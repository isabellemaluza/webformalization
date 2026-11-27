theory JSEval
imports JSMemoryModel
begin

(* ==========================================================================
   Expression evaluator

   eval_expr_fuel is total thanks to an explicit fuel argument; it threads
   the state through evaluation and supports assignment and closures.
   Unbound variables are looked up among the globals of the window (heap
   id 0), so the builtins alert, changeColor, createElement and
   getElementById are resolved there.  Builtins update the js_state
   directly in the same evaluation step.

   Fuel exhaustion and runtime errors are kept apart:
     - None                     : evaluation ran out of fuel;
     - Some (VTypeError m, st)  : evaluation finished with a runtime error.
   Running out of fuel in any sub-evaluation makes the whole evaluation
   return None.  This is what makes fuel monotonicity provable (JSFuel).
   ========================================================================== *)

fun is_truthy :: "js_vle => bool" where
  "is_truthy (VBool b)        = b"
| "is_truthy VNull            = False"
| "is_truthy VUndefined       = False"
| "is_truthy VNaN             = False"
| "is_truthy (VNumber n)      = (n ~= 0)"
| "is_truthy (VString s)      = (s ~= '''')"
| "is_truthy (VObject _)      = True"
| "is_truthy (VDOMElement _ _) = True"
| "is_truthy (VWindow _)      = True"
| "is_truthy (VRef _)         = True"
| "is_truthy (VFunction _ _ _) = True"
| "is_truthy (VBuiltin _)     = True"
| "is_truthy (VTypeError _)   = False"

fun eval_binop :: "string => js_vle => js_vle => js_vle" where
  "eval_binop ''+'' (VNumber a) (VNumber b) = VNumber (a + b)"
| "eval_binop op _ _ = VTypeError (''Unsupported binop: '' @ op)"

(* Application of a builtin to already evaluated arguments.  Builtins never
   consume fuel. *)
fun apply_builtin :: "builtin => js_vle list => js_state => (js_vle * js_state)" where
  "apply_builtin BAlert vargs st =
     (case vargs of
        [VString msg] => (VUndefined, st(|Alerts_s := Alerts_s st @ [msg]|))
      | _             => (VTypeError ''alert: bad args'', st))"
| "apply_builtin BChangeColor vargs st =
     (case vargs of
        [VRef obj_id, VString color] =>
          (VUndefined, change_element_color obj_id color st)
      | _ => (VTypeError ''changeColor: bad args'', st))"
| "apply_builtin BCreateElement vargs st =
     (case vargs of
        [VString tag] =>
          (let (new_id, st1) = alloc_dom_element tag [] st
           in (VRef new_id, st1))
      | _ => (VTypeError ''createElement: bad args'', st))"
| "apply_builtin BGetElementById vargs st =
     (case vargs of
        [VString x] =>
          (case element_by_id x st of
             Some k => (VRef k, st)
           | None   => (VNull, st))
      | _ => (VTypeError ''getElementById: bad args'', st))"

fun eval_expr_fuel  :: "nat => expr => js_state => (js_vle * js_state) option"
and eval_exprs_fuel :: "nat => expr list => js_state => (js_vle list * js_state) option"
where
  "eval_expr_fuel 0 e st = None"

| "eval_expr_fuel (Suc n) (EConst v) st = Some (v, st)"

| "eval_expr_fuel (Suc n) (EVar x) st =
     (case load_var x st of
        Some v => Some (v, st)
      | None =>
          (case load_global x st of
             Some v => Some (v, st)
           | None   => Some (VUndefined, st)))"

| "eval_expr_fuel (Suc n) (EAssign x e) st =
     (case eval_expr_fuel n e st of
        None => None
      | Some (v, st1) => Some (v, write_var x v st1))"

| "eval_expr_fuel (Suc n) (EBinOp op e1 e2) st =
     (case eval_expr_fuel n e1 st of
        None => None
      | Some (v1, st1) =>
          (case eval_expr_fuel n e2 st1 of
             None => None
           | Some (v2, st2) => Some (eval_binop op v1 v2, st2)))"

| "eval_expr_fuel (Suc n) (EIf c t f) st =
     (case eval_expr_fuel n c st of
        None => None
      | Some (vc, st1) =>
          (if is_truthy vc then eval_expr_fuel n t st1 else eval_expr_fuel n f st1))"

| "eval_expr_fuel (Suc n) (ESeq e1 e2) st =
     (case eval_expr_fuel n e1 st of
        None => None
      | Some (_, st1) => eval_expr_fuel n e2 st1)"

| "eval_expr_fuel (Suc n) (EReturn e) st = eval_expr_fuel n e st"

| "eval_expr_fuel (Suc n) (ECall fexp args) st =
     (case eval_expr_fuel n fexp st of
        None => None
      | Some (vf, st1) =>
          (case eval_exprs_fuel n args st1 of
             None => None
           | Some (vargs, st2) =>
               (case vf of
                  VBuiltin b => Some (apply_builtin b vargs st2)
                | VFunction params body clos_env =>
                    (case eval_expr_fuel n body
                            (push_frame (zip params vargs @ clos_env) st2) of
                       None => None
                     | Some (vres, st3) => Some (vres, pop_frame st3))
                | _ => Some (VTypeError ''Call on non-function'', st2))))"

| "eval_exprs_fuel 0 es st = None"
| "eval_exprs_fuel (Suc n) [] st = Some ([], st)"
| "eval_exprs_fuel (Suc n) (e # es) st =
     (case eval_expr_fuel n e st of
        None => None
      | Some (v1, st1) =>
          (case eval_exprs_fuel n es st1 of
             None => None
           | Some (vs, st2) => Some (v1 # vs, st2)))"

definition default_fuel :: nat where
  "default_fuel = 200"

definition eval_expr :: "expr => js_state => (js_vle * js_state) option" where
  "eval_expr e st = eval_expr_fuel default_fuel e st"

definition eval_exprs :: "expr list => js_state => (js_vle list * js_state) option" where
  "eval_exprs es st = eval_exprs_fuel default_fuel es st"

(* Runs the body of an event handler (e.g. onclick) attached to element
   target_id, binding "this" to a reference to that element.  If the
   handler runs out of fuel, the event has no effect.  Used by
   JSEvents.make_event_handler. *)
fun run_handler :: "nat => js_vle => js_state => js_state" where
  "run_handler target_id (VFunction params body clos_env) st =
     (case eval_expr body (push_frame (clos_env @ [(''this'', VRef target_id)]) st) of
        None          => st
      | Some (_, st1) => pop_frame st1)"
| "run_handler _ _ st = st"

value "eval_expr (EBinOp ''+'' (EConst (VNumber 1)) (EConst (VNumber 2))) browser_init_state"
value "eval_expr (ECall (EVar ''alert'') [EConst (VString ''oi'')]) browser_init_state"

end