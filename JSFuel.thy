theory JSFuel
imports JSEval
begin

(* ==========================================================================
   Fuel monotonicity

   If an evaluation finishes (does not run out of fuel) with fuel n, then
   it finishes with the SAME value and the SAME final state with any fuel
   m >= n.  This justifies the use of a fixed default_fuel: the result of a
   finished evaluation does not depend on the amount of fuel.

   The property relies on fuel exhaustion being propagated (None) instead
   of being turned into an ordinary value; see JSEval.
   ========================================================================== *)

definition eval_succeeds :: "nat => expr => js_state => bool" where
  "eval_succeeds n e s = (eval_expr_fuel n e s ~= None)"

lemma eval_expr_fuel_0:
  "eval_expr_fuel 0 e s = None"
  by simp

lemma eval_exprs_fuel_0:
  "eval_exprs_fuel 0 es s = None"
  by simp


(* --------------------------------------------------------------------------
   One additional unit of fuel does not change a finished evaluation.
   Proved by induction on the fuel, simultaneously for expressions and
   expression lists.
   -------------------------------------------------------------------------- *)

lemma eval_fuel_step:
  "(ALL e s. eval_expr_fuel n e s ~= None -->
             eval_expr_fuel (Suc n) e s = eval_expr_fuel n e s) &
   (ALL es s. eval_exprs_fuel n es s ~= None -->
              eval_exprs_fuel (Suc n) es s = eval_exprs_fuel n es s)"
proof (induct n)
  case 0
  show ?case by simp
next
  case (Suc n)

  have IH1:
    "!!e s. eval_expr_fuel n e s ~= None ==>
            eval_expr_fuel (Suc n) e s = eval_expr_fuel n e s"
    using Suc by blast

  have IH2:
    "!!es s. eval_exprs_fuel n es s ~= None ==>
             eval_exprs_fuel (Suc n) es s = eval_exprs_fuel n es s"
    using Suc by blast

  have E:
    "ALL e s. eval_expr_fuel (Suc n) e s ~= None -->
              eval_expr_fuel (Suc (Suc n)) e s = eval_expr_fuel (Suc n) e s"
  proof (intro allI impI)
    fix e s
    assume H: "eval_expr_fuel (Suc n) e s ~= None"
    then show "eval_expr_fuel (Suc (Suc n)) e s = eval_expr_fuel (Suc n) e s"
      by (cases e)
         (auto simp: IH1 IH2 split: option.splits prod.splits js_vle.splits if_splits)
  qed

  have L:
    "ALL es s. eval_exprs_fuel (Suc n) es s ~= None -->
               eval_exprs_fuel (Suc (Suc n)) es s = eval_exprs_fuel (Suc n) es s"
  proof (intro allI impI)
    fix es s
    assume H: "eval_exprs_fuel (Suc n) es s ~= None"
    then show "eval_exprs_fuel (Suc (Suc n)) es s = eval_exprs_fuel (Suc n) es s"
      by (cases es)
         (auto simp: IH1 IH2 split: option.splits prod.splits)
  qed

  from E L show ?case by blast
qed

lemma eval_expr_fuel_Suc:
  "eval_expr_fuel n e s ~= None ==>
   eval_expr_fuel (Suc n) e s = eval_expr_fuel n e s"
  using eval_fuel_step by blast

lemma eval_exprs_fuel_Suc:
  "eval_exprs_fuel n es s ~= None ==>
   eval_exprs_fuel (Suc n) es s = eval_exprs_fuel n es s"
  using eval_fuel_step by blast


(* --------------------------------------------------------------------------
   Fuel monotonicity
   -------------------------------------------------------------------------- *)

theorem eval_expr_fuel_mono:
  assumes EV: "eval_expr_fuel n e s = Some r"
      and LE: "n <= m"
  shows "eval_expr_fuel m e s = Some r"
  using LE
proof (induct rule: dec_induct)
  case base
  show ?case using EV .
next
  case (step k)
  then show ?case by (simp add: eval_expr_fuel_Suc)
qed

theorem eval_exprs_fuel_mono:
  assumes EV: "eval_exprs_fuel n es s = Some rs"
      and LE: "n <= m"
  shows "eval_exprs_fuel m es s = Some rs"
  using LE
proof (induct rule: dec_induct)
  case base
  show ?case using EV .
next
  case (step k)
  then show ?case by (simp add: eval_exprs_fuel_Suc)
qed

corollary eval_succeeds_mono:
  assumes "eval_succeeds n e s" "n <= m"
  shows "eval_expr_fuel m e s = eval_expr_fuel n e s"
proof -
  from assms(1) obtain r where R: "eval_expr_fuel n e s = Some r"
    by (auto simp: eval_succeeds_def)
  from eval_expr_fuel_mono [OF R assms(2)] R show ?thesis
    by simp
qed

(* A finished evaluation with the default fuel gives the same result with
   any larger amount of fuel. *)
corollary eval_expr_stable:
  assumes "eval_expr e s = Some r" "default_fuel <= m"
  shows "eval_expr_fuel m e s = Some r"
proof -
  from assms(1) have "eval_expr_fuel default_fuel e s = Some r"
    by (simp add: eval_expr_def)
  from eval_expr_fuel_mono [OF this assms(2)] show ?thesis .
qed


(* --------------------------------------------------------------------------
   Executable example: the sequence below needs 4 units of fuel.  With
   less fuel it does not finish; with 4 or more it always gives the same
   result (the alert is recorded).
   -------------------------------------------------------------------------- *)

definition fuel_example :: expr where
  "fuel_example =
     ESeq (ECall (EVar ''alert'') [EConst (VString ''x'')])
          (EConst (VNumber 1))"

value "eval_expr_fuel 3 fuel_example browser_init_state"
value "eval_expr_fuel 4 fuel_example browser_init_state"
value "eval_expr_fuel 10 fuel_example browser_init_state"

end