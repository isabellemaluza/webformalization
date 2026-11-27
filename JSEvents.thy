theory JSEvents
imports JSDOM JSEval
begin

(* ==========================================================================
   Event dispatch

   Dispatching an event: find the target DOM element in the heap, read the
   handler property for the event kind (onclick / onmouseover), and run
   its body with the evaluator (JSEval.run_handler), which binds "this"
   and applies the effects of the builtins directly to the state.
   ========================================================================== *)

datatype js_event_kind =
    EvClick
  | EvMouseOver

fun prop_of_event :: "js_event_kind => string" where
  "prop_of_event EvClick      = ''onclick''"
| "prop_of_event EvMouseOver  = ''onmouseover''"

fun make_event_handler :: "js_event_kind => nat => js_state => js_state" where
  "make_event_handler ev_kind target_id state =
     (let prop = prop_of_event ev_kind
      in case load_object target_id state of
           Some (VDOMElement tag props) =>
             (case get_prop prop props of
                Some f => run_handler target_id f state
              | None   => state)
         | _ => state)"

value "dom_state"
value "make_event_handler EvClick 2 dom_state"
value "make_event_handler EvMouseOver 2 dom_state"
value "make_event_handler EvClick 99 dom_state"

value "Alerts_s (make_event_handler EvClick 2 dom_state)"
value "load_object 1 (make_event_handler EvClick 2 dom_state)"

(* --------------------------------------------------------------------------
   Behaviour of the sample button: clicking it records the alert and turns
   the paragraph (id 1) blue, while the button itself (id 2) is unchanged.
   -------------------------------------------------------------------------- *)

lemma click_button_alerts:
  "Alerts_s (make_event_handler EvClick 2 dom_state) = [''Ola'']"
  by eval

lemma click_button_turns_paragraph_blue:
  "load_object 1 (make_event_handler EvClick 2 dom_state) =
   Some (VDOMElement ''p''
           [(''text'', VString ''Ola''),
            (''id'', VString ''msg''),
            (''color'', VString ''blue'')])"
  by eval

lemma click_button_keeps_button:
  "load_object 2 (make_event_handler EvClick 2 dom_state) =
   load_object 2 dom_state"
  by eval

end
