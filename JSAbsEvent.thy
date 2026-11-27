theory JSAbsEvent
imports JSRender JSQuerySelector
begin

(* ==========================================================================
   Event absorption

   In the event semantics of JSEvents, dispatching an event
   (make_event_handler) to a target without a matching handler has no
   effect: the state "absorbs" the event unchanged.  This theory formalizes
   this property and its consequences.

   Properties proved:
     1. Absorption by a non-element target
     2. Absorption by a missing handler
     3. Absorption by a non-function handler
     4. Absorption by the wrong event kind
     5. Absorption by the window
     6. Concrete absorption on the canonical dom_state
     7. Heap stability under repeated events
     8. Existence lemma: if an event changes the state, a handler exists
     9. Compatibility with querySelector and tohtml
   ========================================================================== *)

(* --------------------------------------------------------------------------
   Auxiliary lemma: run_handler on a value that is not a VFunction is a no-op.
   -------------------------------------------------------------------------- *)
lemma run_handler_non_function:
  "run_handler target_id h state = state"
  if "!!params body env. h ~= VFunction params body env"
  using that by (cases h; auto)

(* --------------------------------------------------------------------------
   1. ABSORPTION BY A NON-ELEMENT TARGET
   Dispatching an event to a target that is not a VDOMElement leaves the
   state unchanged.
   -------------------------------------------------------------------------- *)
theorem absorb_non_element:
  assumes no: "load_object obj_id state = None"
  shows "make_event_handler ev obj_id state = state"
  using no
  by (induct ev; simp add: make_event_handler.simps)

theorem absorb_non_vdom:
  assumes ld: "load_object obj_id state = Some v"
    and nv: "!!t p. v ~= VDOMElement t p"
  shows "make_event_handler ev obj_id state = state"
  using ld nv
  by (induct ev; simp add: make_event_handler.simps split: js_vle.splits)

(* --------------------------------------------------------------------------
   2. ABSORPTION BY A MISSING HANDLER
   If the element exists but has no handler property for this event kind,
   the state is unchanged.
   -------------------------------------------------------------------------- *)
theorem absorb_no_handler:
  "make_event_handler ev obj_id state = state"
  if "load_object obj_id state = Some (VDOMElement t p)"
    and "get_prop (prop_of_event ev) p = None"
  using that by (induct ev; simp)

(* --------------------------------------------------------------------------
   3. ABSORPTION BY A NON-FUNCTION HANDLER
   If the property exists but its value is not a VFunction, run_handler
   falls into its catch-all case and returns the state unchanged.  This
   covers corrupted handlers and non-function values.
   -------------------------------------------------------------------------- *)
theorem absorb_non_function_handler:
  "make_event_handler ev obj_id state = state"
  if "load_object obj_id state = Some (VDOMElement t p)"
    and "get_prop (prop_of_event ev) p = Some h"
    and "!!params body env. h ~= VFunction params body env"
  using that by (induct ev; simp add: run_handler_non_function)

(* --------------------------------------------------------------------------
   4. ABSORPTION BY THE WRONG EVENT KIND
   If the element has a handler for ev1 but not for ev2, dispatching ev2 is
   absorbed.  This is a direct corollary of absorb_no_handler; the
   assumptions about ev1 only describe the intended scenario and are not
   needed by the proof.
   -------------------------------------------------------------------------- *)
theorem absorb_wrong_event_kind:
  "make_event_handler ev2 obj_id state = state"
  if "get_prop (prop_of_event ev1) p ~= None"
    and "get_prop (prop_of_event ev2) p = None"
    and "ev1 ~= ev2"
    and "load_object obj_id state = Some (VDOMElement t p)"
  using that by (simp add: absorb_no_handler)

(* --------------------------------------------------------------------------
   5. ABSORPTION BY THE WINDOW
   The window (id 0 in the canonical state) is never a VDOMElement and
   therefore absorbs every event.
   -------------------------------------------------------------------------- *)
theorem absorb_event_on_window:
  "make_event_handler ev 0 dom_state = dom_state"
  by (induct ev; eval)

(* --------------------------------------------------------------------------
   6. CONCRETE ABSORPTION ON THE CANONICAL dom_state
   dom_state (see JSDOM) contains:
     id 0: VWindow   -- absorbs every event
     id 1: p#msg     -- no onclick, no onmouseover
     id 2: button    -- has onclick, no onmouseover
   -------------------------------------------------------------------------- *)

(* The paragraph (id 1) has neither a click nor a mouseover handler *)
theorem absorb_click_on_paragraph:
  "make_event_handler EvClick 1 dom_state = dom_state"
  by eval

theorem absorb_mouseover_on_paragraph:
  "make_event_handler EvMouseOver 1 dom_state = dom_state"
  by eval

(* The button (id 2) has no mouseover handler *)
theorem absorb_mouseover_on_button:
  "make_event_handler EvMouseOver 2 dom_state = dom_state"
  by eval

(* The window (id 0) absorbs everything *)
theorem absorb_click_on_window:
  "make_event_handler EvClick 0 dom_state = dom_state"
  by eval

theorem absorb_mouseover_on_window:
  "make_event_handler EvMouseOver 0 dom_state = dom_state"
  by eval

(* Nonexistent target (id 99): absorption by a non-element target *)
theorem absorb_nonexistent_target:
  "make_event_handler ev 99 dom_state = dom_state"
  by (induct ev; eval)

(* --------------------------------------------------------------------------
   7. HEAP STABILITY UNDER REPEATED EVENTS
   Two clicks may differ in Alerts_s (alerts accumulate), but the heap is
   stable: turning the paragraph blue twice is the same as turning it blue
   once (cf. change_element_color_idempotent in JSProofs).
   -------------------------------------------------------------------------- *)

theorem heap_absorption_click_button:
  "Heap_s (make_event_handler EvClick 2 (make_event_handler EvClick 2 dom_state))
   = Heap_s (make_event_handler EvClick 2 dom_state)"
  by eval

(* The paragraph is the same (blue, see
   JSEvents.click_button_turns_paragraph_blue) after one or two clicks. *)
theorem load_paragraph_after_clicks:
  "load_object 1 (make_event_handler EvClick 2 dom_state)
   = load_object 1 (make_event_handler EvClick 2 (make_event_handler EvClick 2 dom_state))"
  by eval

(* --------------------------------------------------------------------------
   8. EXISTENCE OF A HANDLER
   If make_event_handler changes the state, the target element necessarily
   has a handler for the event.  This is the contrapositive of absorption:
   no handler implies absorption, hence an effect implies a handler.
   -------------------------------------------------------------------------- *)

theorem event_effect_implies_handler:
  assumes "make_event_handler ev obj_id state ~= state"
  shows "\<exists>tag p f.
    load_object obj_id state = Some (VDOMElement tag p) \<and>
    get_prop (prop_of_event ev) p = Some f"
using assms
proof (induct ev)
  case EvClick
  then show ?case by (auto split: option.splits js_vle.splits if_splits)
next
  case EvMouseOver
  then show ?case by (auto split: option.splits js_vle.splits if_splits)
qed

(* --------------------------------------------------------------------------
   9. COMPATIBILITY WITH OBSERVERS
   If an event is absorbed, CSS selectors and HTML rendering observe the
   same state.
   -------------------------------------------------------------------------- *)

theorem querySelector_stable_under_absorbed_event:
  "querySelector (make_event_handler ev obj_id state) sel
   = querySelector state sel"
  if "make_event_handler ev obj_id state = state"
  using that by simp

theorem tohtml_stable_under_absorbed_event:
  "tohtml (make_event_handler ev obj_id state) pos = tohtml state pos"
  if "make_event_handler ev obj_id state = state"
  using that by simp

end
