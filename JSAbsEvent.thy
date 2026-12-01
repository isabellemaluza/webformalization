(*  Title:      WebFormalization/JSAbsEvent.thy
    Authors:    Isabelle Maluza Paes dos Reis and Alexandre Garcia de Oliveira
*)

section \<open>Event absorption\<close>

theory JSAbsEvent
imports JSRender JSQuerySelector
begin

text \<open>
In the event semantics of JSEvents, dispatching an event (\<^verbatim>\<open>make_event_handler\<close>) to a target without a matching handler has no effect: the state "absorbs" the event unchanged. This theory formalizes this property and its consequences.

Properties proved:

  \<^item> Absorption by a non-element target
  \<^item> Absorption by a missing handler
  \<^item> Absorption by a non-function handler
  \<^item> Absorption by the wrong event kind
  \<^item> Absorption by the window
  \<^item> Concrete absorption on the canonical \<^verbatim>\<open>dom_state\<close>
  \<^item> Heap stability under repeated events
  \<^item> Existence lemma: if an event changes the state, a handler exists
  \<^item> Compatibility with querySelector and tohtml
\<close>

text \<open>
Auxiliary lemma: \<^verbatim>\<open>run_handler\<close> on a value that is not a VFunction is a no-op.
\<close>
lemma run_handler_non_function:
  "run_handler target_id h state = state"
  if "!!params body env. h ~= VFunction params body env"
  using that by (cases h; auto)

subsection \<open>Absorption by a non-element target\<close>

text \<open>
Dispatching an event to a target that is not a VDOMElement leaves the state unchanged.
\<close>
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

subsection \<open>Absorption by a missing handler\<close>

text \<open>
If the element exists but has no handler property for this event kind, the state is unchanged.
\<close>
theorem absorb_no_handler:
  "make_event_handler ev obj_id state = state"
  if "load_object obj_id state = Some (VDOMElement t p)"
    and "get_prop (prop_of_event ev) p = None"
  using that by (induct ev; simp)

subsection \<open>Absorption by a non-function handler\<close>

text \<open>
If the property exists but its value is not a VFunction, \<^verbatim>\<open>run_handler\<close> falls into its catch-all case and returns the state unchanged. This covers corrupted handlers and non-function values.
\<close>
theorem absorb_non_function_handler:
  "make_event_handler ev obj_id state = state"
  if "load_object obj_id state = Some (VDOMElement t p)"
    and "get_prop (prop_of_event ev) p = Some h"
    and "!!params body env. h ~= VFunction params body env"
  using that by (induct ev; simp add: run_handler_non_function)

subsection \<open>Absorption by the wrong event kind\<close>

text \<open>
If the element has a handler for ev1 but not for ev2, dispatching ev2 is absorbed. This is a direct corollary of \<^verbatim>\<open>absorb_no_handler\<close>; the assumptions about ev1 only describe the intended scenario and are not needed by the proof.
\<close>
theorem absorb_wrong_event_kind:
  "make_event_handler ev2 obj_id state = state"
  if "get_prop (prop_of_event ev1) p ~= None"
    and "get_prop (prop_of_event ev2) p = None"
    and "ev1 ~= ev2"
    and "load_object obj_id state = Some (VDOMElement t p)"
  using that by (simp add: absorb_no_handler)

subsection \<open>Absorption by the window\<close>

text \<open>
The window (id 0 in the canonical state) is never a VDOMElement and therefore absorbs every event.
\<close>
theorem absorb_event_on_window:
  "make_event_handler ev 0 dom_state = dom_state"
  by (induct ev; eval)

subsection \<open>Concrete absorption on the canonical DOM state\<close>

text \<open>
\<^verbatim>\<open>dom_state\<close> (see JSDOM) contains:

  \<^item> id 0: VWindow -- absorbs every event
  \<^item> id 1: \<^verbatim>\<open>p#msg\<close> -- no onclick, no onmouseover
  \<^item> id 2: button -- has onclick, no onmouseover
\<close>

text \<open>
The paragraph (id 1) has neither a click nor a mouseover handler
\<close>
theorem absorb_click_on_paragraph:
  "make_event_handler EvClick 1 dom_state = dom_state"
  by eval

theorem absorb_mouseover_on_paragraph:
  "make_event_handler EvMouseOver 1 dom_state = dom_state"
  by eval

text \<open>
The button (id 2) has no mouseover handler
\<close>
theorem absorb_mouseover_on_button:
  "make_event_handler EvMouseOver 2 dom_state = dom_state"
  by eval

text \<open>
The window (id 0) absorbs everything
\<close>
theorem absorb_click_on_window:
  "make_event_handler EvClick 0 dom_state = dom_state"
  by eval

theorem absorb_mouseover_on_window:
  "make_event_handler EvMouseOver 0 dom_state = dom_state"
  by eval

text \<open>
Nonexistent target (id 99): absorption by a non-element target
\<close>
theorem absorb_nonexistent_target:
  "make_event_handler ev 99 dom_state = dom_state"
  by (induct ev; eval)

subsection \<open>Heap stability under repeated events\<close>

text \<open>
Two clicks may differ in \<^verbatim>\<open>Alerts_s\<close> (alerts accumulate), but the heap is stable: turning the paragraph blue twice is the same as turning it blue once (cf. \<^verbatim>\<open>change_element_color_idempotent\<close> in JSProofs).
\<close>

theorem heap_absorption_click_button:
  "Heap_s (make_event_handler EvClick 2 (make_event_handler EvClick 2 dom_state))
   = Heap_s (make_event_handler EvClick 2 dom_state)"
  by eval

text \<open>
The paragraph is the same (blue, see \<^verbatim>\<open>JSEvents.click_button_turns_paragraph_blue\<close>) after one or two clicks.
\<close>
theorem load_paragraph_after_clicks:
  "load_object 1 (make_event_handler EvClick 2 dom_state)
   = load_object 1 (make_event_handler EvClick 2 (make_event_handler EvClick 2 dom_state))"
  by eval

subsection \<open>Existence of a handler\<close>

text \<open>
If \<^verbatim>\<open>make_event_handler\<close> changes the state, the target element necessarily has a handler for the event. This is the contrapositive of absorption: no handler implies absorption, hence an effect implies a handler.
\<close>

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

subsection \<open>Compatibility with observers\<close>

text \<open>
If an event is absorbed, CSS selectors and HTML rendering observe the same state.
\<close>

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
