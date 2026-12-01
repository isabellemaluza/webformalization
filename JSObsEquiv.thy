(*  Title:      WebFormalization/JSObsEquiv.thy
    Authors:    Isabelle Maluza Paes dos Reis and Alexandre Garcia de Oliveira
*)

section \<open>Observational equivalence\<close>

theory JSObsEquiv
imports JSRender JSLocality JSProofs JSAbsEvent
begin

text \<open>
Two states are observationally equivalent when they produce the same rendered HTML and the same alert history.
\<close>

definition observable ::
  "js_state => dom_pos => html_node list * string list"
where
  "observable s pos =
     (tohtml s pos, Alerts_s s)"


definition obs_equiv ::
  "js_state => js_state => dom_pos => bool"
where
  "obs_equiv s1 s2 p =
     (tohtml s1 p = tohtml s2 p &
      Alerts_s s1 = Alerts_s s2)"


subsection \<open>Characterization through observable\<close>

lemma obs_equiv_iff_observable:
  "obs_equiv s1 s2 p =
   (observable s1 p = observable s2 p)"
  by (simp add: obs_equiv_def observable_def)


subsection \<open>Basic properties\<close>

lemma obs_equiv_refl:
  "obs_equiv s s p"
  by (simp add: obs_equiv_def)


lemma obs_equiv_sym:
  assumes E:
    "obs_equiv s1 s2 p"
  shows
    "obs_equiv s2 s1 p"
  using E
  by (simp add: obs_equiv_def)


lemma obs_equiv_trans:
  assumes E12:
    "obs_equiv s1 s2 p"
  and E23:
    "obs_equiv s2 s3 p"
  shows
    "obs_equiv s1 s3 p"
  using E12 E23
  by (auto simp: obs_equiv_def)


subsection \<open>State equality implies observational equivalence\<close>

lemma state_eq_imp_obs_equiv:
  assumes EQ:
    "s1 = s2"
  shows
    "obs_equiv s1 s2 p"
  using EQ
  by (simp add: obs_equiv_def)


subsection \<open>Projection lemmas\<close>

lemma obs_equiv_tohtml:
  assumes E:
    "obs_equiv s1 s2 p"
  shows
    "tohtml s1 p = tohtml s2 p"
  using E
  by (simp add: obs_equiv_def)


lemma obs_equiv_alerts:
  assumes E:
    "obs_equiv s1 s2 p"
  shows
    "Alerts_s s1 = Alerts_s s2"
  using E
  by (simp add: obs_equiv_def)


subsection \<open>Event absorption\<close>

theorem absorbed_event_preserves_obs_equiv:
  assumes ABS:
    "make_event_handler ev obj_id s = s"
  shows
    "obs_equiv (make_event_handler ev obj_id s) s p"
  using ABS
  by (simp add: obs_equiv_def)


theorem absorption_implies_obs_stable:
  assumes ABS:
    "make_event_handler ev obj_id s = s"
  shows
    "tohtml (make_event_handler ev obj_id s) p =
     tohtml s p"
  using ABS
  by simp


theorem absorption_implies_alerts_stable:
  assumes ABS:
    "make_event_handler ev obj_id s = s"
  shows
    "Alerts_s (make_event_handler ev obj_id s) =
     Alerts_s s"
  using ABS
  by simp


subsection \<open>Idempotence gives observational equivalence\<close>

theorem color_change_idempotent_obs:
  "obs_equiv
     (change_element_color i c
        (change_element_color i c s))
     (change_element_color i c s)
     p"
proof -
  have EQ:
    "change_element_color i c
       (change_element_color i c s)
     =
     change_element_color i c s"
    by (rule change_element_color_idempotent)

  show ?thesis
    using EQ
    by (simp add: obs_equiv_def)
qed


subsection \<open>Equal color-change results are observationally equivalent\<close>

lemma color_change_same_result_obs:
  assumes EQ:
    "change_element_color i c1 s =
     change_element_color i c2 s"
  shows
    "obs_equiv
       (change_element_color i c1 s)
       (change_element_color i c2 s)
       p"
  using EQ
  by (simp add: obs_equiv_def)


subsection \<open>Concrete absorbed-event examples\<close>

lemma absorbed_click_on_paragraph_obs:
  "obs_equiv
     (make_event_handler EvClick 1 dom_state)
     dom_state
     sample_pos"
proof -
  have ABS:
    "make_event_handler EvClick 1 dom_state =
     dom_state"
    by (rule absorb_click_on_paragraph)

  show ?thesis
    using ABS
    by (simp add: obs_equiv_def)
qed


lemma absorbed_mouseover_on_paragraph_obs:
  "obs_equiv
     (make_event_handler EvMouseOver 1 dom_state)
     dom_state
     sample_pos"
proof -
  have ABS:
    "make_event_handler EvMouseOver 1 dom_state =
     dom_state"
    by (rule absorb_mouseover_on_paragraph)

  show ?thesis
    using ABS
    by (simp add: obs_equiv_def)
qed


lemma absorbed_mouseover_on_button_obs:
  "obs_equiv
     (make_event_handler EvMouseOver 2 dom_state)
     dom_state
     sample_pos"
proof -
  have ABS:
    "make_event_handler EvMouseOver 2 dom_state =
     dom_state"
    by (rule absorb_mouseover_on_button)

  show ?thesis
    using ABS
    by (simp add: obs_equiv_def)
qed


lemma absorbed_click_on_window_obs:
  "obs_equiv
     (make_event_handler EvClick 0 dom_state)
     dom_state
     sample_pos"
proof -
  have ABS:
    "make_event_handler EvClick 0 dom_state =
     dom_state"
    by (rule absorb_click_on_window)

  show ?thesis
    using ABS
    by (simp add: obs_equiv_def)
qed


lemma absorbed_nonexistent_target_obs:
  "obs_equiv
     (make_event_handler ev 99 dom_state)
     dom_state
     sample_pos"
proof -
  have ABS:
    "make_event_handler ev 99 dom_state =
     dom_state"
    by (rule absorb_nonexistent_target)

  show ?thesis
    using ABS
    by (simp add: obs_equiv_def)
qed


end
