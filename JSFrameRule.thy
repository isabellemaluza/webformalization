(*  Title:      WebFormalization/JSFrameRule.thy
    Authors:    Isabelle Maluza Paes dos Reis and Alexandre Garcia de Oliveira
*)

section \<open>Frame rules and event reordering\<close>

theory JSFrameRule
imports JSObsEquiv JSFuel
begin

text \<open>
This theory proves three kinds of results:

  \<^item> Heap-level frame rules: writes to distinct heap cells commute up to extensional heap equivalence (\<^verbatim>\<open>heap_ext_eq\<close>).
  \<^item> Event reordering: two events whose handlers change the color of DISTINCT elements commute, for ANY state in which the handlers are installed and the builtin changeColor is visible. The result is proved against the real event semantics (\<^verbatim>\<open>make_event_handler\<close>, which runs the handler body with the evaluator of JSEval); nothing is assumed about the intermediate states.
  \<^item> Last-write-wins law for repeated color changes of the same element.

Two executions are compared with \<^verbatim>\<open>state_equiv\<close>: same heap contents (\<^verbatim>\<open>heap_ext_eq\<close>), same stack, same alerts and same event queue. Exact equality of states does not hold in general, because the heap is a list whose order depends on the order of the writes (see the example \<^verbatim>\<open>two_buttons_heaps_differ\<close> below).
\<close>


subsection \<open>Heap-level frame rule\<close>

theorem frame_rule_write_object:
  assumes IJ: "i ~= j"
  shows
    "heap_ext_eq
       (write_object i vi
         (write_object j vj s))
       (write_object j vj
         (write_object i vi s))"
  using IJ
  by (rule write_object_commute_ext)


theorem frame_rule_write_dom_element:
  assumes IJ: "i ~= j"
  shows
    "heap_ext_eq
       (write_dom_element i tag_i props_i
         (write_dom_element j tag_j props_j s))
       (write_dom_element j tag_j props_j
         (write_dom_element i tag_i props_i s))"
  using IJ
  by (rule write_dom_element_commute_ext)


subsection \<open>Locality of color change\<close>

lemma frame_rule_change_color_load:
  assumes IJ: "i ~= j"
  shows
    "load_object i
       (change_element_color j color s)
     =
     load_object i s"
  using IJ
  by (rule load_object_change_color_independent)


text \<open>
What \<^verbatim>\<open>load_object\<close> observes after a color change, for any identifier.
\<close>
lemma load_object_change_color:
  "load_object x (change_element_color k c s) =
   (if x = k then
      (case load_object k s of
         Some (VDOMElement tag props) =>
           Some (VDOMElement tag (update_prop ''color'' (VString c) props))
       | v => v)
    else load_object x s)"
proof (cases "x = k")
  case False
  then show ?thesis
    by (simp add: load_object_change_color_independent
             del: load_object.simps change_element_color.simps)
next
  case True
  then show ?thesis
    by (auto simp: load_object_write_dom_same
             simp del: load_object.simps write_dom_element.simps
             split: option.splits js_vle.splits)
qed


text \<open>
Color changes on distinct elements commute up to \<^verbatim>\<open>heap_ext_eq\<close>.
\<close>
lemma change_color_commute_ext:
  assumes D: "k1 ~= k2"
  shows
    "heap_ext_eq
       (change_element_color k2 c2 (change_element_color k1 c1 s))
       (change_element_color k1 c1 (change_element_color k2 c2 s))"
  unfolding heap_ext_eq_def
proof
  fix x
  from D have D': "k2 ~= k1"
    by (rule not_sym)
  show
    "load_object x (change_element_color k2 c2 (change_element_color k1 c1 s)) =
     load_object x (change_element_color k1 c1 (change_element_color k2 c2 s))"
    using D D'
    by (cases "x = k1"; cases "x = k2";
        simp add: load_object_change_color
             del: load_object.simps change_element_color.simps)
qed


text \<open>
A color change touches only the heap.
\<close>
lemma change_color_Stack:
  "Stack_s (change_element_color k c s) = Stack_s s"
  by (auto simp: Let_def split: option.splits js_vle.splits)

lemma change_color_Alerts:
  "Alerts_s (change_element_color k c s) = Alerts_s s"
  by (auto simp: Let_def split: option.splits js_vle.splits)

lemma change_color_Events:
  "Events_s (change_element_color k c s) = Events_s s"
  by (auto simp: Let_def split: option.splits js_vle.splits)


subsection \<open>Event sequences\<close>

fun run_events ::
  "(js_event_kind * nat) list => js_state => js_state"
where
  "run_events [] s = s"
| "run_events ((ev, target) # rest) s =
     run_events rest
       (make_event_handler ev target s)"


lemma run_events_Nil:
  "run_events [] s = s"
  by simp


lemma run_events_single:
  "run_events [(ev, i)] s =
   make_event_handler ev i s"
  by simp


lemma run_events_two:
  "run_events [(ev_i, i), (ev_j, j)] s =
   make_event_handler ev_j j
     (make_event_handler ev_i i s)"
  by simp


subsection \<open>Equivalence of executions\<close>

definition state_equiv :: "js_state => js_state => bool" where
  "state_equiv s1 s2 =
     (heap_ext_eq s1 s2 &
      Stack_s s1 = Stack_s s2 &
      Alerts_s s1 = Alerts_s s2 &
      Events_s s1 = Events_s s2)"

lemma state_equiv_refl:
  "state_equiv s s"
  by (simp add: state_equiv_def heap_ext_eq_refl)


subsection \<open>Color handlers\<close>

text \<open>
A color handler is an event handler whose body is a call \<^verbatim>\<open>changeColor(ref, c)\<close>, where \<^verbatim>\<open>ref\<close> is a constant reference to an element k and \<^verbatim>\<open>c\<close> is a color. An event (ev, i) is a color event in state s if element i has such a handler installed for ev. The environment is well-behaved (\<^verbatim>\<open>js_env_ok\<close>) if the global changeColor is the builtin and is not shadowed by a local variable on the stack.
\<close>

definition color_body :: "nat => string => expr" where
  "color_body k c =
     ECall (EVar ''changeColor'') [EConst (VRef k), EConst (VString c)]"

definition color_event ::
  "js_state => js_event_kind => nat => nat => string => bool"
where
  "color_event s ev i k c =
     (EX tag props.
        load_object i s = Some (VDOMElement tag props) &
        get_prop (prop_of_event ev) props = Some (VFunction [] (color_body k c) []))"

definition js_env_ok :: "js_state => bool" where
  "js_env_ok s =
     (load_global ''changeColor'' s = Some (VBuiltin BChangeColor) &
      lookup_stack ''changeColor'' (Stack_s s) = None)"


subsubsection \<open>Auxiliary facts about frames and properties\<close>

lemma pop_frame_push_frame:
  "pop_frame (push_frame f s) = s"
  by simp

lemma change_element_color_push_frame:
  "change_element_color k c (push_frame f s) =
   push_frame f (change_element_color k c s)"
  by (auto simp: Let_def split: option.splits js_vle.splits)

lemma get_prop_update_other:
  "k ~= key ==> get_prop k (update_prop key v ps) = get_prop k ps"
  by (induct key v ps rule: update_prop.induct) auto

lemma prop_of_event_not_color:
  "prop_of_event ev ~= ''color''"
  by (cases ev) simp_all

lemma load_global_window:
  "load_global x s = Some v ==> EX w. load_object 0 s = Some (VWindow w)"
  by (auto simp del: load_object.simps split: option.splits js_vle.splits)


subsubsection \<open>Evaluation of a color handler\<close>

lemma eval_color_body:
  assumes G: "load_global ''changeColor'' s = Some (VBuiltin BChangeColor)"
      and V: "load_var ''changeColor'' s = None"
  shows
    "eval_expr_fuel (Suc (Suc (Suc (Suc n)))) (color_body k c) s =
     Some (VUndefined, change_element_color k c s)"
  using G V
  by (simp add: color_body_def
           del: load_var.simps load_global.simps change_element_color.simps)

lemma run_color_handler:
  assumes G: "load_global ''changeColor'' s = Some (VBuiltin BChangeColor)"
      and V: "lookup_stack ''changeColor'' (Stack_s s) = None"
  shows
    "run_handler i (VFunction [] (color_body k c) []) s =
     change_element_color k c s"
proof -
  have G1:
    "load_global ''changeColor'' (push_frame [(''this'', VRef i)] s) =
     Some (VBuiltin BChangeColor)"
    using G by simp
  have V1:
    "load_var ''changeColor'' (push_frame [(''this'', VRef i)] s) = None"
    using V by simp
  have F: "default_fuel = Suc (Suc (Suc (Suc 196)))"
    by (simp add: default_fuel_def)
  have E:
    "eval_expr (color_body k c) (push_frame [(''this'', VRef i)] s) =
     Some (VUndefined,
           change_element_color k c (push_frame [(''this'', VRef i)] s))"
    unfolding eval_expr_def F
    by (rule eval_color_body [OF G1 V1])
  show ?thesis
    using E
    by (simp add: change_element_color_push_frame pop_frame_push_frame
             del: push_frame.simps pop_frame.simps change_element_color.simps)
qed


subsubsection \<open>Effect of a color event: exactly one color change\<close>

lemma color_event_effect:
  assumes C: "color_event s ev i k c"
      and ENV: "js_env_ok s"
  shows "make_event_handler ev i s = change_element_color k c s"
proof -
  from C obtain tag props where
    L: "load_object i s = Some (VDOMElement tag props)" and
    H: "get_prop (prop_of_event ev) props = Some (VFunction [] (color_body k c) [])"
    unfolding color_event_def by blast
  from ENV have
    G: "load_global ''changeColor'' s = Some (VBuiltin BChangeColor)" and
    V: "lookup_stack ''changeColor'' (Stack_s s) = None"
    unfolding js_env_ok_def by blast+
  have "make_event_handler ev i s =
        run_handler i (VFunction [] (color_body k c) []) s"
    using L H
    by (simp add: Let_def del: load_object.simps run_handler.simps)
  also have "... = change_element_color k c s"
    by (rule run_color_handler [OF G V])
  finally show ?thesis .
qed


subsubsection \<open>Color changes preserve installed handlers and the environment\<close>

lemma handler_preserved_by_color:
  assumes L: "load_object i s = Some (VDOMElement tag props)"
  shows
    "EX tag' props'.
       load_object i (change_element_color k c s) = Some (VDOMElement tag' props') &
       get_prop (prop_of_event ev) props' = get_prop (prop_of_event ev) props"
proof (cases "i = k")
  case True
  have W:
    "change_element_color k c s =
     write_dom_element k tag (update_prop ''color'' (VString c) props) s"
    using True L
    by (simp del: load_object.simps write_dom_element.simps)
  have X:
    "load_object i (change_element_color k c s) =
     Some (VDOMElement tag (update_prop ''color'' (VString c) props))"
    using True W
    by (simp add: load_object_write_dom_same
             del: load_object.simps write_dom_element.simps
                  change_element_color.simps)
  show ?thesis
  proof (intro exI conjI)
    show
      "load_object i (change_element_color k c s) =
       Some (VDOMElement tag (update_prop ''color'' (VString c) props))"
      by (rule X)
    show
      "get_prop (prop_of_event ev) (update_prop ''color'' (VString c) props) =
       get_prop (prop_of_event ev) props"
      by (simp add: get_prop_update_other prop_of_event_not_color)
  qed
next
  case False
  have Y: "load_object i (change_element_color k c s) = load_object i s"
    using False by (rule load_object_change_color_independent)
  have Z: "load_object i (change_element_color k c s) = Some (VDOMElement tag props)"
    by (simp only: Y L)
  then show ?thesis
    by blast
qed

lemma color_event_change:
  assumes C: "color_event s ev i k c"
  shows "color_event (change_element_color k' c' s) ev i k c"
proof -
  from C obtain tag props where
    L: "load_object i s = Some (VDOMElement tag props)" and
    H: "get_prop (prop_of_event ev) props = Some (VFunction [] (color_body k c) [])"
    unfolding color_event_def by blast
  from handler_preserved_by_color [OF L, where k = k' and c = c' and ev = ev]
  obtain tag' props' where
    L': "load_object i (change_element_color k' c' s) = Some (VDOMElement tag' props')" and
    E: "get_prop (prop_of_event ev) props' = get_prop (prop_of_event ev) props"
    by blast
  show ?thesis
    unfolding color_event_def
  proof (intro exI conjI)
    show "load_object i (change_element_color k' c' s) = Some (VDOMElement tag' props')"
      by (rule L')
    show "get_prop (prop_of_event ev) props' = Some (VFunction [] (color_body k c) [])"
      using E H by simp
  qed
qed

lemma load_global_change_color:
  assumes W: "load_object 0 s = Some (VWindow w)"
  shows "load_global x (change_element_color k c s) = load_global x s"
proof (cases "k = 0")
  case True
  then show ?thesis
    using W by (simp del: load_object.simps)
next
  case False
  from False have NZ: "0 ~= k"
    by simp
  have L: "load_object 0 (change_element_color k c s) = load_object 0 s"
    by (rule load_object_change_color_independent [OF NZ])
  show ?thesis
    by (simp only: load_global.simps L)
qed

lemma js_env_ok_change:
  assumes ENV: "js_env_ok s"
  shows "js_env_ok (change_element_color k c s)"
proof -
  from ENV have
    G: "load_global ''changeColor'' s = Some (VBuiltin BChangeColor)" and
    V: "lookup_stack ''changeColor'' (Stack_s s) = None"
    unfolding js_env_ok_def by blast+
  from load_global_window [OF G] obtain w where
    W: "load_object 0 s = Some (VWindow w)"
    by blast
  have A:
    "load_global ''changeColor'' (change_element_color k c s) =
     load_global ''changeColor'' s"
    by (rule load_global_change_color [OF W])
  have B: "Stack_s (change_element_color k c s) = Stack_s s"
    by (rule change_color_Stack)
  show ?thesis
    unfolding js_env_ok_def A B
    using G V by blast
qed


subsection \<open>Event reordering theorem\<close>

text \<open>
Two color events commute whenever they change the color of distinct elements (or set the same color on the same element). The events may target any elements, even the same one, and the first event may change the very element that holds the second handler.
\<close>

theorem color_events_commute:
  assumes ENV: "js_env_ok s"
      and A: "color_event s ev1 i1 k1 c1"
      and B: "color_event s ev2 i2 k2 c2"
      and D: "k1 ~= k2 | c1 = c2"
  shows
    "state_equiv
       (run_events [(ev1, i1), (ev2, i2)] s)
       (run_events [(ev2, i2), (ev1, i1)] s)"
proof -
  have L:
    "run_events [(ev1, i1), (ev2, i2)] s =
     change_element_color k2 c2 (change_element_color k1 c1 s)"
  proof -
    have S1: "make_event_handler ev1 i1 s = change_element_color k1 c1 s"
      by (rule color_event_effect [OF A ENV])
    have S2:
      "make_event_handler ev2 i2 (change_element_color k1 c1 s) =
       change_element_color k2 c2 (change_element_color k1 c1 s)"
      by (rule color_event_effect [OF color_event_change [OF B] js_env_ok_change [OF ENV]])
    show ?thesis
      by (simp only: run_events.simps S1 S2)
  qed
  have R:
    "run_events [(ev2, i2), (ev1, i1)] s =
     change_element_color k1 c1 (change_element_color k2 c2 s)"
  proof -
    have S2: "make_event_handler ev2 i2 s = change_element_color k2 c2 s"
      by (rule color_event_effect [OF B ENV])
    have S1:
      "make_event_handler ev1 i1 (change_element_color k2 c2 s) =
       change_element_color k1 c1 (change_element_color k2 c2 s)"
      by (rule color_event_effect [OF color_event_change [OF A] js_env_ok_change [OF ENV]])
    show ?thesis
      by (simp only: run_events.simps S1 S2)
  qed
  show ?thesis
  proof (cases "k1 = k2")
    case False
    have H:
      "heap_ext_eq
         (change_element_color k2 c2 (change_element_color k1 c1 s))
         (change_element_color k1 c1 (change_element_color k2 c2 s))"
      by (rule change_color_commute_ext [OF False])
    show ?thesis
      unfolding state_equiv_def L R
      using H
      by (simp add: change_color_Stack change_color_Alerts change_color_Events
               del: change_element_color.simps)
  next
    case True
    with D have C: "c1 = c2"
      by blast
    show ?thesis
      using True C
      by (simp only: L R state_equiv_refl)
  qed
qed


subsection \<open>Concrete instance: two buttons painting two paragraphs\<close>

text \<open>
  \<^item> id 1: paragraph \<^verbatim>\<open>p#a\<close>
  \<^item> id 2: paragraph \<^verbatim>\<open>p#b\<close>
  \<^item> id 3: button whose onclick handler turns \<^verbatim>\<open>p#a\<close> red
  \<^item> id 4: button whose onclick handler turns \<^verbatim>\<open>p#b\<close> blue
\<close>

definition two_buttons_html :: "html_node list" where
  "two_buttons_html = [
     HtmlElement ''p'' [Attr ''id'' ''a''] [HtmlText ''A''],
     HtmlElement ''p'' [Attr ''id'' ''b''] [HtmlText ''B''],
     HtmlElement ''button'' [AttrOnClick (color_body 1 ''red'')] [],
     HtmlElement ''button'' [AttrOnClick (color_body 2 ''blue'')] []
   ]"

definition two_buttons_state :: js_state where
  "two_buttons_state = build_dom_list two_buttons_html browser_init_state"

lemma two_buttons_env:
  "js_env_ok two_buttons_state"
  by eval

lemma two_buttons_button1:
  "color_event two_buttons_state EvClick 3 1 ''red''"
  unfolding color_event_def
proof (intro exI conjI)
  show
    "load_object 3 two_buttons_state =
     Some (VDOMElement ''button'' [(''onclick'', VFunction [] (color_body 1 ''red'') [])])"
    by eval
  show
    "get_prop (prop_of_event EvClick) [(''onclick'', VFunction [] (color_body 1 ''red'') [])] =
     Some (VFunction [] (color_body 1 ''red'') [])"
    by simp
qed

lemma two_buttons_button2:
  "color_event two_buttons_state EvClick 4 2 ''blue''"
  unfolding color_event_def
proof (intro exI conjI)
  show
    "load_object 4 two_buttons_state =
     Some (VDOMElement ''button'' [(''onclick'', VFunction [] (color_body 2 ''blue'') [])])"
    by eval
  show
    "get_prop (prop_of_event EvClick) [(''onclick'', VFunction [] (color_body 2 ''blue'') [])] =
     Some (VFunction [] (color_body 2 ''blue'') [])"
    by simp
qed

text \<open>
Clicking the two buttons in either order gives equivalent states.
\<close>
corollary two_buttons_commute:
  "state_equiv
     (run_events [(EvClick, 3), (EvClick, 4)] two_buttons_state)
     (run_events [(EvClick, 4), (EvClick, 3)] two_buttons_state)"
  by (rule color_events_commute [OF two_buttons_env two_buttons_button1 two_buttons_button2])
     simp

text \<open>
The heap lists themselves differ, so equality of states would be too strong: equivalence (\<^verbatim>\<open>state_equiv\<close>) is the right notion.
\<close>
lemma two_buttons_heaps_differ:
  "Heap_s (run_events [(EvClick, 3), (EvClick, 4)] two_buttons_state) ~=
   Heap_s (run_events [(EvClick, 4), (EvClick, 3)] two_buttons_state)"
  by eval

text \<open>
The distinctness hypothesis cannot be dropped: two different colors on the same element do not commute.
\<close>
lemma same_target_order_matters:
  "load_object 1 (change_element_color 1 ''blue'' (change_element_color 1 ''red'' two_buttons_state)) ~=
   load_object 1 (change_element_color 1 ''red'' (change_element_color 1 ''blue'' two_buttons_state))"
  by eval


subsection \<open>Absorption law for repeated writes to the SAME element\<close>

text \<open>
The last color wins.
\<close>

lemma change_element_color_absorbs:
  "change_element_color i c2
     (change_element_color i c1 s)
   =
   change_element_color i c2 s"
proof (cases "load_object i s")

  case None

  then show ?thesis
    by (simp add: change_element_color.simps)

next

  case (Some v)

  show ?thesis
  proof (cases v)

    case (VNumber x)

    then show ?thesis
      using Some
      by (simp add: change_element_color.simps)

  next

    case VNaN

    then show ?thesis
      using Some
      by (simp add: change_element_color.simps)

  next

    case (VBool x)

    then show ?thesis
      using Some
      by (simp add: change_element_color.simps)

  next

    case (VString x)

    then show ?thesis
      using Some
      by (simp add: change_element_color.simps)

  next

    case VNull

    then show ?thesis
      using Some
      by (simp add: change_element_color.simps)

  next

    case VUndefined

    then show ?thesis
      using Some
      by (simp add: change_element_color.simps)

  next

    case (VRef x)

    then show ?thesis
      using Some
      by (simp add: change_element_color.simps)

  next

    case (VObject ps)

    then show ?thesis
      using Some
      by (simp add: change_element_color.simps)

  next

    case (VWindow ps)

    then show ?thesis
      using Some
      by (simp add: change_element_color.simps)

  next

    case (VDOMElement tag props)

    define props1 where
      "props1 =
       update_prop ''color'' (VString c1) props"

    define props2 where
      "props2 =
       update_prop ''color'' (VString c2) props"

    have STEP1:
      "change_element_color i c1 s =
       write_dom_element i tag props1 s"
      using Some VDOMElement
      unfolding props1_def
      by simp

    have LOAD1:
      "load_object i
         (write_dom_element i tag props1 s) =
       Some (VDOMElement tag props1)"
      by (rule load_object_write_dom_same)

    have STEP2:
      "change_element_color i c2
         (write_dom_element i tag props1 s) =
       write_dom_element i tag
         (update_prop ''color'' (VString c2) props1)
         (write_dom_element i tag props1 s)"
      using LOAD1
      by simp

    have PROP:
      "update_prop ''color'' (VString c2) props1 =
       props2"
      unfolding props1_def props2_def
    proof (induct props)
      case Nil
      then show ?case
        by simp
    next
      case (Cons a props)
      then show ?case
        by (cases a)
           (auto split: if_split)
    qed

    have WRITE:
      "write_dom_element i tag props2
         (write_dom_element i tag props1 s)
       =
       write_dom_element i tag props2 s"
      unfolding write_dom_element.simps
      by (simp add: write_object.simps)

    have DIRECT:
      "change_element_color i c2 s =
       write_dom_element i tag props2 s"
      using Some VDOMElement
      unfolding props2_def
      by simp

    show ?thesis
      unfolding STEP1 STEP2 PROP
      using WRITE DIRECT
      by simp

  next

    case (VFunction params body env)

    then show ?thesis
      using Some
      by (simp add: change_element_color.simps)

  next

    case (VBuiltin b)

    then show ?thesis
      using Some
      by (simp add: change_element_color.simps)

  next

    case (VTypeError msg)

    then show ?thesis
      using Some
      by (simp add: change_element_color.simps)

  qed

qed


theorem write_absorption_law:
  "obs_equiv
     (change_element_color i c2
       (change_element_color i c1 s))
     (change_element_color i c2 s)
     p"
proof -
  have EQ:
    "change_element_color i c2
       (change_element_color i c1 s)
     =
     change_element_color i c2 s"
    by (rule change_element_color_absorbs)

  show ?thesis
    using EQ
    by (rule state_eq_imp_obs_equiv)
qed


end
