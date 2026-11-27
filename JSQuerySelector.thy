theory JSQuerySelector
imports JSDOM
begin

(* ==========================================================================
   querySelector / querySelectorAll

   Selectors match VDOMElement heap entries.  As in the DOM, results follow
   document order: since identifiers grow in allocation order, the heap is
   sorted by identifier before searching (the heap list itself is not in
   document order, see element_by_id in JSMemoryModel).
   ========================================================================== *)

fun tag_of :: "js_vle => string option" where
  "tag_of (VDOMElement t _) = Some t"
| "tag_of _ = None"

datatype selector =
    SelTag string
  | SelClass string
  | SelId string
  | SelUnsupported string

fun parse_selector :: "string => selector" where
  "parse_selector [] = SelUnsupported []"
| "parse_selector (c # cs) =
     (if c = CHR ''.'' then SelClass cs
      else if c = CHR ''#'' then SelId cs
      else SelTag (c # cs))"

fun matches_selector :: "js_vle => selector => bool" where
  "matches_selector v (SelTag t) = (tag_of v = Some t)"
| "matches_selector v (SelClass c) =
     (case v of
        VDOMElement _ props => get_prop ''class'' props = Some (VString c)
      | _ => False)"
| "matches_selector v (SelId i) =
     (case v of
        VDOMElement _ props => get_prop ''id'' props = Some (VString i)
      | _ => False)"
| "matches_selector _ (SelUnsupported _) = False"

fun querySelector :: "js_state => string => nat option" where
  "querySelector st selStr =
     (let sel = parse_selector selStr
      in case find (%(k, v). matches_selector v sel) (sort_key fst (Heap_s st)) of
           None        => None
         | Some (k, _) => Some k)"

fun querySelectorAll :: "js_state => string => nat list" where
  "querySelectorAll st selStr =
     (let sel = parse_selector selStr
      in map fst (filter (%(k, v). matches_selector v sel) (sort_key fst (Heap_s st))))"

definition JS_querySelector_blue :: "string => js_state => js_state" where
  "JS_querySelector_blue sel st =
     (case querySelector st sel of
        None        => st
      | Some obj_id => change_element_color obj_id ''blue'' st)"

definition JS_querySelectorAll_yellow :: "string => js_state => js_state" where
  "JS_querySelectorAll_yellow sel st =
     fold (%obj_id acc. change_element_color obj_id ''yellow'' acc) (querySelectorAll st sel) st"

(* Demo state: the canonical dom_state (JSDOM) extended with two list
   items allocated with alloc_dom_element (ids 3 and 4). *)
definition demo_state :: js_state where
  "demo_state =
     (let (_, s1) = alloc_dom_element ''li'' [(''class'', VString ''item'')] dom_state;
          (_, s2) = alloc_dom_element ''li'' [(''id'', VString ''special'')] s1
      in s2)"

value "demo_state"
value "querySelector demo_state ''p''"
value "querySelector demo_state ''#msg''"
value "querySelectorAll demo_state ''li''"
value "JS_querySelector_blue ''#msg'' demo_state"
value "JS_querySelectorAll_yellow ''li'' demo_state"

(* Document order: the first li in the document (id 3) is returned, and
   querySelectorAll lists the matches in document order. *)
lemma querySelector_document_order:
  "querySelector demo_state ''li'' = Some 3"
  by eval

lemma querySelectorAll_document_order:
  "querySelectorAll demo_state ''li'' = [3, 4]"
  by eval

end
