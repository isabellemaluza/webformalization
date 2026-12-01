(*  Title:      WebFormalization/JSHTMLSyntax.thy
    Authors:    Isabelle Maluza Paes dos Reis and Alexandre Garcia de Oliveira
*)

section \<open>HTML surface syntax\<close>

theory JSHTMLSyntax
imports JSMemoryModel
begin

text \<open>
Abstract syntax of HTML documents: elements with a tag, a list of attributes (including onclick and onmouseover event handlers) and a list of children, and text nodes.
\<close>

datatype html_attr =
    Attr string string
  | AttrOnClick expr
  | AttrOnMouseOver expr

datatype html_node =
    HtmlText string
  | HtmlElement string "html_attr list" "html_node list"

end
