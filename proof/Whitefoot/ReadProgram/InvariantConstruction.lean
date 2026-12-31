module

public import Whitefoot.ReadProgram.InvariantChildren

/-! A construction can replace a qualified callee with one token, or
expand an alias into a type name and a variant. The marker and arguments
remain in their original positions relative to the callee node. -/

@[expose] public section

namespace Kernel.ReadProgram.Declarations.Transfer
open ReadRecords DeliveryProof Ebnf

def variantTail := Ebnf.opt (.seq [k "::",.alt [.term .ident,.term .typeid]])
def calleeShape := Ebnf.alt [.term .opname,.seq [.term .ident,.opt (.seq [k "::",r "callee_path"])],
  .seq [.alt [k "pkg",k "std"],k "::",r "callee_path"],.seq [r "pack_use",variantTail]]

theorem constructName {t : Tok} {ts : List Tok} (h : t.shape = .upper)
    (tail : Derives variantTail ts) : Derives (.ref "callee") (canon t :: ts) := by
  have pack : Derives (.ref "pack_use") [canon t] :=
    refOf (e := idPath) (by decide +kernel)
      (.seqCons (.term (canonUpper h)) (.seqCons .optNone .seqNil))
  apply refOf (e := calleeShape) (by decide +kernel)
  apply Derives.alt (x := .seq [r "pack_use",variantTail]) (by simp)
  have end_ : Derives (.seq [variantTail]) ts := by simpa using Derives.seqCons tail .seqNil
  exact .seqCons pack end_

theorem singleName (ts : List Tok) (s : String) :
    Derives (.ref "callee") ((inPlace ts [(.upper,s)]).toks.map canon) :=
  constructName rfl .optNone

theorem doubleName (ts : List Tok) (s v : String) :
    Derives (.ref "callee") ((inPlace ts [(.upper,s),word "::",(.upper,v)]).toks.map canon) := by
  have w : word "::" = (.punct,"::") := by decide +kernel
  rw [w]
  unfold inPlace
  dsimp only [List.map_cons,List.map_nil]
  apply constructName rfl
  apply Derives.optSome
  apply Derives.seqCons (ts := [_])
  · exact .term (by rfl)
  · exact .seqCons (.alt (x := .term .typeid) (by simp) (.term (canonUpper rfl))) .seqNil

theorem construction (m : Nominal) (c : Tree) (id : DeclId) (v : Option String)
    (clear : (constructionOut m.e c id v).unread = []) :
    Derives (.ref "callee") ((constructionOut m.e c id v).toks.map canon) := by
  unfold constructionOut at clear ⊢
  have empty : ∀ t, closedArguments m.e t = none := by simp [closedArguments,m.plain]
  cases e : (ReadRecords.partsOf c).pack.bind (child? · "targs") with
  | some l => simp [e,empty,Setting.report] at clear
  | none =>
    cases id <;> cases v <;> first | exact singleName _ _ | exact doubleName _ _ _

def marker := Ebnf.opt (.alt [k "musttail",k "spawn"])
def callRest := [Ebnf.opt (.seq [k "::",r "targs"]),k "(",.opt (.alt [r "atom_list",r "fieldinit_list"]),k ")"]
def callShape := Ebnf.seq (marker :: r "callee" :: callRest)

theorem upToFirst {α : Type} {xs : List α} {p : α → Bool} (before : ∀ x ∈ xs, p x = true)
    {y : α} (stop : p y = false) (zs : List α) : (xs ++ y :: zs).takeWhile p = xs := by
  induction xs with
  | nil => simp [stop]
  | cons x xs ih =>
    simp [before _ List.mem_cons_self,ih (fun k hk => before _ (List.mem_cons_of_mem _ hk))]

def prefixOut (xs : List Tree) : Out := {toks := xs.flatMap Tree.tokens}

theorem constructCall {m : Nominal} {i : Nat} {a : Around} {ks : List Tree}
    (good : ReadRecords.Good (.node "call" ks)) (go : Descend m i a ks)
    {c : Tree} (hc : child? (.node "call" ks) "callee" = some c) (id : DeclId) (v : Option String) :
    let xs := ks.takeWhile (·.prod != "callee")
    let rest := (ks.drop xs.length).drop 1
    let o := prefixOut xs ++ constructionOut m.e c id v ++ Out.join (rest.map (rewrite m.e i a))
    o.unread = [] → Written (.node "call" ks) (o.toks.map canon) := by
  obtain ⟨xs,ys,rfl,hx,hy⟩ := inv_seqCons (Header.rhs (q := "call") good.shapes (e := callShape) (by decide +kernel))
  obtain ⟨cs,zs,rfl,hc',hz⟩ := inv_seqCons hy
  obtain ⟨_,l,rfl,_,_⟩ := inv_ref hc'
  have no := Header.nos hx (q := "callee") (by decide) (by decide +kernel)
  simp only [child?,Tree.kids,List.find?_append,no.1] at hc
  have ce : c = .node "callee" l := (Option.some.inj hc).symm
  subst c
  have before := Header.excludes hx (q := "callee") (by decide) (by decide +kernel)
  have pre := upToFirst (xs := xs) (p := fun x => x.prod != "callee")
    (by simpa using before) (y := .node "callee" l) (by rfl) zs
  simp only [List.singleton_append,pre,List.drop_left,List.drop_succ_cons,List.drop_zero]
  let c := Tree.node "callee" l
  let out := constructionOut m.e c id v
  intro clear
  change ([] ++ out.unread) ++ (Out.join (zs.map (rewrite m.e i a))).unread = [] at clear
  rw [List.nil_append,List.append_eq_nil_iff] at clear
  obtain ⟨us,hu,eu⟩ := derives_iff_shapes.mp (construction m c id v clear.1)
  obtain ⟨_,us,rfl,hp,hs⟩ := inv_ref hu
  have suffix : Descend m i a zs := fun n mem => go n (by simp [mem])
  have kids := childGroup suffix clear.2 "call"
  have rep := replace hz (feed m i a) (key "call")
  have plain : ∀ x ∈ termsE (.seq callRest), plainTerm x = true := by decide +kernel
  have edges : ∀ x ∈ refsE (.seq callRest), x ≠ "" ∧ x ≠ "type_path" ∧
      (live.contains x = true ∨ x = "callee" ∨ x = "targs") := by decide +kernel
  obtain ⟨ws,ew,hw,kw⟩ := rep
    (fun t x _ term sat => ⟨_,feedLeaf _ _ _ _,plainToken sat (plain _ term),leafKey _ _⟩)
    (fun x l mem hx _ => keyed (fun _ => (edges x hx).2.2) (kids _ mem (edges x hx).1 (edges x hx).2.1))
  obtain ⟨p,prod,_⟩ := ReadTrees.shapes_kids (n := "call") good.shapes
  apply finishNode prod (rhs_of (e := callShape) (by decide +kernel) prod)
    (ls := normals xs ++ [Tree.node "callee" us] ++ ws)
  · change ((xs.flatMap Tree.tokens ++ out.toks) ++ (Out.join (zs.map (rewrite m.e i a))).toks).map canon = _
    rw [Tree.tokensList_append,Tree.tokensList_append,normTokensList,Header.flatten xs,
        List.map_append,List.map_append,join,← ew]
    change Tree.tokensList [Tree.node "callee" us] = out.toks.map canon at eu
    rw [eu]; rfl
  · rw [List.append_assoc,normal_map]
    exact .seqCons (normal_shapes hx (by decide +kernel)) (.seqCons (.ref hp hs) hw)
  · have eq : (normals xs).map (key "call") = xs.map (key "call") := by
      change (normals xs).map form = xs.map form
      rw [← forms_map,forms_normal,forms_map]
    rw [List.append_assoc,List.map_append,List.map_append,eq]
    simp only [List.singleton_append,List.map_cons,kw]
    rfl

end Kernel.ReadProgram.Declarations.Transfer
