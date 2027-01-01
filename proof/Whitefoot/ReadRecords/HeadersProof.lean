module

public import Whitefoot.ReadRecords.ClausesProof
public import Whitefoot.ReadRecords.ExprsProof
public import Whitefoot.ReadRecords.ValuesProof
public import Whitefoot.ReadRecords.Headers

/-!
# Signatures and generic lists meet the source format (GRAM-2, EFF-1)
-/

@[expose] public section


namespace Kernel.ReadRecords

open DeliveryProof Ebnf
open Modules (FileId RecordView STok WTok TyW Param Generic FnSigW Use)
open L3.SourceRecord (token covered roleCovered tokensCovered typePath typeTokens signature parameter effectRow
  genericParam signaturePaths)

/-- The nodes of a list that stands among a node's children. -/
theorem listed {n k : Tree} {p q : String} (h : Good n) (hk : k ∈ ((child? n p).map (children · q)).getD [])
    (hp : p ≠ "" := by decide) (hq : q ≠ "" := by decide) : Good k ∧ k.prod = q ∧ k.size + 2 ≤ n.size := by
  cases hc : child? n p with
  | none => rw [hc] at hk; cases hk
  | some l =>
    rw [hc] at hk
    have fl := h.child hc hp
    have fk := fl.good.childIn hk hq
    have := fl.size
    have := fk.size
    exact ⟨fk.good, fk.prod, by omega⟩

/-- A production none of a derivation's children has. -/
theorem absent_of {e : Ebnf} {q : String} {ks : List Tree} (h : Shapes e ks) (p : String)
    (t : (!(refsE e).contains p) = true) (hp : p ≠ "" := by decide) : child? (.node q ks) p = none := by
  cases hc : child? (.node q ks) p with
  | none => rfl
  | some k =>
    have mem : k ∈ ks := List.mem_of_find?_eq_some hc
    have prod : k.prod = p := by simpa using List.find?_some hc
    rcases kid_of h k mem with ⟨_, _, rfl, _⟩ | ⟨p', ls, rfl, m, _⟩
    · exact absurd prod.symm hp
    · rw [show p' = p from prod] at m
      simp [m] at t

/-! ## Parameters and results -/

theorem parameter_plain {x : Param} (hk : x.kind = "" ∨ x.kind = "&") (ht : typeTokens x.ty = true) :
    parameter x = true := by
  unfold parameter
  split
  · rename_i ts e
    rw [e] at ht
    simp [typeTokens] at ht
  · rcases hk with e | e <;> simp [e, ht]

/-- What the source format asks of a parameter or a result where it is
written. -/
def TypeCovered (f : FileId) (r : RecordView) (x : Param) : Prop := tokensCovered f r x.ty = true

/-- A run's brackets stand after `&` alone [GRAM-2]. -/
theorem param_run {n : Tree} (h : Good n) (hq : n.prod = "param") (run : writes n "[" = true) : writes n "&" = true := by
  obtain ⟨ks, rfl, s⟩ := h.open hq (e := .seq [.term .ident, k ":",
    .alt [r "type", .seq [k "&", .alt [r "type", .seq [k "[", r "type", k "]"]]]]]) (by decide +kernel)
  have shaped : ∀ t, Tree.leaf t ∈ ks → t.shaped = true := fun t m => h.leaf m
  obtain ⟨x, b1, e1, hx, h1⟩ := seq_term s
  obtain ⟨c, b2, e2, hc, h2⟩ := seq_term h1
  obtain ⟨a, b3, e3, ha, h3⟩ := inv_seqCons h2
  cases inv_seqNil h3
  obtain ⟨y, hy, hs⟩ := inv_alt ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl
  · obtain ⟨_, ls, rfl, _, _⟩ := inv_ref hs
    have nx := Word.ne (s := "[") ⟨shaped x (by rw [e1]; simp), hx⟩ (by decide +kernel)
    rw [writes_node, e1, e2, e3] at run
    simp [nx, text_of_fixed hc] at run
  · obtain ⟨am, b4, e4, ham, _⟩ := seq_term hs
    rw [writes_node, e1, e2, e3, e4]
    simp [text_of_fixed ham]

/-- What a reading of a parameter or a result gives. -/
def GivesParam (f : FileId) (result : Bool) (res : Got (Option Param)) : Prop :=
  ∃ x, res.1 = some x ∧ Fine f res.2 ∧
    (token [.ident] x.name = true ∧ parameter x = true ∧ (result = true → x.kind = "" ∧ typeTokens x.ty = true)) ∧
    ∀ r, Within r res.2 → TypeCovered f r x

theorem readParam_ok {cls : RootClass} {w : Where} {n : Tree} (h : Good n) (result : Bool)
    (hq : n.prod = if result then "result_binding" else "param") : GivesParam w.file result (readParam cls w n) := by
  have type : TypeRead w.file (if (child? n "rtype").isSome then typeOf w n "rtype" else typeOf w n) := by
    cases result with
    | true =>
      obtain ⟨t, ht⟩ := h.has hq "rtype" (by decide +kernel)
      rw [ht]
      exact typeOf_ok h (.inr rfl) ht
    | false =>
      obtain ⟨t, ht⟩ := h.has hq "type" (by decide +kernel)
      rw [h.lacks hq "rtype" (by decide +kernel)]
      exact typeOf_ok h (.inl rfl) ht
  obtain ⟨x, hx⟩ : ∃ x, leaf? n .ident = some x := by
    cases result with
    | true => exact h.hasLeaf hq .ident (by decide +kernel)
    | false => exact h.hasLeaf hq .ident (by decide +kernel)
  have name : token [.ident] x.text = true := token_of (h.word hx) (by simp)
  unfold readParam
  dsimp only
  generalize (if (child? n "rtype").isSome then typeOf w n "rtype" else typeOf w n) = t at type ⊢
  rw [hx]
  dsimp only
  cases run : writes n "[" with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append]
    refine ⟨_, rfl, type.fine.append (fine_roots _ _), ⟨name, parameter_plain ?_ type.complete, fun e => ?_⟩, fun r hr => ?_⟩
    · dsimp only
      split
      · exact .inr rfl
      · exact .inl rfl
    · subst e
      refine ⟨?_, type.complete⟩
      dsimp only
      rw [h.silent hq "&" (by decide +kernel)]
      rfl
    · exact type.covers r (within_append.mp hr).1
  | true =>
    cases result with
    | true =>
      rw [h.silent hq "[" (by decide +kernel)] at run
      cases run
    | false =>
      have amp := param_run h hq run
      simp only [↓reduceIte, amp]
      refine ⟨_, rfl, type.fine.append (fine_roots _ _), ⟨name, ?_, fun e => by cases e⟩, fun r hr => ?_⟩
      · show parameter { name := x.text, kind := "&", ty := .run :: spelledToks t.1 } = true
        unfold parameter
        simp [type.complete]
      · exact type.covers r (within_append.mp hr).1

/-! ## Effect rows -/

theorem readEffect_ok {w : Where} {n : Tree} (h : Good n) (hq : n.prod = "effect") :
    ∃ dir rest, readEffect w n = (.lit dir :: rest, {}) ∧ (dir = "reads" ∨ dir = "writes") ∧
      ∀ q, STok.path q ∉ rest := by
  obtain ⟨p, hp⟩ := h.has hq "effect_path" (by decide +kernel)
  have fp := h.child hp
  obtain ⟨b, hb⟩ := fp.good.has fp.prod "epbase" (by decide +kernel)
  obtain ⟨t, rest, ht, dir⟩ : ∃ t rest, leaves n = t :: rest ∧ (t.text = "reads" ∨ t.text = "writes") := by
    obtain ⟨ks, rfl, s⟩ := h.open hq (e := .alt [.seq [k "reads", k "(", r "effect_path", k ")"],
      .seq [k "writes", k "(", r "effect_path", k ")"]]) (by decide +kernel)
    obtain ⟨y, hy, hs⟩ := inv_alt s
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl <;> obtain ⟨t, b, rfl, st, _⟩ := seq_term hs
    · exact ⟨t, _, by rw [leaves_node, toksOf_leaf], .inl (text_of_fixed st)⟩
    · exact ⟨t, _, by rw [leaves_node, toksOf_leaf], .inr (text_of_fixed st)⟩
  unfold readEffect
  rw [ht, hp]
  dsimp only [List.head?_cons]
  rw [hb]
  exact ⟨_, _, rfl, dir, by simp⟩

structure RowOk (f : FileId) (res : Got (List STok)) : Prop where
  fine : Fine f res.2
  row : effectRow res.1 = true
  paths : ∀ q, STok.path q ∉ res.1

theorem readRow_ok {w : Where} {n : Tree} (h : Good n) (hq : n.prod = "effects") : RowOk w.file (readRow w n) := by
  have each : ∀ k ∈ children n "effect", ∃ dir rest, readEffect w k = (.lit dir :: rest, {}) ∧
      (dir = "reads" ∨ dir = "writes") ∧ ∀ q, STok.path q ∉ rest := fun k hk =>
    readEffect_ok (h.childIn hk).good (h.childIn hk).prod
  unfold readRow
  dsimp only
  have none' : ∀ q, STok.path q ∉ ((children n "effect").map (readEffect w)).flatMap (·.1) := by
    intro q hm
    obtain ⟨x, hx, hm⟩ := List.mem_flatMap.mp hm
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
    obtain ⟨dir, rest, e, _, no⟩ := each k hk
    rw [e] at hm
    rcases List.mem_cons.mp hm with hm | hm
    · cases hm
    · exact no q hm
  refine ⟨fine_join fun m hm => ?_, ?_, fun q hm => ?_⟩
  · simp only [List.map_map] at hm
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hm
    obtain ⟨dir, rest, e, _, _⟩ := each k hk
    show Fine w.file (readEffect w k).2
    rw [e]
    exact fine_empty _
  · cases pure : writes n "pure" with
    | true => rfl
    | false =>
      rcases h.oneOf hq [.fixed "pure"] ["effect"] (by decide +kernel) with ⟨y, hy, t, e⟩ | ⟨p, hp, k, e⟩
      · rw [List.mem_singleton.mp hy] at e
        rw [leaf_writes e] at pure
        cases pure
      · rw [List.mem_singleton.mp hp] at e
        have f := h.child e
        have mem : k ∈ children n "effect" := List.mem_filter.mpr ⟨f.mem, by simp [f.prod]⟩
        cases hc : children n "effect" with
        | nil => rw [hc] at mem; cases mem
        | cons c cs =>
          obtain ⟨dir, rest, e', two, _⟩ := each c (by rw [hc]; simp)
          simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append, List.map_cons, List.flatMap_cons, e',
            List.cons_append, effectRow]
          rcases two with rfl | rfl <;> simp
  · rcases List.mem_append.mp hm with hm | hm
    · split at hm
      · simp at hm
      · cases hm
    · exact none' q hm

/-! ## Signatures -/

/-- What a signature a reader gives has. -/
structure SigOk (f : FileId) (res : Got FnSigW) : Prop where
  fine : Fine f res.2
  signature : signature res.1.params res.1.results = true
  results : res.1.results ≠ []
  row : effectRow res.1.row = true
  types : ∀ r, Within r res.2 → ∀ x ∈ res.1.params ++ res.1.results, TypeCovered f r x
  paths : ∀ r, Within r res.2 → signaturePaths f r res.1.row res.1.clauses = true

theorem readSignature_ok {cls : RootClass} {w : Where} {outer : Binders} {n : Tree} (h : Good n)
    (hq : n.prod = "fn_decl" ∨ n.prod = "fn_sig") : SigOk w.file (readSignature cls w outer n) := by
  obtain ⟨e, he⟩ : ∃ e, child? n "effects" = some e := by
    rcases hq with hq | hq <;> exact h.has hq "effects" (by decide +kernel)
  obtain ⟨b, hb⟩ : ∃ b, child? n "result_binding" = some b := by
    rcases hq with hq | hq <;> exact h.has hq "result_binding" (by decide +kernel)
  have fe := h.child he
  have fb := h.child hb
  have row := readRow_ok (w := w) fe.good fe.prod
  have ps := gather_all (f := w.file) (read := readParam cls w)
    (ns := ((child? n "param_list").map (children · "param")).getD [])
    (P := fun x => token [.ident] x.name = true ∧ parameter x = true ∧ (false = true → x.kind = "" ∧ typeTokens x.ty = true))
    (C := TypeCovered w.file) fun k hk => readParam_ok (listed h hk).1 false (listed h hk).2.1
  have each : ∀ k ∈ children n "result_binding", GivesParam w.file true (readParam cls w k) := fun k hk =>
    readParam_ok (h.childIn hk).good true (h.childIn hk).prod
  have rs := gather_all (f := w.file) (read := readParam cls w) (ns := children n "result_binding")
    (P := fun x => token [.ident] x.name = true ∧ parameter x = true ∧ (true = true → x.kind = "" ∧ typeTokens x.ty = true))
    (C := TypeCovered w.file) each
  have some' : (gather (readParam cls w) (children n "result_binding")).1 ≠ [] := by
    have mem : b ∈ children n "result_binding" := List.mem_filter.mpr ⟨fb.mem, by simp [fb.prod]⟩
    obtain ⟨x, ex, _⟩ := each b mem
    exact gather_nonempty mem ex
  unfold readSignature
  rw [he]
  dsimp only
  generalize gather (readParam cls w) (((child? n "param_list").map (children · "param")).getD []) = p at ps ⊢
  generalize gather (readParam cls w) (children n "result_binding") = q at rs some' ⊢
  have cs := readContract_ok (w := w) (b := { outer with values := outer.values ++ (p.1 ++ q.1).map (·.name) }) h
  generalize readContract w { outer with values := outer.values ++ (p.1 ++ q.1).map (·.name) }
    (child? n "contract_block") = c at cs ⊢
  refine ⟨((ps.1.append rs.1).append row.fine).append cs.fine, ?_, some', row.row, fun r hr x hx => ?_, fun r hr => ?_⟩
  · unfold signature
    simp only [Bool.and_eq_true, List.all_eq_true]
    refine ⟨fun x hx => ?_, fun x hx => (ps.2.1 x hx).2.1, fun x hx => ?_⟩
    · rcases List.mem_append.mp hx with hx | hx
      · exact (ps.2.1 x hx).1
      · exact (rs.2.1 x hx).1
    · obtain ⟨a, b⟩ := (rs.2.1 x hx).2.2 rfl
      exact ⟨by rw [a]; rfl, b⟩
  · obtain ⟨hr, _⟩ := within_append.mp hr
    obtain ⟨hr, _⟩ := within_append.mp hr
    obtain ⟨ha, hb⟩ := within_append.mp hr
    rcases List.mem_append.mp hx with hx | hx
    · exact ps.2.2 r ha x hx
    · exact rs.2.2 r hb x hx
  · exact signature_paths (paths_free _ _ row.paths) (cs.paths r (within_append.mp hr).2)

/-! ## Generic lists -/

theorem indexed_mem {α : Type} {l : List α} {i : Nat} {x : α} (h : (i, x) ∈ Modules.indexed l) : x ∈ l :=
  (List.of_mem_zip h).2

/-- What a group introduction and a binding write: a path to an interface's
name, and a list of arguments. -/
theorem group_parts {n : Tree} (h : Good n) (either : ∃ p ∈ ["pack_use", "type_path"], ∃ k, child? n p = some k) :
    ∃ pre x, (groupParts n).1 = pre ++ [x] ∧ Front pre ∧ Word x .typeid ∧
      ∀ t, (groupParts n).2 = some t → Good t ∧ t.prod = "targs" := by
  unfold groupParts
  cases h1 : child? n "pack_use" with
  | some k =>
    have f := h.child h1
    obtain ⟨x, hx, wx⟩ := pack_name f.good f.prod
    exact ⟨[], x, hx, trivial, wx, fun t e => ⟨(targs_child f.good e).1, (targs_child f.good e).2.1⟩⟩
  | none =>
    obtain ⟨p, hp, k, e⟩ := either
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · rw [h1] at e; cases e
    · have f := h.child e
      obtain ⟨pre, x, nm, front, wx⟩ := type_path_names f.good f.prod
      exact ⟨pre, x, by rw [e]; exact nm, front, wx,
        fun t e => ⟨(targs_child h e).1, (targs_child h e).2.1⟩⟩

/-- A group argument that is one name, one literal or one keyword is a
binder's spelling. -/
theorem single_binder {t : TyW} {s : String} (h : Fills t) (e : singleArgument t = some s) :
    (token [.typeid, .ident] s || concreteArg s) = true := by
  have one := h.one
  unfold singleArgument at e
  split at e
  · rename_i kw
    cases e
    simp only [L3.SourceRecord.arguments, Bool.and_eq_true] at one
    simp [concreteArg, one.1]
  · rename_i q
    simp only [L3.SourceRecord.arguments, Bool.and_eq_true] at one
    have tp := one.1
    unfold typePath L3.SourceRecord.pathShape at tp
    obtain ⟨root, comps⟩ := q
    unfold Modules.Path.single? at e
    split at e
    · rename_i root' comps' n er ec
      dsimp only at er ec
      subst er ec
      cases e
      simp only [Modules.Path.single?, Option.any_some, Bool.and_eq_true, List.getLast?_singleton, Option.getD_some] at tp
      have t := L3.typeid_of tp.1 tp.2
      have : token [.typeid, .ident] s = true := by
        unfold token at t ⊢
        split at t
        · simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true] at t ⊢
          simp [t.1, t.2]
        · cases t
      rw [this]
      rfl
    · cases e
  · rename_i n
    cases e
    obtain ⟨ne, all⟩ := nat_chars n
    have ne' : (toString n).isEmpty = false := by
      cases h : (toString n).isEmpty with
      | false => rfl
      | true => exact absurd (by rw [String.isEmpty_iff.mp h]; decide +kernel) ne
    unfold concreteArg
    rw [all, ne']
    simp
  · rename_i s'
    cases e
    simp only [L3.SourceRecord.arguments, L3.SourceRecord.constArgument, L3.SourceRecord.constTerm, Bool.and_eq_true] at one
    have t := one.1.1
    have : token [.typeid, .ident] s = true := by
      unfold token at t ⊢
      split at t
      · simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true] at t ⊢
        simp [t.1, t.2]
      · cases t
    rw [this]
    rfl
  · cases e

/-- What the source format asks of the paths of a generic parameter. -/
structure GenericCovers (f : FileId) (r : RecordView) (g : Generic) : Prop where
  group : g.group.all (fun q => roleCovered f r (groupUse q none default)) = true
  paths : g.fnSig.all (fun s => signaturePaths f r s.row s.clauses) = true
  types : ∀ s ∈ g.fnSig, ∀ x ∈ s.params ++ s.results, TypeCovered f r x
  const : g.kind = "const" → tokensCovered f r g.ty = true

def GivesGeneric (f : FileId) (res : Got (Option Generic)) : Prop :=
  ∃ g, res.1 = some g ∧ Fine f res.2 ∧ genericParam g = true ∧ ∀ r, Within r res.2 → GenericCovers f r g

theorem readGeneric_ok {w : Where} {outer : Binders} {n : Tree} (h : Good n) (hq : n.prod = "gparam") :
    GivesGeneric w.file (readGeneric w outer n) := by
  unfold readGeneric
  dsimp only
  cases h1 : child? n "fn_sig" with
  | some s =>
    have f := h.child h1
    obtain ⟨x, hx⟩ := f.good.hasLeaf f.prod .ident (by decide +kernel)
    have sig := readSignature_ok (cls := .formal) (w := { w with role := .fnFormal }) (outer := outer) f.good (.inr f.prod)
    dsimp only
    rw [hx]
    dsimp only
    refine ⟨_, rfl, sig.fine, ?_, fun r hr => ⟨rfl, sig.paths r hr, fun s hs => ?_, fun e => ?_⟩⟩
    · have name : token [.ident] x.text = true := token_of (f.good.word hx) (by simp)
      have ne : (readSignature .formal { w with role := .fnFormal } outer s).1.results.isEmpty = false := by
        simpa using sig.results
      simp [genericParam, name, ne, sig.signature, sig.row]
    · cases hs
      exact sig.types r hr
    · simp at e
  | none =>
    dsimp only
    have named := h
    obtain ⟨ks, rfl, s⟩ := h.open hq (e := .alt [.seq [.term .typeid, .opt (.seq [k ":", .alt [.term .typeid, r "capability_bound"]])],
      .seq [k "const", .term .ident, k ":", r "type"], r "fn_sig",
      .seq [k "interface", .alt [r "pack_use", .seq [r "type_path", .opt (r "targs")]]]]) (by decide +kernel)
    have shaped : ∀ t, Tree.leaf t ∈ ks → t.shaped = true := fun t m => h.leaf m
    obtain ⟨y, hy, hs⟩ := inv_alt s
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · -- a type parameter
      rw [ite_eq_right (by rw [writes_node, silent_of hs shaped "interface" (by decide +kernel)]; exact Bool.false_ne_true),
        ite_eq_right (by rw [writes_node, silent_of hs shaped "const" (by decide +kernel)]; exact Bool.false_ne_true)]
      obtain ⟨t, b, e, st, hb⟩ := seq_term hs
      have wt : Word t .typeid := ⟨shaped t (by rw [e]; simp), st⟩
      have first : ∃ rest, (leaves (.node "gparam" ks)).filter (satisfies · .typeid) = t :: rest := by
        rw [leaves_node, e, toksOf_leaf, List.filter_cons, ite_eq_left st]
        exact ⟨_, rfl⟩
      obtain ⟨rest, first⟩ := first
      have others : ∀ u ∈ rest, token [.typeid] u.text = true := fun u hu =>
        token_of (h.wordIn (x := .typeid) (by rw [first]; exact List.mem_cons_of_mem _ hu)) (by simp)
      rw [first]
      dsimp only
      refine ⟨_, rfl, fine_empty _, ?_, fun r _ => ⟨rfl, rfl, fun s hs => (by cases hs), fun e => by simp at e⟩⟩
      have name : token [.typeid] t.text = true := token_of wt (by simp)
      have bound : ∀ b : Option Tok, (∀ u ∈ b, (token [.typeid] u.text ||
          (production? "capability_bound").any (fun p => p.rhs.atoms.contains u.text)) = true) →
          genericParam { name := t.text, bound := b.map (·.text), site := some (nodeSpan w.file (.node "gparam" ks)) } = true := by
        intro b hb
        cases b with
        | none => simp [genericParam, name]
        | some u =>
          have := hb u rfl
          simp only [genericParam, name, Bool.true_and, Option.map_some, Option.all_some]
          exact this
      apply bound
      intro u hu
      cases hc : child? (.node "gparam" ks) "capability_bound" with
      | some c =>
        rw [hc] at hu
        have f := h.child hc
        obtain ⟨o, ho, word⟩ := fixed_word f.good f.prod (by decide +kernel)
        dsimp only at hu
        rw [ho] at hu
        cases hu
        rw [word, Bool.or_true]
      | none =>
        rw [hc] at hu
        rw [others u (List.mem_of_head? hu), Bool.true_or]
    · -- a const parameter
      obtain ⟨t, b1, e1, st, hb1⟩ := seq_term hs
      obtain ⟨x, b2, e2, sx, hb2⟩ := seq_term hb1
      obtain ⟨c, b3, e3, sc, hb3⟩ := seq_term hb2
      obtain ⟨ls, b4, e4, hb4⟩ := seq_ref hb3
      have wc : writes (.node "gparam" ks) "const" = true := by
        rw [writes_node, e1]
        simp [text_of_fixed st]
      rw [ite_eq_right (by rw [writes_node, silent_of hs shaped "interface" (by decide +kernel)]; exact Bool.false_ne_true),
        ite_eq_left wc]
      have wx : Word x .ident := ⟨shaped x (by rw [e1, e2]; simp), sx⟩
      have st' : satisfies t .ident = false :=
        unsat (shaped t (by rw [e1]; simp)) (text_of_fixed st) (by decide +kernel)
      have lx : leaf? (.node "gparam" ks) .ident = some x := by
        unfold leaf?
        rw [leaves_node, e1, e2]
        simp [st', sx]
      have ty : child? (.node "gparam" ks) "type" = some (.node "type" ls) := by
        rw [e1, e2, e3, e4]
        simp [child?, Tree.kids, Tree.prod]
      have type := typeOf_ok (w := w) h (.inl rfl) ty
      rw [lx]
      dsimp only
      refine ⟨_, rfl, type.fine.append (fine_roots _ _), ?_, fun r hr => ⟨rfl, rfl, fun s hs => (by cases hs),
        fun _ => type.covers r (within_append.mp hr).1⟩⟩
      have name : token [.ident] x.text = true := token_of wx (by simp)
      simp [genericParam, name, type.complete]
    · obtain ⟨_, ls, e, _, _⟩ := inv_ref hs
      rw [e] at h1
      simp [child?, Tree.kids, Tree.prod] at h1
    · -- a group introduction
      obtain ⟨t, b1, e1, st, hb1⟩ := seq_term hs
      obtain ⟨a, b2, e2, ha, hb2⟩ := inv_seqCons hb1
      cases inv_seqNil hb2
      have wi : writes (.node "gparam" ks) "interface" = true := by
        rw [writes_node, e1]
        simp [text_of_fixed st]
      rw [ite_eq_left wi]
      have either : ∃ p ∈ ["pack_use", "type_path"], ∃ k, child? (.node "gparam" ks) p = some k := by
        obtain ⟨y, hy, hh⟩ := inv_alt ha
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl
        · obtain ⟨_, ls, e, _, _⟩ := inv_ref hh
          exact ⟨"pack_use", by simp, _, by rw [e1, e2, e]; simp [child?, Tree.kids, Tree.prod]; rfl⟩
        · obtain ⟨ls, b, e, _⟩ := seq_ref hh
          exact ⟨"type_path", by simp, _, by rw [e1, e2, e]; simp [child?, Tree.kids, Tree.prod]; rfl⟩
      obtain ⟨pre, x, nm, front, wx, list⟩ := group_parts h either
      have args := readTargs_ok (w := w) (o := (groupParts (.node "gparam" ks)).2) list
      generalize groupParts (.node "gparam" ks) = gp at nm list args ⊢
      obtain ⟨names, l⟩ := gp
      dsimp only at nm list args ⊢
      subst nm
      generalize readTargs w l = as at args ⊢
      refine ⟨_, rfl, (pathUse_fine w _ _ rfl).append args.fine, ?_, fun r hr => ⟨?_, rfl, fun s hs => (by cases hs),
        fun e => (by simp at e)⟩⟩
      · have name : token [.typeid] x.text = true := token_of wx (by simp)
        have q := front_type front wx
        have bs : ((as.1.map spelledToks).filterMap singleArgument).all
            (fun b => token [.typeid, .ident] b || concreteArg b) = true := by
          rw [List.all_eq_true]
          intro b hb
          obtain ⟨t, ht, e⟩ := List.mem_filterMap.mp hb
          exact single_binder (args.fills t ht) e
        have os : ((Modules.indexed (as.1.map spelledToks)).filter fun (_, t) => (singleArgument t).isNone).all
            (fun o => L3.SourceRecord.arguments 1 o.2) = true := by
          rw [List.all_eq_true]
          rintro ⟨i, t⟩ hb
          exact (args.fills t (indexed_mem (List.mem_filter.mp hb).1)).one
        have last : ((pre ++ [x]).getLast?.map (·.text)).getD "" = x.text := by simp
        unfold genericParam
        dsimp only
        rw [last]
        simp only [name, q, Bool.true_and, Bool.and_eq_true]
        exact ⟨bs, os⟩
      · show roleCovered w.file r _ = true
        rw [role_group]
        exact pathUse_covered rfl (within_append.mp hr).1

/-- A declaration's generic list. -/
theorem readGenerics_ok {w : Where} {n : Tree} (h : Good n) :
    Fine w.file (readGenerics w (child? n "generics")).2 ∧
      (readGenerics w (child? n "generics")).1.all genericParam = true ∧
      ∀ r, Within r (readGenerics w (child? n "generics")).2 → ∀ g ∈ (readGenerics w (child? n "generics")).1,
        GenericCovers w.file r g := by
  have := gather_all (f := w.file)
    (read := readGeneric w (listBinders (((child? n "generics").map (children · "gparam")).getD [])))
    (ns := ((child? n "generics").map (children · "gparam")).getD [])
    (P := fun g => genericParam g = true) (C := GenericCovers w.file)
    fun k hk => readGeneric_ok (listed h hk).1 (listed h hk).2.1
  exact ⟨this.1, List.all_eq_true.mpr this.2.1, this.2.2⟩

/-! ## The names MOD-14 reads -/

theorem client_covers {f : FileId} {m : Met} (fine : Fine f m) {r : RecordView} (hr : Within r m) {own : Binders}
    {field : Option (Option String × String)} {x : Use × Option (Option String × String)} (hx : x ∈ clientNames own field m.names) :
    (match x.1.kind with
      | .path dom q => covered f r dom q
      | _ => true) = true := by
  obtain ⟨u, hu, e⟩ := List.mem_filterMap.mp hx
  dsimp only at e
  split at e
  · rename_i dom q hk
    have own : (u, field) = x := by
      cases dom <;> (dsimp only at e; split at e) <;> first | (exact Option.some.inj e) | (cases e)
    rw [← own]
    dsimp only
    rw [hk]
    exact fine.covers hr hu hk
  · cases e

end Kernel.ReadRecords
