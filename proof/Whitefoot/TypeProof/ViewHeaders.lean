import Whitefoot.TypeProof.ApplicationHeaders
import Whitefoot.TypeProof.Generated
import Whitefoot.TypeProof.SelectedCalls
import Whitefoot.TypeProof.ViewResolution

/-! # Headers of the functions named in written uses

Every function a use names is one a lookup found. It is a function of the
unit, in its module's inventory, or one PRE-1 declares, so it has a header.
A binding entry's function is found in the binding's own record, and a
header is read from the program, so the reading scope does not matter. -/

namespace Kernel.L3.ViewProof
open Modules (BoundUnit CallW DeclRef Site TyW WTok)
open Selection (InUnit)

variable {u : BoundUnit} {sc src : NameScope} {pt : Point} {s : Site} {a : Argument}
  {ws : List TyW} {xs : List Argument} {r : DeclRef}

/-- Scopes of one program read one header for a function. -/
theorem header_same (same : src.pr = sc.pr ∧ src.l3 = sc.l3 ∧ src.p = sc.p) (r : DeclRef) :
    functionHeader src r = functionHeader sc r := by
  cases r <;> simp only [functionHeader, same.1, same.2.1, same.2.2]

private theorem prelude_known {n : String}
    (row : sc.pr.prel.any (fun x => x.1 == n && x.2 == .callable) = true) :
    (functionHeader sc (.prel n)).isSome = true := by
  obtain ⟨⟨name, dom⟩, mem, test⟩ := List.any_eq_true.mp row
  obtain ⟨same, callable⟩ := Bool.and_eq_true_iff.mp test
  change (name, dom) ∈ Prelude.moduleNames at mem
  have eq : name = n := eq_of_beq same
  have kind : dom = .callable := by cases dom <;> first | rfl | cases callable
  subst eq kind
  unfold Prelude.moduleNames at mem
  rcases List.mem_append.mp mem with types | fns
  · rcases List.mem_append.mp types with h | h
    · obtain ⟨⟨_, _⟩, _, e⟩ := List.mem_map.mp h
      exact nomatch (congrArg Prod.snd e : Modules.Domain.typeName = .callable)
    · exact nomatch (congrArg Prod.snd (List.mem_singleton.mp h) : Modules.Domain.callable = .typeName)
  · obtain ⟨f, hf, e⟩ := List.mem_map.mp fns
    have name_eq : f.name = name := congrArg Prod.fst e
    have found : (Prelude.function? name).isSome = true := by
      rw [Prelude.function?, List.find?_isSome]
      exact ⟨f, hf, beq_iff_eq.mpr name_eq⟩
    obtain ⟨g, get⟩ := Option.isSome_iff_exists.mp found
    have sig : sc.l3.prelSig name = some g.header := by
      change Prelude.signature name = _
      rw [Prelude.signature, get]
      rfl
    rw [functionHeader, sig]
    rfl

private theorem target_header {q : Modules.Path} {target : FnArgTarget} {qualifier : List TyW}
    (v : InUnit u sc) (path : q ∈ sc.d.paths)
    (selected : fnArgTarget sc q pt s qualifier = .ok target)
    (ref : target.ordinaryRef = some r) : (functionHeader sc r).isSome = true := by
  have get := ApplicationReports.ordinary selected ref
  unfold ordinaryFnArgTarget at get
  split at get
  next id d cls found =>
    cases get
    change some id = some r at ref
    cases ref
    obtain ⟨_, _, _, _, hdr⟩ := ApplicationReports.sourceHeader v path found
    rw [hdr]
    rfl
  next name dom cls found =>
    cases get
    change some (DeclRef.prel name) = some r at ref
    cases ref
    have lex := lexical (u := fnArgUse q pt s) rfl rfl found
    exact prelude_known (prelude_row lex.1 lex.2.1)
  · split at get <;> cases get
    cases ref
  · contradiction
  · contradiction

private theorem constant_none (c : CArg) : ¬ Subterm (.constant c) (.function r xs) := by
  induction c with
  | op _ _ _ first second =>
    intro h
    cases h with
    | left _ _ _ _ h => exact first h
    | right _ _ _ _ h => exact second h
  | _ => intro h; cases h

/-- An introduction forwards parameters only. -/
private theorem forwarded_none {gi : Nat} {g : Modules.Generic} (ha : a ∈ forwards sc gi g) :
    ¬ Subterm a (.function r xs) := by
  unfold forwards at ha
  rcases List.mem_append.mp ha with h | h
  · obtain ⟨b, _, rfl⟩ := List.mem_map.mp h
    split
    · intro h; cases h
    · exact constant_none _
  · obtain ⟨⟨j, n⟩, _, eq⟩ := List.mem_filterMap.mp h
    dsimp only at eq
    split at eq <;> cases eq
    intro h; cases h

theorem expansion_headers (h : Expands sc pt s ws xs) :
    InUnit u sc → Selection.Written sc.d ws.flatten → ListHeaders sc xs := by
  induction h with
  | nil => intro _ _ a ha; contradiction
  | append sc pt s x xs ys zs _ _ ih iy =>
    intro v hw a ha
    rw [List.flatten_cons] at hw
    have first : Selection.Written sc.d x := fun t ht => hw t (List.mem_append.mpr (.inl ht))
    rcases List.mem_append.mp ha with h | h
    · exact ih v first.single a h
    · exact iy v (fun t ht => hw t (List.mem_append.mpr (.inr ht))) a h
  | const =>
    intro _ _ a ha r xs sub
    rw [List.mem_singleton.mp ha] at sub
    exact (constant_none _ sub).elim
  | atom _ _ _ _ _ a _ _ open_ part =>
    intro _ _ b hb r xs sub
    rw [List.mem_singleton.mp hb] at sub
    cases a with
    | nominal =>
      simp only [typePart, Option.some.injEq] at part
      exact (open_ _ _ _ _ part.symm).elim
    | constant | function | fnParam => simp [typePart] at part
    | _ => cases sub
  | nominal sc pt s q n rest items d ts cs fs args _ ht _ _ ih =>
    intro v hw b hb r xs sub
    have written : Selection.Written sc.d (.name q n :: rest) := by simpa using hw
    rw [List.mem_singleton.mp hb] at sub
    cases sub with
    | nominal _ _ y _ mem sub => exact ih v (written.nested ht) y mem r xs sub
  | formal =>
    intro _ _ b hb r xs sub
    rw [List.mem_singleton.mp hb] at sub
    cases sub
  | function sc pt s q n rest items target r args htarget hr _ ht _ ih =>
    intro v hw b hb g xs sub
    have written : Selection.Written sc.d (.fnArg q n :: rest) := by simpa using hw
    have hq := written (.fnArg q n) (by simp) q (by simp [WTok.paths, Modules.Path.callablePaths])
    rw [List.mem_singleton.mp hb] at sub
    cases sub with
    | self => exact target_header v hq htarget hr
    | function _ _ y _ mem sub => exact ih v (written.nested ht) y mem g xs sub
  | boundMember sc pt s q r b j src args selected ht _ _ hp _ ih =>
    intro v hw a ha
    let groupPath : Modules.Path := { q with comps := q.comps.dropLast }
    have short := (fnArgTarget_member_prefix ht).1
    have hq := hw (.fnArg q 0) (by simp) groupPath (by simp [WTok.paths, Modules.Path.callablePaths, groupPath, short])
    have h : Selection.Written sc.d [[.name groupPath 0]].flatten := by
      intro tok mem name path
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_singleton] at mem
      subst tok
      simp [WTok.paths, WTok.path?] at path
      simpa only [path] using hq
    rw [List.mem_singleton.mp ha]
    exact ih v h selected (List.mem_of_getElem? hp)
  | binding sc pt s q r b bsc target items dst args entries hg hb ht _ _ _ _ _ ia ie =>
    intro v hw a ha r' xs sub
    have hq := hw (.name q 0) (by simp) q (by simp [WTok.paths, WTok.path?])
    have vb := v.scope (v.binding hq hg) hb
    obtain ⟨⟨_, _⟩, _, rfl⟩ := Option.map_eq_some_iff.mp hb
    rw [← header_same ⟨rfl, rfl, rfl⟩]
    rcases List.mem_append.mp ha with h | h
    · exact ia vb (Selection.written_binding ht) a h r' xs sub
    · exact ie vb (Selection.written_entries _) a h r' xs sub
  | group =>
    intro _ _ a ha r xs sub
    exact (forwarded_none ha sub).elim

private theorem pure_result (x : Option CalleeIs) :
    (Id.run ((pure x : TM (Option CalleeIs)).run {})).1 = x := rfl

private theorem prelude_callee {cx : TCtx} {c : CallW} {n : String}
    (h : (Id.run ((resolveCallee cx pt c).run {})).1 = some (.prelude n)) :
    (functionHeader cx.sc (.prel n)).isSome = true := by
  simp only [resolveCallee] at h
  split at h
  · cases hl : lookup cx.sc (typeCalleeUse c.callee pt c.member c.site) with
    | error miss =>
      simp only [typeCallee, hl] at h
      split at h <;> change none = some (CalleeIs.prelude n) at h <;> cases h
    | ok x =>
      simp only [typeCallee, hl, pure_result] at h
      repeat' split at h
      all_goals cases h
  · split at h
    · split at h <;> simp only [pure_result] at h <;> cases h
    · split at h <;> simp only [pure_result] at h <;> cases h
    next name md cls hl =>
      simp only [pure_result] at h
      cases h
      have lex := lexical rfl rfl hl
      exact prelude_known (prelude_row lex.1 lex.2.1)
    · simp only [pure_result] at h; cases h
    · split at h
      · simp only [pure_result] at h; cases h
      · split at h <;> change none = some (CalleeIs.prelude n) at h <;> cases h

private theorem group_fields {g : Modules.Generic} (h : groupScope sc g = some (r, src)) :
    src.pr = sc.pr ∧ src.l3 = sc.l3 ∧ src.p = sc.p := by
  unfold groupScope at h
  split at h
  · split at h
    · split at h
      · obtain ⟨_, scope, eq⟩ := Option.map_eq_some_iff.mp h
        cases eq
        obtain ⟨⟨_, _⟩, _, rfl⟩ := Option.map_eq_some_iff.mp scope
        exact ⟨rfl, rfl, rfl⟩
      · contradiction
    · contradiction
  · contradiction

private theorem call_headers (v : InUnit u sc) (call : Call sc s a) : FunctionHeaders sc a := by
  obtain ⟨i, c, hc, _, ht⟩ := call
  have hw := (Selection.written_call hc).2
  simp only [TargetOf] at ht
  split at ht
  · obtain ⟨_, _, rfl⟩ := ht
    intro _ _ h; cases h
  · obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := ht
    intro _ _ h; cases h
  next m f d he =>
    obtain ⟨args, hx, rfl⟩ := ht
    obtain ⟨_, _, get, file⟩ := Selection.callee_source he
    obtain ⟨_, _, rfl, source, hdr⟩ :=
      ApplicationReports.sourceHeader v (Selection.written_callee hc) get
    cases source.symm.trans file
    intro r xs sub
    cases sub with
    | self => rw [hdr]; rfl
    | function _ _ y _ mem sub => exact expansion_headers hx v hw y mem r xs sub
  next n he =>
    obtain ⟨_, args, hx, rfl⟩ := ht
    intro r xs sub
    cases sub with
    | self => exact prelude_callee he
    | function _ _ y _ mem sub => exact expansion_headers hx v hw y mem r xs sub
  · contradiction

/-- `UseChecks` asks this of a use before it compares the kinds of a
function's arguments with the function's header. -/
theorem use_headers (v : InUnit u sc) (use : Use sc s a) : FunctionHeaders sc a := by
  rcases use with call | member | ⟨pt, w, written, xs, he, ha⟩ | ⟨id, xs, ⟨pt, c, hw, _, _, he⟩, rfl⟩
  · exact call_headers v call
  · obtain ⟨_, gi, g, hg, _, isc, hs, mem, hm, w, b, hw, ⟨xs, ex, hb⟩, he⟩ := member
    have vi := v.member (List.mem_of_getElem? hg) hs
    have inside := expansion_headers ex vi
      ((Selection.written_member hm hw).referent isc none mem.site) b hb
    intro r ys sub
    rcases GeneratedProof.origin (d := .function r) (ys := ys) sub rfl he with
      ⟨x, hx, old⟩ | ⟨zs, part, _⟩
    · exact (forwarded_none hx old).elim
    · rw [← header_same (group_fields hs)]
      exact inside r zs part
  · refine expansion_headers he v (Selection.Written.referent ?_ sc pt s) a ha
    rcases written with hr | ⟨_, e, bound, _, rfl⟩
    · exact Selection.written_expansion hr
    · exact Selection.written_entry bound
  · intro r ys sub
    cases sub with
    | nominal _ _ y _ mem sub =>
      refine expansion_headers he v ?_ y mem r ys sub
      rcases hw with ⟨i, _, h⟩ | ⟨_, h⟩
      · exact (Selection.written_call h).1
      · exact Selection.written_ctor h

end Kernel.L3.ViewProof
