module

public import Whitefoot.DescribeProof.HeldReferences.Written
public import Whitefoot.StateProof.Extend.Call

/-!
# Versions made by a call

A row write creates a region and a conditional version. A table
operation may then store a window. None of these three kinds supplies
a reference target. A root with a known target therefore keeps its
earlier version, even when other roots change.
-/

@[expose] public section


namespace Kernel.DescribeProof.HeldReferences

open StateProof StateProof.Growing StateProof.Extend StateProof.CallReads

variable {σ : StateSetting} {S T : State σ} {site : String}

structure CallVersions (site : String) (S T : State σ) : Prop where
  nodes : ∀ n ∈ T.nodes, Prefixed site n.name → SaysNothing n.kind
  roots : ∀ rv ∈ T.roots, rv ∈ S.roots ∨ (Prefixed site rv.2 ∧ T.rootVer rv.1 = some rv.2)
  lookup : ∀ r x, T.rootVer r = some x → S.rootVer r = some x ∨ Prefixed site x

theorem CallVersions.add (h : CallVersions site S T) (name : String) (k : NodeKind)
    (ty : σ.Ty) (kind : SaysNothing k) : CallVersions site S (T.addNode name k ty) := by
  unfold State.addNode
  split
  · exact h
  refine ⟨?_, h.roots, h.lookup⟩
  intro n mem pref
  rcases List.mem_cons.1 mem with rfl | old
  · exact kind
  exact h.nodes n old pref

theorem CallVersions.set (h : CallVersions site S T) (r : String) {x : String}
    (pref : Prefixed site x) : CallVersions site S (T.setRoot r x) := by
  refine ⟨h.nodes, fun rv mem => ?_, fun s y eq => ?_⟩
  · rcases Iterations.setRoot_mem mem with rfl | ⟨old, ne⟩
    · exact .inr ⟨pref, setRoot_rootVer_self T r x⟩
    rcases h.roots rv old with orig | ⟨pr, eq⟩
    · exact .inl orig
    exact .inr ⟨pr, by rw [setRoot_rootVer_ne _ _ ne]; exact eq⟩
  · by_cases same : s = r
    · rw [same, setRoot_rootVer_self] at eq
      exact .inr (Option.some.inj eq ▸ pref)
    rw [setRoot_rootVer_ne _ _ same] at eq
    exact h.lookup s y eq

theorem call_versions {info : CallInfo σ} (formed : info.formedIn S = true) :
    CallVersions info.site S (callValued σ S info) := by
  have start : CallVersions info.site S S :=
    ⟨fun n mem pref => False.elim ((callFormed_of formed).formed.nodes n mem pref),
      fun _ mem => .inl mem, fun _ _ eq => .inl eq⟩
  have written : CallVersions info.site S (callWritten σ S info) := by
    unfold callWritten
    dsimp only
    refine foldl_inv (CallVersions info.site S) _ ?_ S start
    rintro s ⟨⟨r, row⟩, i⟩ _ h
    dsimp only
    rw [writeThrough_eq]
    refine foldl_inv (CallVersions info.site S) _ ?_ s h
    rintro t ⟨tg, j⟩ _ ht
    unfold throughStep
    dsimp only
    split
    · split
      · refine ((ht.add _ _ _ ?_).add _ _ _ ?_).set _
          (prefixed_more (prefixed_more (writeName_prefixed info i) "?") (toString j))
        all_goals exact trivial
      · exact ht
    · exact ht
  unfold callValued
  split
  · dsimp only
    refine foldl_inv (CallVersions info.site S) _ ?_ _ written
    intro s x _ h
    unfold storedStep
    split
    · split
      · refine (h.add _ _ _ ?_).set _ (unused_prefixed s (rowName_prefixed info.site x.1) [])
        exact trivial
      · exact h
    · exact h
  · exact written

theorem call_root_version (laws : StateLaws σ) (wf : S.WellFormed = true) {info : CallInfo σ}
    (formed : info.formedIn S = true) {r x : String}
    (mem : (r, x) ∈ (callContinuation σ S info).roots) :
    (r, x) ∈ S.roots ∨ (S.has x = false ∧ (callContinuation σ S info).placesKnown x = false ∧
      ∃ y, S.rootVer r = some y ∧ (callContinuation σ S info).tyOf x = S.tyOf y) := by
  have w := wellFormed_iff.1 wf
  have q := callContinuation_quiet laws w formed
  have f := callFormed_of formed
  have v := callValued_inv laws w f
  have versions := call_versions formed
  rw [q.1.roots] at mem
  rcases versions.roots (r, x) mem with old | ⟨pref, here⟩
  · exact .inl old
  have fresh := (prefixed_version laws f (x := x) pref).new
  have has := has_of_isVer (wf_rootVer v.wf.wellFormed (r, x) mem)
  obtain ⟨n, hn, name⟩ := node_of_has has
  have kind := versions.nodes n hn (by rw [name]; exact pref)
  have unknown := unknown_of_kind q.2.wellFormed (q.1.adds.nodes n hn) kind
  rw [name] at unknown
  refine .inr ⟨fresh, unknown, ?_⟩
  change (callValued σ S info).rootVer r = some x at here
  have types := (callValued_versions wf info f.formed.nodes).types r
  rw [here, Option.bind_some] at types
  rw [tyOf_cases v.wf.wellFormed q.2.wellFormed q.1.adds.nodes (.inl has)]
  cases eq : S.rootVer r with
  | some y => exact ⟨y, rfl, by rw [types, eq]; rfl⟩
  | none =>
    rw [eq, Option.bind_none] at types
    have ty := tyOf_of_mem v.wf.nodup hn
    rw [name, types] at ty
    cases ty

end Kernel.DescribeProof.HeldReferences
