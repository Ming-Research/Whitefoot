import Whitefoot.CallProof.MemberChildren
import Whitefoot.CallProof.OtherAccesses
import Whitefoot.ConcurrencyProof.MemberWords

/-! # Private words and objects created by a member [SHARE-3, PAR-1] -/

namespace Kernel.CallProof

variable {T K Q : Type} [DecidableEq T] [TypeSys T] [ContractReads K]
  {prog : Prog T K} {c : Started SiteCode} {env : Env} {r : Realization T SourcePt}
  {J : Judges Q} {view : LaunchReading SourcePt Q T}
  {ms : Nat → Machine SourcePt} {p t n j : Nat} {st : Strand SourcePt} {g : Frame SourcePt}
  {members : List (SourcePt × List (String × Held))} {cells : List Cell} {next : SourcePt}
  {y s : StrandId} {k : MemberKey} {a : Access} {x : ActId}

omit [DecidableEq T] [TypeSys T] [ContractReads K] in
theorem Allowed.word (ok : Allowed a) {o : ObjId} (root : a.place.root = .word o) :
    a.shared = true := by
  rcases ok with read | ⟨hs, adm⟩
  · simp [Access.shared, root, read]
  simp only [Access.admitted, root, Bool.or_eq_true, Bool.and_eq_true] at adm
  simp only [Access.shared, root, Bool.or_eq_true]
  exact adm.imp_right And.right

omit [TypeSys T] [ContractReads K] in
/-- A read or claim of a word is visible in the endpoint trace. A
permitted member cannot call a public word operation, so confinement
puts the object under this member. No access cover is used here. -/
theorem MemberEndpoint.word_owned (end_ : MemberEndpoint c env J view (ms p))
    (run : RunTo c env ms p)
    (L : MemberLaunch c env ms p j st g members cells next y k)
    (lt : t < p) (made : MadeAt ms t n s x a) (below : y <+: s)
    {o : ObjId} (root : a.place.root = .word o) (shared : a.shared = true) :
    OwnRoot y a.place.root := by
  obtain ⟨sites, _, permitted⟩ := end_
  obtain ⟨b, occurs, ⟨origin, site, _, index, _⟩, _⟩ := L.occurs run L.begins.lt (Nat.le_refl _)
  have free := MemberSite.unbarred occurs sites permitted index
  rw [← origin, ← site] at free
  have barred : J.reachesWord (((viewsAt c view.views (ms p)) k.origin k.site).member k.index).calls = false := by
    cases h : J.reachesWord (((viewsAt c view.views (ms p)) k.origin k.site).member k.index).calls with
    | false => rfl
    | true => simp [Member.barred, h] at free
  have reach := run.started (Nat.le_refl p)
  have calls := sites.2.2 (ms p) ⟨reach, .refl _⟩
  obtain ⟨i, e, event, kind, strand⟩ := turn_of_made made
  have seen := event.endpoint run lt
  have owner := (StrandTrace.logged reach).homes i e seen (fun _ h => by rw [kind] at h; cases h)
  have pref : y.isPrefixOf e.origin = true :=
    List.isPrefixOf_iff_prefix.mpr (ov_prefix_trans (strand.symm ▸ below) owner.under)
  have mem : e ∈ (ms p).trace.toList :=
    List.mem_of_getElem? (by rw [Array.getElem?_toList]; exact seen : (ms p).trace.toList[i]? = some e)
  unfold wordCallsIn at calls
  have here := List.all_eq_true.mp calls e mem
  simp only [kind, shared, Bool.not_true, Bool.false_or] at here
  have listed := members_of_reaches (run.started L.begins.lt)
    (run.reaches L.begins.lt (Nat.le_refl _)) L.begins.listed
  have priv : (ms p).privateWord y (.word o) = true := by
    simpa [pref, barred, root] using List.all_eq_true.mp here (y, k) listed
  rw [root]
  change y.isPrefixOf o.1 = true
  exact List.isPrefixOf_iff_prefix.mpr (MemberWords.private_own priv)

/-- After removing private roots, a program access is either a read of
an immutable value, a binding, or an access to a shared state. -/
theorem MemberEndpoint.external_kind (end_ : MemberEndpoint c env J view (ms p))
    (R : RowPremises prog c r env ms p)
    (L : MemberLaunch c env ms p j st g members cells next y k)
    (lt : t < p) (made : MadeAt ms t n s x a) (named : ¬ OwnRelease (ms t) s a)
    (below : y <+: s) (from_ : BegunFrom c env ms p (y, 0) x)
    (outside : ¬ OwnRoot y a.place.root) :
    (a.place.root.immutableB = true ∧ a.writes = false) ∨
    (∃ d name, a.place.root = .binding d name ∧ ¬ BegunFrom c env ms p (y, 0) d) ∨
    ∃ o, a.place.root = .state o := by
  have binding : ∀ d name, a.place.root = .binding d name → ¬ BegunFrom c env ms p (y, 0) d := by
    intro d name eq under
    apply outside
    rw [eq]
    change y.isPrefixOf d.1 = true
    exact List.isPrefixOf_iff_prefix.mpr (begun_prefix under)
  cases other_source R.run R.controls lt made from_ with
  | released own => exact absurd own named
  | created kind o eq origin _ =>
    apply False.elim
    apply outside
    have pre : y <+: o.1 := by rw [← origin]; exact begun_prefix from_
    rw [eq]
    cases kind <;> exact List.isPrefixOf_iff_prefix.mpr pre
  | storage root =>
    rcases root with ⟨d, name, eq⟩ | state
    · exact .inr (.inl ⟨d, name, eq, binding d name eq⟩)
    · exact .inr (.inr state)
  | allowed ok =>
    cases eq : a.place.root with
    | word o => exact absurd (end_.word_owned R.run L lt made below eq (ok.word eq)) outside
    | constant l => exact .inl ⟨rfl, ok.reads (.inl ⟨l, eq⟩)⟩
    | frozen o => exact .inl ⟨rfl, ok.reads (.inr ⟨o, eq⟩)⟩
    | binding d name => exact .inr (.inl ⟨d, name, rfl, binding d name eq⟩)
    | state o => exact .inr (.inr ⟨o, rfl⟩)

end Kernel.CallProof
