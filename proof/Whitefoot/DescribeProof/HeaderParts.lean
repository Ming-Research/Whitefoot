module

public import Whitefoot.StateProof.Header.Followed
public import Whitefoot.DescribeProof.AlikeOverlay
public import Whitefoot.DescribeProof.VersionsKept
public import Whitefoot.StateProof.CallWrites
public import Whitefoot.StateProof.Header.Backedge
public import Whitefoot.DescribeStatements.Headers

/-!
# A partially written referent at a loop's header (part L8, #2128)

The effect row gives presence of content through formal agreement.
Agreement on the entire content outside other writing parameters comes
from the input version and the comparison with the entering version.
-/

@[expose] public section


namespace Kernel
namespace FormsProof

open StateProof StateProof.Growing StateProof.Iterations StateProof.HeaderPlaces StateProof.FollowsProof

variable {σ : StateSetting} {r : String} {d : FormalReads} {a : ArrivalAt σ}

/-- A referent with an effect entry has a version with content precisely
when the capture does. The range itself always has a content, even where
some elements have none. -/
theorem covered_presence (laws : StateLaws σ) {S : State σ} {v : SValuation}
    (cover : CoversUnder σ S a v) (formal : S.formal? r = some d) (rows : d.rows ≠ [])
    {ver : String} (root : (r, ver) ∈ S.roots) {c : Held} (cap : contentIn (evalAll σ v S) d.capture = some c) :
    (contentValue (evalAll σ v S) ver).isSome = (captureContents a.store c).isSome := by
  obtain ⟨p, _, agree⟩ := cover.2.2.2.1 (r, ver) root
  unfold RootAgreement at agree
  dsimp only at agree
  rw [formal] at agree
  obtain ⟨h, ty, F⟩ := formalParts_of laws agree
  have same := Option.some.inj (F.capture.symm.trans cap)
  subst h
  by_cases run : ∃ b es ks, c = .range b es ks
  · obtain ⟨b, es, ks, eq⟩ := run
    obtain ⟨w, value, _⟩ := F.count b es ks eq
    rw [value, eq]
    rfl
  · exact (F.plain (fun b es ks eq => run ⟨b, es, ks, eq⟩) (by
      simp [observedEach, FormalReads.regions, rows])).1

theorem partial_list {entering : State σ} {h : HeaderInfo} {nexts : List (State σ)}
    (formed : h.formedIn entering nexts = true) (formal : entering.formal? r = some d)
    (written : r ∈ h.overlayRoots) (inPart : ∀ c ∈ h.writes, c.1 = r → c.2.whole = false) :
    h.takesPart r = true ∧ (h.placesOf r).isEmpty = false ∧ ¬ (h.placesOf r).any (·.whole) = true := by
  have unsummarized : h.summaries.any (·.1 == r) = false := by
    simpa using (List.mem_filter.1 written).2
  have uncounted : h.counted.map (·.root) ≠ some r := by
    intro eq
    obtain ⟨b, hb, same⟩ := Option.map_eq_some_iff.1 eq
    exact (Extend.headerOk_of formed).binder b hb (r, d) (known_of_formal formal) same.symm
  refine ⟨?_, ?_, ?_⟩
  · unfold HeaderInfo.takesPart
    rw [unsummarized, bne_iff_ne.2 uncounted]
    simp only [Bool.not_false, Bool.true_and, Bool.not_eq_true', List.any_eq_false]
    intro c mem whole
    obtain ⟨eq, all⟩ := Bool.and_eq_true_iff.1 whole
    rw [inPart c mem (beq_iff_eq.1 eq)] at all
    cases all
  · obtain ⟨x, hx, eq⟩ := List.mem_map.1 (List.mem_eraseDups.1 (List.mem_filter.1 written).1)
    have mem : x.2 ∈ h.placesOf r := List.mem_map.2 ⟨x, List.mem_filter.2 ⟨hx, beq_iff_eq.2 eq⟩, rfl⟩
    apply Bool.eq_false_iff.2
    intro nil
    rw [List.isEmpty_iff.1 nil] at mem
    cases mem
  · intro whole
    obtain ⟨c, mem, all⟩ := List.any_eq_true.1 whole
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 mem
    obtain ⟨hx, eq⟩ := List.mem_filter.1 hx
    rw [inPart x hx (beq_iff_eq.1 eq)] at all
    cases all

/-- The overlay takes the listed places from the store and has room for
the slots of a grown window. Elsewhere the input already agrees. -/
theorem partial_overlay (laws : StateLaws σ) {cs : List ChangedPlace} {pj : Bool} {ty : σ.Ty}
    {o y x : Owned} {free : Path → Bool} (ok : cs.any ChangedPlace.everyValue = false)
    (ends : DiffersAt (namedAt σ cs pj ty) (roomsAt σ cs pj ty) o y)
    (follows : ownedAlike free y x = true) :
    ownedAlike free (headerOverlay σ pj o x ty cs) x = true := by
  rcases overlay_of_differs laws ok x ends with whole | parts
  · rw [whole]
    exact AlikeProof.ownedAlike_refl x
  · exact alike_taken parts.ends parts.laid parts.takes parts.roomy parts.mix follows

open StateProof.HeaderSummary (versionName)

/-- On an input from the loop body, the referent's version at the
header agrees with the store wherever the input's had to agree. -/
theorem backedge_follow (laws : StateLaws σ) {entering input T : State σ}
    {h : HeaderInfo} {nexts : List (State σ)} (wf : entering.WellFormed = true) (wi : input.WellFormed = true)
    (formed : h.formedIn entering nexts = true) (kept : h.keptByNexts entering nexts = true)
    (next : input ∈ nexts) (made : HeaderMade entering h T)
    (formal : entering.formal? r = some d) (written : r ∈ h.overlayRoots)
    (inPart : ∀ c ∈ h.writes, c.1 = r → c.2.whole = false) {ver : String} (mem : (r, ver) ∈ T.roots)
    {v w : SValuation} (cover : CoversUnder σ input a v) (follow : versionsFollow σ input v a = true)
    (keeps : KeepsInputs entering v w) (value : w.own (versionName h r) = rootContent entering a r)
    (after : CoversUnder σ T a w) :
    rootFollows σ T a (evalAll σ w T) (capturesOf T (evalAll σ w T)) r ver = true := by
  obtain ⟨part, nonempty, partial_⟩ := partial_list formed formal written inPart
  have headed := headerParts_of laws formed
  have shares : SharesRoots entering input :=
    ⟨wi, headed.known _ next, headed.roots _ next, fun k hk x hx => (headed.params k hk x hx).2.2 _ next⟩
  have same := JoinCovered.formal_same wf wi shares.known
  have inputFormal := (same r).trans formal
  have nodes := backedge_nodes laws kept next
  have carries : Carries input T (evalAll σ v input) (evalAll σ w T) := by
    refine header_carries wf made (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 kept).1).1 same ?_
    intro y has
    rw [content_carried wf made.wf made.enters keeps has, content_cases v wf wi nodes (.inl has)]
  have unsummarized : h.summaries.any (·.1 == r) = false := by
    simpa using (List.mem_filter.1 written).2
  rcases root_cases wf headed ((made.roots r d formal ver).1 mem) unsummarized with
    ⟨_, unchanged⟩ | ⟨_, ev, ty, first, typed, named, node⟩
  · exact absurd (List.isEmpty_iff.2 (show h.placesOf r = [] from unchanged)) (Bool.eq_false_iff.1 nonempty)
  have first : entering.rootVer r = some ev := first
  have named : ver = versionName h r := named
  obtain ⟨_, member, _⟩ := shares.roots (r, ev) (mem_of_lookup _ first)
  obtain ⟨now, last⟩ := CallWrites.lookup_some member
  have root : (r, now) ∈ input.roots := mem_of_lookup _ last
  obtain ⟨ok, rows, _⟩ := backedge_listed kept next part first last
  have observes := rows nonempty d formal
  have follows := follows_root follow root
  cases cap : contentIn (evalAll σ v input) d.capture with
  | none =>
    simp [rootFollows, inputFormal, cap] at follows
  | some c =>
    have held := (carries.capture r d inputFormal).trans cap
    have headerFormal := (carries.formal r).trans inputFormal
    have present := covered_presence laws cover inputFormal observes root cap
    have present' := covered_presence laws after headerFormal observes mem held
    rw [rootFollows_formal inputFormal cap] at follows
    rw [rootFollows_formal headerFormal held]
    apply follow_mono (carries.more r c)
    have stored := value.trans (root_content laws headed wf shares cover formal root cap)
    rw [named] at present' ⊢
    cases actual : captureContents a.store c with
    | none =>
      rw [actual] at present'
      cases result : contentValue (evalAll σ w T) (versionName h r) with
      | none => rfl
      | some => rw [result] at present'; cases present'
    | some x =>
      rw [actual, Option.map_some] at stored
      rw [actual] at present present' follows
      obtain ⟨y, finish⟩ := Option.isSome_iff_exists.1 present
      rw [finish] at follows
      have has := has_of_tyOf typed
      have typed' := (tyOf_cases wf made.wf made.enters (.inl has)).trans typed
      have entered : contentValue (evalAll σ w T) ev = contentValue (evalAll σ v entering) ev := by
        unfold contentValue
        rw [content_carried wf made.wf made.enters keeps has]
      have node' := made.sub _ node
      cases old : contentValue (evalAll σ w T) ev with
      | none =>
        have empty : contentValue (evalAll σ w T) (versionName h r) = none := by
          unfold contentValue
          rw [header_entering made.wf w node' partial_ (.inl old)]
          exact old
        rw [empty] at present'
        cases present'
      | some o =>
        have ends := backedge_differs laws wf wi formed kept next cover part first last typed
          (entered.symm.trans old) finish
        rw [contentValue_of (header_over made.wf w node' partial_ old typed' stored)]
        exact partial_overlay laws ok ends follows

/-- Formation and the states at the source and destination of the edge
supply the hypotheses of the comparison. -/
theorem parts_follow {c : SrcCode σ} {derives : State σ → Obligation → Bool}
    (laws : StateLaws σ) (formed : CodeFormed σ c derives)
    (wf : ∀ p st, stateAt c derives p = some st → st.WellFormed = true) (p q : SPt) :
    PartsFollow c derives p q := by
  intro e eacts acts h est st T into next entering at_ state
  obtain ⟨rule, made, eq⟩ := Option.map_eq_some_iff.1 (state_made formed.1 state)
  obtain ⟨back, _⟩ := formed_into formed state
  obtain ⟨nexts, among, formedIn⟩ := formed_nexts formed state
  rw [into] at made formedIn
  simp only [transferRule, entering, Option.map_some, Option.some.injEq] at made
  simp only [Into.formedIn, entering, Option.map_some, Option.getD_some, Bool.and_eq_true] at formedIn
  subst eq
  subst made
  have wi := (Grows.acts laws (wf _ _ at_) (back _ _ next st at_)).two
  have we := (Grows.acts laws (wf _ _ entering) formedIn.1.1.1).two
  intro r d ver formal written inPart mem a v w cover follow keeps value after
  exact backedge_follow laws we wi formedIn.1.1.2 formedIn.2.2 (among _ _ _ next at_)
    (header_made laws derives we formedIn.1.1.2) formal written inPart mem cover follow keeps value after

end FormsProof

/-- On a loop back edge the partially overlaid versions follow the store. -/
theorem headerPartsFollow : HeaderPartsFollow := by
  intro formed R src accepts reads laws q e p eacts acts h est st T
  exact FormsProof.parts_follow laws (formed R src accepts reads)
    (DescribeProof.Formed.accepted_wellFormed R src accepts reads laws) p q e eacts acts h est st T

end Kernel
