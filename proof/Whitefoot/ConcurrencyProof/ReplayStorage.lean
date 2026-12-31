module

public import Whitefoot.ConcurrencyProof.ReplaySides
public import Whitefoot.ConcurrencyProof.MemberObjectPlaces
public import Whitefoot.ConcurrencyProof.ReplayChildWrites

/-! # The storage at one child's return (#1170)

The shared statement is `MemberReplayStorage` in `ConcurrencyLemmas.lean`.
The position at the child's return (`ReplayAt`) already compares, through
`ReplayStorage`, every root `ReplayCompared` names. `storageOf` reads each
clause of the statement from it, root by root:

* a target holds the child's copy (`ReplayStorage.copies`);
* a binding, a constant and the state the statement around the site holds
  are compared roots;
* a frozen value or a word of an object born in the child's subtree is
  compared too, and so is a word the starter selects, which lives;
* a frozen value of an older object the starter selects lives at the return,
  since every stored handle does (`MemberFacts.soloHandles`); a step of the
  replay creates only objects of the child's subtree (`ObjectPlaces.bornAlong`),
  so the object already existed at the child's turn, and `FrozenRootKept`
  keeps its root from there.

A write of the child after its launch to the frozen value or the word of an
older object would leave the last two cases without a comparison. `storageOf`
takes that no such ordinary write exists as its premise `older`, and
`ChildWrites.olderWrites` (`ReplayChildWrites.lean`) proves it of the child's
run, so `memberReplayStorage` proves the statement.
-/

@[expose] public section


namespace Kernel
namespace ReplayStorageProof

variable {C P Q : Type} [Code C P] {c : C} {env : Env} {J : Judges Q} {V : Views Q}
  {den : Denotes Q} {T : CellDomain} {m : Machine P} {y : StrandId} {k : MemberKey}
  {st : Strand P} {b : MemberSite P} {ids : List StrandId} {n start after : Machine P}
  {z : StrandId} {varied : Store} {v q : Machine P} {current : Strand P} {rest : List (Frame P)}

/-- A handle a frame selects is held by some place of the store. -/
theorem selectsStored {s : Store} {t : Strand P} {f : Frame P} {source : Place → Prop} {o : ObjId}
    (h : SelectsHandle s t f source o) : ∃ p hd, s.get? p = some hd ∧ o ∈ hd.handleList := by
  cases h with
  | selected _ _ get has _ => exact ⟨_, _, get, has⟩
  | frozen _ _ _ get has => exact ⟨_, _, get, has⟩

/-- At return a frozen value needs a stored handle. A concrete read
and a retained occurrence supply it in different ways. -/
def ReturnStorage (out : Machine P) (t : Strand P) (p : Place) : Prop :=
  match p.root with
  | .frozen o => ∃ q hd, out.store.get? q = some hd ∧ o ∈ hd.handleList
  | _ => MemberStorage out t p

theorem ReturnStorage.ofMember {out : Machine P} {t : Strand P} {p : Place}
    (need : MemberStorage out t p) : ReturnStorage out t p := by
  unfold ReturnStorage
  cases root : p.root with
  | frozen o =>
    simp only [MemberStorage, root] at need
    obtain ⟨_, _, sel⟩ := need
    exact selectsStored sel
  | _ => exact need

/-- The clauses of `MemberReplayStorage` at one return, given that no
ordinary write of the child's execution after its launch reaches the frozen
value or the word of an object older than the replay. -/
theorem storageAtReturn (frk : FrozenRootKept)
    (g : ReplayGiven c env J V den T m y k st b ids n start after z varied v q current rest)
    {out : Machine P}
    (path : StepsAlone c env.solo b.starter.id (fun a => z <+: a.originOf b.starter.id) q out)
    (final : ReplayAt c env b z varied v q current rest v out)
    (older : ∀ i (e : Event) (a : Access) (o : ObjId), b.start.trace.size ≤ i →
      v.trace[i]? = some e → e.kind = .access a → v.objectReleaseAt i = false → a.writes = true →
      (a.place.root = .frozen o ∨ a.place.root = .word o) → z <+: o.1) :
    (∀ x : CellPart, b.Uses c env x →
        out.store.get? (b.starter.reached x.cell) = v.store.get? (x.copy (z, 0))) ∧
      ∀ t, out.strand? b.starter.id = some t → ∀ p, ReturnStorage out t p →
        (∀ name, p.root ≠ .binding (z, 0) name) →
        (∀ x : CellPart, b.Uses c env x → p.overlaps (b.starter.reached x.cell) = false) →
        (¬ InFootprint b.start v p → PlaceAgrees q.store out.store p) ∧
        (∀ i (e : Event) (a : Access), b.start.trace.size ≤ i → v.trace[i]? = some e →
          e.kind = .access a → v.objectReleaseAt i = false → a.writes = true →
          a.place.covers p = true → PlaceAgrees v.store out.store p) := by
  refine ⟨fun x hx => ?_, ?_⟩
  · have proj := (final.storage.copies x hx).2 []
    simp only [List.append_nil] at proj
    exact proj
  intro t found p need away apart
  obtain ⟨tc, here, _, back⟩ := final.child
  obtain ⟨child, there, complete⟩ := g.input.complete
  have same : tc = child := Option.some.inj (here.symm.trans there)
  subst same
  obtain ⟨steps, stack⟩ := (back complete).1.stack
  have record : t = { current with frames := rest, steps } := Option.some.inj (found.symm.trans stack)
  subst record
  have rootOf : ∀ a : Access, a.place.covers p = true → a.place.root = p.root := fun a cov =>
    (beq_iff_eq.mp (Bool.and_eq_true_iff.mp cov).1).symm
  cases hr : p.root with
  | binding act name =>
    exact ⟨final.storage.untouched p away apart (by rw [hr]; trivial),
      final.storage.written p away apart (by rw [hr]; trivial)⟩
  | constant x =>
    exact ⟨final.storage.untouched p away apart (by rw [hr]; trivial),
      final.storage.written p away apart (by rw [hr]; trivial)⟩
  | state o =>
    simp only [ReturnStorage, MemberStorage, hr] at need
    exact ⟨final.storage.untouched p away apart (by rw [hr]; exact .inr need),
      final.storage.written p away apart (by rw [hr]; exact .inr need)⟩
  | word o =>
    simp only [ReturnStorage, MemberStorage, hr] at need
    obtain ⟨ob, hob, hl⟩ := ReplaySides.liveRoot_live need.2
    have alive : (out.obj? o).all Obj.live = true := by rw [hob]; simp [hl]
    refine ⟨final.storage.untouched p away apart (by rw [hr]; exact .inr alive),
      fun i e a le seen kind ordinary writes cov => ?_⟩
    by_cases mine : z <+: o.1
    · exact final.storage.written p away apart (by rw [hr]; exact .inl mine)
        i e a le seen kind ordinary writes cov
    · exact (mine (older i e a o le seen kind ordinary writes (.inr ((rootOf a cov).trans hr)))).elim
  | frozen o =>
    by_cases mine : z <+: o.1
    · exact ⟨final.storage.untouched p away apart (by rw [hr]; exact mine),
        final.storage.written p away apart (by rw [hr]; exact mine)⟩
    refine ⟨fun _ => ?_, fun i e a le seen kind ordinary writes cov =>
      (mine (older i e a o le seen kind ordinary writes (.inl ((rootOf a cov).trans hr)))).elim⟩
    simp only [ReturnStorage, hr] at need
    obtain ⟨held, h, get, has⟩ := need
    obtain ⟨w, mem, has'⟩ := Store.handleAtRoot get has
    obtain ⟨_, birth, toOut, _⟩ := ReplaySides.starterPath g path
    have facts := ReplaySides.soloFacts g.facts birth g.ready.live toOut
    obtain ⟨ob, hob, hl⟩ := facts.handlesLive _ mem o has'
    obtain ⟨_, _, toQ, _⟩ := ReplaySides.starterPath g (.refl q)
    obtain ⟨_, s, reached, step, _, _, _, _⟩ := birth
    have toStart : Reaches c env (Machine.start c) start :=
      Lineage.append reached (.step _ _ _ (.strand s) step (.refl _))
    have present : out.obj? o ≠ none := by rw [hob]; simp
    rcases ObjectPlaces.bornAlong toStart toQ.reaches path present with atQ | ⟨x, inside, born⟩
    · have kept := frk C P c env env.solo start q out o toStart toQ.reaches path.reaches atQ
        (by rw [hob]; simp [hl])
      exact agreesRoot (.inl hr) (by rw [hr]; exact kept.symm)
    · exact (mine (born ▸ inside)).elim

/-- The clauses of `MemberReplayStorage` at one return, given that no
ordinary write of the child's execution after its launch reaches the frozen
value or the word of an object older than the replay. -/
theorem storageOf (frk : FrozenRootKept)
    (g : ReplayGiven c env J V den T m y k st b ids n start after z varied v q current rest)
    {out : Machine P}
    (path : StepsAlone c env.solo b.starter.id (fun a => z <+: a.originOf b.starter.id) q out)
    (final : ReplayAt c env b z varied v q current rest v out)
    (older : ∀ i (e : Event) (a : Access) (o : ObjId), b.start.trace.size ≤ i →
      v.trace[i]? = some e → e.kind = .access a → v.objectReleaseAt i = false → a.writes = true →
      (a.place.root = .frozen o ∨ a.place.root = .word o) → z <+: o.1) :
    (∀ x : CellPart, b.Uses c env x →
        out.store.get? (b.starter.reached x.cell) = v.store.get? (x.copy (z, 0))) ∧
      ∀ t, out.strand? b.starter.id = some t → ∀ p, MemberStorage out t p →
        (∀ name, p.root ≠ .binding (z, 0) name) →
        (∀ x : CellPart, b.Uses c env x → p.overlaps (b.starter.reached x.cell) = false) →
        (¬ InFootprint b.start v p → PlaceAgrees q.store out.store p) ∧
        (∀ i (e : Event) (a : Access), b.start.trace.size ≤ i → v.trace[i]? = some e →
          e.kind = .access a → v.objectReleaseAt i = false → a.writes = true →
          a.place.covers p = true → PlaceAgrees v.store out.store p) := by
  obtain ⟨copies, places⟩ := storageAtReturn frk g path final older
  refine ⟨copies, ?_⟩
  intro t found p need
  exact places t found p (ReturnStorage.ofMember need)

end ReplayStorageProof

theorem memberReplayStorage : MemberReplayStorage := by
  intro frk C P Q _ c env J V den T m y k st b ids n start after z varied v q current rest given out
    path final
  exact ReplayStorageProof.storageOf frk given path final (ChildWrites.olderWrites given)

end Kernel
