module

public import Whitefoot.EntryReturnStatements
public import Whitefoot.DescribeProof.VersionsKept

/-!
# What `BodyKept.kept` gives of the caller's store

`BodyKept.kept` compares the caller's store after a call with the store at the
callee's end at whole roots, the destinations the call left empty emptied. At a
place apart from those the two hold the same (`kept_place`). So they agree
where a clause of the return reads through a reference whose places are apart
from those destinations (`kept_reads`), and the caller's arrival holds what the
machine's store does at every root of its state (`kept_holds`).
-/

@[expose] public section


namespace Kernel

namespace DescribeProof

/-- What is apart from the places emptied is as it was. -/
theorem emptied_apart {q : Place} : ∀ (ps : List Place) (s : Store), (∀ p ∈ ps, p.overlaps q = false) →
    (s.emptied ps).get? q = s.get? q
  | [], _, _ => rfl
  | p :: ps, s, apart => by
    show (((s.put p none).getD s).emptied ps).get? q = s.get? q
    rw [emptied_apart ps _ fun x hx => apart x (List.mem_cons_of_mem _ hx)]
    cases put : s.put p none with
    | none => rfl
    | some t => exact StateProof.get?_put_apart put (apart p List.mem_cons_self)

/-- Use the root comparison before building `BodyKept`. Both the reads
and the written places are fields of the store being built. -/
theorem place_of_emptied {Z : Root → Prop} {t u : Store} {ps : List Place}
    (same : StrandLocal.SameOn Z t (u.emptied ps)) {q : Place}
    (root : Z q.root) (apart : ∀ d ∈ ps, d.overlaps q = false) : u.get? q = t.get? q := by
  rw [← emptied_apart _ u apart]
  exact same.get? q.path root

variable {R : Reader} {src : SourceProgram} {prior earlier : List (Machine SourcePt)} {s : StrandId}
  {made atEnd : Machine SourcePt} {g h : Frame SourcePt} {store : Store} {events : List RowEvent}
  {c : Control SourcePt} {st : State (R.setting src)} {info : CallInfo (R.setting src)}
  {a1 a2 : ArrivalAt (R.setting src)} {args : SValuation → Prop}
  {params : List (RootEntry (R.setting src).toRelSetting)} {result : RootEntry (R.setting src).toRelSetting}
  {rs : List Owned}

/-- At a place that lies at a root the caller's strand can read, apart from the
destinations the call left empty, the two stores hold the same. -/
theorem kept_place (kept : BodyKept R src prior s made earlier g store events c st info a1 args a2 params result atEnd h rs)
    {under : Strand SourcePt} (running : atEnd.strand? s = some under) {q : Place}
    (root : KeptRoot s under.holding h.act q.root) (apart : ∀ d ∈ c.vacated store, d.overlaps q = false) :
    a2.store.get? q = atEnd.store.get? q :=
  place_of_emptied (kept.kept under running) root apart

theorem reads_of_emptied {σ : StateSetting} {info : CallInfo σ} {params : List (RootEntry σ.toRelSetting)}
    {Z : Root → Prop} {t u : Store} {ps : List Place} (same : StrandLocal.SameOn Z t (u.emptied ps))
    (leads : ∀ e ∈ params, info.readsThrough e.name → ∀ p ∈ heldPlaces e.held,
      Z p.root ∧ ∀ d ∈ ps, d.overlaps p = false) :
    ∀ e ∈ params, info.readsThrough e.name → ∀ p ∈ heldPlaces e.held, u.get? p = t.get? p :=
  fun e he read p hp => place_of_emptied same (leads e he read p hp).1 (leads e he read p hp).2

/-- `StoreKept.reads` of a call that ran a body: where a clause reads through a
parameter, the reference leads to roots the strand can read, apart from the
destinations the call left empty. -/
theorem kept_reads (kept : BodyKept R src prior s made earlier g store events c st info a1 args a2 params result atEnd h rs)
    {under : Strand SourcePt} (running : atEnd.strand? s = some under)
    (leads : ∀ e ∈ params, info.readsThrough e.name → ∀ p ∈ heldPlaces e.held,
      KeptRoot s under.holding h.act p.root ∧ ∀ d ∈ c.vacated store, d.overlaps p = false) :
    ∀ e ∈ params, info.readsThrough e.name → ∀ p ∈ heldPlaces e.held, a2.store.get? p = atEnd.store.get? p :=
  reads_of_emptied (info := info) (params := params) (kept.kept under running) leads

/-- Agreement at the roots a caller can read suffices for both kinds of
return. This includes the places selected by still valid references. -/
theorem holds_of_same {σ : StateSetting} {T : State σ} {a : ArrivalAt σ} {u : Store} {Z : Root → Prop}
    (same : StrandLocal.SameOn Z u a.store)
    (placed : ∀ r ∈ T.roots, T.formal? r.1 = none → ∀ p, a.place r.1 = some p →
      Z p.root ∧ ∀ v, u.get? p = some v → σ.refValid a.history p.root = true → ∀ q ∈ heldPlaces v, Z q.root) :
    Reader.holdsAt T u a = true := by
  unfold Reader.holdsAt
  refine List.all_eq_true.2 fun r mem => ?_
  cases formal : T.formal? r.1 with
  | some _ => rfl
  | none =>
    rw [Option.isSome_none, Bool.false_or, Option.all_eq_true]
    intro p place
    rw [Option.all_eq_true]
    intro v there
    obtain ⟨root, leads⟩ := placed r mem formal p place
    have at_ : a.store.get? p = u.get? p := same.get? p.path root
    rw [Bool.and_eq_true]
    refine ⟨?_, ?_⟩
    · show sameHeld (a.store.get? p) (some v) = true
      rw [at_, there]
      exact FormsProof.sameHeld_self _
    · cases valid : σ.refValid a.history p.root with
      | false => rfl
      | true =>
        rw [Bool.not_true, Bool.false_or]
        refine List.all_eq_true.2 fun q hq => ?_
        have eq : a.store.get? q = u.get? q :=
          same.get? q.path (leads v there valid q hq)
        rw [eq]
        exact FormsProof.sameHeld_self _

/-- With the destinations the call left empty emptied, the arrival after the
call holds what the machine's store does at each root of a state (`holdsAt`),
where the roots are placed at roots the strand can read, and so are the places
of the references they hold that count as valid. -/
theorem kept_holds (kept : BodyKept R src prior s made earlier g store events c st info a1 args a2 params result atEnd h rs)
    {under : Strand SourcePt} (running : atEnd.strand? s = some under) (T : State (R.setting src))
    (placed : ∀ r ∈ T.roots, T.formal? r.1 = none → ∀ p, a2.place r.1 = some p →
      KeptRoot s under.holding h.act p.root ∧
        ∀ v, atEnd.store.get? p = some v → (R.setting src).refValid a2.history p.root = true →
          ∀ q ∈ heldPlaces v, KeptRoot s under.holding h.act q.root) :
    Reader.holdsAt T atEnd.store { a2 with store := a2.store.emptied (c.vacated store) } = true :=
  holds_of_same (a := { a2 with store := a2.store.emptied (c.vacated store) }) (kept.kept under running) placed

end DescribeProof

end Kernel
