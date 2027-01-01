module

public import Whitefoot.DescribeProof.HeldReferences.NumberTracking
public import Whitefoot.DescribeProof.HeldReferences.ProjectedNumbers

/-! # The fixed table of a range passed to an active invocation -/

@[expose] public section


namespace Kernel.DescribeProof.HeldReferences

open StateProof StateProof.Growing StateProof.Extend ReferencesSelect ClauseReads _root_.Kernel.WaysKept

variable {R : Reader} {src : SourceProgram} {ms : List (Machine SourcePt)}

/-- The entry of the activation being read, including its original store.
It precedes the machine supplying a wait, even after several returns. -/
theorem trace_begins {s : StrandId} {act : ActId} {p : SPt}
    {a : ArrivalAt (R.setting src)} {inputs : SValuation → Prop} (h : R.Traced src s act ms p a inputs) :
    (∃ v, inputs v) → ∃ e sig first, SymCode.into (R.symbolic src) e = .entry sig ∧
      EntryArrival (R.setting src) sig first ∧ R.BeginsAt src s act ms e first ∧ a.entry = first.store := by
  induction h with
  | entry ms p sig a into arrival _ begins => exact fun _ => ⟨_, _, _, into, arrival, begins, arrival.2.1⟩
  | along ms p q a b before after _ step _ ih =>
    intro hv
    obtain ⟨hb, he⟩ := step_entry step hv
    obtain ⟨_, _, _, into, arrival, begins, eq⟩ := ih hb
    exact ⟨_, _, _, into, arrival, begins, he.trans eq⟩
  | returned ms p q a b before after a1 args a2 _ back _ ih =>
    intro hv
    obtain ⟨hb, he⟩ := return_entry back hv
    obtain ⟨_, _, _, into, arrival, begins, eq⟩ := ih hb
    exact ⟨_, _, _, into, arrival, begins, he.trans eq⟩
  | later m ms p a inputs _ ih =>
    intro hv
    obtain ⟨_, _, _, into, arrival, begins, eq⟩ := ih hv
    exact ⟨_, _, _, into, arrival, beginsAt_later (List.suffix_cons m ms) begins, eq⟩
  | settles m prior f a inputs _ _ _ settled _ _ ih =>
    intro hv
    obtain ⟨_, _, _, into, arrival, begins, eq⟩ := ih hv
    exact ⟨_, _, _, into, arrival, begins, settled.1.trans eq⟩

/-- At a reading during the invocation, only a still valid binding
holding the length of a keyed argument asks for its map's table. -/
def ActiveCallTables (R : Reader) (src : SourceProgram) (ms : List (Machine SourcePt)) : Prop :=
  ∀ m prior, m :: prior <:+ ms → ∀ s act e sig first, SymCode.into (R.symbolic src) e = .entry sig →
    EntryArrival (R.setting src) sig first → R.BeginsAt src s act (m :: prior) e first →
    ∀ p a inputs, R.Traced src s act (m :: prior) p a inputs → a.entry = first.store →
    ∀ param (w : EntriesWord) xs, first.store.get? (.binding act param) = some (.range ⟨w.map, none⟩ xs w.keys) →
    w.count = xs.length → w.count < 2 ^ 64 →
    ∀ r, a.store.get? (.binding act r) = some w.held → m.store.get? (.binding act r) = some w.held →
    (R.setting src).refValid a.history (.binding act r) = true →
    (R.setting src).refValid (R.history src m.trace) (.binding act r) = true →
    TablesKept a.store m.store w.held

theorem active_tables (know : FormalsApart.RunsKnown R src) (tables : ActiveCallTables R src ms)
    {s : StrandId} {act : ActId} {p : SPt} {a b : ArrivalAt (R.setting src)} {inputs : SValuation → Prop}
    (settled : Settles (R.symbolic src) (R.derives src) p inputs a b) (valid : R.ValidFrom src act p a b)
    (read : ReadingAt R src s act ms p a b inputs)
    (S : State (R.setting src)) (state : R.stateAt src p = some S) (u : SValuation) (hu : inputs u)
    (before : CoversUnder (R.setting src) S a u) (after : CoversUnder (R.setting src) S b u)
    (A : Place → (R.setting src).Ty → Prop) (al : AliveNumbers S u a A)
    (r ver : String) (q : Place) (mem : (r, ver) ∈ S.roots) (place : a.place r = some q)
    (still : (R.setting src).refValid b.history q.root = true) :
    NumberTables S u a.store b.store ver := by
  intro t ty typed refers known addr keys content sel tg one c par hc captured nil outside
  obtain ⟨m, prior, f, rfl, rfl, _, suffix, trace⟩ := read
  obtain ⟨e, sig, first, into, arrival, begins, entry⟩ := trace_begins trace ⟨u, hu⟩
  have binding : ∀ z, referentBinding z = none → a.place z = some (Place.binding f.readAct z) := by
    intro z own
    rw [← settled.2.1]
    show placesAt _ _ _ _ z = _
    unfold placesAt
    rw [own]
  have ordinary : S.formal? r = none := by
    cases h : S.formal? r with
    | none => rfl
    | some d =>
      rw [al.clean r ver t mem (.inl (by rw [h]; rfl)) typed (by rw [refers]; rfl)] at known
      cases known
  have own : referentBinding r = none := by
    cases h : referentBinding r with
    | none => rfl
    | some d =>
      rw [al.clean r ver t mem (.inr (by rw [h]; rfl)) typed (by rw [refers]; rfl)] at known
      cases known
  obtain rfl := Option.some.inj (place.symm.trans (binding r own))
  obtain ⟨tg', only, mark, other, hit⟩ := sel
  obtain rfl := List.singleton_inj.mp (one.symm.trans only)
  obtain ⟨rfl, word, eq, bound, _⟩ := length_word know.laws mark other hit
  rw [← eq] at hit content ⊢
  obtain ⟨k, _, _, _, root, _, _, cap, view, _⟩ :=
    projected_view (w := word) hc nil mark other (fun g now => by
      obtain rfl := Option.some.inj (now.symm.trans captured)
      exact outside word eq) hit
  obtain ⟨d, formal, _, rfl⟩ := projection_formal hc
  obtain ⟨xs, rfl, count, _⟩ := view_count view
  have passed := (capture_held before (rooted_at know.formed state) (mem_of_lookup _ root) formal).symm.trans cap
  unfold ArrivalAt.capture at passed
  rw [entry, binding d.parameter (al.own _ _ formal).2, Option.bind_some] at passed
  exact tables m prior suffix s _ e sig first into arrival begins p a inputs trace entry d.parameter word xs
    passed count bound r ((ordinary_held before mem ordinary place).1.trans content)
    ((ordinary_held after mem ordinary (by rw [settled.2.1]; exact place)).1.trans content)
    (valid S state _ mem still) still

end Kernel.DescribeProof.HeldReferences
