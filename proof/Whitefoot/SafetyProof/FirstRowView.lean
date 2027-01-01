module

public import Whitefoot.DescribeProof.Expressions.Operands
public import Whitefoot.OwnProofs.NamedPrefixes

/-!
# A member's first row in the names of the activation that reached it [PAR-1]

The row a member executes names the bindings declared outside it by their home
activations. A site judges the source's row, in which the activation that
reached it has every binding. `viewedRows` exchanges the two namings for this
one member, whatever its siblings are doing, so a prefix of the executed row is
a prefix of the source's row from the renamed store.

`viewWalking` walks that source row beside the acts of an edge. The arrival has
the row's own store at every cut, so its values are those the row read.
-/

@[expose] public section


namespace Kernel

/-- The place the next instruction of a row accesses. -/
def Row.accesses? {P : Type} : Row P → Option Place
  | .read p _ | .consume p _ _ | .write p _ _ | .claim p _ _ => some p
  | _ => none

namespace FirstRowView

open DescribeProof StateProof

/-! ## Accesses apart from the copies of cells -/

section Copies

variable {P : Type} {R : StrandReach} {start row next : Row P} {initial s t : Store} {events : List RowEvent}

/-- No access among these records is of a cell the strand has a copy of. -/
def ApartFromCopies (R : StrandReach) (start : Row P) (initial : Store) (events : List RowEvent) : Prop :=
  ∀ (now next : Row P) (u v : Store) (a : Access) (before added later : List RowEvent),
    events = before ++ added ++ later → RowPrefix R start initial now u before →
      RowAdvance R now u a added next v → ∀ p, now.accesses? = some p → p.redirectBy R.redirect = p

theorem _root_.Kernel.RowAdvance.unredirected {a : Access} {added : List RowEvent}
    (step : RowAdvance R row s a added next t)
    (apart : ∀ p, row.accesses? = some p → p.redirectBy R.redirect = p) :
    RowAdvance { R with redirect := [] } row s a added next t := by
  cases step with
  | read ha hd hg => exact .read (by rw [ha, apart _ rfl]; rfl) hd hg
  | consume ha hd hg hp => exact .consume (by rw [ha, apart _ rfl]; rfl) hd hg hp
  | write ha hd hp => exact .write (by rw [ha, apart _ rfl]; rfl) hd hp
  | claim ha hd hg hu hp => exact .claim (by rw [ha, apart _ rfl]; rfl) hd hg hu hp

/-- A prefix that meets no copied cell is one of a strand without copies. -/
theorem _root_.Kernel.RowPrefix.unredirected (path : RowPrefix R start initial row t events)
    (apart : ApartFromCopies R start initial events) :
    RowPrefix { R with redirect := [] } start initial row t events := by
  revert apart
  induction path with
  | entry => exact fun _ => .entry
  | @step now s acc a added next t before move ih =>
    intro apart
    refine .step (ih fun now' next' u v b pre more later eq past did => ?_)
      (move.unredirected (apart now next s t a acc added [] (List.append_nil _).symm before move))
    exact apart now' next' u v b pre more (later ++ added)
      (by rw [eq]; simp only [List.append_assoc]) past did

end Copies

/-! ## The view of one member -/

/-- The store in the names of the activation that reached a member. -/
theorem viewedStore {s : Store} {own : ActId} {w : MemberAt}
    (acts : w.base ∈ s.acts ∧ ∀ n, w.home own n ∈ s.acts)
    (held : ∀ r v, s.root? r = some v → ∀ n, .binding own n ∈ v.rootsNamed → w.home own n = own) :
    NamedAs (w.exchange own) (MemberAt.Sound (w.exchange own) (w.inBase own)) s (s.renamed (w.exchange own)) :=
  Store.named (fun _ _ same => swapOwner_injective _ _ same)
    (fun r => viewNames_live (xs := [(own, w)]) (fun x mem => by cases List.mem_singleton.mp mem; exact acts) r)
    fun r v there => w.sound_of own id (held r v there)

/-- The rows of a member and of the activation that reached it, from a store
and from its reading in the names of that activation. Only this member's own
bindings are exchanged, so its siblings need not be apart from it. -/
theorem viewedRows {s : Store} {own : ActId} {w : MemberAt} {R : StrandReach} {r u : Row SourcePt}
    (acts : w.base ∈ s.acts ∧ ∀ n, w.home own n ∈ s.acts)
    (held : ∀ r v, s.root? r = some v → ∀ n, .binding own n ∈ v.rootsNamed → w.home own n = own)
    (along : RowsAlong.Follows (w.inBase own) r u) (plain : R.redirect = []) :
    NamedRows (w.exchange own) (MemberAt.Sound (w.exchange own) (w.inBase own))
      (MemberAt.Refused (RowsAlong.ControlAlong (w.inBase own)))
      (w.Ends own (RowsAlong.ControlAlong (w.inBase own)))
      R s (s.renamed (w.exchange own)) (w.row own r) u where
  names := swapOwner_rootMap _ _
  inj := fun _ _ same => swapOwner_injective _ _ same
  owned := fun _ => rfl
  plain := plain
  seen := viewedStore acts held
  along := w.row_along own (w.reads own id) along

/-! ## The walk of the source's row -/

section Walk

variable {R : Reader} {src : SourceProgram} {f : Frame SourcePt} {fn : SourceFn} {W : EdgeSource (R.setting src)}
  {Q : Type} {start : Row Q} {initial : Store} {reach : StrandReach}
  {Valid : List RowEvent → State (R.setting src) → ArrivalAt (R.setting src) → Prop}

/-- What the arrivals along an edge keep as the row goes on. `Valid` relates an
arrival to the records made so far.

- `kept`: acts that place no root keep it.
- `read`: a read keeps it, and a reference read through is valid [REF-2].
- `consume`: so for a consumption, whose act is taken to the store the row leaves. -/
structure ViewArrivals (W : EdgeSource (R.setting src)) (act : ActId) (reach : StrandReach) (start : Row Q)
    (initial : Store) (Valid : List RowEvent → State (R.setting src) → ArrivalAt (R.setting src) → Prop) :
    Prop where
  kept : ∀ {acc st st1 a}, st1.roots = st.roots → Valid acc st a → Valid acc st1 a
  read : ∀ {p : Place} {k : Held → Row Q} {acc st a}, RowPrefix reach start initial (.read p k) a.store acc →
    Valid acc st a → Valid (acc ++ [.access { kind := .read, place := p } none]) st a ∧
      ∀ root below, p = ⟨.binding act root, below⟩ → (∃ ver, (root, ver) ∈ st.roots) →
        a.place root = some (Place.binding act root) → holderValid a root = true
  consume : ∀ {p : Place} {k : Held → Row Q} {acc st a t}, RowPrefix reach start initial (.consume p k) a.store acc →
    Valid acc st a → a.store.put p none = some t →
      (∀ root below, p = ⟨.binding act root, below⟩ → (∃ ver, (root, ver) ∈ st.roots) →
        a.place root = some (Place.binding act root) → holderValid a root = true) ∧
      ∀ (st1 : State (R.setting src)) (held : SValuation → Prop) (taken : Act (R.setting src)),
        st1.roots = st.roots → W.At [taken] st1 a held → taken.WritesTyped st1 →
        (∀ v, held v → CoversUnder (R.setting src) st1 a v →
          WrittenAt st1 v a p none taken ∧ WriteStands st1 v a taken) →
        ∃ b out, ActsTaken (R.setting src) st1 [taken] a b held out ∧ b.store = t ∧
          Valid (acc ++ [.access { kind := .consume, place := p } none]) (st1.perform taken) b

/-- The source's row beside the arrivals of an edge. Both are at one store. -/
def viewWalking (T : EdgeTyping R src f fn W) (plain : reach.redirect = [])
    (V : ViewArrivals W f.readAct reach start initial Valid) :
    Walking (R.setting src) Q f.readAct True where
  Ends := fun t part e => Walks reach t part e
  Stands := fun row acc st a => RowPrefix reach start initial row a.store acc ∧ Valid acc st a
  Left := fun _ _ _ _ _ _ => True
  Edge := W.At
  where_ := fun p => p
  here := fun t x k acc => by rw [List.append_nil]
  outside := fun _ _ _ _ => rfl
  bind := Walks.bind
  bind_stops := fun walk => Walks.bind_stops walk
  stands_kept := fun row roots => ⟨row.1, V.kept roots row.2⟩
  left_kept := fun _ _ => trivial
  left_after := fun _ _ => trivial
  edge_after := fun _ free on taken => on.after T free taken
  edge_first := fun on => on.next
  stays := fun _ => rfl
  read := by
    intro p k acc st a row
    have same : p.redirectBy reach.redirect = p := by rw [plain]; rfl
    rcases walks_read (P := Q) reach a.store p with ⟨x, here, exists_, walk⟩ | ⟨why, owner, walk⟩
    · rw [same] at here exists_ walk
      obtain ⟨valid, holder⟩ := V.read row.1 row.2
      have defined : ({ kind := .read, place := p } : Access).defined a.store reach.holding = true := by
        cases defined : ({ kind := .read, place := p } : Access).defined a.store reach.holding with
        | true => rfl
        | false =>
          have ran := walk (fun _ => .finish (.ret [])) []
          simp [execRow, same, defined] at ran
      exact .inr ⟨_, x, x, here, exists_, walk, .refl x, ⟨.step row.1 (.read (by rw [same]) defined here), valid⟩,
        fun _ _ => trivial, holder⟩
    · exact .inl ⟨why, by rw [owner]; simp, walk⟩
  consume := by
    intro p k acc st a row
    have same : p.redirectBy reach.redirect = p := by rw [plain]; rfl
    rcases walks_consume (P := Q) reach a.store p with ⟨x, t, here, gone, walk⟩ | ⟨why, owner, walk⟩
    · rw [same] at here gone walk
      obtain ⟨holder, takes⟩ := V.consume row.1 row.2 gone
      refine .inr ⟨_, x, x, t, here, walk, .refl x, holder, fun st1 held taken roots edge typed written => ?_⟩
      obtain ⟨b, out, acts, store, valid⟩ := takes st1 held taken roots edge typed written
      refine ⟨b, out, acts, store, trivial, ?_, valid⟩
      rw [store]
      have defined : ({ kind := .consume, place := p } : Access).defined a.store reach.writeHolding = true := by
        cases defined : ({ kind := .consume, place := p } : Access).defined a.store reach.writeHolding with
        | true => rfl
        | false =>
          have ran := walk (fun _ => .finish (.ret [])) []
          simp [execRow, same, defined] at ran
      exact .step row.1 (.consume (mark := false) (by rw [same]) defined here gone)
    · exact .inl ⟨why, by rw [owner]; simp, walk⟩

end Walk

end FirstRowView
end Kernel

#print axioms Kernel.RowPrefix.unredirected
#print axioms Kernel.FirstRowView.viewedRows
#print axioms Kernel.FirstRowView.viewWalking
