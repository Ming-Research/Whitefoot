module

public import Whitefoot.DescribeProof.Expressions.RowReads
public import Whitefoot.DescribeProof.Forms.Taken
public import Whitefoot.DescribeProof.Expressions.RowsRan

/-!
# What walks an expression (part L8, #2153)

A strand's row walks expressions and places, and so does the test of an atomic
statement's guard, which is no part of a row, makes no records and refuses a
row that takes or writes. The acts of the walk are the same, so one induction
is to serve them all. `Walking` is what it asks of the one that walks: that
walks compose (`Ends`), that the row or the test stands beside the arrival of
the acts (`Stands`), what a part of it leaves (`Left`), and that a read there
finds a value like the arrival's in a binding the arrival has valid, or stops
for a reason that is none of an operation's.

`rowWalking` is a strand's row (`RowAt`).
-/

@[expose] public section


namespace Kernel
namespace DescribeProof

/-- What walks an expression of the activation `act`, beside the arrivals of an
edge.

- `Ends`: how a part of what is walked ends from a store (`Walks`,
  `TestWalks`).
- `Stands`: what is walked next, after some records, beside an arrival in a
  state.
- `Left`: what a part of the walk, with its records, leaves of the arrival it
  began at (`ValidOn`).
- `Edge`: that acts are the next of the edge walked.
- `where_`: the storage a place of the row is, the place itself (`stays`). -/
structure Walking (σ : StateSetting) (Q : Type) (act : ActId) (E : Prop) where
  Ends : ∀ {α : Type}, Store → ((α → Row Q) → Row Q) → WalkEnd α → Prop
  Stands : Row Q → List RowEvent → State σ → ArrivalAt σ → Prop
  Left : List RowEvent → List RowEvent → State σ → ArrivalAt σ → State σ → ArrivalAt σ → Prop
  Edge : List (Act σ) → State σ → ArrivalAt σ → (SValuation → Prop) → Prop
  where_ : Place → Place
  /-- A walk that reads nothing gives its value. -/
  here : ∀ {α : Type} (s : Store) (x : α), Ends s (fun k => k x) (.gives s [] x)
  /-- A row that stops itself. -/
  outside : ∀ {α : Type} (s : Store) (why : String), Ends (α := α) s (fun _ => .outside why) (.stops why)
  /-- A walk after one that gives a value. -/
  bind : ∀ {α β : Type} {s s' : Store} {evs : List RowEvent} {W : (α → Row Q) → Row Q}
    {V : α → (β → Row Q) → Row Q} {x : α} {e : WalkEnd β}, Ends s W (.gives s' evs x) → Ends s' (V x) e →
      Ends s (fun k => W fun y => V y k) (e.after evs)
  /-- A walk that stops, whatever is after it. -/
  bind_stops : ∀ {α β : Type} {s : Store} {W : (α → Row Q) → Row Q} {V : α → (β → Row Q) → Row Q} {why : String},
    Ends s W (.stops why) → Ends s (fun k => W fun y => V y k) (.stops why)
  /-- Acts that keep the state's roots leave it standing. -/
  stands_kept : ∀ {row : Row Q} {acc : List RowEvent} {st st1 : State σ} {a : ArrivalAt σ}, Stands row acc st a →
    st1.roots = st.roots → Stands row acc st1 a
  /-- They leave the arrival what it was. -/
  left_kept : ∀ {row : Row Q} {acc : List RowEvent} {st st1 : State σ} {a : ArrivalAt σ}, Stands row acc st a →
    st1.roots = st.roots → Left acc [] st a st1 a
  /-- What two parts leave, one after the other. -/
  left_after : ∀ {acc evs more : List RowEvent} {st st1 st2 : State σ} {a b c : ArrivalAt σ},
    Left acc evs st a st1 b → Left (acc ++ evs) more st1 b st2 c → Left acc (evs ++ more) st a st2 c
  /-- After the first acts of an edge the others follow on it, where those
  place no root and make no operation. -/
  edge_after : ∀ {xs ys : List (Act σ)} {st : State σ} {a b : ArrivalAt σ} {held out : SValuation → Prop},
    Formed.Rootless xs → RowFree xs → Edge (xs ++ ys) st a held → ActsTaken σ st xs a b held out → Edge ys (st.applyAll xs) b out
  /-- The first acts of an edge are on it. -/
  edge_first : ∀ {xs ys : List (Act σ)} {st : State σ} {a : ArrivalAt σ} {held : SValuation → Prop},
    Edge (xs ++ ys) st a held → Edge xs st a held
  /-- A place is where it is: what walks here has no copies that another place is
  read in. A binding's own place alone does not settle where its parts are. -/
  stays : ∀ p : Place, where_ p = p
  /-- A read of a place that exists, which changes neither the state's roots nor the arrival. The
  root it reads below, where it is a binding of the activation, holds no
  reference the arrival counts as ended. -/
  read : ∀ {p : Place} {k : Held → Row Q} {acc : List RowEvent} {st : State σ} {a : ArrivalAt σ},
    Stands (.read p k) acc st a →
    (∃ why, stuckOwner why ≠ some .operations ∧ Ends a.store (fun k => .read p k) (.stops why)) ∨
    ∃ evs x y, a.store.get? (where_ p) = some x ∧ a.store.placeExists (where_ p) = true ∧
      Ends a.store (fun k => .read p k) (.gives a.store evs x) ∧ Alike E x y ∧ Stands (k y) (acc ++ evs) st a ∧
      (∀ st1 : State σ, st1.roots = st.roots → Left acc evs st a st1 a) ∧
      ∀ root below, where_ p = ⟨.binding act root, below⟩ → (∃ ver, (root, ver) ∈ st.roots) →
        a.place root = some (Place.binding act root) → holderValid a root = true
  /-- What takes a place, which the act that consumes it next on the edge does
  too. -/
  consume : ∀ {p : Place} {k : Held → Row Q} {acc : List RowEvent} {st : State σ} {a : ArrivalAt σ},
    Stands (.consume p k) acc st a →
    (∃ why, stuckOwner why ≠ some .operations ∧ Ends a.store (fun k => .consume p k) (.stops why)) ∨
    ∃ evs x y t, a.store.get? (where_ p) = some x ∧
      Ends a.store (fun k => .consume p k) (.gives t evs x) ∧ Alike E x y ∧
      (∀ root below, where_ p = ⟨.binding act root, below⟩ → (∃ ver, (root, ver) ∈ st.roots) →
        a.place root = some (Place.binding act root) → holderValid a root = true) ∧
      ∀ (st1 : State σ) (held : SValuation → Prop) (taken : Act σ), st1.roots = st.roots →
        Edge [taken] st1 a held → taken.WritesTyped st1 →
        (∀ v, held v → CoversUnder σ st1 a v → WrittenAt st1 v a (where_ p) none taken ∧ WriteStands st1 v a taken) →
        ∃ b out, ActsTaken σ st1 [taken] a b held out ∧ b.store = t ∧ Left acc evs st1 a (st1.perform taken) b ∧
          Stands (k y) (acc ++ evs) (st1.perform taken) b

/-- A binding of the activation is where it is. -/
theorem Walking.own {σ : StateSetting} {Q : Type} {act : ActId} {E : Prop} (K : Walking σ Q act E) (r : String) :
    K.where_ (Place.binding act r) = Place.binding act r :=
  K.stays _

/-- What a value is kept through, by whatever walks it. -/
theorem Walking.map {σ : StateSetting} {Q : Type} {act : ActId} {E : Prop} (K : Walking σ Q act E) {α β : Type}
    {s : Store} {W : (α → Row Q) → Row Q} (g : α → β) {e : WalkEnd α} (walk : K.Ends s W e) :
    K.Ends s (fun k => W fun x => k (g x))
      (match e with
        | .gives t evs x => .gives t evs (g x)
        | .stops why => .stops why) := by
  cases e with
  | gives t evs x =>
    have both := K.bind (V := fun x k => k (g x)) walk (K.here t (g x))
    simpa only [WalkEnd.after, List.append_nil] using both
  | stops why => exact K.bind_stops (V := fun x k => k (g x)) walk

/-! ## A strand's row -/

section Rows

theorem validOn_after {P : Type} {σ : StateSetting} {m : Machine P} {s : StrandId} {act : ActId}
    {acc evs more : List RowEvent} {st st1 st2 : State σ} {a b c : ArrivalAt σ}
    (first : ValidOn m s act acc evs st a st1 b) (second : ValidOn m s act (acc ++ evs) more st1 b st2 c) :
    ValidOn m s act acc (evs ++ more) st a st2 c := by
  unfold ValidOn at first second ⊢
  rw [← List.append_assoc]
  exact ⟨second.1, fun as => second.2.1 (first.2.1 as), fun as => second.2.2 (first.2.2 as)⟩

theorem validWith_kept {P : Type} {σ : StateSetting} {m : Machine P} {s : StrandId} {act : ActId}
    {acc : List RowEvent} {st st1 : State σ} {a : ArrivalAt σ} (valid : ValidWith m s act acc st a)
    (roots : st1.roots = st.roots) : ValidWith m s act acc st1 a := by
  unfold ValidWith keepsValid at valid ⊢
  rw [roots]
  exact valid

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed} {w : Witness R} {permits : HostPermits}
  {m : Machine SourcePt} {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt}
  {prior : List (Machine SourcePt)}

/-- The acts are the next of an edge from the point of the frame (`OnEdge`), and
the arrival has the roots where the row has them (`RootsPlaced`), where the run
admits a valuation there. -/
structure EdgeOf (R : Reader) (src : SourceProgram) (m : Machine SourcePt) (prior : List (Machine SourcePt))
    (s : StrandId) (f : Frame SourcePt) (acts : List (Act (R.setting src))) (st : State (R.setting src))
    (a : ArrivalAt (R.setting src)) (held : SValuation → Prop) : Prop where
  on : OnEdge R src m prior s f acts st a held
  placed : ∀ v, held v → CoversUnder (R.setting src) st a v → RootsPlaced R src m prior s f a

theorem EdgeOf.after {xs ys : List (Act (R.setting src))} {st : State (R.setting src)} {a b : ArrivalAt (R.setting src)}
    {held out : SValuation → Prop} (rootless : Formed.Rootless xs) (edge : EdgeOf R src m prior s f (xs ++ ys) st a held)
    (taken : ActsTaken (R.setting src) st xs a b held out) : EdgeOf R src m prior s f ys (st.applyAll xs) b out := by
  refine ⟨onEdge_after edge.on taken, fun v holds covers => ?_⟩
  obtain ⟨⟨u, before, covered⟩, _⟩ := FormsProof.acts_back taken ⟨v, holds, covers⟩
  intro r
  rw [FormsProof.places_stay taken rootless ⟨v, holds, covers⟩]
  exact edge.placed u before covered r

theorem EdgeOf.first {xs ys : List (Act (R.setting src))} {st : State (R.setting src)} {a : ArrivalAt (R.setting src)}
    {held : SValuation → Prop} (edge : EdgeOf R src m prior s f (xs ++ ys) st a held) :
    EdgeOf R src m prior s f xs st a held :=
  ⟨onEdge_first edge.on, edge.placed⟩

/-- A strand's row walks the expressions of its point. Where it takes a place,
its edge's act does by what the writes take (`WritesTake`), which asks that the
roots are where the row has them (`InRow`). -/
def rowWalking (h : RunsAt w permits src env start received m) (tries : AttemptsMatch w src env start received)
    (ready : Ready m s f)
    (found : m.strand? s = some strand) (plain : strand.reach.redirect = []) (writes : WritesTake R src env start m prior)
    (E : Prop) : Walking (R.setting src) SourcePt f.readAct E where
  Ends := fun t W e => Walks strand.reach t W e
  Stands := fun row acc st a => RowAt R src m s f strand E row acc st a
  Left := fun acc evs st a st1 a1 => ValidOn m s f.readAct acc evs st a st1 a1
  Edge := EdgeOf R src m prior s f
  where_ := fun p => p.redirectBy strand.reach.redirect
  here := fun t x k acc => by rw [List.append_nil]
  outside := fun _ _ _ _ => rfl
  bind := Walks.bind
  bind_stops := fun walk => Walks.bind_stops walk
  stands_kept := fun row roots => ⟨row.stands, validWith_kept row.valid roots, row.ordinary⟩
  left_kept := fun row roots => validOn_reads (fun _ mem => by cases mem) row.valid roots rfl
  left_after := validOn_after
  edge_after := fun rootless _ => EdgeOf.after rootless
  edge_first := EdgeOf.first
  stays := fun p => by rw [plain]; rfl
  read := by
    intro p k acc st a row
    obtain ⟨u, path, keeps, _⟩ := row.stands
    obtain ⟨old, there, _⟩ := row_reads h tries ready found path
    obtain ⟨y, alike, next⟩ := row.read h tries ready found
    rcases walks_read (P := SourcePt) strand.reach a.store p with ⟨x, here, exists_, walk⟩ | ⟨why, owner, walk⟩
    · refine .inr ⟨_, x, y, here, exists_, walk, alike x here, next, fun st1 roots => validOn_reads (fun e mem => ?_)
        row.valid roots rfl, fun root below at_ inside place => ?_⟩
      · rw [List.mem_singleton] at mem
        subst mem
        rfl
      · have at_ : p.redirectBy strand.reach.redirect = _ := at_
        rw [at_] at there
        refine holder_valid h tries row.ordinary ready found path keeps row.valid inside place (below := below)
          (value := none) (kind := .read) (by simp) ?_ there
        exact congrArg (fun q => Attempt.access { kind := .read, place := q } none) at_
    · exact .inl ⟨why, by rw [owner]; simp, walk⟩
  consume := by
    intro p k acc st a row
    obtain ⟨u, path, keeps, same⟩ := row.stands
    obtain ⟨y, u', there, put, step⟩ := row_consumes h tries ready found path
    rcases walks_consume (P := SourcePt) strand.reach a.store p with ⟨x, t, here, gone, walk⟩ | ⟨why, owner, walk⟩
    · refine .inr ⟨_, x, y, t, here, walk, alike_at keeps same there here,
        fun root below at_ inside place => ?_, fun st1 held taken roots edge typed written => ?_⟩
      · have at_ : p.redirectBy strand.reach.redirect = _ := at_
        rw [at_] at there
        refine holder_valid h tries row.ordinary ready found path keeps row.valid inside place (below := below)
          (value := none) (kind := .consume) (by simp) ?_ there
        exact congrArg (fun q => Attempt.access { kind := .consume, place := q } none) at_
      · have keeps' := keeps.consume put gone
        have after : E → t = u' := fun e => by
          rw [same e, put] at gone
          exact (Option.some.inj gone).symm
        obtain ⟨b, out, acts, store, _, left⟩ := writes.takes s f strand ready found taken st1 a held acc
          ⟨edge.on, validWith_kept row.valid roots, edge.placed⟩ typed _ none t written
          (fun _ => ⟨u', .inl ⟨_, u, _, _, path, step⟩⟩) gone
        have left := left u' (.inl ⟨_, u, _, _, path, step⟩) (keeps'.keepsReferences _ _)
        exact ⟨b, out, acts, store, left,
          ⟨⟨u', .step path step, by rw [store]; exact keeps', fun e => store.trans (after e)⟩, left.1, row.ordinary⟩⟩
    · exact .inl ⟨why, by rw [owner]; simp, walk⟩

end Rows

end DescribeProof
end Kernel
