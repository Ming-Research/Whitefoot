import Whitefoot.DescribeProof.Expressions.RowReads
import Whitefoot.DescribeProof.Forms.Taken

/-!
# What the induction over an evaluation says (part L8, #2033)

`Evaluated` is what the induction proves of each walk of a row, an atom, a
place, an expression: from an arrival beside the row (`RowAt`), the walk gives
a value or stops. Where it gives one, its acts are taken to an arrival that has
the store the walk leaves and the validity its events do, the value is what the
acts say, and the row stands beside that arrival again before what it does with
a value like it (`Alike`). The two need not be one: a row may read or move a
window with an empty slot, or a value a part of which it consumed before, of
which the arrival says nothing (`KeepsComplete`). Where it stops for a reason of an operation's, an act of the walk's,
or the one that uses the place it was to find, is undefined.

A walk after a walk is evaluated from where the first leaves the row
(`Evaluated.bind`, `Evaluated.bind_used`), and the ends are those `WalkTaken`
asks for (`Evaluated.walkTaken`).
-/

namespace Kernel
namespace DescribeProof

variable {E : Prop} {R : Reader} {src : SourceProgram} {m : Machine SourcePt} {s : StrandId}
  {f : Frame SourcePt} {strand : Strand SourcePt} {α β : Type} {W : (α → Row SourcePt) → Row SourcePt}
  {st : State (R.setting src)} {a : ArrivalAt (R.setting src)} {held : SValuation → Prop} {acc : List RowEvent}

/-- What a walk's value is, in the state after its acts. -/
abbrev Says (R : Reader) (src : SourceProgram) (α : Type) : Type :=
  State (R.setting src) → ArrivalAt (R.setting src) → SValuation → α → Prop

/-- The walk `W` from the arrival `a`, `acts` being the acts that evaluate it
and `k` what the row does with the value it finds. The row makes the walk from
its own store, and its value is `like` the one the walk from the arrival
gives. -/
inductive Evaluated (E : Prop) (R : Reader) (src : SourceProgram) (m : Machine SourcePt) (s : StrandId)
    (f : Frame SourcePt) (strand : Strand SourcePt) (W : (α → Row SourcePt) → Row SourcePt) (k : α → Row SourcePt)
    (acts : List (Act (R.setting src))) (says : Says R src α) (like : α → α → Prop) (target : List ActPath)
    (acc : List RowEvent) (st : State (R.setting src)) (a : ArrivalAt (R.setting src)) (held : SValuation → Prop) :
    Prop
  | gives (events : List RowEvent) (x y : α) (b : ArrivalAt (R.setting src)) (out : SValuation → Prop)
      (walk : Walks strand.reach a.store W (.gives b.store events x))
      (taken : ActsTaken (R.setting src) st acts a b held out)
      (left : ValidOn m s f.readAct acc events st a (st.applyAll acts) b)
      (value : ∀ v, out v → CoversUnder (R.setting src) (st.applyAll acts) b v → says (st.applyAll acts) b v x)
      (alike : like x y) (row : RowAt R src m s f strand E (k y) (acc ++ events) (st.applyAll acts) b)
  | stops (why : String) (walk : Walks strand.reach a.store W (.stops why))
      (undefined : WalkTaken (α := α) st acts a held (fun _ _ => True) (fun _ _ _ => True) target (.stops why))

/-- The end the walk has is what `WalkTaken` asks of the one a statement
names. -/
theorem Evaluated.walkTaken {k : α → Row SourcePt} {acts : List (Act (R.setting src))} {says : Says R src α}
    {like : α → α → Prop} {target : List ActPath}
    (h : Evaluated E R src m s f strand W k acts says like target acc st a held) {fin : WalkEnd α}
    (walk : Walks strand.reach a.store W fin) :
    WalkTaken st acts a held (fun events b => ValidOn m s f.readAct acc events st a (st.applyAll acts) b)
      (says (st.applyAll acts)) target fin := by
  cases h with
  | gives events x y b out here taken left value _ _ =>
    rw [Walks.unique walk here]
    exact ⟨b, out, taken, rfl, left, value⟩
  | stops why here undefined =>
    rw [Walks.unique walk here]
    exact undefined

theorem validOn_after {P : Type} {σ : StateSetting} {m : Machine P} {act : ActId} {acc evs more : List RowEvent}
    {st st1 st2 : State σ} {a b c : ArrivalAt σ} (first : ValidOn m s act acc evs st a st1 b)
    (second : ValidOn m s act (acc ++ evs) more st1 b st2 c) : ValidOn m s act acc (evs ++ more) st a st2 c := by
  unfold ValidOn at first second ⊢
  rw [← List.append_assoc]
  exact ⟨second.1, fun as => second.2 (first.2 as)⟩

section Bind

variable {V : α → (β → Row SourcePt) → Row SourcePt} {j : α → Row SourcePt} {k : β → Row SourcePt}
  {xs ys : List (Act (R.setting src))} {says : Says R src α} {says' : Says R src β} {like : α → α → Prop}
  {like' : β → β → Prop} {target target' : List ActPath}

/-- A walk whose place the act right after it uses, or that finds no place,
and then another. `j` is what the row does after the first. -/
theorem Evaluated.bind_used (first : Evaluated E R src m s f strand W j xs says like target acc st a held)
    (uses : target = [] ∨ ∃ act rest p, ys = act :: rest ∧ act.place? = some p ∧ p ∈ target)
    (second : ∀ events x y b out, ActsTaken (R.setting src) st xs a b held out →
      ValidOn m s f.readAct acc events st a (st.applyAll xs) b →
      (∀ v, out v → CoversUnder (R.setting src) (st.applyAll xs) b v → says (st.applyAll xs) b v x) → like x y →
      RowAt R src m s f strand E (j y) (acc ++ events) (st.applyAll xs) b →
      Evaluated E R src m s f strand (V x) k ys says' like' target' (acc ++ events) (st.applyAll xs) b out) :
    Evaluated E R src m s f strand (fun k => W fun x => V x k) k (xs ++ ys) says' like' target' acc st a held := by
  cases first with
  | stops why walk undefined =>
    refine .stops why (Walks.bind_stops walk) ?_
    rcases uses with rfl | ⟨act, rest, p, rfl, place, mem⟩
    · exact undefined.stops_append ys _ _ _
    · exact undefined.used place mem _ _ _
  | gives events x y b out walk taken left value alike row =>
    have next := second events x y b out taken left value alike row
    cases next with
    | gives more x' y' c last walk' taken' left' value' alike' row' =>
      refine .gives (events ++ more) x' y' c last (Walks.bind (V := V) (e := .gives c.store more x') walk walk')
        (taken.append taken') ?_ ?_ alike' ?_
      · rw [State.applyAll_append]
        exact validOn_after left left'
      · rw [State.applyAll_append]
        exact value'
      · rw [State.applyAll_append, ← List.append_assoc]
        exact row'
    | stops why walk' undefined =>
      refine .stops why (Walks.bind (V := V) (e := .stops why) walk walk') ?_
      exact WalkTaken.after (e := .stops why) events taken undefined

/-- A walk that finds a value, and then another. -/
theorem Evaluated.bind (first : Evaluated E R src m s f strand W j xs says like [] acc st a held)
    (second : ∀ events x y b out, ActsTaken (R.setting src) st xs a b held out →
      ValidOn m s f.readAct acc events st a (st.applyAll xs) b →
      (∀ v, out v → CoversUnder (R.setting src) (st.applyAll xs) b v → says (st.applyAll xs) b v x) → like x y →
      RowAt R src m s f strand E (j y) (acc ++ events) (st.applyAll xs) b →
      Evaluated E R src m s f strand (V x) k ys says' like' target' (acc ++ events) (st.applyAll xs) b out) :
    Evaluated E R src m s f strand (fun k => W fun x => V x k) k (xs ++ ys) says' like' target' acc st a held :=
  first.bind_used (.inl rfl) second

/-- A walk's value taken into another, by the row (`g'`) and by the arrival
(`g`). -/
theorem Evaluated.map {g g' : α → β} (first : Evaluated E R src m s f strand W (fun y => k (g' y)) xs says like
      target acc st a held)
    (value : ∀ st b v x, says st b v x → says' st b v (g x)) (alike : ∀ x y, like x y → like' (g x) (g' y)) :
    Evaluated E R src m s f strand (fun k => W fun x => k (g x)) k xs says' like' target acc st a held := by
  cases first with
  | stops why walk undefined => exact .stops why (fun k acc => walk _ acc) undefined
  | gives events x y b out walk taken left holds is row =>
    exact .gives events (g x) (g' y) b out (fun k acc => walk _ acc) taken left
      (fun v o covers => value _ _ _ _ (holds v o covers)) (alike x y is) row

end Bind

/-! ## One step -/

section Steps

variable {k : Held → Row SourcePt} {act : Act (R.setting src)} {says : Says R src Held} {target : List ActPath}

/-- The walk stops for a reason that is none of an operation's. -/
theorem Evaluated.outside {k : α → Row SourcePt} {acts : List (Act (R.setting src))} {says : Says R src α}
    {like : α → α → Prop} {why : String} (owner : stuckOwner why ≠ some .operations) :
    Evaluated E R src m s f strand (fun _ => .outside why) k acts says like target acc st a held :=
  .stops why (fun _ _ => rfl) fun operation => absurd operation owner

/-- The row goes on with a value it reads nothing for, which an act names. -/
theorem Evaluated.here {x y : α} {k : α → Row SourcePt} {acts : List (Act (R.setting src))} {says : Says R src α}
    {like : α → α → Prop} {out : SValuation → Prop} (row : RowAt R src m s f strand E (k y) acc st a)
    (alike : like x y) (taken : ActsTaken (R.setting src) st acts a a held out)
    (roots : (st.applyAll acts).roots = st.roots)
    (value : ∀ v, out v → CoversUnder (R.setting src) (st.applyAll acts) a v → says (st.applyAll acts) a v x) :
    Evaluated E R src m s f strand (fun k => k x) k acts says like target acc st a held := by
  have valid : ValidWith m s f.readAct acc (st.applyAll acts) a := by
    have valid := row.valid
    unfold ValidWith keepsValid at valid ⊢
    rw [roots]
    exact valid
  refine .gives [] x y a out (fun k acc => by rw [List.append_nil]) taken
    (validOn_reads (fun _ mem => by cases mem) row.valid roots rfl) value alike ?_
  rw [List.append_nil]
  exact ⟨row.stands, valid⟩

variable {env : Env} {start : EntryStart} {received : start.Formed} {w : Witness R} {permits : HostPermits}

/-- The walk reads a value, which an act names. -/
theorem Evaluated.read (h : DescribePremises w permits src env start received) (free : RaceFreeRuns (R.started src start received) env)
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) m) (ready : Ready m s f)
    (found : m.strand? s = some strand) {p : Place} (row : RowAt R src m s f strand E (.read p k) acc st a)
    (roots : (st.applyAll [act]).roots = st.roots)
    (named : ∀ x, a.store.get? (p.redirectBy strand.reach.redirect) = some x →
      ∃ out, ActsTaken (R.setting src) st [act] a a held out ∧
        ∀ v, out v → CoversUnder (R.setting src) (st.applyAll [act]) a v → says (st.applyAll [act]) a v x) :
    Evaluated E R src m s f strand (fun k => .read p k) k [act] says (Alike E) target acc st a held := by
  obtain ⟨y, alike, next⟩ := row.read h free reach ready found
  rcases walks_read (P := SourcePt) strand.reach a.store p with ⟨x, there, walk⟩ | ⟨why, owner, walk⟩
  · obtain ⟨out, taken, value⟩ := named x there
    refine .gives _ x y a out walk taken (validOn_reads (fun e mem => ?_) row.valid roots rfl) value (alike x there)
      ⟨next.stands, ?_⟩
    · rw [List.mem_singleton] at mem
      subst mem
      rfl
    · have valid := next.valid
      unfold ValidWith keepsValid at valid ⊢
      rw [roots]
      exact valid
  · refine .stops why walk fun operation => ?_
    rw [owner] at operation
    cases operation

end Steps

end DescribeProof
end Kernel
