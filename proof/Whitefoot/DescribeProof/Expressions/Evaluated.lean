import Whitefoot.DescribeProof.Expressions.RowReads
import Whitefoot.DescribeProof.Forms.Taken

/-!
# What the induction over an evaluation says (part L8, #2033)

`Evaluated` is what the induction proves of each walk of a row, an atom, a
place, an expression: from an arrival beside the row (`RowAt`), the walk gives
a value or stops. Where it gives one, its acts are taken to an arrival that has
the store the walk leaves and the validity its events do, the value is what the
acts say, and the row stands beside that arrival again before what it does with
the value. Where it stops for a reason of an operation's, an act of the walk's,
or the one that uses the place it was to find, is undefined.

A walk after a walk is evaluated from where the first leaves the row
(`Evaluated.bind`, `Evaluated.bind_used`), and the ends are those `WalkTaken`
asks for (`Evaluated.walkTaken`).
-/

namespace Kernel
namespace DescribeProof

variable {R : Reader} {src : SourceProgram} {m : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId}
  {f : Frame SourcePt} {strand : Strand SourcePt} {α β : Type} {W : (α → Row SourcePt) → Row SourcePt}
  {st : State (R.setting src)} {a : ArrivalAt (R.setting src)} {held : SValuation → Prop} {acc : List RowEvent}

/-- What a walk's value is, in the state after its acts. -/
abbrev Says (R : Reader) (src : SourceProgram) (α : Type) : Type :=
  State (R.setting src) → ArrivalAt (R.setting src) → SValuation → α → Prop

/-- The walk `W` from the arrival `a`, `k` being what the row does with its
value and `acts` the acts that evaluate it. -/
inductive Evaluated (R : Reader) (src : SourceProgram) (m : Machine SourcePt) (s : StrandId) (f : Frame SourcePt)
    (strand : Strand SourcePt) (W : (α → Row SourcePt) → Row SourcePt) (k : α → Row SourcePt)
    (acts : List (Act (R.setting src))) (says : Says R src α) (target : List ActPath) (acc : List RowEvent)
    (st : State (R.setting src)) (a : ArrivalAt (R.setting src)) (held : SValuation → Prop) : Prop
  | gives (events : List RowEvent) (x : α) (b : ArrivalAt (R.setting src)) (out : SValuation → Prop)
      (walk : Walks strand.reach a.store W (.gives b.store events x))
      (taken : ActsTaken (R.setting src) st acts a b held out)
      (left : ValidOn m s f.readAct acc events st a (st.applyAll acts) b)
      (value : ∀ v, out v → CoversUnder (R.setting src) (st.applyAll acts) b v → says (st.applyAll acts) b v x)
      (row : RowAt R src m s f strand (k x) (acc ++ events) (st.applyAll acts) b)
  | stops (why : String) (walk : Walks strand.reach a.store W (.stops why))
      (undefined : WalkTaken (α := α) st acts a held (fun _ _ => True) (fun _ _ _ => True) target (.stops why))

/-- The end the walk has is what `WalkTaken` asks of the one a statement
names. -/
theorem Evaluated.walkTaken {k : α → Row SourcePt} {acts : List (Act (R.setting src))} {says : Says R src α}
    {target : List ActPath} (h : Evaluated R src m s f strand W k acts says target acc st a held) {fin : WalkEnd α}
    (walk : Walks strand.reach a.store W fin) :
    WalkTaken st acts a held (fun events b => ValidOn m s f.readAct acc events st a (st.applyAll acts) b)
      (says (st.applyAll acts)) target fin := by
  cases h with
  | gives events x b out here taken left value _ =>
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

variable {V : α → (β → Row SourcePt) → Row SourcePt} {k : β → Row SourcePt}
  {xs ys : List (Act (R.setting src))} {says : Says R src α} {says' : Says R src β} {target target' : List ActPath}

/-- A walk whose place the act right after it uses, or that finds no place,
and then another. -/
theorem Evaluated.bind_used (first : Evaluated R src m s f strand W (fun x => V x k) xs says target acc st a held)
    (uses : target = [] ∨ ∃ act rest p, ys = act :: rest ∧ act.place? = some p ∧ p ∈ target)
    (second : ∀ events x b out, ActsTaken (R.setting src) st xs a b held out →
      ValidOn m s f.readAct acc events st a (st.applyAll xs) b →
      (∀ v, out v → CoversUnder (R.setting src) (st.applyAll xs) b v → says (st.applyAll xs) b v x) →
      RowAt R src m s f strand (V x k) (acc ++ events) (st.applyAll xs) b →
      Evaluated R src m s f strand (V x) k ys says' target' (acc ++ events) (st.applyAll xs) b out) :
    Evaluated R src m s f strand (fun k => W fun x => V x k) k (xs ++ ys) says' target' acc st a held := by
  cases first with
  | stops why walk undefined =>
    refine .stops why (Walks.bind_stops walk) ?_
    rcases uses with rfl | ⟨act, rest, p, rfl, place, mem⟩
    · exact undefined.stops_append ys _ _ _
    · exact undefined.used place mem _ _ _
  | gives events x b out walk taken left value row =>
    have next := second events x b out taken left value row
    cases next with
    | gives more y c last walk' taken' left' value' row' =>
      refine .gives (events ++ more) y c last (Walks.bind (V := V) (e := .gives c.store more y) walk walk')
        (taken.append taken') ?_ ?_ ?_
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
theorem Evaluated.bind (first : Evaluated R src m s f strand W (fun x => V x k) xs says [] acc st a held)
    (second : ∀ events x b out, ActsTaken (R.setting src) st xs a b held out →
      ValidOn m s f.readAct acc events st a (st.applyAll xs) b →
      (∀ v, out v → CoversUnder (R.setting src) (st.applyAll xs) b v → says (st.applyAll xs) b v x) →
      RowAt R src m s f strand (V x k) (acc ++ events) (st.applyAll xs) b →
      Evaluated R src m s f strand (V x) k ys says' target' (acc ++ events) (st.applyAll xs) b out) :
    Evaluated R src m s f strand (fun k => W fun x => V x k) k (xs ++ ys) says' target' acc st a held :=
  first.bind_used (.inl rfl) second

end Bind

/-! ## One step -/

section Steps

variable {k : Held → Row SourcePt} {act : Act (R.setting src)} {says : Says R src Held} {target : List ActPath}

/-- The row goes on with a value it reads nothing for, which an act names. -/
theorem Evaluated.here {x : α} {k : α → Row SourcePt} {acts : List (Act (R.setting src))} {says : Says R src α}
    {out : SValuation → Prop} (row : RowAt R src m s f strand (k x) acc st a)
    (taken : ActsTaken (R.setting src) st acts a a held out) (roots : (st.applyAll acts).roots = st.roots)
    (value : ∀ v, out v → CoversUnder (R.setting src) (st.applyAll acts) a v → says (st.applyAll acts) a v x) :
    Evaluated R src m s f strand (fun k => k x) k acts says target acc st a held := by
  have valid : ValidWith m s f.readAct acc (st.applyAll acts) a := by
    have valid := row.valid
    unfold ValidWith keepsValid at valid ⊢
    rw [roots]
    exact valid
  refine .gives [] x a out (fun k acc => by rw [List.append_nil]) taken
    (validOn_reads (fun _ mem => by cases mem) row.valid roots rfl) value ?_
  rw [List.append_nil]
  exact ⟨row.stands, valid⟩

variable {env : Env} {w : Witness R} {permits : HostPermits}

/-- The row reads a complete value, which an act names. -/
theorem Evaluated.read (h : DescribePremises w permits src env) (free : RaceFreeRuns (R.code src) env)
    (reach : Reaches (R.code src) env (Machine.start (R.code src)) m) (ready : Ready m s f)
    (found : m.strand? s = some strand) {p : Place} (row : RowAt R src m s f strand (.read p k) acc st a)
    (whole : ∀ u held, RowPrefix strand.reach (Code.rowAt (R.code src) f.point f.act) m.store (.read p k) u acc →
      u.get? (p.redirectBy strand.reach.redirect) = some held → held.complete = true)
    (roots : (st.applyAll [act]).roots = st.roots)
    (named : ∀ x, a.store.get? (p.redirectBy strand.reach.redirect) = some x →
      ∃ out, ActsTaken (R.setting src) st [act] a a held out ∧
        ∀ v, out v → CoversUnder (R.setting src) (st.applyAll [act]) a v → says (st.applyAll [act]) a v x) :
    Evaluated R src m s f strand (fun k => .read p k) k [act] says target acc st a held := by
  obtain ⟨x, there, next⟩ := row.read h free reach ready found whole
  rcases walks_read (P := SourcePt) strand.reach there with walk | ⟨why, owner, walk⟩
  · obtain ⟨out, taken, value⟩ := named x there
    refine .gives _ x a out walk taken (validOn_reads (fun e mem => ?_) row.valid roots rfl) value ⟨next.stands, ?_⟩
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
