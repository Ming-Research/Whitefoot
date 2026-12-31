module

public import Whitefoot.DescribeProof.Expressions.Walking
public import Whitefoot.DescribeProof.Forms.Taken

/-!
# What the induction over an evaluation says (part L8, #2033)

`Evaluated` is what the induction proves of each walk of an atom, a place, an
expression, by whatever walks it (`Walking`): from an arrival it stands beside,
the walk gives a value or stops. Where it gives one, its acts are taken to an
arrival that has the store the walk leaves and what its events leave of
validity, the value is what the acts say, and the walker stands beside that
arrival again before what it does with a value like it (`Alike`). The two need
not be one: a row may read or move a window with an empty slot, or a value a
part of which it consumed before, of which the arrival says nothing
(`KeepsComplete`). Where it stops for a reason of an operation's, an act of the
walk's, or the one that uses the place it was to find, is undefined.

A walk after a walk is evaluated from where the first leaves the walker
(`Evaluated.bind`, `Evaluated.bind_used`), and the ends are those `WalkTaken`
asks for (`Evaluated.taken`, and `Evaluated.walkTaken` of a strand's row).
-/

@[expose] public section


namespace Kernel
namespace DescribeProof

variable {σ : StateSetting} {Q : Type} {act : ActId} {E : Prop} {K : Walking σ Q act E} {α β : Type}
  {W : (α → Row Q) → Row Q} {st : State σ} {a : ArrivalAt σ} {held : SValuation → Prop} {acc : List RowEvent}

/-- What a walk's value is, in the state after its acts. -/
abbrev Says (σ : StateSetting) (α : Type) : Type := State σ → ArrivalAt σ → SValuation → α → Prop

/-- The walk `W` from the arrival `a`, `acts` being the acts that evaluate it
and `k` what is done with the value it finds. The walker makes the walk from
its own store, and its value is `like` the one the walk from the arrival
gives. -/
inductive Evaluated (K : Walking σ Q act E) (W : (α → Row Q) → Row Q) (k : α → Row Q) (acts : List (Act σ))
    (says : Says σ α) (like : α → α → Prop) (target : List ActPath) (acc : List RowEvent) (st : State σ)
    (a : ArrivalAt σ) (held : SValuation → Prop) : Prop
  | gives (events : List RowEvent) (x y : α) (b : ArrivalAt σ) (out : SValuation → Prop)
      (walk : K.Ends a.store W (.gives b.store events x)) (taken : ActsTaken σ st acts a b held out)
      (left : K.Left acc events st a (st.applyAll acts) b)
      (value : ∀ v, out v → CoversUnder σ (st.applyAll acts) b v → says (st.applyAll acts) b v x)
      (alike : like x y) (stands : K.Stands (k y) (acc ++ events) (st.applyAll acts) b)
  | stops (why : String) (walk : K.Ends a.store W (.stops why))
      (undefined : WalkTaken (α := α) st acts a held (fun _ _ => True) (fun _ _ _ => True) target (.stops why))

/-- The walk ends, and its end is what `WalkTaken` asks. -/
theorem Evaluated.taken {k : α → Row Q} {acts : List (Act σ)} {says : Says σ α} {like : α → α → Prop}
    {target : List ActPath} (h : Evaluated K W k acts says like target acc st a held) :
    ∃ fin, K.Ends a.store W fin ∧
      WalkTaken st acts a held (fun events b => K.Left acc events st a (st.applyAll acts) b)
        (says (st.applyAll acts)) target fin := by
  cases h with
  | gives events x y b out walk taken left value _ _ => exact ⟨_, walk, b, out, taken, rfl, left, value⟩
  | stops why walk undefined => exact ⟨_, walk, undefined⟩

section Bind

variable {V : α → (β → Row Q) → Row Q} {j : α → Row Q} {k : β → Row Q} {xs ys : List (Act σ)} {says : Says σ α}
  {says' : Says σ β} {like : α → α → Prop} {like' : β → β → Prop} {target target' : List ActPath}

/-- A walk whose place the act right after it uses, or that finds no place,
and then another. `j` is what is done after the first. -/
theorem Evaluated.bind_walk (first : Evaluated K W j xs says like target acc st a held)
    (uses : target = [] ∨ ∃ act rest p, ys = act :: rest ∧ act.place? = some p ∧ p ∈ target)
    (second : ∀ events x y b out, K.Ends a.store W (.gives b.store events x) →
      ActsTaken σ st xs a b held out → K.Left acc events st a (st.applyAll xs) b →
      (∀ v, out v → CoversUnder σ (st.applyAll xs) b v → says (st.applyAll xs) b v x) → like x y →
      K.Stands (j y) (acc ++ events) (st.applyAll xs) b →
      Evaluated K (V x) k ys says' like' target' (acc ++ events) (st.applyAll xs) b out) :
    Evaluated K (fun k => W fun x => V x k) k (xs ++ ys) says' like' target' acc st a held := by
  cases first with
  | stops why walk undefined =>
    refine .stops why (K.bind_stops walk) ?_
    rcases uses with rfl | ⟨act, rest, p, rfl, place, mem⟩
    · exact undefined.stops_append ys _ _ _
    · exact undefined.used place mem _ _ _
  | gives events x y b out walk taken left value alike row =>
    have next := second events x y b out walk taken left value alike row
    cases next with
    | gives more x' y' c last walk' taken' left' value' alike' row' =>
      refine .gives (events ++ more) x' y' c last (K.bind (V := V) (e := .gives c.store more x') walk walk')
        (taken.append taken') ?_ ?_ alike' ?_
      · rw [State.applyAll_append]
        exact K.left_after left left'
      · rw [State.applyAll_append]
        exact value'
      · rw [State.applyAll_append, ← List.append_assoc]
        exact row'
    | stops why walk' undefined =>
      refine .stops why (K.bind (V := V) (e := .stops why) walk walk') ?_
      exact WalkTaken.after (e := .stops why) events taken undefined

/-- Composition when the second walk needs only what the first established. -/
theorem Evaluated.bind_used (first : Evaluated K W j xs says like target acc st a held)
    (uses : target = [] ∨ ∃ act rest p, ys = act :: rest ∧ act.place? = some p ∧ p ∈ target)
    (second : ∀ events x y b out, ActsTaken σ st xs a b held out → K.Left acc events st a (st.applyAll xs) b →
      (∀ v, out v → CoversUnder σ (st.applyAll xs) b v → says (st.applyAll xs) b v x) → like x y →
      K.Stands (j y) (acc ++ events) (st.applyAll xs) b →
      Evaluated K (V x) k ys says' like' target' (acc ++ events) (st.applyAll xs) b out) :
    Evaluated K (fun k => W fun x => V x k) k (xs ++ ys) says' like' target' acc st a held :=
  first.bind_walk uses fun events x y b out _ => second events x y b out

/-- A walk that finds a value, and then another. -/
theorem Evaluated.bind (first : Evaluated K W j xs says like [] acc st a held)
    (second : ∀ events x y b out, ActsTaken σ st xs a b held out → K.Left acc events st a (st.applyAll xs) b →
      (∀ v, out v → CoversUnder σ (st.applyAll xs) b v → says (st.applyAll xs) b v x) → like x y →
      K.Stands (j y) (acc ++ events) (st.applyAll xs) b →
      Evaluated K (V x) k ys says' like' target' (acc ++ events) (st.applyAll xs) b out) :
    Evaluated K (fun k => W fun x => V x k) k (xs ++ ys) says' like' target' acc st a held :=
  first.bind_used (.inl rfl) second

/-- A walk's value taken into another, by the walker (`g'`) and by the arrival
(`g`). -/
theorem Evaluated.map {g g' : α → β} (first : Evaluated K W (fun y => k (g' y)) xs says like target acc st a held)
    (value : ∀ st b v x, says st b v x → says' st b v (g x)) (alike : ∀ x y, like x y → like' (g x) (g' y)) :
    Evaluated K (fun k => W fun x => k (g x)) k xs says' like' target acc st a held := by
  cases first with
  | stops why walk undefined => exact .stops why (K.map g walk) undefined
  | gives events x y b out walk taken left holds is row =>
    exact .gives events (g x) (g' y) b out (K.map g walk) taken left
      (fun v o covers => value _ _ _ _ (holds v o covers)) (alike x y is) row

end Bind

/-! ## One step -/

section Steps

variable {k : Held → Row Q} {one : Act σ} {says : Says σ Held} {target : List ActPath}

/-- The walk stops for a reason that is none of an operation's. -/
theorem Evaluated.outside {k : α → Row Q} {acts : List (Act σ)} {says : Says σ α} {like : α → α → Prop} {why : String}
    (owner : stuckOwner why ≠ some .operations) :
    Evaluated K (fun _ => .outside why) k acts says like target acc st a held :=
  .stops why (K.outside _ _) fun operation => absurd operation owner

/-- The walk goes on with a value it reads nothing for, which an act names. -/
theorem Evaluated.here {x y : α} {k : α → Row Q} {acts : List (Act σ)} {says : Says σ α} {like : α → α → Prop}
    {out : SValuation → Prop} (row : K.Stands (k y) acc st a) (alike : like x y)
    (taken : ActsTaken σ st acts a a held out) (roots : (st.applyAll acts).roots = st.roots)
    (value : ∀ v, out v → CoversUnder σ (st.applyAll acts) a v → says (st.applyAll acts) a v x) :
    Evaluated K (fun k => k x) k acts says like target acc st a held := by
  refine .gives [] x y a out (K.here _ _) taken (K.left_kept row roots) value alike ?_
  rw [List.append_nil]
  exact K.stands_kept row roots

/-- The walk reads a value at a place that exists, which an act names. The binding of the
activation it reads at or below holds no reference the arrival counts as ended. -/
theorem Evaluated.read_there {p : Place} (row : K.Stands (.read p k) acc st a)
    (roots : (st.applyAll [one]).roots = st.roots)
    (named : ∀ x, a.store.get? (K.where_ p) = some x → a.store.placeExists (K.where_ p) = true →
      (∀ root below, K.where_ p = ⟨.binding act root, below⟩ → (∃ ver, (root, ver) ∈ st.roots) →
        a.place root = some (Place.binding act root) → holderValid a root = true) →
      ∃ out, ActsTaken σ st [one] a a held out ∧
        ∀ v, out v → CoversUnder σ (st.applyAll [one]) a v → says (st.applyAll [one]) a v x) :
    Evaluated K (fun k => .read p k) k [one] says (Alike E) target acc st a held := by
  rcases K.read row with ⟨why, owner, walk⟩ | ⟨evs, x, y, there, exists_, walk, alike, next, left, valid⟩
  · exact .stops why walk fun operation => absurd operation owner
  · obtain ⟨out, taken, value⟩ := named x there exists_ valid
    exact .gives evs x y a out walk taken (left _ roots) value alike (K.stands_kept next roots)

/-- The word a page count is taken of. -/
theorem selectorWord_int {h : Held} {n : Nat} (word : selectorWord h = some n) : h = .owned (.int 64 false n) := by
  unfold selectorWord at word
  split at word
  · split at word
    · next inside =>
      rw [← Option.some.inj word, Int.toNat_of_nonneg inside.1]
    · cases word
  · cases word

/-- The walk reads a length at a place that exists and goes on with the number of pages that
hold it, which an act names. -/
theorem Evaluated.read_pages {p : Place} {size : Nat} (row : K.Stands (.read p (withPageCount size k)) acc st a)
    (roots : (st.applyAll [one]).roots = st.roots)
    (named : ∀ n : Nat, a.store.get? (K.where_ p) = some (.owned (.int 64 false n)) →
      a.store.placeExists (K.where_ p) = true →
      ∃ out, ActsTaken σ st [one] a a held out ∧ ∀ v, out v → CoversUnder σ (st.applyAll [one]) a v →
        says (st.applyAll [one]) a v (.owned (.int 64 false (pageCount size n)))) :
    Evaluated K (fun k => .read p (withPageCount size k)) k [one] says (Alike E) target acc st a held := by
  rcases K.read row with ⟨why, owner, walk⟩ | ⟨evs, x, y, there, exists_, walk, alike, next, left, _⟩
  · exact .stops why (K.bind_stops (V := fun x k => withPageCount size k x) walk) fun operation => absurd operation owner
  · cases word : selectorWord x with
    | none =>
      have same : (fun k : Held → Row Q => withPageCount size k x) =
          fun _ => .outside "a page count of a length that is no u64" := by
        funext k
        simp only [withPageCount, word]
      refine .stops "a page count of a length that is no u64"
        (K.bind (V := fun x k => withPageCount size k x) (e := .stops _) walk ?_) fun operation =>
          absurd operation (by decide +kernel)
      show K.Ends a.store (fun k => withPageCount size k x) _
      rw [same]
      exact K.outside _ _
    | some n =>
      cases selectorWord_int word
      have same := alike.leaf rfl
      subst same
      have goes : ∀ k : Held → Row Q, withPageCount size k (.owned (.int 64 false n)) =
          k (.owned (.int 64 false (pageCount size n))) := fun k => by simp only [withPageCount, word]
      obtain ⟨out, taken, value⟩ := named n there exists_
      have here : K.Ends a.store (fun k => withPageCount size k (.owned (.int 64 false n)))
          (.gives a.store [] (.owned (.int 64 false (pageCount size n)))) := by
        rw [funext goes]
        exact K.here _ _
      have both := K.bind (V := fun x k => withPageCount size k x) walk here
      simp only [WalkEnd.after, List.append_nil] at both
      rw [goes] at next
      exact .gives evs _ _ a out both taken (left _ roots) value (Alike.refl _) (K.stands_kept next roots)

theorem Evaluated.read {p : Place} (row : K.Stands (.read p k) acc st a)
    (roots : (st.applyAll [one]).roots = st.roots)
    (named : ∀ x, a.store.get? (K.where_ p) = some x →
      (∀ root below, K.where_ p = ⟨.binding act root, below⟩ → (∃ ver, (root, ver) ∈ st.roots) →
        a.place root = some (Place.binding act root) → holderValid a root = true) →
      ∃ out, ActsTaken σ st [one] a a held out ∧
        ∀ v, out v → CoversUnder σ (st.applyAll [one]) a v → says (st.applyAll [one]) a v x) :
    Evaluated K (fun k => .read p k) k [one] says (Alike E) target acc st a held :=
  .read_there row roots fun x there _ => named x there

end Steps

/-! ## A strand's row -/

section Rows

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed} {w : Witness R} {permits : HostPermits}
  {m : Machine SourcePt} {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt}
  {prior : List (Machine SourcePt)}

/-- The end a walk of a strand's row has is what `WalkTaken` asks of the one a
statement names. -/
theorem Evaluated.walkTaken {h : RunsAt w permits src env start received m}
    {tries : AttemptsMatch w src env start received} {ready : Ready m s f}
    {found : m.strand? s = some strand} {plain : strand.reach.redirect = []} {writes : WritesTake R src env start m prior}
    {W : (α → Row SourcePt) → Row SourcePt} {st : State (R.setting src)} {a : ArrivalAt (R.setting src)}
    {k : α → Row SourcePt} {acts : List (Act (R.setting src))} {says : Says (R.setting src) α} {like : α → α → Prop}
    {target : List ActPath}
    (walked : Evaluated (rowWalking h tries ready found plain writes E) W k acts says like target acc st a held)
    {fin : WalkEnd α} (walk : Walks strand.reach a.store W fin) :
    WalkTaken st acts a held (fun events b => ValidOn m s f.readAct acc events st a (st.applyAll acts) b)
      (says (st.applyAll acts)) target fin := by
  obtain ⟨fin', here, taken⟩ := walked.taken
  rw [Walks.unique walk here]
  exact taken

end Rows

end DescribeProof
end Kernel
