module

public import Whitefoot.RowActsStatements.Common

/-!
# Composing the walks of a row (part L8, #1998)

A walk ends one way whatever the row does after it (`Walks`), so two walks one
after the other end as the first, where it stops, or as the second from the
store the first leaves. `WalkTaken` composes alike: what a walk that stops
asks of its acts is not changed by the acts after them.
-/

@[expose] public section


namespace Kernel

section Rows

variable {α β Q : Type} {r : StrandReach} {s s' : Store} {evs : List RowEvent}

/-- The end of a walk with the events before it. -/
def WalkEnd.after (evs : List RowEvent) : WalkEnd α → WalkEnd α
  | .gives s es x => .gives s (evs ++ es) x
  | .stops why => .stops why

/-- A row's part ends one way: the rest of the row, a finish or a stop named
after the value, tells its ends apart. -/
theorem Walks.unique {W : (α → Row Q) → Row Q} {e e' : WalkEnd α} (h : Walks r s W e) (h' : Walks r s W e') :
    e = e' := by
  cases e with
  | gives t es x =>
    cases e' with
    | gives t' es' x' =>
      have ends := (h (fun _ => .finish (.ret [])) []).symm.trans (h' (fun _ => .finish (.ret [])) [])
      simp only [execRow, List.nil_append, RowResult.ok.injEq] at ends
      have same : x' = x := by
        refine Classical.byContradiction fun ne => ?_
        have told := (h (fun y => .outside (@ite _ (y = x) (Classical.propDecidable _) "a" "b")) []).symm.trans
          (h' (fun y => .outside (@ite _ (y = x) (Classical.propDecidable _) "a" "b")) [])
        simp [execRow, ne] at told
      obtain ⟨rfl, rfl, _⟩ := ends
      rw [same]
    | stops why =>
      have ends := (h (fun _ => .finish (.ret [])) []).symm.trans (h' (fun _ => .finish (.ret [])) [])
      simp [execRow] at ends
  | stops why =>
    cases e' with
    | gives t' es' x' =>
      have ends := (h (fun _ => .finish (.ret [])) []).symm.trans (h' (fun _ => .finish (.ret [])) [])
      simp [execRow] at ends
    | stops why' =>
      have ends := (h (fun _ => .finish (.ret [])) []).symm.trans (h' (fun _ => .finish (.ret [])) [])
      simp only [RowResult.stuck.injEq] at ends
      rw [ends]

/-- A walk after one that gives a value. -/
theorem Walks.bind {W : (α → Row Q) → Row Q} {V : α → (β → Row Q) → Row Q} {x : α} {e : WalkEnd β}
    (first : Walks r s W (.gives s' evs x)) (second : Walks r s' (V x) e) :
    Walks r s (fun k => W fun y => V y k) (e.after evs) := by
  cases e with
  | gives t es y =>
    intro k acc
    rw [first (fun y => V y k) acc, second k (acc ++ evs), List.append_assoc]
  | stops why =>
    intro k acc
    rw [first (fun y => V y k) acc, second k (acc ++ evs)]

/-- A walk that stops, whatever walk is after it. -/
theorem Walks.bind_stops {W : (α → Row Q) → Row Q} {V : α → (β → Row Q) → Row Q} {why : String}
    (first : Walks r s W (.stops why)) : Walks r s (fun k => W fun y => V y k) (.stops why) :=
  fun k acc => first (fun y => V y k) acc

end Rows

section Taken

variable {σ : StateSetting}

theorem State.applyAll_append (st : State σ) (xs ys : List (Act σ)) :
    st.applyAll (xs ++ ys) = (st.applyAll xs).applyAll ys := by
  simp [State.applyAll, List.foldl_append]

theorem ActsTaken.append {st : State σ} {xs ys : List (Act σ)} {a b c : ArrivalAt σ}
    {prior mid out : SValuation → Prop} (first : ActsTaken σ st xs a b prior mid)
    (second : ActsTaken σ (st.applyAll xs) ys b c mid out) : ActsTaken σ st (xs ++ ys) a c prior out := by
  induction first with
  | nil => exact second
  | @cons st act acts a a' a'' prior out permit taken _ ih =>
    exact .cons st act _ a a' c prior _ (permit := permit) taken (ih second)
  | @known st act acts a a' a'' prior x h out permit value taken _ ih =>
    exact .known st act _ a a' c prior x h _ (permit := permit) value taken (ih second)

/-- A walk whose own acts hold an undefined one is taken so beside any acts
after them. Where the undefined act is the one that uses the place the walk was
to find, `WalkTaken.used` gives it. -/
theorem WalkTaken.stops_append {α : Type} {st : State σ} {xs : List (Act σ)} {a : ArrivalAt σ}
    {held : SValuation → Prop} {leaves : List RowEvent → ArrivalAt σ → Prop}
    {says : ArrivalAt σ → SValuation → α → Prop} {why : String}
    (first : WalkTaken st xs a held leaves says [] (.stops why)) (ys : List (Act σ)) {β : Type}
    (leaves' : List RowEvent → ArrivalAt σ → Prop) (says' : ArrivalAt σ → SValuation → β → Prop)
    (target : List ActPath) :
    WalkTaken st (xs ++ ys) a held leaves' says' target (.stops why) := by
  intro owner
  rcases first owner with ⟨pre, rest, act, post, a1, out, rfl, taken, undefined⟩ | ⟨_, _, _, _, _, _, none, _⟩
  · exact .inl ⟨pre, rest, act, post ++ ys, a1, out, by simp, taken, undefined⟩
  · exact absurd rfl none

/-- A place's walk that stops, with the act that uses the place next. -/
theorem WalkTaken.used {α β : Type} {st : State σ} {xs ys : List (Act σ)} {a : ArrivalAt σ}
    {held : SValuation → Prop} {leaves : List RowEvent → ArrivalAt σ → Prop}
    {says : ArrivalAt σ → SValuation → α → Prop} {target : List ActPath} {why : String}
    (walk : WalkTaken st xs a held leaves says target (.stops why)) {act : Act σ} {p : ActPath}
    (uses : act.place? = some p)
    (at_ : p ∈ target) (leaves' : List RowEvent → ArrivalAt σ → Prop)
    (says' : ArrivalAt σ → SValuation → β → Prop) (other : List ActPath) :
    WalkTaken st (xs ++ act :: ys) a held leaves' says' other (.stops why) := by
  intro owner
  rcases walk owner with ⟨pre, rest, bad, post, a1, out, rfl, taken, undefined⟩ |
    ⟨pre, rest, a1, out, rfl, taken, _, undefined⟩
  · exact .inl ⟨pre, rest, bad, post ++ act :: ys, a1, out, by simp, taken, undefined⟩
  · exact .inl ⟨pre, rest, act, ys, a1, out, rfl, taken, fun v hv covers => undefined v hv covers act p at_ uses⟩

/-- An act undefined after some acts is so after more acts before those. -/
theorem UndefinedBefore.later {st : State σ} {v : SValuation} {pre rest : List (Act σ)} {act : Act σ}
    (h : UndefinedBefore σ st v pre rest act) (xs : List (Act σ)) : UndefinedBefore σ st v (xs ++ pre) rest act := by
  rcases h with now | ⟨names, past, ⟨init, last, rfl, gives⟩, others⟩
  · exact .inl now
  · exact .inr ⟨names, past, ⟨xs ++ init, last, (List.append_assoc ..).symm, gives⟩, others⟩

/-- A walk after one that gave its value with the events `evs`. What it leaves
is said of the events of both. -/
theorem WalkTaken.after {β : Type} {st : State σ} {xs ys : List (Act σ)} {a a1 : ArrivalAt σ}
    {held mid : SValuation → Prop} {leaves : List RowEvent → ArrivalAt σ → Prop}
    {says : ArrivalAt σ → SValuation → β → Prop} {target : List ActPath}
    {e : WalkEnd β} (evs : List RowEvent) (first : ActsTaken σ st xs a a1 held mid)
    (second : WalkTaken (st.applyAll xs) ys a1 mid (fun es a2 => leaves (evs ++ es) a2) says target e) :
    WalkTaken st (xs ++ ys) a held leaves says target (e.after evs) := by
  cases e with
  | gives t es y =>
    obtain ⟨a2, out, taken, store, left, value⟩ := second
    refine ⟨a2, out, first.append taken, store, left, fun v hv covers => ?_⟩
    rw [State.applyAll_append] at covers
    exact value v hv covers
  | stops why =>
    intro owner
    rcases second owner with ⟨pre, rest, act, post, a2, out, rfl, taken, undefined⟩ |
      ⟨pre, rest, a2, out, rfl, taken, some_, undefined⟩
    · refine .inl ⟨xs ++ pre, rest, act, post, a2, out, by simp, first.append taken, fun v hv covers => ?_⟩
      rw [State.applyAll_append] at covers ⊢
      exact (undefined v hv covers).later xs
    · refine .inr ⟨xs ++ pre, rest, a2, out, by simp, first.append taken, some_, fun v hv covers => ?_⟩
      rw [State.applyAll_append] at covers ⊢
      exact fun act p at_ uses => (undefined v hv covers act p at_ uses).later xs

end Taken

end Kernel
