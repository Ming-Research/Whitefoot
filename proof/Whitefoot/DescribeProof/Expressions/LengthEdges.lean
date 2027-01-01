module

public import Whitefoot.DescribeProof.Expressions.LengthExchange

/-!
# Length occurrences in source transfers (#2272)

A sequence can end in arbitrary writes when no length follows them.
Only sequences followed by more operands need the store count at exit.
A transfer can change its reading, in particular on entering a guard.
-/

@[expose] public section


namespace Kernel.DescribeProof.LengthEdges

open FormsProof _root_.Kernel.DescribeProof.Formed HeldReferences

variable {σ : StateSetting} {xs ys : List (Act σ)} {rd : ActReads σ}
  {fuel : Nat} {name x : String} {prm : RowParams} {sp : SourceStateParams σ} {src : Source}

def DropsLeaves (keep : Act σ → Bool) : Prop :=
  ∀ a, keep a = false → ∃ r, a = .leave r

theorem unchanged {keep : Act σ → Bool} (drops : DropsLeaves keep) (ev : _root_.Kernel.DescribeProof.Formed.Evaluated xs) :
    xs.filter keep = xs := by
  apply List.filter_eq_self.2
  intro a mem
  cases h : keep a with
  | true => rfl
  | false =>
    obtain ⟨_, rfl⟩ := drops a h
    cases ev.rootless _ mem

def Located (xs : List (Act σ)) : Prop :=
  ∀ keep, DropsLeaves keep → ∀ {st : State σ}, StateLaws σ → HasEntry st → st.actsFormed (xs.filter keep) = true →
    ∀ first rest name ref, xs.filter keep = first ++ .lengthOf name ref :: rest →
      ∃ rd, LengthAt rd st first name ref

def Sequence (xs : List (Act σ)) : Prop :=
  Located xs ∧ ∀ keep, DropsLeaves keep → ∀ {st : State σ}, StateLaws σ → HasEntry st →
    st.actsFormed (xs.filter keep) = true → KeepsCounts st (xs.filter keep)

def Free (xs : List (Act σ)) : Prop := ∀ a ∈ xs, readsLength a = false

theorem Free.located (free : Free xs) : Located xs := by
  intro keep _ st _ _ _ first rest name ref eq
  have mem : Act.lengthOf name ref ∈ xs.filter keep := eq.symm ▸ List.mem_append_right _ List.mem_cons_self
  cases free _ (List.mem_filter.1 mem).1

theorem Located.ending (found : Located xs) (free : Free ys) : Located (xs ++ ys) := by
  intro keep drops st laws entry formed first rest name ref eq
  rw [List.filter_append] at formed eq
  rcases length_split eq with ⟨tail, left⟩ | ⟨inside, _, right⟩
  · exact found keep drops laws entry (RootTypes.formed_append formed).1 first tail name ref left
  · have mem : Act.lengthOf name ref ∈ ys.filter keep := by
      rw [right]
      exact List.mem_append_right _ List.mem_cons_self
    cases free _ (List.mem_filter.1 mem).1

theorem Sequence.thenLocated (h : Sequence xs) (k : Located ys) : Located (xs ++ ys) := by
  intro keep drops st laws entry formed first rest name ref eq
  rw [List.filter_append] at formed eq
  obtain ⟨front, back⟩ := RootTypes.formed_append formed
  rcases length_split eq with ⟨tail, left⟩ | ⟨inside, rfl, right⟩
  · exact h.1 keep drops laws entry front first tail name ref left
  · obtain ⟨reading, stage⟩ := k keep drops laws (entry.acts laws front) back inside rest name ref right
    exact ⟨reading, LengthAt.after (h.2 keep drops laws entry front) stage⟩

theorem Sequence.append (h : Sequence xs) (k : Sequence ys) : Sequence (xs ++ ys) := by
  refine ⟨h.thenLocated k.1, ?_⟩
  intro keep drops st laws entry formed
  rw [List.filter_append] at formed ⊢
  obtain ⟨front, back⟩ := RootTypes.formed_append formed
  exact KeepsCounts.append (h.2 keep drops laws entry front) (k.2 keep drops laws (entry.acts laws front) back)

theorem operands (ops : OperandActs xs) (walk : LengthWalk rd xs) : Sequence xs := by
  constructor
  case right =>
    intro keep drops
    rw [unchanged drops ops.evaluated]
    exact fun _ _ _ => KeepsCounts.operands ops
  intro keep drops
  rw [unchanged drops ops.evaluated]
  intro st _ _ _ first rest name ref eq
  exact ⟨rd, LengthStages.operands (st := st) ops walk first rest name ref eq⟩

theorem atom {a : Tree} (made : atomActs rd name fuel a = some (xs, x)) : Sequence xs :=
  operands (atom_operands made) ((length_walks rd fuel).atom _ _ _ made)

theorem place {p : Tree} {q : PlaceAt} (made : placeActs rd name fuel p = some (xs, q)) : Sequence xs :=
  operands ((operand_walks rd fuel).place _ _ _ made) ((length_walks rd fuel).place _ _ _ made)

theorem expr {truth : σ.Ty} {e : Tree} (made : exprActs prm sp src rd truth fuel name e = some (xs, x)) :
    Sequence xs := by
  constructor <;> intro keep drops <;> rw [unchanged drops (expr_evaluated made)]
  case right => exact fun laws entry => KeepsCounts.expr laws entry made
  intro st _ _ _ first rest name ref eq
  exact ⟨rd, expr_stages (st := st) made first rest name ref eq⟩

theorem truncated {truth : σ.Ty} {e : Tree} {n : Nat}
    (made : exprActs prm sp src rd truth fuel name e = some (xs, x)) : Located (xs.take n) := by
  intro keep drops
  rw [unchanged (xs := xs.take n) drops (fun a mem => expr_evaluated made a (List.mem_of_mem_take mem))]
  intro st _ _ _ first rest name ref eq
  refine ⟨rd, expr_stages (st := st) made first (rest ++ xs.drop n) name ref ?_⟩
  calc
    xs = xs.take n ++ xs.drop n := (List.take_append_drop n xs).symm
    _ = _ := by rw [eq, List.append_assoc, List.cons_append]

theorem target {p : Tree} (made : targetActs rd fuel name x p = some xs) : Located xs := by
  intro keep drops
  rw [unchanged drops (target_evaluated made)]
  intro st _ _ _ first rest name ref eq
  exact ⟨rd, target_stages (st := st) made first rest name ref eq⟩

theorem moved {pos : SPos} {nm : String → String} {m : PartMove}
    (made : partMoveActs rd fuel pos m nm = some xs) : Located xs := by
  intro keep drops
  have same : xs.filter keep = xs := by
    obtain ⟨holds, held, shape⟩ := FormsProof.partMoveActs_some made
    have each : ∀ x ∈ holds, x.filter keep = x := by
      refine gives_mapM (P := fun x => x.filter keep = x) m.held ?_ holds held
      rintro ⟨_, _⟩ _ acts gives
      obtain ⟨as, _, evaluated, rfl, _⟩ := FormsProof.heldActs_some gives
      have quiet : as.filter keep = as := unchanged drops ((walks_evaluated rd fuel).atom _ _ _ evaluated)
      refine List.filter_eq_self.2 fun a mem => ?_
      rcases List.mem_append.1 mem with mem | mem
      · exact List.filter_eq_self.1 quiet a mem
      · cases h : keep a with
        | true => rfl
        | false =>
          obtain ⟨_, rfl⟩ := drops _ h
          simp at mem
    rw [shape, List.filter_eq_self.mpr]
    intro a mem
    rcases List.mem_append.1 mem with left | right
    · obtain ⟨as, there, mem⟩ := List.mem_flatten.1 left
      exact List.filter_eq_self.1 (each as there) a mem
    · cases h : keep a with
      | true => rfl
      | false =>
        obtain ⟨_, rfl⟩ := drops _ h
        obtain ⟨_, _, eq⟩ := List.mem_map.1 right
        cases eq
  rw [same]
  intro st laws entry formed first rest name ref eq
  exact ⟨rd, part_move_at_entry laws entry made formed first rest name ref eq⟩

theorem call {dc : DeclaredCall σ} {nm : String → String} {site : String} {info : CallInfo σ}
    (made : callInfoOf rd fuel dc nm name site = some (xs, info)) : Located xs :=
  (operands (WaysKept.given_operands made).operands (call_lengths made)).1

theorem launch {caller : String} {e : Tree} {nm : String → String} {site : String} {info : CallInfo σ}
    (made : startCall prm sp src caller rd fuel e nm name site = some (xs, info)) : Located xs := by
  suffices Gives (startCall prm sp src caller rd fuel e nm name site) fun x => Located x.1 from this _ made
  unfold startCall
  refine gives_bind (gives_any _) fun ⟨_, _⟩ _ => ?_
  refine gives_bind (gives_any _) fun _ _ => ?_
  dsimp only
  refine gives_bind (Q := fun x => Located x.1) (fun x found => call (info := x.2) found) fun ⟨_, _⟩ h => ?_
  exact gives_bind (gives_any _) fun _ _ => gives_some h

theorem update {dc : DeclaredCall σ} {param : String} {p : Tree} {nm : String → String}
    {site ver : String} {info : CallInfo σ} {put : Act σ}
    (made : updateActs rd fuel dc param p nm name site ver = some (xs, info, put)) : Located xs :=
  (operands (WaysKept.update_operands made).operands (update_lengths made)).1

theorem handles {inner : List (String × String)} {tag : Nat → String → String} {items : List (Tree × Nat)}
    (made : handleReads inner rd fuel tag items = some xs) : Sequence xs :=
  operands (handle_lengths made).1 (handle_lengths made).2

theorem bindings {tag : Nat → String → String} {items : List ((Tree × String × String) × Nat)}
    (made : stateBinds sp rd tag items = some xs) : Sequence xs := by
  have same : ∀ keep, DropsLeaves keep → xs.filter keep = xs := by
    intro keep drops
    induction items generalizing xs with
    | nil => rw [stateBinds] at made; cases made; rfl
    | cons item rest ih =>
      obtain ⟨⟨_, _, _⟩, _⟩ := item
      rw [stateBinds] at made
      obtain ⟨_, _, made⟩ := Option.bind_eq_some_iff.mp made
      obtain ⟨_, _, made⟩ := Option.bind_eq_some_iff.mp made
      obtain ⟨_, _, made⟩ := Option.bind_eq_some_iff.mp made
      dsimp only at made
      obtain ⟨_, later, made⟩ := Option.bind_eq_some_iff.mp made
      cases made
      rw [List.filter_append, ih later, List.filter_eq_self.mpr]
      intro a mem
      cases h : keep a with
      | true => rfl
      | false =>
        obtain ⟨_, rfl⟩ := drops _ h
        simp at mem
  constructor <;> intro keep drops <;> rw [same keep drops]
  · intro st laws entry formed first rest name ref eq
    subst xs
    cases (state_binds_counted laws made entry.1 formed).2 _ (List.mem_append_right _ List.mem_cons_self)
  · intro st laws entry formed
    exact (state_binds_counted laws made entry.1 formed).1

theorem parts {α : Type} {l : List α} {g : α → Option (List (Act σ) × String)}
    {results : List (List (Act σ) × String)} (made : l.mapM g = some results)
    (each : ∀ a ∈ l, Gives (g a) fun y => Sequence y.1) : Sequence (results.flatMap (·.1)) := by
  have all := gives_mapM (P := fun y => Sequence y.1) l each _ made
  clear made
  induction results with
  | nil => exact ⟨Free.located (fun _ mem => nomatch mem), by
    intro _ _ _ _ _ _
    exact KeepsCounts.operands operand_nil⟩
  | cons part rest ih =>
    exact (all part List.mem_cons_self).append (ih fun p mem => all p (List.mem_cons_of_mem _ mem))

end Kernel.DescribeProof.LengthEdges
