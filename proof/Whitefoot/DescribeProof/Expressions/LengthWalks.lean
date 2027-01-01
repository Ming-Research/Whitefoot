module

public import Whitefoot.DescribeProof.Forms.Evaluating

/-!
# Locating a range length in generated operand acts (#2272)

Keep the exact suffix of the preceding acts that produced this operand.
An earlier length can itself be in a subscript or either endpoint.
-/

@[expose] public section


namespace Kernel.DescribeProof.Formed

variable {σ : StateSetting} {rd : ActReads σ}

def LengthWalk (rd : ActReads σ) (xs : List (Act σ)) : Prop :=
  ∀ first rest name ref, xs = first ++ .lengthOf name ref :: rest →
    ∃ fuel p base, ∃ (how : MeasureRead) (pre acts : List (Act σ)),
      (how = .elements ∨ how = .entries) ∧
      measureActs rd name fuel p base how = some (acts ++ [.lengthOf name ref]) ∧ first = pre ++ acts

theorem length_nil : LengthWalk rd [] := by
  intro first rest name ref eq
  cases first <;> cases eq

theorem length_append {xs ys : List (Act σ)} (h : LengthWalk rd xs) (k : LengthWalk rd ys) :
    LengthWalk rd (xs ++ ys) := by
  intro first rest name ref eq
  rcases List.append_eq_append_iff.1 eq with ⟨more, left, right⟩ | ⟨more, left, right⟩
  · obtain ⟨fuel, p, b, how, pre, acts, length, gives, split⟩ := k _ _ _ _ right
    exact ⟨fuel, p, b, how, xs ++ pre, acts, length, gives, by rw [left, split, List.append_assoc]⟩
  · cases more with
    | nil =>
      rw [List.nil_append] at right
      obtain ⟨fuel, p, b, how, pre, acts, length, gives, split⟩ := k [] rest name ref right.symm
      exact ⟨fuel, p, b, how, first ++ pre, acts, length, gives, by
        rw [List.append_assoc, ← split, List.append_nil]⟩
    | cons act more =>
      rw [List.cons_append] at right
      obtain ⟨same, _⟩ := List.cons.inj right
      subst same
      exact h _ _ _ _ left

def readsLength : Act σ → Bool
  | .lengthOf .. => true
  | _ => false

theorem length_one {act : Act σ} (no : readsLength act = false) : LengthWalk rd [act] := by
  intro first rest name ref eq
  cases first with
  | nil => cases eq; cases no
  | cons => simp at eq

theorem length_cons {act : Act σ} {xs : List (Act σ)} (no : readsLength act = false)
    (h : LengthWalk rd xs) : LengthWalk rd (act :: xs) := length_append (length_one no) h

theorem length_last {fuel : Nat} {name ref : String} {p base : Tree} {how : MeasureRead} {xs : List (Act σ)}
    (length : how = .elements ∨ how = .entries) (h : LengthWalk rd xs)
    (gives : measureActs rd name fuel p base how = some (xs ++ [.lengthOf name ref])) :
    LengthWalk rd (xs ++ [.lengthOf name ref]) := by
  intro first rest n r eq
  rcases List.append_eq_append_iff.1 eq with ⟨more, left, right⟩ | ⟨more, left, right⟩
  · cases more with
    | nil =>
      rw [List.nil_append] at right
      cases right
      exact ⟨fuel, p, base, how, [], xs, length, gives, by rw [left, List.append_nil, List.nil_append]⟩
    | cons => simp at right
  · cases more with
    | nil =>
      rw [List.nil_append] at right
      cases right
      exact ⟨fuel, p, base, how, [], xs, length, gives, by rw [List.nil_append, left, List.append_nil]⟩
    | cons act more =>
      rw [List.cons_append] at right
      obtain ⟨same, _⟩ := List.cons.inj right
      subst same
      exact h _ _ _ _ left

theorem reading_length_free (q : PlaceAt) (name : String) :
    Gives (q.reading (σ := σ) name) fun a => readsLength a = false := by
  unfold PlaceAt.reading
  split
  · exact gives_some rfl
  · exact gives_map (gives_any _) fun _ _ => rfl

theorem forming_length_free (q : PlaceAt) (name : String) (ty : σ.Ty) (how : Option (Tree × MeasureRead)) :
    Gives (q.forming (σ := σ) name ty how) fun a => readsLength a = false := by
  unfold PlaceAt.forming
  split
  · exact gives_some rfl
  · exact gives_map (gives_any _) fun _ _ => rfl

theorem selecting_length_free (rd : ActReads σ) (name : String) (m set e : Tree) {as bs : List (Act σ)}
    (p q : PlaceAt) (h : LengthWalk rd as) (h' : LengthWalk rd bs) :
    Gives (selectingActs rd name m set e as p bs q) (LengthWalk rd) := by
  unfold selectingActs
  refine gives_bind (gives_any _) fun _ _ => ?_
  refine gives_bind (gives_any _) fun _ _ => ?_
  refine gives_bind (forming_length_free _ _ _ _) fun _ one => ?_
  refine gives_bind (gives_any _) fun _ _ => ?_
  refine gives_bind (forming_length_free _ _ _ _) fun _ two => ?_
  refine gives_bind (gives_any _) fun _ _ => ?_
  exact gives_some (length_append (length_append (length_append h (length_one one))
    (length_append h' (length_one two))) (length_cons rfl (length_one rfl)))

/-- Every length in an operand has its own measure producer. -/
structure LengthWalks (rd : ActReads σ) (fuel : Nat) : Prop where
  atom : ∀ name a, Gives (atomActs rd name fuel a) fun x => LengthWalk rd x.1
  run : ∀ name run e, Gives (runActs rd name fuel run e) fun x => LengthWalk rd x.1
  measure : ∀ name p b how, Gives (measureActs rd name fuel p b how) (LengthWalk rd)
  place : ∀ name p, Gives (placeActs rd name fuel p) fun x => LengthWalk rd x.1
  steps : ∀ name j ss, Gives (stepsActs rd name fuel j ss) fun x => LengthWalk rd x.1

theorem length_walks (rd : ActReads σ) : ∀ fuel, LengthWalks rd fuel
  | 0 => by
    refine ⟨fun _ _ => ?_, fun _ _ _ => ?_, fun _ _ _ _ => ?_, fun _ _ => ?_, fun _ _ _ => ?_⟩
    · unfold atomActs; exact gives_none
    · unfold runActs; exact gives_none
    · unfold measureActs; exact gives_none
    · unfold placeActs; exact gives_none
    · unfold stepsActs; exact gives_none
  | fuel + 1 => by
    have ih := length_walks rd fuel
    refine ⟨fun name a => ?_, fun name run e => ?_, fun name p b how => ?_, fun name p => ?_, fun name j ss => ?_⟩
    · unfold atomActs
      split
      · split
        · exact gives_map (gives_any _) fun _ _ => length_one rfl
        · exact gives_none
      · split
        · exact gives_map (ih.run _ _ _) fun _ h => h
        · split
          · refine gives_bind (ih.place _ _) fun ⟨_, _⟩ h => ?_
            refine gives_bind (ih.place _ _) fun ⟨_, _⟩ h' => ?_
            exact gives_bind (selecting_length_free _ _ _ _ _ _ _ h h') fun _ all => gives_some all
          refine gives_bind (ih.place _ _) fun ⟨_, _⟩ h => ?_
          refine gives_bind (gives_any _) fun _ _ => ?_
          dsimp only
          split
          · refine gives_bind (gives_any _) fun ⟨_, _⟩ _ => ?_
            refine gives_bind (gives_any _) fun ⟨_, _⟩ _ => ?_
            unfold descriptorActs
            exact gives_some (length_append h (length_cons rfl (length_one rfl)))
          · exact gives_bind (forming_length_free _ _ _ _) fun _ h' => gives_some (length_append h (length_one h'))
      · exact gives_none
      · refine gives_bind (ih.place _ _) fun ⟨_, _⟩ h => ?_
        dsimp only
        split
        · split
          · exact gives_some (length_append h (length_cons rfl (length_one rfl)))
          · exact gives_none
        · exact gives_none
      · split
        · exact gives_map (ih.measure _ _ _ _) fun _ h => h
        · refine gives_bind (ih.place _ _) fun ⟨_, _⟩ h => ?_
          exact gives_bind (reading_length_free _ name) fun _ h' => gives_some (length_append h (length_one h'))
      · exact gives_none
    · unfold runActs
      refine gives_bind (ih.place _ _) fun ⟨_, _⟩ ha => ?_
      refine gives_bind (ih.atom _ _) fun ⟨_, _⟩ hl => ?_
      refine gives_bind (ih.atom _ _) fun ⟨_, _⟩ hu => ?_
      refine gives_bind (gives_any _) fun _ _ => ?_
      refine gives_bind (gives_any _) fun _ _ => ?_
      have all : ∀ form : List (Act σ), LengthWalk rd form → LengthWalk rd (_ ++ form) := fun _ h' =>
        length_append (length_append (length_append ha hl) hu) h'
      dsimp only
      split
      · exact gives_bind (Q := LengthWalk rd) (gives_some (length_one rfl)) fun form h' => gives_some (all form h')
      · split
        · exact gives_bind (Q := LengthWalk rd) (gives_some (length_one rfl)) fun form h' => gives_some (all form h')
        · exact gives_bind (Q := LengthWalk rd)
            (gives_map (gives_any _) fun _ _ => length_cons rfl (length_one rfl)) fun form h' => gives_some (all form h')
      · exact gives_bind (Q := LengthWalk rd) gives_none fun form h' => gives_some (all form h')
    · cases how with
      | elements | entries =>
        have length : ∀ {how : MeasureRead}, how = .elements ∨ how = .entries →
            Gives (measureActs rd name (fuel + 1) p b how) (LengthWalk rd) := by
          intro how isLength acts actual
          have parts : Gives (measureActs rd name (fuel + 1) p b how)
              (fun ys => ∃ xs ref, LengthWalk rd xs ∧ ys = xs ++ [.lengthOf name ref]) := by
            rcases isLength with rfl | rfl
            all_goals
              unfold measureActs
              split
              · exact gives_map (ih.run _ _ _) fun _ h => ⟨_, _, h, rfl⟩
              · refine gives_bind (ih.place _ _) fun ⟨_, _⟩ h => ?_
                refine gives_bind (gives_any _) fun _ _ => ?_
                exact gives_bind (gives_any _) fun _ _ => gives_some ⟨_, _, h, rfl⟩
          obtain ⟨_, _, before, rfl⟩ := parts acts actual
          exact length_last isLength before actual
        exact length (by simp)
      | _ =>
        unfold measureActs
        refine gives_bind (gives_any _) fun _ _ => ?_
        refine gives_bind (ih.place _ _) fun ⟨_, _⟩ h => ?_
        dsimp only
        split
        · exact gives_some (length_append h (length_one rfl))
        · exact gives_bind (gives_any _) fun _ _ => gives_some (length_append h (length_one rfl))
    · unfold placeActs
      split
      · refine gives_bind (gives_any _) fun _ _ => ?_
        dsimp only
        split
        · refine gives_bind (gives_any _) fun ⟨_, _⟩ _ => ?_
          refine gives_bind (gives_any _) fun _ _ => ?_
          refine gives_bind (ih.run _ _ _) fun ⟨_, _⟩ h => ?_
          exact gives_bind (ih.steps _ _ _) fun ⟨_, _⟩ h' => gives_some (length_append h h')
        · split
          · split
            · exact gives_map (ih.steps _ _ _) fun _ h => length_cons rfl h
            · exact gives_map (ih.steps _ _ _) fun _ h => h
          · exact gives_some length_nil
      · exact gives_none
    · cases ss with
      | nil => unfold stepsActs; exact gives_some length_nil
      | cons s rest =>
        unfold stepsActs
        split
        · split
          · split
            · exact gives_none
            split
            · rename_i one two
              exact gives_some (length_append (ih.atom _ _ _ one) (ih.steps _ _ _ _ two))
            · exact gives_none
          · split
            · exact gives_none
            · exact gives_none
            · exact gives_map (ih.steps _ _ _) fun _ h => h
        · exact gives_none


theorem length_flat {α : Type _} {l : List α} {f : α → List (Act σ)}
    (h : ∀ x ∈ l, LengthWalk rd (f x)) : LengthWalk rd (l.flatMap f) := by
  induction l with
  | nil => exact length_nil
  | cons x l ih =>
    rw [List.flatMap_cons]
    exact length_append (h x List.mem_cons_self) (ih fun y mem => h y (List.mem_cons_of_mem _ mem))

theorem writing_length_free (q : PlaceAt) (v ver : String) :
    Gives (q.writing (σ := σ) v ver) fun a => readsLength a = false := by
  unfold PlaceAt.writing
  split
  · exact gives_some rfl
  · exact gives_map (gives_any _) fun _ _ => rfl

theorem ordinary_lengths {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {rd : ActReads σ} {truth : σ.Ty}
    {fuel : Nat} {name x : String} {e : Tree} {acts : List (Act σ)}
    (ordinary : ∀ ck, e.kids = [.node "call" ck] → resolveCall prm src (.node "call" ck) ≠ .exchange)
    (h : exprActs prm sp src rd truth fuel name e = some (acts, x)) : LengthWalk rd acts := by
  have walks := length_walks rd fuel
  have operands : ∀ (as : List Tree),
      Gives ((as.zipIdx).mapM fun (a, i) => atomActs rd s!"{name} operand {i}" fuel a)
        fun parts => ∀ y ∈ parts, LengthWalk rd y.1 := fun as => gives_mapM _ fun ⟨_, _⟩ _ => walks.atom _ _
  suffices Gives (exprActs prm sp src rd truth fuel name e) fun x => LengthWalk rd x.1 from this _ h
  unfold exprActs
  dsimp only
  split
  · refine gives_bind (walks.atom _ _) fun ⟨_, _⟩ ha => ?_
    refine gives_bind (walks.atom _ _) fun ⟨_, _⟩ hb => ?_
    exact gives_bind (gives_any _) fun _ _ => gives_some (length_append (length_append ha hb) (length_one rfl))
  · exact walks.atom _ _
  · exact gives_bind (operands _) fun _ h => gives_some (length_append (length_flat h) (length_one rfl))
  · next ck kids =>
    split
    · split
      · exact gives_none
      · refine gives_bind (operands _) fun _ h => ?_
        exact gives_bind (gives_any _) fun _ _ => gives_some (length_append (length_flat h) (length_one rfl))
    · exact (ordinary ck kids (by assumption)).elim
    · exact gives_bind (gives_any _) fun _ _ => gives_some (length_one rfl)
    · refine gives_bind (operands _) fun _ h => ?_
      refine gives_bind (gives_any _) fun _ _ => ?_
      exact gives_bind (gives_any _) fun _ _ => gives_some (length_append (length_flat h) (length_one rfl))
    · exact gives_none
  · exact gives_none

theorem target_lengths {rd : ActReads σ} {fuel : Nat} {name v : String} {p : Tree} {acts : List (Act σ)}
    (h : targetActs rd fuel name v p = some acts) : LengthWalk rd acts := by
  have : Gives (targetActs rd fuel name v p) (LengthWalk rd) := by
    unfold targetActs
    refine gives_bind ((length_walks rd fuel).place _ _) fun ⟨_, _⟩ h => ?_
    exact gives_bind (writing_length_free _ v name) fun _ h' => gives_some (length_append h (length_one h'))
  exact this _ h

theorem expr_lengths {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {rd : ActReads σ} {truth : σ.Ty}
    {fuel : Nat} {name x : String} {e : Tree} {acts : List (Act σ)}
    (h : exprActs prm sp src rd truth fuel name e = some (acts, x)) : LengthWalk rd acts := by
  by_cases exchange : ∃ ck, e.kids = [.node "call" ck] ∧ resolveCall prm src (.node "call" ck) = .exchange
  · obtain ⟨ck, kids, exchanged⟩ := exchange
    suffices Gives (exprActs prm sp src rd truth fuel name e) fun x => LengthWalk rd x.1 from this _ h
    simp only [exprActs, kids, exchanged]
    refine gives_bind (gives_any _) fun ⟨_, _⟩ _ => ?_
    dsimp only
    unfold exchangeActs
    refine gives_bind (gives_any _) fun _ _ => ?_
    refine gives_bind ((length_walks rd fuel).place _ _) fun ⟨_, _⟩ ha => ?_
    refine gives_bind ((length_walks rd fuel).place _ _) fun ⟨_, _⟩ hb => ?_
    refine gives_bind (gives_any _) fun _ _ => ?_
    refine gives_bind (reading_length_free _ _) fun _ h1 => ?_
    refine gives_bind (reading_length_free _ _) fun _ h2 => ?_
    refine gives_bind (writing_length_free _ _ _) fun _ h3 => ?_
    refine gives_bind (writing_length_free _ _ _) fun _ h4 => ?_
    exact gives_some (length_append (length_append ha hb)
      (length_cons h1 (length_cons h2 (length_cons h3 (length_cons h4 (length_one rfl))))))
  · exact (ordinary_lengths (fun ck kids ex => exchange ⟨ck, kids, ex⟩) h)

theorem length_take {xs : List (Act σ)} (walk : LengthWalk rd xs) (n : Nat) :
    LengthWalk rd (xs.take n) := by
  intro first rest name ref eq
  apply walk first (rest ++ xs.drop n) name ref
  calc
    xs = xs.take n ++ xs.drop n := (List.take_append_drop n xs).symm
    _ = _ := by rw [eq, List.append_assoc, List.cons_append]

theorem length_flatten {xs : List (List (Act σ))} (each : ∀ x ∈ xs, LengthWalk rd x) :
    LengthWalk rd xs.flatten := by
  induction xs with
  | nil => exact length_nil
  | cons x xs ih =>
    rw [List.flatten_cons]
    exact length_append (each x List.mem_cons_self) (ih fun y hy => each y (List.mem_cons_of_mem _ hy))

theorem length_map {α : Type} {l : List α} {g : α → Act σ} (free : ∀ x, readsLength (g x) = false) :
    LengthWalk rd (l.map g) := by
  induction l with
  | nil => exact length_nil
  | cons x xs ih => exact length_cons (free x) ih

theorem call_lengths {rd : ActReads σ} {fuel : Nat} {dc : DeclaredCall σ} {nm : String → String}
    {result site : String} {acts : List (Act σ)} {info : CallInfo σ}
    (h : callInfoOf rd fuel dc nm result site = some (acts, info)) : LengthWalk rd acts := by
  suffices Gives (callInfoOf rd fuel dc nm result site) fun x => LengthWalk rd x.1 from this _ h
  unfold callInfoOf callInfoBy
  dsimp only
  refine gives_map (Q := fun ys => ∀ y ∈ ys, LengthWalk rd y.2.1) (gives_mapM _ fun ⟨n, a⟩ _ => ?_) fun ys hys =>
    length_flat fun y hy => hys y hy
  refine gives_bind (gives_any _) fun ty _ => ?_
  refine gives_bind ((length_walks rd fuel).atom _ _) fun ⟨_, _⟩ ha => ?_
  exact gives_some ha

theorem start_lengths {caller : String} {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {rd : ActReads σ} {fuel : Nat}
    {e : Tree} {launch : String → String} {result site : String} {acts : List (Act σ)} {info : CallInfo σ}
    (h : startCall prm sp src caller rd fuel e launch result site = some (acts, info)) : LengthWalk rd acts := by
  suffices Gives (startCall prm sp src caller rd fuel e launch result site) fun x => LengthWalk rd x.1 from this _ h
  unfold startCall
  refine gives_bind (gives_any _) fun ⟨_, _⟩ _ => ?_
  refine gives_bind (gives_any _) fun _ _ => ?_
  dsimp only
  refine gives_bind (Q := fun x => LengthWalk rd x.1) (fun x found => call_lengths (info := x.2) found) fun ⟨_, _⟩ h => ?_
  exact gives_bind (gives_any _) fun _ _ => gives_some h

theorem update_lengths {rd : ActReads σ} {fuel : Nat} {dc : DeclaredCall σ} {param : String} {place : Tree} {nm : String → String}
    {result site ver : String} {acts : List (Act σ)} {info : CallInfo σ} {put : Act σ}
    (h : updateActs rd fuel dc param place nm result site ver = some (acts, info, put)) : LengthWalk rd acts := by
  suffices Gives (updateActs rd fuel dc param place nm result site ver) fun x => LengthWalk rd x.1 from this _ h
  have each : ∀ (old : String) (as : List (Act σ)) (take : Act σ), LengthWalk rd as → readsLength take = false →
      Gives (callInfoBy (fun name a => if name == old then some (as ++ [take], old) else atomActs rd name fuel a) dc nm
        result site) fun x => LengthWalk rd x.1 := by
    intro old as take has ht
    unfold callInfoBy
    dsimp only
    refine gives_map (Q := fun ys => ∀ y ∈ ys, LengthWalk rd y.2.1) (gives_mapM _ fun ⟨n, a⟩ _ => ?_) fun ys hys =>
      length_flat fun y hy => hys y hy
    refine gives_bind (gives_any _) fun ty _ => ?_
    refine gives_bind (Q := fun x => LengthWalk rd x.1) ?_ fun ⟨_, _⟩ ha => gives_some ha
    split
    · exact gives_some (length_append has (length_one ht))
    · exact (length_walks rd fuel).atom _ _
  unfold updateActs
  refine gives_bind ((length_walks rd fuel).place _ _) fun ⟨as, q⟩ has => ?_
  dsimp only
  split <;> first
    | exact gives_none
    | exact gives_bind (Q := fun x => LengthWalk rd x.1) (each _ as _ has rfl) fun ⟨_, _⟩ h => gives_some h
    | exact gives_bind (Q := fun x : Act σ × Act σ => readsLength x.1 = false) (gives_some rfl) fun ⟨_, _⟩ ht =>
        gives_bind (Q := fun x => LengthWalk rd x.1) (each _ as _ has ht) fun ⟨_, _⟩ h => gives_some h

theorem partMove_lengths {rd : ActReads σ} {fuel : Nat} {pos : SPos} {m : PartMove} {nm : String → String}
    {acts : List (Act σ)} (h : partMoveActs rd fuel pos m nm = some acts) : LengthWalk rd acts := by
  suffices Gives (partMoveActs rd fuel pos m nm) (LengthWalk rd) from this _ h
  unfold partMoveActs
  refine gives_bind (Q := fun holds => ∀ x ∈ holds, LengthWalk rd x) (gives_mapM _ fun ⟨x, a⟩ _ => ?_) fun holds each =>
    gives_some (length_append (length_flatten each) (length_map fun _ => rfl))
  dsimp only
  refine gives_bind (gives_any _) fun _ _ => ?_
  exact gives_bind ((length_walks rd fuel).atom _ _) fun ⟨_, _⟩ ha =>
    gives_some (length_append ha (length_cons rfl length_nil))

end Kernel.DescribeProof.Formed
