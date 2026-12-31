module

public import Whitefoot.DescribeProof.KnownReferents.Inputs

/-!
# Evaluation keeps fixed references (part L8, #2193)

The five walks of an evaluation call each other with less fuel. Alongside
the acts, keep track of the roots a place and a run can name. Thus even a
range that a subscript forms on the way through a place cannot give a
reference to a fixed binding. No case needs the acts to be formed.
-/

@[expose] public section


namespace Kernel.DescribeProof.KnownReferents

open _root_.Kernel.DescribeProof.Formed (Gives gives_none gives_some gives_any gives_bind gives_map)

variable {σ : StateSetting} {F : Fixes} {rd : ActReads σ} {A : Tree → Prop} {fuel : Nat}

theorem walks_one {a : Act σ} (h : Calm F a) : Walks F [a] := .calm h .nil

theorem walks_flat {α : Type} {f : α → List (Act σ)} {l : List α} (h : ∀ x ∈ l, Walks F (f x)) :
    Walks F (l.flatMap f) := by
  induction l with
  | nil => exact .nil
  | cons a l ih => exact (h a List.mem_cons_self).append (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem reading_calm (q : PlaceAt) (name : String) : Gives (q.reading (σ := σ) name) (Calm F) := by
  unfold PlaceAt.reading
  split
  · exact gives_some trivial
  · exact gives_map (gives_any _) fun _ _ => trivial

theorem writing_calm {q : PlaceAt} (out : PathOutput F false q) (v ver : String) (stem : WrittenStem ver) :
    Gives (q.writing (σ := σ) v ver) (Calm F) := by
  unfold PlaceAt.writing
  split
  · exact gives_some ⟨stem, _, rfl⟩
  · next bare =>
    intro a h
    obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨out.root rfl r hr, out.direct bare r hr, fun e => nomatch e⟩

structure Evaluations (F : Fixes) (rd : ActReads σ) (A : Tree → Prop) (fuel : Nat) : Prop where
  atom : ∀ name a, A a → Gives (atomActs rd name fuel a) fun x => Walks F x.1
  borrow : ∀ name a amp p, a.kids = [.node "borrow_expr" [amp, p]] → PathInput F rd A false p →
    Gives (atomActs rd name fuel a) fun x => Walks F x.1
  run : ∀ name run e, RunInput F rd A run →
    Gives (runActs rd name fuel run e) fun x => Walks F x.1 ∧ RunOutput F x.2
  measure : ∀ name p b how, PathInput F rd A false b → Gives (measureActs rd name fuel p b how) (Walks F)
  place : ∀ name p {bare}, PathInput F rd A bare p →
    Gives (placeActs rd name fuel p) fun x => Walks F x.1 ∧ PathOutput F bare x.2
  steps : ∀ name j ss, Offsets A ss → Gives (stepsActs rd name fuel j ss) fun x => Walks F x.1

theorem place_has_base {p : Tree} {name : String} {res : List (Act σ) × PlaceAt}
    (got : placeActs rd name fuel p = some res) : ∃ x steps, p.kids = .node "pbase" [.leaf x] :: steps := by
  cases fuel with
  | zero => unfold placeActs at got; cases got
  | succ n =>
    unfold placeActs at got
    split at got
    · next x steps hk => exact ⟨x, steps, hk⟩
    · cases got

theorem forming_calm {q : PlaceAt} (away : ∀ r, q.root = some r → ¬F.Whole r) (name : String) (ty : σ.Ty)
    (how : Option (Tree × MeasureRead)) : Gives (q.forming (σ := σ) name ty how) (Calm F) := by
  unfold PlaceAt.forming
  split
  · next r hr => exact gives_some (away r (PlaceAt.formationRoot_known hr))
  · exact gives_map (gives_any _) fun _ _ => trivial

/-- A selection forms a reference to its map, as any borrow does, and one to its
key set. The set can be read whole, and the acts then refuse a fixed reference. -/
theorem selecting_walks (I : Inputs F rd A) {name : String} {m set e : Tree} {as bs : List (Act σ)} {p q : PlaceAt}
    (one : Walks F as) (map : PathOutput F false p) (two : Walks F bs) (keys : PathOutput F true q) :
    Gives (selectingActs rd name m set e as p bs q) (Walks F) := by
  intro acts h
  unfold selectingActs at h
  obtain ⟨_, free, h⟩ := Option.bind_eq_some_iff.1 h
  have free := StateProof.of_guard_some free
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨formMap, hm, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨formSet, hs, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
  cases h
  have away : ∀ r, q.root = some r → ¬F.Whole r := by
    intro r hr whole
    cases through : q.through with
    | some y => exact keys.through y through r hr whole
    | none =>
      simp [through, hr, I.fixed r whole] at free
  exact ((one.append (walks_one (forming_calm (map.root rfl) _ _ _ _ hm))).append
    (two.append (walks_one (forming_calm away _ _ _ _ hs)))).append (.calm trivial (walks_one trivial))

/-- A borrow of a place whose steps are known, an operand of the source or the
one whose length a measure reads. -/
theorem borrow_walks (I : Inputs F rd A) (ih : Evaluations F rd A fuel) (name : String) (a amp p : Tree)
    (hk : a.kids = [.node "borrow_expr" [amp, p]]) (path : PathInput F rd A false p) :
    Gives (atomActs rd name (fuel + 1) a) fun x => Walks F x.1 := by
  unfold atomActs
  simp only [hk]
  split
  · next run hr => exact gives_map (ih.run _ _ _ (path.of_run hr)) fun _ h => h.1
  split
  · next m set chosen =>
    obtain ⟨ofMap, ofSet⟩ := path.of_entries chosen
    intro res h
    obtain ⟨⟨as, p⟩, first, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨⟨bs, q⟩, second, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨acts, made, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    obtain ⟨x, steps, kids⟩ := place_has_base first
    obtain ⟨one, map⟩ := ih.place _ _ ofMap _ first
    obtain ⟨two, keys⟩ := ih.place _ _ (I.read _ _ (ofSet x steps kids) rfl) _ second
    exact selecting_walks I one map two keys _ made
  · refine gives_bind (ih.place _ _ path) fun ⟨as, q⟩ h => ?_
    refine gives_bind (gives_any _) fun _ _ => ?_
    dsimp only
    split
    · rename_i d _
      refine gives_bind (Q := fun z => ¬ F.Whole z.1) ?_ fun ⟨root,path⟩ away => ?_
      · intro z made
        unfold PlaceAt.storageRoot at made
        split at made
        · rename_i r e
          cases made
          exact h.2.root rfl r e
        · obtain ⟨rp,e,made⟩ := Option.bind_eq_some_iff.1 made
          obtain ⟨_,_,made⟩ := Option.bind_eq_some_iff.1 made
          cases made
          exact h.2.place rp e
      · refine gives_bind (gives_any _) fun ⟨_,_⟩ _ => ?_
        exact gives_some (h.1.append (.calm trivial (walks_one ⟨away, by cases d.selector <;> trivial⟩)))
    ·
      unfold PlaceAt.forming
      split
      · next r hr =>
        exact gives_bind (Q := Calm F) (gives_some (h.2.root rfl r (PlaceAt.formationRoot_known hr))) fun _ c =>
          gives_some (h.1.append (walks_one c))
      · exact gives_bind (Q := Calm F) (gives_map (gives_any _) fun _ _ => trivial) fun _ c =>
          gives_some (h.1.append (walks_one c))

theorem atom_walks (I : Inputs F rd A) (ih : Evaluations F rd A fuel) (name : String) (a : Tree) (ok : A a) :
    Gives (atomActs rd name (fuel + 1) a) fun x => Walks F x.1 := by
  unfold atomActs
  split
  · split
    · exact gives_map (gives_any _) fun _ _ => walks_one trivial
    · exact gives_none
  · next amp p hk =>
    have whole := borrow_walks I ih name a amp p hk (I.borrow a amp p ok hk)
    unfold atomActs at whole
    simp only [hk] at whole
    exact whole
  · exact gives_none
  · next w p hk =>
    refine gives_bind (ih.place _ _ (I.move a w p ok hk)) fun ⟨as, q⟩ h => ?_
    dsimp only
    split
    · next r hr bare =>
      split
      · exact gives_some (h.1.append (.calm trivial (walks_one
          ⟨h.2.root rfl r hr, h.2.direct bare r hr, fun e => nomatch e⟩)))
      · exact gives_none
    · exact gives_none
  · next p _ _ _ hk =>
    have path := I.read a p ok hk
    split
    · next b how hm =>
      obtain ⟨s, eq, off⟩ := I.measure p b how hm
      exact gives_map (ih.measure _ _ _ _ (path.base eq off)) fun _ h => h
    · refine gives_bind (ih.place _ _ path) fun ⟨_, _⟩ h => ?_
      exact gives_bind (reading_calm _ name) fun _ c => gives_some (h.1.append (walks_one c))
  · exact gives_none

theorem run_walks (ih : Evaluations F rd A fuel) (name : String) (run : RunBorrow) (e : Tree)
    (input : RunInput F rd A run) : Gives (runActs rd name (fuel + 1) run e) fun x => Walks F x.1 ∧ RunOutput F x.2 := by
  intro res h
  unfold runActs at h
  obtain ⟨⟨as, q⟩, hp, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨x, steps, hk⟩ := place_has_base hp
  obtain ⟨ha, out⟩ := ih.place _ _ input.1 _ hp
  obtain ⟨loOK, hiOK⟩ := input.2 x steps hk
  obtain ⟨⟨ls, lo⟩, hl, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨us, hi⟩, hu, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨ty, _, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨src, hs, h⟩ := Option.bind_eq_some_iff.1 h
  have source := run_output out hs
  have first := (ha.append (ih.atom _ _ loOK _ hl)).append (ih.atom _ _ hiOK _ hu)
  dsimp only at h
  split at h
  · next root path hr =>
    obtain ⟨_, form, h⟩ := Option.bind_eq_some_iff.1 h
    cases form
    cases h
    exact ⟨first.append (walks_one ⟨source root path hr, trivial⟩), source⟩
  · split at h
    · obtain ⟨_, form, h⟩ := Option.bind_eq_some_iff.1 h
      cases form
      cases h
      exact ⟨first.append (walks_one trivial), source⟩
    · obtain ⟨_, form, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 form
      cases h
      exact ⟨first.append (.calm trivial (walks_one trivial)), source⟩
  · obtain ⟨_, form, _⟩ := Option.bind_eq_some_iff.1 h
    cases form

theorem measure_walks (ih : Evaluations F rd A fuel) (name : String) (p b : Tree) (how : MeasureRead)
    (path : PathInput F rd A false b) : Gives (measureActs rd name (fuel + 1) p b how) (Walks F) := by
  cases how with
  | elements | entries =>
    unfold measureActs
    split
    · next run hr => exact gives_map (ih.run _ _ _ (path.of_run hr)) fun _ h => h.1.append (walks_one trivial)
    · split
      · exact gives_map (ih.borrow _ _ _ _ rfl path) fun _ h => h.append (walks_one trivial)
      · refine gives_bind (ih.place _ _ path) fun ⟨_, _⟩ h => ?_
        refine gives_bind (gives_any _) fun _ _ => ?_
        exact gives_bind (gives_any _) fun _ _ => gives_some (h.1.append (walks_one trivial))
  | _ =>
    unfold measureActs
    refine gives_bind (gives_any _) fun _ _ => ?_
    refine gives_bind (ih.place _ _ (path.of_measure _)) fun ⟨_, _⟩ h => ?_
    dsimp only
    split
    · exact gives_some (h.1.append (walks_one trivial))
    · exact gives_bind (gives_any _) fun _ _ => gives_some (h.1.append (walks_one trivial))

theorem place_walks (I : Inputs F rd A) (ih : Evaluations F rd A fuel) (name : String) (p : Tree) {bare : Bool}
    (ok : PathInput F rd A bare p) :
    Gives (placeActs rd name (fuel + 1) p) fun x => Walks F x.1 ∧ PathOutput F bare x.2 := by
  intro res h
  unfold placeActs at h
  split at h
  · next x steps hk =>
    obtain ⟨r, hr, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨start, offsets⟩ := ok x steps hk
    have away : bare = false → (steps.take 1).any isReferentStep = false → ¬F.Whole r := by
      intro strict off known
      rcases start r hr known with ⟨on, _⟩ | first
      · exact Bool.noConfusion (on.symm.trans strict)
      · exact Bool.noConfusion (first.symm.trans off)
    dsimp only at h
    split at h
    · next s rest hd =>
      obtain ⟨within, more⟩ := ok.cut hk hd
      obtain ⟨rb, hb, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨⟨as, src⟩, run, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨⟨bs, path⟩, tail, h⟩ := Option.bind_eq_some_iff.1 h
      cases h
      obtain ⟨first, out⟩ := ih.run _ _ _ (within.of_run hb) _ run
      refine ⟨first.append (ih.steps _ _ _ more _ tail), fun _ _ e => (by cases e), fun rp e => ?_, (fun _ _ _ e => by cases e),
        fun _ _ e => by cases e⟩
      obtain ⟨⟨root, path⟩, got, eq⟩ := Option.map_eq_some_iff.1 e
      cases eq
      exact out root path got
    · cases steps with
      | nil =>
        cases h
        refine ⟨.nil, fun strict _ e => ?_, (fun _ e => by cases e), (fun _ e => by cases e), fun _ _ e => by
          cases e
          exact I.names _ _ hr⟩
        cases e
        exact away strict rfl
      | cons s rest =>
        dsimp only at h
        split at h
        · obtain ⟨⟨as, path⟩, got, eq⟩ := Option.map_eq_some_iff.1 h
          cases eq
          have more : Offsets A rest := fun t ht => offsets t (List.mem_cons_of_mem _ ht)
          exact ⟨.calm trivial (ih.steps _ _ _ more _ got), fun _ => I.refers r, I.place r, fun _ _ => I.refers r,
            fun e => by cases e⟩
        · next no =>
          obtain ⟨⟨as, path⟩, got, eq⟩ := Option.map_eq_some_iff.1 h
          cases eq
          refine ⟨ih.steps _ _ _ offsets _ got, fun strict _ e => ?_, (fun _ e => by cases e), (fun _ e => by cases e),
            fun _ _ e => by
              cases e
              exact I.names _ _ hr⟩
          cases e
          exact away strict (by simp [no])
  · cases h

theorem steps_walks (ih : Evaluations F rd A fuel) (name : String) (j : Nat) (ss : List Tree)
    (ok : Offsets A ss) : Gives (stepsActs rd name (fuel + 1) j ss) fun x => Walks F x.1 := by
  cases ss with
  | nil => unfold stepsActs; exact gives_some .nil
  | cons s rest =>
    have more : Offsets A rest := fun t ht => ok t (List.mem_cons_of_mem _ ht)
    unfold stepsActs
    split
    · next o a tail hk =>
      split
      · next yes =>
        have atom := eq_of_beq (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 yes).1).2
        have operand := (ok s List.mem_cons_self o a tail hk).1 atom
        split
        · exact gives_none
        split
        · next one two => exact gives_some ((ih.atom _ _ operand _ one).append (ih.steps _ _ _ more _ two))
        · exact gives_none
      · split
        · exact gives_none
        · exact gives_none
        · exact gives_map (ih.steps _ _ _ more) fun _ h => h
    · exact gives_none

theorem evaluations (I : Inputs F rd A) : ∀ fuel, Evaluations F rd A fuel
  | 0 => by
    refine ⟨fun _ _ _ => ?_, fun _ _ _ _ _ _ => ?_, fun _ _ _ _ => ?_, fun _ _ _ _ _ => ?_, fun _ _ _ _ => ?_,
      fun _ _ _ _ => ?_⟩
    · unfold atomActs; exact gives_none
    · unfold atomActs; exact gives_none
    · unfold runActs; exact gives_none
    · unfold measureActs; exact gives_none
    · unfold placeActs; exact gives_none
    · unfold stepsActs; exact gives_none
  | fuel + 1 => by
    have ih := evaluations I fuel
    exact ⟨atom_walks I ih, borrow_walks I ih, run_walks ih, measure_walks ih, place_walks I ih, steps_walks ih⟩

end Kernel.DescribeProof.KnownReferents
