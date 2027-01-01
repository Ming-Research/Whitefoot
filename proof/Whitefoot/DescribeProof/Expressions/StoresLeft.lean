module

public import Whitefoot.DescribeProof.Expressions.FoundPlaces
public import Whitefoot.DescribeProof.Forms.Following
public import Whitefoot.DescribeProof.Expressions.Conditions

/-!
# The store the acts of an operand leave (part L8, #2200)

A place's row reads the words that find a slot before it evaluates the offsets after it,
and an offset may take the value of a binding (`move`). The acts of an atom, a place or a
run change a store only in that: they take whole bindings of the scope
(`operands_empty`). So the store they leave has each root as it was or has nothing there
(`Emptied`), and what the row read below a root is there still where the root holds a
value at the end (`Emptied.same`).
-/

@[expose] public section


namespace Kernel
namespace DescribeProof

open FormsProof StateProof StateProof.Growing StateProof.ValueActs _root_.Kernel.DescribeProof.Formed

/-! ## Stores with roots taken -/

/-- The store `t` is `s` with some roots emptied. -/
structure Emptied (s t : Store) : Prop where
  acts : t.acts = s.acts
  roots : ∀ r, t.root? r = s.root? r ∨ t.root? r = none

namespace Emptied

variable {s t u : Store}

theorem refl (s : Store) : Emptied s s := ⟨rfl, fun _ => .inl rfl⟩

theorem trans (first : Emptied s t) (second : Emptied t u) : Emptied s u := by
  refine ⟨second.acts.trans first.acts, fun r => ?_⟩
  rcases second.roots r with same | gone
  · rw [same]
    exact first.roots r
  · exact .inr gone

theorem take (s : Store) (r : Root) : Emptied s (s.setRoot r none) := by
  refine ⟨rfl, fun x => ?_⟩
  by_cases same : x = r
  · rw [same]
    exact .inr (Store.root?_setRoot_self s r none)
  · exact .inl (Store.root?_setRoot_other s none same)

/-- What a root holds at the end is what it held. -/
theorem same (h : Emptied s t) {r : Root} (there : (t.root? r).isSome = true) (path : Path) :
    t.get? ⟨r, path⟩ = s.get? ⟨r, path⟩ := by
  rcases h.roots r with same | gone
  · unfold Store.get?
    dsimp only
    rw [same]
  · rw [gone] at there
    cases there

/-- A place with steps is there only where its root holds a value. -/
theorem rooted {p : Place} (steps : p.path ≠ []) (there : t.placeExists p = true) : (t.root? p.root).isSome = true := by
  unfold Store.placeExists at there
  simp only [Bool.and_eq_true] at there
  have first := List.all_eq_true.1 there.1.2 0 (List.mem_range.2 (List.length_pos_iff.2 steps))
  exact first

/-- What was read below the root of such a place is there still. -/
theorem kept (h : Emptied s t) {p : Place} (steps : p.path ≠ []) (there : t.placeExists p = true) (path : Path) :
    t.get? ⟨p.root, path⟩ = s.get? ⟨p.root, path⟩ := h.same (rooted steps there) path

end Emptied

/-! ## The acts of an operand -/

section Acts

variable {σ : StateSetting}

/-- The act leaves the store, or takes the whole of a binding of the scope. -/
def Empties (names : List (String × String)) (act : Act σ) : Prop :=
  rooting act = false ∧ (leavesStore act = true ∨
    ∃ x root ver, List.lookup x names = some root ∧ act = .write root [] .consumed ver)

/-- Each of the acts does. -/
def EmptiesAll (names : List (String × String)) (acts : List (Act σ)) : Prop := ∀ act ∈ acts, Empties names act

namespace EmptiesAll

variable {names : List (String × String)}

theorem nil : EmptiesAll names ([] : List (Act σ)) := fun _ h => by cases h

theorem append {xs ys : List (Act σ)} (h : EmptiesAll names xs) (h' : EmptiesAll names ys) : EmptiesAll names (xs ++ ys) :=
  fun act mem => (List.mem_append.1 mem).elim (h act) (h' act)

theorem cons {act : Act σ} {xs : List (Act σ)} (h : Empties names act) (h' : EmptiesAll names xs) :
    EmptiesAll names (act :: xs) := fun x mem => by
  rcases List.mem_cons.1 mem with rfl | mem
  · exact h
  · exact h' x mem

theorem one {act : Act σ} (h : Empties names act) : EmptiesAll names [act] := cons h nil

end EmptiesAll

/-- A place found with no reference, below a root the acts know, has the root a name
stands for. -/
theorem direct_root {rd : ActReads σ} {fuel : Nat} {name root : String} {p : Tree} {acts : List (Act σ)} {q : PlaceAt}
    (gives : placeActs rd name fuel p = some (acts, q)) (direct : q.through = none) (known : q.root = some root) :
    ∃ x, rd.base x = some root := by
  cases fuel with
  | zero => unfold placeActs at gives; cases gives
  | succ fuel =>
    unfold placeActs at gives
    split at gives
    · rename_i x steps _
      obtain ⟨r, scope, gives⟩ := Option.bind_eq_some_iff.1 gives
      dsimp only at gives
      split at gives
      · obtain ⟨run, _, gives⟩ := Option.bind_eq_some_iff.1 gives
        obtain ⟨⟨as, src⟩, _, gives⟩ := Option.bind_eq_some_iff.1 gives
        obtain ⟨⟨bs, path⟩, _, gives⟩ := Option.bind_eq_some_iff.1 gives
        cases Option.some.inj gives
        cases direct
      · split at gives
        · split at gives
          · obtain ⟨⟨as, path⟩, _, gives⟩ := Option.map_eq_some_iff.1 gives
            cases gives
            cases direct
          · obtain ⟨⟨as, path⟩, _, gives⟩ := Option.map_eq_some_iff.1 gives
            cases gives
            cases known
            exact ⟨_, scope⟩
        · cases gives
          cases known
          exact ⟨_, scope⟩
    · cases gives

theorem reading_empties {names : List (String × String)} (q : PlaceAt) (name : String) :
    Gives (q.reading (σ := σ) name) (Empties names) := by
  unfold PlaceAt.reading
  split
  · exact gives_some ⟨rfl, .inl rfl⟩
  · exact gives_map (gives_any _) fun _ _ => ⟨rfl, .inl rfl⟩

theorem forming_empties {names : List (String × String)} (q : PlaceAt) (name : String) (ty : σ.Ty)
    (how : Option (Tree × MeasureRead)) : Gives (q.forming name ty how) (Empties names) := by
  unfold PlaceAt.forming
  split
  · exact gives_some ⟨rfl, .inl rfl⟩
  · exact gives_map (gives_any _) fun _ _ => ⟨rfl, .inl rfl⟩

/-- Selecting entries only consumes what the map and key set walks consume. -/
theorem selecting_empties (rd : ActReads σ) (name : String) (m set e : Tree) {as bs : List (Act σ)}
    (p q : PlaceAt) (left : EmptiesAll rd.names as) (right : EmptiesAll rd.names bs) :
    Gives (selectingActs rd name m set e as p bs q) (EmptiesAll rd.names) := by
  have leaves : ∀ {act : Act σ}, rooting act = false → leavesStore act = true → Empties rd.names act :=
    fun one two => ⟨one, .inl two⟩
  unfold selectingActs
  refine gives_bind (gives_any _) fun _ _ => ?_
  refine gives_bind (gives_any _) fun _ _ => ?_
  refine gives_bind (forming_empties p _ _ none (names := rd.names)) fun _ map => ?_
  refine gives_bind (gives_any _) fun _ _ => ?_
  refine gives_bind (forming_empties q _ _ none (names := rd.names)) fun _ set => ?_
  refine gives_bind (gives_any _) fun _ _ => ?_
  exact gives_some (((left.append (.one map)).append (right.append (.one set))).append
    (.cons (leaves rfl rfl) (.one (leaves rfl rfl))))

/-- What the acts of the walks within `fuel` take. -/
structure WalksEmpty (rd : ActReads σ) (fuel : Nat) : Prop where
  atom : ∀ name a, Gives (atomActs rd name fuel a) fun x => EmptiesAll rd.names x.1
  run : ∀ name run e, Gives (runActs rd name fuel run e) fun x => EmptiesAll rd.names x.1
  measure : ∀ name p b how, Gives (measureActs rd name fuel p b how) (EmptiesAll rd.names)
  place : ∀ name p, Gives (placeActs rd name fuel p) fun x => EmptiesAll rd.names x.1
  steps : ∀ name j ss, Gives (stepsActs rd name fuel j ss) fun x => EmptiesAll rd.names x.1

theorem operands_empty (rd : ActReads σ) : ∀ fuel, WalksEmpty rd fuel
  | 0 => by
    refine ⟨fun _ _ => ?_, fun _ _ _ => ?_, fun _ _ _ _ => ?_, fun _ _ => ?_, fun _ _ _ => ?_⟩
    · unfold atomActs; exact gives_none
    · unfold runActs; exact gives_none
    · unfold measureActs; exact gives_none
    · unfold placeActs; exact gives_none
    · unfold stepsActs; exact gives_none
  | fuel + 1 => by
    have ih := operands_empty rd fuel
    have leaves : ∀ {act : Act σ}, rooting act = false → leavesStore act = true → Empties rd.names act :=
      fun one two => ⟨one, .inl two⟩
    refine ⟨fun name a => ?_, fun name run e => ?_, fun name p b how => ?_, fun name p => ?_, fun name j ss => ?_⟩
    · unfold atomActs
      split
      · split
        · exact gives_map (gives_any _) fun _ _ => .one (leaves rfl rfl)
        · exact gives_none
      · split
        · exact gives_map (ih.run _ _ _) fun _ h => h
        · split
          · refine gives_bind (ih.place _ _) fun ⟨_, p⟩ left => ?_
            refine gives_bind (ih.place _ _) fun ⟨_, q⟩ right => ?_
            exact gives_bind (selecting_empties _ _ _ _ _ _ _ left right) fun _ all => gives_some all
          · refine gives_bind (ih.place _ _) fun ⟨_, _⟩ h => ?_
            refine gives_bind (gives_any _) fun _ _ => ?_
            dsimp only
            split
            · refine gives_bind (gives_any _) fun ⟨_, _⟩ _ => ?_
              refine gives_bind (gives_any _) fun ⟨_, _⟩ _ => ?_
              exact gives_some (h.append (.cons ⟨rfl, .inl rfl⟩ (.one ⟨rfl, .inl rfl⟩)))
            · exact gives_bind (forming_empties _ name _ _) fun _ h' => gives_some (h.append (.one h'))
      · exact gives_none
      · rename_i o p _
        have both : Gives (placeActs rd name fuel p) fun x => EmptiesAll rd.names x.1 ∧
            ∀ root, x.2.root = some root → x.2.through = none → ∃ y, rd.base y = some root :=
          fun x eq => ⟨ih.place _ _ x eq, fun root known direct => direct_root (q := x.2) eq direct known⟩
        refine gives_bind both fun ⟨_, q⟩ h => ?_
        obtain ⟨h, scope⟩ := h
        dsimp only at scope ⊢
        split
        · rename_i root known direct
          split
          · next whole =>
            obtain ⟨y, scope⟩ := scope root known direct
            have scope := ActReads.base_own scope (writableRoot_iff.1 (Bool.and_eq_true_iff.1 whole).2)
            exact gives_some (h.append (.cons (leaves rfl rfl) (.one ⟨rfl, .inr ⟨y, root, _, scope, rfl⟩⟩)))
          · exact gives_none
        · exact gives_none
      · split
        · exact gives_map (ih.measure _ _ _ _) fun _ h => h
        · refine gives_bind (ih.place _ _) fun ⟨_, _⟩ h => ?_
          exact gives_bind (reading_empties _ name) fun _ h' => gives_some (h.append (.one h'))
      · exact gives_none
    · unfold runActs
      refine gives_bind (ih.place _ _) fun ⟨_, _⟩ ha => ?_
      refine gives_bind (ih.atom _ _) fun ⟨_, _⟩ hl => ?_
      refine gives_bind (ih.atom _ _) fun ⟨_, _⟩ hu => ?_
      refine gives_bind (gives_any _) fun _ _ => ?_
      refine gives_bind (gives_any _) fun _ _ => ?_
      have all : ∀ form : List (Act σ), EmptiesAll rd.names form → EmptiesAll rd.names (_ ++ form) := fun _ h' =>
        ((ha.append hl).append hu).append h'
      dsimp only
      split
      · exact gives_bind (Q := EmptiesAll rd.names) (gives_some (.one (leaves rfl rfl))) fun form h' =>
          gives_some (all form h')
      · split
        · exact gives_bind (Q := EmptiesAll rd.names) (gives_some (.one (leaves rfl rfl))) fun form h' =>
            gives_some (all form h')
        · exact gives_bind (Q := EmptiesAll rd.names)
            (gives_map (gives_any _) fun _ _ => .cons (leaves rfl rfl) (.one (leaves rfl rfl))) fun form h' =>
              gives_some (all form h')
      · exact gives_bind (Q := EmptiesAll rd.names) gives_none fun form h' => gives_some (all form h')
    · cases how with
      | elements | entries =>
        unfold measureActs
        split
        · exact gives_map (ih.run _ _ _) fun _ h => h.append (.one (leaves rfl rfl))
        · refine gives_bind (ih.place _ _) fun ⟨_, _⟩ h => ?_
          refine gives_bind (gives_any _) fun _ _ => ?_
          exact gives_bind (gives_any _) fun _ _ => gives_some (h.append (.one (leaves rfl rfl)))
      | _ =>
        unfold measureActs
        refine gives_bind (gives_any _) fun _ _ => ?_
        refine gives_bind (ih.place _ _) fun ⟨_, _⟩ h => ?_
        dsimp only
        split
        · exact gives_some (h.append (.one (leaves rfl rfl)))
        · exact gives_bind (gives_any _) fun _ _ => gives_some (h.append (.one (leaves rfl rfl)))
    · unfold placeActs
      split
      · refine gives_bind (gives_any _) fun _ _ => ?_
        dsimp only
        split
        · refine gives_bind (gives_any _) fun _ _ => ?_
          refine gives_bind (ih.run _ _ _) fun ⟨_, _⟩ h => ?_
          exact gives_bind (ih.steps _ _ _) fun ⟨_, _⟩ h' => gives_some (h.append h')
        · split
          · split
            · exact gives_map (ih.steps _ _ _) fun _ h => .cons (leaves rfl rfl) h
            · exact gives_map (ih.steps _ _ _) fun _ h => h
          · exact gives_some .nil
      · exact gives_none
    · cases ss with
      | nil => unfold stepsActs; exact gives_some .nil
      | cons s rest =>
        unfold stepsActs
        split
        · split
          · split
            · exact gives_none
            · split
              · rename_i one two
                exact gives_some ((ih.atom _ _ _ one).append (ih.steps _ _ _ _ two))
              · exact gives_none
          · split
            · exact gives_none
            · exact gives_none
            · exact gives_map (ih.steps _ _ _) fun _ h => h
        · exact gives_none

/-! ## The store they leave -/

/-- Acts of an operand leave the store with some roots emptied, where the run admits a
valuation after them. `own` is `OnEdge.named` at each cut. -/
theorem emptied_by_acts {names : List (String × String)} {act : ActId} {st : State σ} {acts : List (Act σ)}
    {a b : ArrivalAt σ} {prior out : SValuation → Prop} (taken : ActsTaken σ st acts a b prior out)
    (each : EmptiesAll names acts)
    (own : ∀ pre post, acts = pre ++ post → ∀ x r, List.lookup x names = some r → (st.applyAll pre).formal? r = none)
    (placed : NamesPlaced names act st a prior) (some_ : ∃ v, out v ∧ CoversUnder σ (st.applyAll acts) b v) :
    Emptied a.store b.store := by
  induction acts generalizing st a prior with
  | nil => cases taken; exact .refl _
  | cons one acts ih =>
    obtain ⟨a', mid, head, rest⟩ := taken_split [one] taken
    change ActsTaken σ (st.perform one) acts a' b mid out at rest
    obtain ⟨⟨w, from_, covered⟩, _⟩ := acts_back rest some_
    obtain ⟨v, holds, covers, _⟩ := fromAct_keeps (from_one head w from_)
    obtain ⟨batch, fresh, step⟩ := prepare_one head v holds covers
    obtain ⟨still, how⟩ := each one List.mem_cons_self
    have places := (act_keeps step).2.2
    have first : Emptied a.store a'.store := by
      rcases how with leaves | ⟨x, root, ver, scope, rfl⟩
      · rw [act_store step leaves (Rootless.within (rootless_one still) one List.mem_cons_self)]
        exact .refl _
      · obtain ⟨p, h, _, place, gives, put, _⟩ := step
        have known : (st.rootVer root).isSome = true := by
          rw [placeUnder_eq] at place
          cases at_ : st.rootVer root with
          | some _ => rfl
          | none =>
            rw [at_] at place
            split at place
            · rename_i one two
              cases two
            · cases place
        have where_ := whole_place (coversUnder_supply batch fresh covers) (own [] _ rfl x root scope) known
          ((placed v holds covers).1 x root scope)
        rw [where_] at place
        cases place
        have none_ : h = none := gives
        subst none_
        have put : some (a.store.setRoot (Place.binding act root).root none) = some a'.store := put
        rw [← Option.some.inj put]
        exact .take _ _
    refine first.trans (ih rest (fun x mem => each x (List.mem_cons_of_mem _ mem))
      (fun pre post eq => own (one :: pre) post (by rw [eq]; rfl)) ?_ some_)
    intro w from_ _
    obtain ⟨v, holds, covers, _⟩ := fromAct_keeps (from_one head w from_)
    have same : ∀ r, a'.place r = a.place r := fun r =>
      places r (FormsProof.unplaced (rootless_one still) r one List.mem_cons_self)
    obtain ⟨bindings, constants⟩ := placed v holds covers
    exact ⟨fun x r scope => (same r).trans (bindings x r scope), fun c => (same _).trans (constants c)⟩

end Acts

end DescribeProof
end Kernel
