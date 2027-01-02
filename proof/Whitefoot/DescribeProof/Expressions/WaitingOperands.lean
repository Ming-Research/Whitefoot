module

public import Whitefoot.DescribeProof.Expressions.AtomForms
public import Whitefoot.DescribeProof.Expressions.WaitingStore
public import Whitefoot.DescribeProof.Forms.Evaluating

/-!
# Store changes during resolution

An offset can consume a whole local binding. This classification also
suffices for guards, so only exchange needs to be excluded separately.
Neither walk opens a root or declares a binding.
-/

@[expose] public section


namespace Kernel.DescribeProof.WaitingCuts

open _root_.Kernel.DescribeProof.Formed

variable {σ : StateSetting}

def Ordinary (rd : ActReads σ) : Prop :=
  ∀ x r, List.lookup x rd.names = some r → referentBinding r = none

def allowed : Act σ → Bool
  | .write r [] .consumed _ => (referentBinding r).isNone
  | .write .. | .through .. | .atomic .. | .declare .. => false
  | _ => true

def Quiet (acts : List (Act σ)) : Prop := ∀ a ∈ acts, allowed a = true

theorem Quiet.allowed_at {acts : List (Act σ)} (h : Quiet acts) {a : Act σ} (mem : a ∈ acts) :
    permitted a ∧ installed a = none := by
  have ok := h a mem
  cases a with
  | write r path w ver =>
    cases path <;> cases w <;> simp [allowed, permitted, installed] at ok ⊢
    exact ok
  | through | declare | atomic => cases ok
  | _ => exact ⟨trivial, rfl⟩

theorem quiet_nil : Quiet ([] : List (Act σ)) := fun _ h => by cases h

theorem quiet_append {xs ys : List (Act σ)} (h : Quiet xs) (h' : Quiet ys) : Quiet (xs ++ ys) :=
  fun a mem => (List.mem_append.1 mem).elim (h a) (h' a)

theorem quiet_cons {a : Act σ} {xs : List (Act σ)} (h : allowed a = true) (h' : Quiet xs) :
    Quiet (a :: xs) :=
  fun b mem => (List.mem_cons.1 mem).elim (fun e => e ▸ h) (h' b)

theorem quiet_one {a : Act σ} (h : allowed a = true) : Quiet [a] := quiet_cons h quiet_nil

theorem quiet_flat {α : Type _} {l : List α} {f : α → List (Act σ)} (h : ∀ x ∈ l, Quiet (f x)) :
    Quiet (l.flatMap f) := by
  intro a mem
  obtain ⟨x, hx, mem⟩ := List.mem_flatMap.1 mem
  exact h x hx a mem

theorem reading_quiet (q : PlaceAt) (name : String) : Gives (q.reading (σ := σ) name) fun a => allowed a = true := by
  unfold PlaceAt.reading
  split
  · exact gives_some rfl
  · exact gives_map (gives_any _) fun _ _ => rfl

theorem forming_quiet (q : PlaceAt) (name : String) (ty : σ.Ty) (how : Option (Tree × MeasureRead)) :
    Gives (q.forming (σ := σ) name ty how) fun a => allowed a = true := by
  unfold PlaceAt.forming
  split
  · exact gives_some rfl
  · exact gives_map (gives_any _) fun _ _ => rfl

theorem selecting_quiet (rd : ActReads σ) (name : String) (m set e : Tree) {as bs : List (Act σ)}
    (p q : PlaceAt) (h : Quiet as) (h' : Quiet bs) :
    Gives (selectingActs rd name m set e as p bs q) Quiet := by
  unfold selectingActs
  refine gives_bind (gives_any _) fun _ _ => ?_
  refine gives_bind (gives_any _) fun _ _ => ?_
  refine gives_bind (forming_quiet _ _ _ _) fun _ one => ?_
  refine gives_bind (gives_any _) fun _ _ => ?_
  refine gives_bind (forming_quiet _ _ _ _) fun _ two => ?_
  refine gives_bind (gives_any _) fun _ _ => ?_
  exact gives_some (quiet_append (quiet_append (quiet_append h (quiet_one one))
    (quiet_append h' (quiet_one two))) (quiet_cons rfl (quiet_one rfl)))

/-- What the acts of the walks within `fuel` are. -/
structure WalksQuiet (rd : ActReads σ) (fuel : Nat) : Prop where
  atom : ∀ name a, Gives (atomActs rd name fuel a) fun x => Quiet x.1
  run : ∀ name run e, Gives (runActs rd name fuel run e) fun x => Quiet x.1
  measure : ∀ name p b how, Gives (measureActs rd name fuel p b how) Quiet
  place : ∀ name p, Gives (placeActs rd name fuel p) fun x => Quiet x.1
  steps : ∀ name j ss, Gives (stepsActs rd name fuel j ss) fun x => Quiet x.1

theorem walks_quiet (rd : ActReads σ) (ordinary : Ordinary rd) : ∀ fuel, WalksQuiet rd fuel
  | 0 => by
    refine ⟨fun _ _ => ?_, fun _ _ _ => ?_, fun _ _ _ _ => ?_, fun _ _ => ?_, fun _ _ _ => ?_⟩
    · unfold atomActs; exact gives_none
    · unfold runActs; exact gives_none
    · unfold measureActs; exact gives_none
    · unfold placeActs; exact gives_none
    · unfold stepsActs; exact gives_none
  | fuel + 1 => by
    have ih := walks_quiet rd ordinary fuel
    refine ⟨fun name a => ?_, fun name run e => ?_, fun name p b how => ?_, fun name p => ?_, fun name j ss => ?_⟩
    · unfold atomActs
      split
      · split
        · exact gives_map (gives_any _) fun _ _ => quiet_one rfl
        · exact gives_none
      · split
        · exact gives_map (ih.run _ _ _) fun _ h => h
        · split
          · refine gives_bind (ih.place _ _) fun ⟨_, _⟩ h => ?_
            refine gives_bind (ih.place _ _) fun ⟨_, _⟩ h' => ?_
            exact gives_bind (selecting_quiet _ _ _ _ _ _ _ h h') fun _ all => gives_some all
          · refine gives_bind (ih.place _ _) fun ⟨_, _⟩ h => ?_
            refine gives_bind (gives_any _) fun _ _ => ?_
            dsimp only
            split
            · refine gives_bind (gives_any _) fun ⟨_, _⟩ _ => ?_
              refine gives_bind (gives_any _) fun ⟨_, _⟩ _ => ?_
              exact gives_some (quiet_append h (quiet_cons rfl (quiet_one rfl)))
            · exact gives_bind (forming_quiet _ _ _ _) fun _ h' => gives_some (quiet_append h (quiet_one h'))
      · exact gives_none
      · rename_i o p _
        intro pair made
        have moved : atomActs rd name (fuel + 1) (.node "atom" [.leaf o, p]) = some pair := by
          rw [atomActs]
          exact made
        obtain ⟨as, x⟩ := pair
        cases saved : savedOffset? o p with
        | some y =>
          obtain ⟨_, _, rfl, rfl⟩ := atomActs_slot (n := .node "atom" [.leaf o, p]) rfl saved moved
          exact quiet_one rfl
        | none =>
        obtain ⟨pr, t, r, n, size, rfl, scope⟩ := moved_name saved moved
        rw [size, atomActs] at moved
        rw [show (Tree.node "atom" [.leaf o, .node pr [.node "pbase" [.leaf t]]]).kids =
          [.leaf o, .node pr [.node "pbase" [.leaf t]]] from rfl] at moved
        simp [saved, placeActs_name scope] at moved
        change Quiet as
        rw [← moved.1]
        exact quiet_cons rfl (quiet_one (by simp [allowed, ordinary _ _ scope]))
      · split
        · exact gives_map (ih.measure _ _ _ _) fun _ h => h
        · refine gives_bind (ih.place _ _) fun ⟨_, _⟩ h => ?_
          exact gives_bind (reading_quiet _ name) fun _ h' => gives_some (quiet_append h (quiet_one h'))
      · exact gives_none
    · unfold runActs
      refine gives_bind (ih.place _ _) fun ⟨_, _⟩ ha => ?_
      refine gives_bind (ih.atom _ _) fun ⟨_, _⟩ hl => ?_
      refine gives_bind (ih.atom _ _) fun ⟨_, _⟩ hu => ?_
      refine gives_bind (gives_any _) fun _ _ => ?_
      refine gives_bind (gives_any _) fun _ _ => ?_
      have all : ∀ form : List (Act σ), Quiet form → Quiet (_ ++ form) := fun _ h' =>
        quiet_append (quiet_append (quiet_append ha hl) hu) h'
      dsimp only
      split
      · exact gives_bind (Q := Quiet) (gives_some (quiet_one rfl)) fun form h' => gives_some (all form h')
      · split
        · exact gives_bind (Q := Quiet) (gives_some (quiet_one rfl)) fun form h' => gives_some (all form h')
        · exact gives_bind (Q := Quiet)
            (gives_map (gives_any _) fun _ _ => quiet_cons rfl (quiet_one rfl)) fun form h' => gives_some (all form h')
      · exact gives_bind (Q := Quiet) gives_none fun form h' => gives_some (all form h')
    · cases how with
      | elements | entries =>
        unfold measureActs
        split
        · exact gives_map (ih.run _ _ _) fun _ h => quiet_append h (quiet_one rfl)
        · refine gives_bind (ih.place _ _) fun ⟨_, _⟩ h => ?_
          refine gives_bind (gives_any _) fun _ _ => ?_
          exact gives_bind (gives_any _) fun _ _ => gives_some (quiet_append h (quiet_one rfl))
      | _ =>
        unfold measureActs
        refine gives_bind (gives_any _) fun _ _ => ?_
        refine gives_bind (ih.place _ _) fun ⟨_, _⟩ h => ?_
        dsimp only
        split
        · exact gives_some (quiet_append h (quiet_one rfl))
        · exact gives_bind (gives_any _) fun _ _ => gives_some (quiet_append h (quiet_one rfl))
    · unfold placeActs
      split
      · refine gives_bind (gives_any _) fun _ _ => ?_
        dsimp only
        split
        · refine gives_bind (gives_any _) fun _ _ => ?_
          refine gives_bind (ih.run _ _ _) fun ⟨_, _⟩ h => ?_
          exact gives_bind (ih.steps _ _ _) fun ⟨_, _⟩ h' => gives_some (quiet_append h h')
        · split
          · split
            · exact gives_map (ih.steps _ _ _) fun _ h => quiet_cons rfl h
            · exact gives_map (ih.steps _ _ _) fun _ h => h
          · exact gives_some quiet_nil
      · exact gives_none
    · cases ss with
      | nil => unfold stepsActs; exact gives_some quiet_nil
      | cons s rest =>
        unfold stepsActs
        split
        · split
          · split
            · exact gives_none
            · split
              · rename_i one two
                exact gives_some (quiet_append (ih.atom _ _ _ one) (ih.steps _ _ _ _ two))
              · exact gives_none
          · split
            · exact gives_none
            · exact gives_none
            · exact gives_map (ih.steps _ _ _) fun _ h => h
        · exact gives_none

theorem expr_quiet {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {rd : ActReads σ} {truth : σ.Ty}
    {fuel : Nat} {name x : String} {e : Tree} {acts : List (Act σ)}
    (ordinary : Ordinary rd) (noSwap : ∀ ck, e.kids = [.node "call" ck] →
      resolveCall prm src (.node "call" ck) ≠ .exchange)
    (h : exprActs prm sp src rd truth fuel name e = some (acts, x)) : Quiet acts := by
  have walks := walks_quiet rd ordinary fuel
  have operands : ∀ (as : List Tree),
      Gives ((as.zipIdx).mapM fun (a, i) => atomActs rd s!"{name} operand {i}" fuel a)
        fun parts => ∀ y ∈ parts, Quiet y.1 := fun as => gives_mapM _ fun ⟨_, _⟩ _ => walks.atom _ _
  suffices Gives (exprActs prm sp src rd truth fuel name e) fun x => Quiet x.1 from this _ h
  unfold exprActs
  dsimp only
  split
  · refine gives_bind (walks.atom _ _) fun ⟨_, _⟩ ha => ?_
    refine gives_bind (walks.atom _ _) fun ⟨_, _⟩ hb => ?_
    exact gives_bind (gives_any _) fun _ _ => gives_some (quiet_append (quiet_append ha hb) (quiet_one rfl))
  · exact walks.atom _ _
  · exact gives_bind (operands _) fun _ h => gives_some (quiet_append (quiet_flat h) (quiet_one rfl))
  · rename_i ck kids
    split
    · split
      · exact gives_none
      · refine gives_bind (operands _) fun _ h => ?_
        exact gives_bind (gives_any _) fun _ _ => gives_some (quiet_append (quiet_flat h) (quiet_one rfl))
    · exact (noSwap ck kids (by assumption)).elim
    · exact gives_bind (gives_any _) fun _ _ => gives_some (quiet_one rfl)
    · refine gives_bind (operands _) fun _ h => ?_
      refine gives_bind (gives_any _) fun _ _ => ?_
      exact gives_bind (gives_any _) fun _ _ => gives_some (quiet_append (quiet_flat h) (quiet_one rfl))
    · exact gives_none
  · exact gives_none

theorem handles_quiet {inner : List (String × String)} {rd : ActReads σ} (ordinary : Ordinary rd) {fuel : Nat}
    {nm : Nat → String → String} {xs : List (Tree × Nat)} {acts : List (Act σ)}
    (read : handleReads inner rd fuel nm xs = some acts) : Quiet acts := by
  induction xs generalizing acts with
  | nil => cases read; exact quiet_nil
  | cons y xs ih =>
    obtain ⟨p, i⟩ := y
    rw [handleReads] at read
    obtain ⟨⟨as, q⟩, made, read⟩ := Option.bind_eq_some_iff.mp read
    dsimp only at read
    split at read
    · obtain ⟨_, hr, restRead⟩ := Option.bind_eq_some_iff.mp read
      obtain ⟨_, tail, eq⟩ := Option.bind_eq_some_iff.mp restRead
      cases eq
      exact quiet_append ((walks_quiet rd ordinary fuel).place _ _ _ made)
        (quiet_cons (reading_quiet _ _ _ hr) (ih tail))
    · cases read

end Kernel.DescribeProof.WaitingCuts
