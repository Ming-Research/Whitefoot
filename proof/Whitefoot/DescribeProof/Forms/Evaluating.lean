import Whitefoot.DescribeProof.Forms.Coded

/-!
# The acts of an evaluation keep the state's roots (part L8, #2000)

The acts of an expression, a place or a write's target neither change the set
of roots nor write a call's effects (`Rootless`). An edge that passes an
invariant statement has them all in the list that starts at its point (`Begins`), and
the arrival after them has each root where the one before them had it.
-/

namespace Kernel.DescribeProof.Formed

variable {σ : StateSetting}

/-- A call's effect stands for whatever the call leaves [EFF-1]. The acts
of the row itself write a value or consume one. -/
def writesEffect : Act σ → Bool
  | .write _ _ w _ | .through _ _ w _ => decide (w = .effect)
  | _ => false

/-- Whether an act gives the state a root, as the read of a constant may, takes
one from it, is a counted loop's test, which reads bindings and no value of
the edge's, or writes an effect. -/
def rooting : Act σ → Bool
  | .declare .. | .atomic .. | .leave _ | .binder .. | .constant .. => true
  | a => writesEffect a

/-- The acts neither place a root nor let one leave, none tests a binder and none
writes an effect. -/
def Rootless (acts : List (Act σ)) : Prop := ∀ a ∈ acts, rooting a = false

theorem rootless_nil : Rootless ([] : List (Act σ)) := fun _ h => by cases h

theorem rootless_append {xs ys : List (Act σ)} (h : Rootless xs) (h' : Rootless ys) : Rootless (xs ++ ys) :=
  fun a mem => (List.mem_append.1 mem).elim (h a) (h' a)

theorem rootless_cons {a : Act σ} {xs : List (Act σ)} (h : rooting a = false) (h' : Rootless xs) :
    Rootless (a :: xs) :=
  fun b mem => (List.mem_cons.1 mem).elim (fun e => e ▸ h) (h' b)

theorem Rootless.plain {acts : List (Act σ)} (h : Rootless acts) : Plain acts := fun a mem => by
  have := h a mem
  cases a <;> first | rfl | exact absurd this (by simp [rooting])

theorem Rootless.within {acts : List (Act σ)} (h : Rootless acts) : Within acts := fun a mem => by
  have := h a mem
  cases a <;> first | rfl | exact absurd this (by simp [rooting])

/-- What holds of the value of an option, where it has one. -/
def Gives {α : Type _} (o : Option α) (P : α → Prop) : Prop := ∀ x, o = some x → P x

theorem gives_none {α : Type _} {P : α → Prop} : Gives none P := fun _ h => by cases h

theorem gives_some {α : Type _} {P : α → Prop} {x : α} (h : P x) : Gives (some x) P := fun _ e => by
  cases e
  exact h

theorem gives_any {α : Type _} (o : Option α) : Gives o fun _ => True := fun _ _ => trivial

theorem gives_bind {α β : Type _} {o : Option α} {f : α → Option β} {Q : α → Prop} {P : β → Prop} (h : Gives o Q)
    (rest : ∀ x, Q x → Gives (f x) P) : Gives (o.bind f) P := by
  intro y e
  obtain ⟨x, found, e⟩ := Option.bind_eq_some_iff.1 e
  exact rest x (h x found) y e

theorem gives_map {α β : Type _} {o : Option α} {f : α → β} {Q : α → Prop} {P : β → Prop} (h : Gives o Q)
    (rest : ∀ x, Q x → P (f x)) : Gives (o.map f) P := by
  intro y e
  obtain ⟨x, found, rfl⟩ := Option.map_eq_some_iff.1 e
  exact rest x (h x found)

theorem gives_mapM {α β : Type _} {f : α → Option β} {P : β → Prop} : ∀ (l : List α), (∀ x ∈ l, Gives (f x) P) →
    Gives (l.mapM f) fun ys => ∀ y ∈ ys, P y
  | [], _ => by
    rw [List.mapM_nil]
    exact gives_some fun _ h => by cases h
  | x :: rest, each => by
    rw [List.mapM_cons]
    refine gives_bind (each x List.mem_cons_self) fun y hy => ?_
    refine gives_bind (gives_mapM rest fun z hz => each z (List.mem_cons_of_mem _ hz)) fun ys hys => ?_
    refine gives_some fun z hz => ?_
    rcases List.mem_cons.1 hz with rfl | hz
    · exact hy
    · exact hys z hz

theorem rootless_one {a : Act σ} (h : rooting a = false) : Rootless [a] := rootless_cons h rootless_nil

theorem rootless_flat {α : Type _} {l : List α} {f : α → List (Act σ)} (h : ∀ x ∈ l, Rootless (f x)) :
    Rootless (l.flatMap f) := by
  intro a mem
  obtain ⟨x, hx, mem⟩ := List.mem_flatMap.1 mem
  exact h x hx a mem

theorem reading_rootless (q : PlaceAt) (name : String) : Gives (q.reading (σ := σ) name) fun a => rooting a = false := by
  unfold PlaceAt.reading
  split
  · exact gives_some rfl
  · exact gives_map (gives_any _) fun _ _ => rfl

theorem writing_rootless (q : PlaceAt) (v ver : String) :
    Gives (q.writing (σ := σ) v ver) fun a => rooting a = false := by
  unfold PlaceAt.writing
  split
  · exact gives_some rfl
  · exact gives_map (gives_any _) fun _ _ => rfl

/-- Whether an act is one of an atom's, a place's or a run's evaluation. Of
these the move of a whole binding alone changes the store [OWN-1]. An
evaluation forms a reference to a place without asking its extent. -/
def operandAct : Act σ → Bool
  | .lit .. | .read .. | .readThrough .. | .measureAt .. | .measureThrough .. | .lengthOf .. | .form _ _ _ _ none
  | .formRange .. | .refPart .. | .slice .. | .write _ [] .consumed _ => true
  | _ => false

/-- The acts are all of an evaluation. -/
def OperandActs (acts : List (Act σ)) : Prop := ∀ a ∈ acts, operandAct a = true

/-! ## Acts that only read, or move a value out -/

/-- Whether an act changes the store by no more than a consumption, and neither
places a root nor lets one leave: it is one that evaluates an operand. -/
def operand : Act σ → Bool
  | .write _ _ .consumed _ | .through _ _ .consumed _ => true
  | .write .. | .through .. | .declare .. | .atomic .. | .leave _ | .binder .. | .constant .. => false
  | _ => true

/-- Every act of a list is one of an operand's evaluation. -/
def Operands (acts : List (Act σ)) : Prop := ∀ a ∈ acts, operand a = true

theorem Operands.rootless {acts : List (Act σ)} (h : Operands acts) : Rootless acts := fun a mem => by
  have := h a mem
  cases a with
  | write _ _ w _ | through _ _ w _ => cases w <;> first | rfl | cases this
  | _ => first | rfl | cases this

theorem operands_nil : Operands ([] : List (Act σ)) := fun _ h => by cases h

theorem operands_append {xs ys : List (Act σ)} (h : Operands xs) (h' : Operands ys) : Operands (xs ++ ys) :=
  fun a mem => (List.mem_append.1 mem).elim (h a) (h' a)

theorem operands_cons {a : Act σ} {xs : List (Act σ)} (h : operand a = true) (h' : Operands xs) :
    Operands (a :: xs) :=
  fun b mem => (List.mem_cons.1 mem).elim (fun e => e ▸ h) (h' b)

theorem operands_one {a : Act σ} (h : operand a = true) : Operands [a] := operands_cons h operands_nil

theorem operands_flat {α : Type _} {l : List α} {f : α → List (Act σ)} (h : ∀ x ∈ l, Operands (f x)) :
    Operands (l.flatMap f) := by
  intro a mem
  obtain ⟨x, hx, mem⟩ := List.mem_flatMap.1 mem
  exact h x hx a mem

/-- Evaluating an argument may consume a whole binding. All other acts
leave the store alone and none place a root or end its scope. -/
def argumentAct : Act σ → Bool
  | .write _ [] .consumed _ => true
  | .write .. | .through .. => false
  | a => !rooting a

def ArgumentActs (acts : List (Act σ)) : Prop := ∀ a ∈ acts, argumentAct a = true

theorem ArgumentActs.rootless {acts : List (Act σ)} (h : ArgumentActs acts) : Rootless acts := by
  intro a mem
  have ok := h a mem
  cases a with
  | write _ path kind _ => cases path <;> cases kind <;> first | rfl | cases ok
  | _ => first | rfl | cases ok

theorem argument_nil : ArgumentActs ([] : List (Act σ)) := fun _ h => by cases h

theorem argument_append {xs ys : List (Act σ)} (h : ArgumentActs xs) (h' : ArgumentActs ys) :
    ArgumentActs (xs ++ ys) := fun a mem => (List.mem_append.mp mem).elim (h a) (h' a)

theorem argument_cons {a : Act σ} {xs : List (Act σ)} (h : argumentAct a = true) (h' : ArgumentActs xs) :
    ArgumentActs (a :: xs) := fun b mem => (List.mem_cons.mp mem).elim (fun e => e ▸ h) (h' b)

theorem argument_one {a : Act σ} (h : argumentAct a = true) : ArgumentActs [a] := argument_cons h argument_nil

/-- The only extent expressions produced by evaluation are differences of
endpoint names. An ordinary borrow has no extent. -/
def sourceShape : Act σ → Bool
  | .form _ _ _ _ extent => extent.isNone
  | .formRange _ _ _ _ _ _ (.sub (.name _) (.name _))
  | .slice _ _ _ _ _ _ _ (.sub (.name _) (.name _)) => true
  | .formRange .. | .slice .. | .arm .. => false
  | _ => true

def outsideEvaluation (a : Act σ) : Bool := rooting a || !sourceShape a

def Evaluated (acts : List (Act σ)) : Prop := ∀ a ∈ acts, outsideEvaluation a = false

theorem Evaluated.rootless {acts : List (Act σ)} (h : Evaluated acts) : Rootless acts := by
  intro a ha
  have eq := h a ha
  simp only [outsideEvaluation, Bool.or_eq_false_iff] at eq
  exact eq.1

theorem evaluated_nil : Evaluated ([] : List (Act σ)) := fun _ h => by cases h

theorem evaluated_append {xs ys : List (Act σ)} (h : Evaluated xs) (h' : Evaluated ys) : Evaluated (xs ++ ys) :=
  fun a mem => (List.mem_append.1 mem).elim (h a) (h' a)

theorem evaluated_cons {a : Act σ} {xs : List (Act σ)} (h : outsideEvaluation a = false) (h' : Evaluated xs) :
    Evaluated (a :: xs) :=
  fun b mem => (List.mem_cons.1 mem).elim (fun e => e ▸ h) (h' b)

theorem evaluated_one {a : Act σ} (h : outsideEvaluation a = false) : Evaluated [a] := evaluated_cons h evaluated_nil

theorem evaluated_flat {α : Type _} {l : List α} {f : α → List (Act σ)} (h : ∀ x ∈ l, Evaluated (f x)) :
    Evaluated (l.flatMap f) := by
  intro a mem
  obtain ⟨x, hx, mem⟩ := List.mem_flatMap.1 mem
  exact h x hx a mem

theorem reading_evaluated (q : PlaceAt) (name : String) : Gives (q.reading (σ := σ) name) fun a => outsideEvaluation a = false := by
  unfold PlaceAt.reading
  split
  · exact gives_some rfl
  · exact gives_map (gives_any _) fun _ _ => rfl

theorem writing_evaluated (q : PlaceAt) (v ver : String) :
    Gives (q.writing (σ := σ) v ver) fun a => outsideEvaluation a = false := by
  unfold PlaceAt.writing
  split
  · exact gives_some rfl
  · exact gives_map (gives_any _) fun _ _ => rfl

/-- What an act is that evaluating an expression's parts makes: one of an
argument, and of a shape a source writes. -/
def walked (a : Act σ) : Bool := argumentAct a && sourceShape a

def Walked (acts : List (Act σ)) : Prop := ∀ a ∈ acts, walked a = true

theorem Walked.arguments {acts : List (Act σ)} (h : Walked acts) : ArgumentActs acts := fun a mem =>
  (Bool.and_eq_true_iff.1 (h a mem)).1

theorem Walked.evaluated {acts : List (Act σ)} (h : Walked acts) : Evaluated acts := fun a mem => by
  unfold outsideEvaluation
  rw [h.arguments.rootless a mem, (Bool.and_eq_true_iff.1 (h a mem)).2]
  rfl

theorem walked_nil : Walked ([] : List (Act σ)) := fun _ h => by cases h

theorem walked_append {xs ys : List (Act σ)} (h : Walked xs) (h' : Walked ys) : Walked (xs ++ ys) :=
  fun a mem => (List.mem_append.1 mem).elim (h a) (h' a)

theorem walked_cons {a : Act σ} {xs : List (Act σ)} (h : walked a = true) (h' : Walked xs) : Walked (a :: xs) :=
  fun b mem => (List.mem_cons.1 mem).elim (fun e => e ▸ h) (h' b)

theorem walked_one {a : Act σ} (h : walked a = true) : Walked [a] := walked_cons h walked_nil

theorem reading_walked (q : PlaceAt) (name : String) : Gives (q.reading (σ := σ) name) fun a => walked a = true := by
  unfold PlaceAt.reading
  split
  · exact gives_some rfl
  · exact gives_map (gives_any _) fun _ _ => rfl

/-- What the acts of the walks within `fuel` are. -/
structure WalksGive (rd : ActReads σ) (fuel : Nat) (P : List (Act σ) → Prop) : Prop where
  atom : ∀ name a, Gives (atomActs rd name fuel a) fun x => P x.1
  run : ∀ name run e, Gives (runActs rd name fuel run e) fun x => P x.1
  measure : ∀ name p b how, Gives (measureActs rd name fuel p b how) P
  place : ∀ name p, Gives (placeActs rd name fuel p) fun x => P x.1
  steps : ∀ name j ss, Gives (stepsActs rd name fuel j ss) fun x => P x.1

theorem WalksGive.mono {rd : ActReads σ} {fuel : Nat} {P Q : List (Act σ) → Prop} (w : WalksGive rd fuel P)
    (give : ∀ acts, P acts → Q acts) : WalksGive rd fuel Q :=
  ⟨fun n a x h => give _ (w.atom n a x h), fun n r e x h => give _ (w.run n r e x h),
    fun n p b k x h => give _ (w.measure n p b k x h), fun n p x h => give _ (w.place n p x h),
    fun n j ss x h => give _ (w.steps n j ss x h)⟩

theorem walks_walked (rd : ActReads σ) : ∀ fuel, WalksGive rd fuel Walked
  | 0 => by
    refine ⟨fun _ _ => ?_, fun _ _ _ => ?_, fun _ _ _ _ => ?_, fun _ _ => ?_, fun _ _ _ => ?_⟩
    · unfold atomActs; exact gives_none
    · unfold runActs; exact gives_none
    · unfold measureActs; exact gives_none
    · unfold placeActs; exact gives_none
    · unfold stepsActs; exact gives_none
  | fuel + 1 => by
    have ih := walks_walked rd fuel
    refine ⟨fun name a => ?_, fun name run e => ?_, fun name p b how => ?_, fun name p => ?_, fun name j ss => ?_⟩
    · unfold atomActs
      split
      · split
        · exact gives_map (gives_any _) fun _ _ => walked_one rfl
        · exact gives_none
      · split
        · exact gives_map (ih.run _ _ _) fun _ h => h
        · refine gives_bind (ih.place _ _) fun ⟨_, _⟩ h => ?_
          refine gives_bind (gives_any _) fun _ _ => ?_
          dsimp only
          split
          · exact gives_bind (Q := fun a => walked a = true) (gives_some rfl) fun _ h' =>
              gives_some (walked_append h (walked_one h'))
          · exact gives_bind (Q := fun a => walked a = true) (gives_map (gives_any _) fun _ _ => rfl) fun _ h' =>
              gives_some (walked_append h (walked_one h'))
      · exact gives_none
      · refine gives_bind (ih.place _ _) fun ⟨_, _⟩ h => ?_
        dsimp only
        split
        · split
          · exact gives_some (walked_append h (walked_cons rfl (walked_one rfl)))
          · exact gives_none
        · exact gives_none
      · split
        · exact gives_map (ih.measure _ _ _ _) fun _ h => h
        · refine gives_bind (ih.place _ _) fun ⟨_, _⟩ h => ?_
          exact gives_bind (reading_walked _ name) fun _ h' => gives_some (walked_append h (walked_one h'))
      · exact gives_none
    · unfold runActs
      refine gives_bind (ih.place _ _) fun ⟨_, _⟩ ha => ?_
      refine gives_bind (ih.atom _ _) fun ⟨_, _⟩ hl => ?_
      refine gives_bind (ih.atom _ _) fun ⟨_, _⟩ hu => ?_
      refine gives_bind (gives_any _) fun _ _ => ?_
      refine gives_bind (gives_any _) fun _ _ => ?_
      have all : ∀ form : List (Act σ), Walked form → Walked (_ ++ form) := fun _ h' =>
        walked_append (walked_append (walked_append ha hl) hu) h'
      dsimp only
      split
      · exact gives_bind (Q := Walked) (gives_some (walked_one rfl)) fun form h' => gives_some (all form h')
      · split
        · exact gives_bind (Q := Walked) (gives_some (walked_one rfl)) fun form h' => gives_some (all form h')
        · exact gives_bind (Q := Walked)
            (gives_map (gives_any _) fun _ _ => walked_cons rfl (walked_one rfl)) fun form h' =>
              gives_some (all form h')
      · exact gives_bind (Q := Walked) gives_none fun form h' => gives_some (all form h')
    · cases how with
      | elements | entries =>
        unfold measureActs
        split
        · exact gives_map (ih.run _ _ _) fun _ h => walked_append h (walked_one rfl)
        · refine gives_bind (ih.place _ _) fun ⟨_, _⟩ h => ?_
          refine gives_bind (gives_any _) fun _ _ => ?_
          exact gives_bind (gives_any _) fun _ _ => gives_some (walked_append h (walked_one rfl))
      | _ =>
        unfold measureActs
        refine gives_bind (gives_any _) fun _ _ => ?_
        refine gives_bind (ih.place _ _) fun ⟨_, _⟩ h => ?_
        dsimp only
        split
        · exact gives_some (walked_append h (walked_one rfl))
        · exact gives_bind (gives_any _) fun _ _ => gives_some (walked_append h (walked_one rfl))
    · unfold placeActs
      split
      · refine gives_bind (gives_any _) fun _ _ => ?_
        dsimp only
        split
        · refine gives_bind (gives_any _) fun _ _ => ?_
          refine gives_bind (ih.run _ _ _) fun ⟨_, _⟩ h => ?_
          exact gives_bind (ih.steps _ _ _) fun ⟨_, _⟩ h' => gives_some (walked_append h h')
        · split
          · split
            · exact gives_map (ih.steps _ _ _) fun _ h => walked_cons rfl h
            · exact gives_map (ih.steps _ _ _) fun _ h => h
          · exact gives_some walked_nil
      · exact gives_none
    · cases ss with
      | nil => unfold stepsActs; exact gives_some walked_nil
      | cons s rest =>
        unfold stepsActs
        split
        · split
          · split
            · rename_i one two
              exact gives_some (walked_append (ih.atom _ _ _ one) (ih.steps _ _ _ _ two))
            · exact gives_none
          · split
            · exact gives_none
            · exact gives_none
            · exact gives_map (ih.steps _ _ _) fun _ h => h
        · exact gives_none

theorem walks_arguments (rd : ActReads σ) (fuel : Nat) : WalksGive rd fuel ArgumentActs :=
  (walks_walked rd fuel).mono fun _ => Walked.arguments

theorem Walked.operands {acts : List (Act σ)} (h : Walked acts) : Operands acts := fun a mem => by
  have ok := h.arguments a mem
  cases a with
  | write _ path kind _ => cases path <;> cases kind <;> first | rfl | cases ok
  | _ => first | rfl | cases ok

theorem walks_operands (rd : ActReads σ) (fuel : Nat) : WalksGive rd fuel Operands :=
  (walks_walked rd fuel).mono fun _ => Walked.operands

theorem walks_evaluated (rd : ActReads σ) (fuel : Nat) : WalksGive rd fuel Evaluated :=
  (walks_walked rd fuel).mono fun _ => Walked.evaluated

theorem walks_rootless (rd : ActReads σ) (fuel : Nat) : WalksGive rd fuel Rootless :=
  (walks_evaluated rd fuel).mono fun _ => Evaluated.rootless

theorem place_evaluated {rd : ActReads σ} {fuel : Nat} {name : String} {p : Tree} {acts : List (Act σ)} {q : PlaceAt}
    (h : placeActs rd name fuel p = some (acts, q)) : Evaluated acts :=
  (walks_evaluated rd fuel).place name p _ h

theorem atom_evaluated {rd : ActReads σ} {fuel : Nat} {name x : String} {a : Tree} {acts : List (Act σ)}
    (h : atomActs rd name fuel a = some (acts, x)) : Evaluated acts :=
  (walks_evaluated rd fuel).atom name a _ h

theorem target_evaluated {rd : ActReads σ} {fuel : Nat} {name v : String} {p : Tree} {acts : List (Act σ)}
    (h : targetActs rd fuel name v p = some acts) : Evaluated acts := by
  have : Gives (targetActs rd fuel name v p) Evaluated := by
    unfold targetActs
    refine gives_bind ((walks_evaluated rd fuel).place _ _) fun ⟨_, _⟩ h => ?_
    exact gives_bind (writing_evaluated _ v name) fun _ h' => gives_some (evaluated_append h (evaluated_one h'))
  exact this _ h

theorem expr_evaluated {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {rd : ActReads σ} {truth : σ.Ty}
    {fuel : Nat} {name x : String} {e : Tree} {acts : List (Act σ)}
    (h : exprActs prm sp src rd truth fuel name e = some (acts, x)) : Evaluated acts := by
  have walks := walks_evaluated rd fuel
  have operands : ∀ (as : List Tree),
      Gives ((as.zipIdx).mapM fun (a, i) => atomActs rd s!"{name} operand {i}" fuel a)
        fun parts => ∀ y ∈ parts, Evaluated y.1 := fun as => gives_mapM _ fun ⟨_, _⟩ _ => walks.atom _ _
  suffices Gives (exprActs prm sp src rd truth fuel name e) fun x => Evaluated x.1 from this _ h
  unfold exprActs
  dsimp only
  split
  · refine gives_bind (walks.atom _ _) fun ⟨_, _⟩ ha => ?_
    refine gives_bind (walks.atom _ _) fun ⟨_, _⟩ hb => ?_
    exact gives_bind (gives_any _) fun _ _ => gives_some (evaluated_append (evaluated_append ha hb) (evaluated_one rfl))
  · exact walks.atom _ _
  · exact gives_bind (operands _) fun _ h => gives_some (evaluated_append (evaluated_flat h) (evaluated_one rfl))
  · split
    · split
      · exact gives_none
      · refine gives_bind (operands _) fun _ h => ?_
        exact gives_bind (gives_any _) fun _ _ => gives_some (evaluated_append (evaluated_flat h) (evaluated_one rfl))
    · refine gives_bind (gives_any _) fun ⟨_, _⟩ _ => ?_
      dsimp only
      unfold exchangeActs
      refine gives_bind (walks.place _ _) fun ⟨_, _⟩ ha => ?_
      refine gives_bind (walks.place _ _) fun ⟨_, _⟩ hb => ?_
      refine gives_bind (gives_any _) fun _ _ => ?_
      refine gives_bind (reading_evaluated _ _) fun _ h1 => ?_
      refine gives_bind (reading_evaluated _ _) fun _ h2 => ?_
      refine gives_bind (writing_evaluated _ _ _) fun _ h3 => ?_
      refine gives_bind (writing_evaluated _ _ _) fun _ h4 => ?_
      exact gives_some (evaluated_append (evaluated_append ha hb)
        (evaluated_cons h1 (evaluated_cons h2 (evaluated_cons h3 (evaluated_cons h4 (evaluated_one rfl))))))
    · exact gives_bind (gives_any _) fun _ _ => gives_some (evaluated_one rfl)
    · refine gives_bind (operands _) fun _ h => ?_
      refine gives_bind (gives_any _) fun _ _ => ?_
      exact gives_bind (gives_any _) fun _ _ => gives_some (evaluated_append (evaluated_flat h) (evaluated_one rfl))
    · exact gives_none
  · exact gives_none

theorem place_rootless {rd : ActReads σ} {fuel : Nat} {name : String} {p : Tree} {acts : List (Act σ)} {q : PlaceAt}
    (h : placeActs rd name fuel p = some (acts, q)) : Rootless acts :=
  (walks_rootless rd fuel).place name p _ h

theorem atom_rootless {rd : ActReads σ} {fuel : Nat} {name x : String} {a : Tree} {acts : List (Act σ)}
    (h : atomActs rd name fuel a = some (acts, x)) : Rootless acts :=
  (walks_rootless rd fuel).atom name a _ h

theorem target_rootless {rd : ActReads σ} {fuel : Nat} {name v : String} {p : Tree} {acts : List (Act σ)}
    (h : targetActs rd fuel name v p = some acts) : Rootless acts :=
  (target_evaluated h).rootless

theorem expr_rootless {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {rd : ActReads σ} {truth : σ.Ty}
    {fuel : Nat} {name x : String} {e : Tree} {acts : List (Act σ)}
    (h : exprActs prm sp src rd truth fuel name e = some (acts, x)) : Rootless acts :=
  (expr_evaluated h).rootless

end Kernel.DescribeProof.Formed
