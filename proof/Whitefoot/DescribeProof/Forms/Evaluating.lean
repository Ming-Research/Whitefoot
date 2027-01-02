module

public import Whitefoot.DescribeProof.Forms.Coded

/-!
# The acts of an evaluation keep the state's roots (part L8, #2000)

The acts of an expression, a place or a write's target neither change the set
of roots nor write a call's effects (`Rootless`). An edge that passes an
invariant statement has them all in the list that starts at its point (`Begins`), and
the arrival after them has each root where the one before them had it.
-/

@[expose] public section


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

/-- An operand reads, forms or constructs a value, or takes a whole root.
The first row of a part move reads its parts and ends the owner separately. -/
def eats : Act σ → Bool
  | .write _ path .consumed _ => path.isEmpty
  | .write .. | .through .. | .declare .. | .atomic .. | .leave _ | .binder .. | .branch .. | .arm ..
  | .constant .. => false
  | _ => true

/-- The acts are ones an operand has. -/
def Eating (acts : List (Act σ)) : Prop := ∀ a ∈ acts, eats a = true

theorem eating_nil : Eating ([] : List (Act σ)) := fun _ h => by cases h

theorem eating_append {xs ys : List (Act σ)} (h : Eating xs) (h' : Eating ys) : Eating (xs ++ ys) :=
  fun a mem => (List.mem_append.1 mem).elim (h a) (h' a)

theorem eating_cons {a : Act σ} {xs : List (Act σ)} (h : eats a = true) (h' : Eating xs) : Eating (a :: xs) :=
  fun b mem => (List.mem_cons.1 mem).elim (fun e => e ▸ h) (h' b)

theorem eating_one {a : Act σ} (h : eats a = true) : Eating [a] := eating_cons h eating_nil

theorem Eating.rootless {acts : List (Act σ)} (h : Eating acts) : Rootless acts := fun a mem => by
  have := h a mem
  cases a with
  | write _ _ w _ => cases w <;> first | rfl | cases this
  | _ => first | rfl | exact absurd this (by simp [eats])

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

theorem Gives.imp {α : Type _} {o : Option α} {P Q : α → Prop} (h : Gives o P) (rest : ∀ x, P x → Q x) : Gives o Q :=
  fun x e => rest x (h x e)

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

/-- The only extent expressions produced by evaluation are differences of
endpoint names, a captured descriptor extent or the length a key set has. An ordinary borrow has no extent. -/
def sourceShape : Act σ → Bool
  | .form _ _ _ _ extent => extent.isNone
  | .formRange _ _ _ _ _ _ (.name _)
  | .formRange _ _ _ _ _ _ (.sub (.name _) (.name _))
  | .slice _ _ _ _ _ _ _ (.sub (.name _) (.name _))
  | .entries _ _ _ _ _ (.name _) => true
  | .formRange .. | .slice .. | .entries .. | .arm .. => false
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

/-- An operand can consume a whole binding. It never replaces it with
another value. Only an exchange can do that in an expression. -/
def replaces : Act σ → Bool
  | .write _ [] .consumed _ => false
  | .write .. | .through .. => true
  | a => rooting a

/-- The walk of an operand has only the acts of one (`eats`), so it replaces no
binding, and has only the extents a
source form gives, so the two facts are shown by one pass over the walks. -/
def outsideOperand (a : Act σ) : Bool := !eats a || !sourceShape a

def OperandActs (acts : List (Act σ)) : Prop := ∀ a ∈ acts, outsideOperand a = false

theorem OperandActs.eating {acts : List (Act σ)} (h : OperandActs acts) : Eating acts := by
  intro a mem
  have ok := h a mem
  simp only [outsideOperand, Bool.or_eq_false_iff, Bool.not_eq_false'] at ok
  exact ok.1

theorem OperandActs.kept {acts : List (Act σ)} (h : OperandActs acts) : ∀ a ∈ acts, replaces a = false := by
  intro a mem
  have ok := h.eating a mem
  cases a with
  | write _ path kind _ =>
    cases path <;> cases kind <;> (first | rfl | cases ok)
  | _ => first | rfl | cases ok

theorem OperandActs.rootless {acts : List (Act σ)} (h : OperandActs acts) : Rootless acts := by
  intro a mem
  have ok := h.kept a mem
  cases a with
  | write _ path kind _ =>
    cases path <;> cases kind <;> (first | rfl | cases ok)
  | through _ _ _ _ => cases ok
  | _ => exact ok

theorem OperandActs.evaluated {acts : List (Act σ)} (h : OperandActs acts) : Evaluated acts := by
  intro a mem
  have ok := h a mem
  simp only [outsideOperand, Bool.or_eq_false_iff] at ok
  simp only [outsideEvaluation, Bool.or_eq_false_iff]
  exact ⟨h.rootless a mem, ok.2⟩

theorem operand_nil : OperandActs ([] : List (Act σ)) := fun _ h => by cases h

theorem operand_append {xs ys : List (Act σ)} (h : OperandActs xs) (h' : OperandActs ys) : OperandActs (xs ++ ys) :=
  fun a mem => (List.mem_append.1 mem).elim (h a) (h' a)

theorem operand_cons {a : Act σ} {xs : List (Act σ)} (h : outsideOperand a = false) (h' : OperandActs xs) :
    OperandActs (a :: xs) :=
  fun b mem => (List.mem_cons.1 mem).elim (fun e => e ▸ h) (h' b)

theorem operand_one {a : Act σ} (h : outsideOperand a = false) : OperandActs [a] := operand_cons h operand_nil

theorem operand_flat {α : Type _} {l : List α} {f : α → List (Act σ)} (h : ∀ x ∈ l, OperandActs (f x)) :
    OperandActs (l.flatMap f) := by
  intro a mem
  obtain ⟨x, hx, mem⟩ := List.mem_flatMap.1 mem
  exact h x hx a mem

theorem reading_operand (q : PlaceAt) (name : String) : Gives (q.reading (σ := σ) name) fun a => outsideOperand a = false := by
  unfold PlaceAt.reading
  split
  · exact gives_some rfl
  · exact gives_map (gives_any _) fun _ _ => rfl

/-- Whether an act is one of an atom's, a place's or a run's evaluation. Of
these the move of a whole binding alone changes the store [OWN-1]. An
evaluation forms a reference to a place without asking its extent, a run by
the difference of its endpoints or an observed extent, and the entries a key set selects by a number
it has read. -/
def argumentAct : Act σ → Bool
  | .own .. | .lit .. | .read .. | .readThrough .. | .measureAt .. | .measureThrough .. | .lengthOf .. | .form _ _ _ _ none
  | .formRange _ _ _ _ _ _ (.name _)
  | .formRange _ _ _ _ _ _ (.sub (.name _) (.name _)) | .slice _ _ _ _ _ _ _ (.sub (.name _) (.name _))
  | .refPart .. | .entries _ _ _ _ _ (.name _) | .write _ [] .consumed _ => true
  | _ => false

/-- The acts are all of an evaluation. -/
def ArgumentActs (acts : List (Act σ)) : Prop := ∀ a ∈ acts, argumentAct a = true

theorem argument_nil : ArgumentActs ([] : List (Act σ)) := fun _ h => by cases h

theorem argument_append {xs ys : List (Act σ)} (h : ArgumentActs xs) (h' : ArgumentActs ys) : ArgumentActs (xs ++ ys) :=
  fun a mem => (List.mem_append.1 mem).elim (h a) (h' a)

theorem argument_cons {a : Act σ} {xs : List (Act σ)} (h : argumentAct a = true) (h' : ArgumentActs xs) :
    ArgumentActs (a :: xs) :=
  fun b mem => (List.mem_cons.1 mem).elim (fun e => e ▸ h) (h' b)

theorem argument_one {a : Act σ} (h : argumentAct a = true) : ArgumentActs [a] := argument_cons h argument_nil

theorem ArgumentActs.operands {acts : List (Act σ)} (h : ArgumentActs acts) : OperandActs acts := fun a mem => by
  have is := h a mem
  unfold argumentAct at is
  split at is <;> first | rfl | cases is

theorem ArgumentActs.rootless {acts : List (Act σ)} (h : ArgumentActs acts) : Rootless acts := h.operands.rootless

/-- An evaluation gives no payload step an enum or a variant. -/
theorem ArgumentActs.quiet {acts : List (Act σ)} (h : ArgumentActs acts) (base : PathBase) :
    ∀ a ∈ acts, a.opensPayload base = false := fun a mem => by
  have is := h a mem
  cases a <;> first | rfl | cases is

theorem reading_argument (q : PlaceAt) (name : String) :
    Gives (q.reading (σ := σ) name) fun a => argumentAct a = true := by
  unfold PlaceAt.reading
  split
  · exact gives_some rfl
  · exact gives_map (gives_any _) fun _ _ => rfl

theorem forming_argument (q : PlaceAt) (name : String) (ty : σ.Ty) (how : Option (Tree × MeasureRead)) :
    Gives (q.forming (σ := σ) name ty how) fun a => argumentAct a = true := by
  unfold PlaceAt.forming
  split
  · exact gives_some rfl
  · exact gives_map (gives_any _) fun _ _ => rfl

theorem selecting_argument (rd : ActReads σ) (name : String) (m set e : Tree) {as bs : List (Act σ)}
    (p q : PlaceAt) (h : ArgumentActs as) (h' : ArgumentActs bs) :
    Gives (selectingActs rd name m set e as p bs q) ArgumentActs := by
  unfold selectingActs
  refine gives_bind (gives_any _) fun _ _ => ?_
  refine gives_bind (gives_any _) fun _ _ => ?_
  refine gives_bind (forming_argument _ _ _ _) fun _ one => ?_
  refine gives_bind (gives_any _) fun _ _ => ?_
  refine gives_bind (forming_argument _ _ _ _) fun _ two => ?_
  refine gives_bind (gives_any _) fun _ _ => ?_
  exact gives_some (argument_append (argument_append (argument_append h (argument_one one))
    (argument_append h' (argument_one two))) (argument_cons rfl (argument_one rfl)))

/-- The acts of the walks within `fuel` evaluate. -/
structure ArgumentWalks (rd : ActReads σ) (fuel : Nat) : Prop where
  atom : ∀ name a, Gives (atomActs rd name fuel a) fun x => ArgumentActs x.1
  run : ∀ name run e, Gives (runActs rd name fuel run e) fun x => ArgumentActs x.1
  measure : ∀ name p b how, Gives (measureActs rd name fuel p b how) ArgumentActs
  place : ∀ name p, Gives (placeActs rd name fuel p) fun x => ArgumentActs x.1
  steps : ∀ name j ss, Gives (stepsActs rd name fuel j ss) fun x => ArgumentActs x.1

theorem argument_walks (rd : ActReads σ) : ∀ fuel, ArgumentWalks rd fuel
  | 0 => by
    refine ⟨fun _ _ => ?_, fun _ _ _ => ?_, fun _ _ _ _ => ?_, fun _ _ => ?_, fun _ _ _ => ?_⟩
    · unfold atomActs; exact gives_none
    · unfold runActs; exact gives_none
    · unfold measureActs; exact gives_none
    · unfold placeActs; exact gives_none
    · unfold stepsActs; exact gives_none
  | fuel + 1 => by
    have ih := argument_walks rd fuel
    refine ⟨fun name a => ?_, fun name run e => ?_, fun name p b how => ?_, fun name p => ?_, fun name j ss => ?_⟩
    · unfold atomActs
      split
      · split
        · exact gives_map (gives_any _) fun _ _ => argument_one rfl
        · exact gives_none
      · split
        · exact gives_map (ih.run _ _ _) fun _ h => h
        · split
          · refine gives_bind (ih.place _ _) fun ⟨_, _⟩ h => ?_
            refine gives_bind (ih.place _ _) fun ⟨_, _⟩ h' => ?_
            exact gives_bind (selecting_argument _ _ _ _ _ _ _ h h') fun _ all => gives_some all
          refine gives_bind (ih.place _ _) fun ⟨_, _⟩ h => ?_
          refine gives_bind (gives_any _) fun _ _ => ?_
          dsimp only
          split
          · refine gives_bind (gives_any _) fun ⟨_, _⟩ _ => ?_
            refine gives_bind (gives_any _) fun ⟨_, _⟩ _ => ?_
            exact gives_some (argument_append h (argument_cons rfl (argument_one rfl)))
          · exact gives_bind (forming_argument _ _ _ _) fun _ h' => gives_some (argument_append h (argument_one h'))
      · exact gives_none
      · refine gives_bind (ih.place _ _) fun ⟨_, _⟩ h => ?_
        dsimp only
        split
        · split
          · exact gives_some (argument_append h (argument_cons rfl (argument_one rfl)))
          · exact gives_none
        · exact gives_none
      · split
        · exact gives_map (ih.measure _ _ _ _) fun _ h => h
        · refine gives_bind (ih.place _ _) fun ⟨_, _⟩ h => ?_
          exact gives_bind (reading_argument _ name) fun _ h' => gives_some (argument_append h (argument_one h'))
      · exact gives_none
    · unfold runActs
      refine gives_bind (ih.place _ _) fun ⟨_, _⟩ ha => ?_
      refine gives_bind (ih.atom _ _) fun ⟨_, _⟩ hl => ?_
      refine gives_bind (ih.atom _ _) fun ⟨_, _⟩ hu => ?_
      refine gives_bind (gives_any _) fun _ _ => ?_
      refine gives_bind (gives_any _) fun _ _ => ?_
      have all : ∀ form : List (Act σ), ArgumentActs form → ArgumentActs (_ ++ form) := fun _ h' =>
        argument_append (argument_append (argument_append ha hl) hu) h'
      dsimp only
      split
      · exact gives_bind (Q := ArgumentActs) (gives_some (argument_one rfl)) fun form h' => gives_some (all form h')
      · split
        · exact gives_bind (Q := ArgumentActs) (gives_some (argument_one rfl)) fun form h' => gives_some (all form h')
        · exact gives_bind (Q := ArgumentActs)
            (gives_map (gives_any _) fun _ _ => argument_cons rfl (argument_one rfl)) fun form h' => gives_some (all form h')
      · exact gives_bind (Q := ArgumentActs) gives_none fun form h' => gives_some (all form h')
    · cases how with
      | elements | entries =>
        unfold measureActs
        split
        · exact gives_map (ih.run _ _ _) fun _ h => argument_append h (argument_one rfl)
        · refine gives_bind (ih.place _ _) fun ⟨_, _⟩ h => ?_
          refine gives_bind (gives_any _) fun _ _ => ?_
          exact gives_bind (gives_any _) fun _ _ => gives_some (argument_append h (argument_one rfl))
      | _ =>
        unfold measureActs
        refine gives_bind (gives_any _) fun _ _ => ?_
        refine gives_bind (ih.place _ _) fun ⟨_, _⟩ h => ?_
        dsimp only
        split
        · exact gives_some (argument_append h (argument_one rfl))
        · exact gives_bind (gives_any _) fun _ _ => gives_some (argument_append h (argument_one rfl))
    · unfold placeActs
      split
      · refine gives_bind (gives_any _) fun _ _ => ?_
        dsimp only
        split
        · refine gives_bind (gives_any _) fun ⟨_, _⟩ _ => ?_
          refine gives_bind (gives_any _) fun _ _ => ?_
          refine gives_bind (ih.run _ _ _) fun ⟨_, _⟩ h => ?_
          exact gives_bind (ih.steps _ _ _) fun ⟨_, _⟩ h' => gives_some (argument_append h h')
        · split
          · split
            · exact gives_map (ih.steps _ _ _) fun _ h => argument_cons rfl h
            · exact gives_map (ih.steps _ _ _) fun _ h => h
          · exact gives_some argument_nil
      · exact gives_none
    · cases ss with
      | nil => unfold stepsActs; exact gives_some argument_nil
      | cons s rest =>
        unfold stepsActs
        split
        · split
          · split
            · exact gives_none
            split
            · rename_i one two
              exact gives_some (argument_append (ih.atom _ _ _ one) (ih.steps _ _ _ _ two))
            · exact gives_none
          · split
            · exact gives_none
            · exact gives_none
            · exact gives_map (ih.steps _ _ _) fun _ h => h
        · exact gives_none

/-- What the acts of the walks within `fuel` are. -/
structure OperandWalks (rd : ActReads σ) (fuel : Nat) : Prop where
  atom : ∀ name a, Gives (atomActs rd name fuel a) fun x => OperandActs x.1
  run : ∀ name run e, Gives (runActs rd name fuel run e) fun x => OperandActs x.1
  measure : ∀ name p b how, Gives (measureActs rd name fuel p b how) OperandActs
  place : ∀ name p, Gives (placeActs rd name fuel p) fun x => OperandActs x.1
  steps : ∀ name j ss, Gives (stepsActs rd name fuel j ss) fun x => OperandActs x.1

theorem operand_walks (rd : ActReads σ) (fuel : Nat) : OperandWalks rd fuel := by
  have h := argument_walks rd fuel
  exact ⟨fun name a x hx => (h.atom name a x hx).operands,
    fun name run e x hx => (h.run name run e x hx).operands,
    fun name p b how x hx => (h.measure name p b how x hx).operands,
    fun name p x hx => (h.place name p x hx).operands,
    fun name j ss x hx => (h.steps name j ss x hx).operands⟩

theorem expr_operands {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {rd : ActReads σ} {truth : σ.Ty}
    {fuel : Nat} {name x : String} {e : Tree} {acts : List (Act σ)}
    (ordinary : ∀ ck, e.kids = [.node "call" ck] → resolveCall prm src (.node "call" ck) ≠ .exchange)
    (h : exprActs prm sp src rd truth fuel name e = some (acts, x)) : OperandActs acts := by
  have walks := operand_walks rd fuel
  have operands : ∀ (as : List Tree),
      Gives ((as.zipIdx).mapM fun (a, i) => atomActs rd s!"{name} operand {i}" fuel a)
        fun parts => ∀ y ∈ parts, OperandActs y.1 := fun as => gives_mapM _ fun ⟨_, _⟩ _ => walks.atom _ _
  suffices Gives (exprActs prm sp src rd truth fuel name e) fun x => OperandActs x.1 from this _ h
  unfold exprActs
  dsimp only
  split
  · refine gives_bind (walks.atom _ _) fun ⟨_, _⟩ ha => ?_
    refine gives_bind (walks.atom _ _) fun ⟨_, _⟩ hb => ?_
    exact gives_bind (gives_any _) fun _ _ => gives_some (operand_append (operand_append ha hb) (operand_one rfl))
  · exact walks.atom _ _
  · exact gives_bind (operands _) fun _ h => gives_some (operand_append (operand_flat h) (operand_one rfl))
  · next ck kids =>
    split
    · split
      · exact gives_none
      · refine gives_bind (operands _) fun _ h => ?_
        exact gives_bind (gives_any _) fun _ _ => gives_some (operand_append (operand_flat h) (operand_one rfl))
    · exact (ordinary ck kids (by assumption)).elim
    · exact gives_bind (gives_any _) fun _ _ => gives_some (operand_one rfl)
    · refine gives_bind (operands _) fun _ h => ?_
      refine gives_bind (gives_any _) fun _ _ => ?_
      exact gives_bind (gives_any _) fun _ _ => gives_some (operand_append (operand_flat h) (operand_one rfl))
    · exact gives_none
  · exact gives_none

/-- The walks within `fuel` have only the acts of an operand. -/
structure WalksEat (rd : ActReads σ) (fuel : Nat) : Prop where
  atom : ∀ name a, Gives (atomActs rd name fuel a) fun x => Eating x.1
  run : ∀ name run e, Gives (runActs rd name fuel run e) fun x => Eating x.1
  measure : ∀ name p b how, Gives (measureActs rd name fuel p b how) Eating
  place : ∀ name p, Gives (placeActs rd name fuel p) fun x => Eating x.1
  steps : ∀ name j ss, Gives (stepsActs rd name fuel j ss) fun x => Eating x.1

theorem walks_eat (rd : ActReads σ) (fuel : Nat) : WalksEat rd fuel := by
  have h := operand_walks rd fuel
  exact ⟨fun name a x hx => (h.atom name a x hx).eating,
    fun name run e x hx => (h.run name run e x hx).eating,
    fun name p b how x hx => (h.measure name p b how x hx).eating,
    fun name p x hx => (h.place name p x hx).eating,
    fun name j ss x hx => (h.steps name j ss x hx).eating⟩

theorem atom_eats {rd : ActReads σ} {fuel : Nat} {name x : String} {a : Tree} {acts : List (Act σ)}
    (h : atomActs rd name fuel a = some (acts, x)) : Eating acts :=
  (walks_eat rd fuel).atom name a _ h

/-- The walks within `fuel` keep the state's roots. -/
structure WalksRootless (rd : ActReads σ) (fuel : Nat) : Prop where
  atom : ∀ name a, Gives (atomActs rd name fuel a) fun x => Rootless x.1
  run : ∀ name run e, Gives (runActs rd name fuel run e) fun x => Rootless x.1
  measure : ∀ name p b how, Gives (measureActs rd name fuel p b how) Rootless
  place : ∀ name p, Gives (placeActs rd name fuel p) fun x => Rootless x.1
  steps : ∀ name j ss, Gives (stepsActs rd name fuel j ss) fun x => Rootless x.1

theorem walks_rootless (rd : ActReads σ) (fuel : Nat) : WalksRootless rd fuel := by
  have h := operand_walks rd fuel
  exact ⟨fun name a x hx => (h.atom name a x hx).rootless,
    fun name run e x hx => (h.run name run e x hx).rootless,
    fun name p b how x hx => (h.measure name p b how x hx).rootless,
    fun name p x hx => (h.place name p x hx).rootless,
    fun name j ss x hx => (h.steps name j ss x hx).rootless⟩

/-- The walks within `fuel` also have only the extents a source form gives. -/
structure WalksEvaluated (rd : ActReads σ) (fuel : Nat) : Prop where
  atom : ∀ name a, Gives (atomActs rd name fuel a) fun x => Evaluated x.1
  run : ∀ name run e, Gives (runActs rd name fuel run e) fun x => Evaluated x.1
  measure : ∀ name p b how, Gives (measureActs rd name fuel p b how) Evaluated
  place : ∀ name p, Gives (placeActs rd name fuel p) fun x => Evaluated x.1
  steps : ∀ name j ss, Gives (stepsActs rd name fuel j ss) fun x => Evaluated x.1

theorem walks_evaluated (rd : ActReads σ) (fuel : Nat) : WalksEvaluated rd fuel := by
  have h := operand_walks rd fuel
  exact ⟨fun name a x hx => (h.atom name a x hx).evaluated,
    fun name run e x hx => (h.run name run e x hx).evaluated,
    fun name p b how x hx => (h.measure name p b how x hx).evaluated,
    fun name p x hx => (h.place name p x hx).evaluated,
    fun name j ss x hx => (h.steps name j ss x hx).evaluated⟩

theorem place_evaluated {rd : ActReads σ} {fuel : Nat} {name : String} {p : Tree} {acts : List (Act σ)} {q : PlaceAt}
    (h : placeActs rd name fuel p = some (acts, q)) : Evaluated acts :=
  (walks_evaluated rd fuel).place name p _ h

theorem atom_operands {rd : ActReads σ} {fuel : Nat} {name x : String} {a : Tree} {acts : List (Act σ)}
    (h : atomActs rd name fuel a = some (acts, x)) : OperandActs acts :=
  (operand_walks rd fuel).atom name a _ h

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
  by_cases exchange : ∃ ck, e.kids = [.node "call" ck] ∧ resolveCall prm src (.node "call" ck) = .exchange
  · obtain ⟨ck, kids, exchanged⟩ := exchange
    suffices Gives (exprActs prm sp src rd truth fuel name e) fun x => Evaluated x.1 from this _ h
    simp only [exprActs, kids, exchanged]
    refine gives_bind (gives_any _) fun ⟨_, _⟩ _ => ?_
    dsimp only
    unfold exchangeActs
    refine gives_bind ((walks_evaluated rd fuel).place _ _) fun ⟨_, _⟩ ha => ?_
    refine gives_bind ((walks_evaluated rd fuel).place _ _) fun ⟨_, _⟩ hb => ?_
    refine gives_bind (gives_any _) fun _ _ => ?_
    refine gives_bind (reading_evaluated _ _) fun _ h1 => ?_
    refine gives_bind (reading_evaluated _ _) fun _ h2 => ?_
    refine gives_bind (writing_evaluated _ _ _) fun _ h3 => ?_
    refine gives_bind (writing_evaluated _ _ _) fun _ h4 => ?_
    exact gives_some (evaluated_append (evaluated_append ha hb)
      (evaluated_cons h1 (evaluated_cons h2 (evaluated_cons h3 (evaluated_cons h4 (evaluated_one rfl))))))
  · exact (expr_operands (fun ck kids ex => exchange ⟨ck, kids, ex⟩) h).evaluated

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

/-- The name of the value an act of an evaluation gives. -/
def valueName? : Act σ → Option String
  | .lit name .. | .read name .. | .readThrough name .. | .measureAt name .. | .measureThrough name ..
  | .lengthOf name .. | .form name .. | .formRange name .. | .refPart name .. | .slice name ..
  | .entries name .. => some name
  | _ => none

/-- One of the acts gives the value `x`. -/
def GivesValue (acts : List (Act σ)) (x : String) : Prop :=
  ∃ before act since, acts = before ++ act :: since ∧ valueName? act = some x

theorem gives_last {acts : List (Act σ)} {act : Act σ} {x : String} (h : valueName? act = some x) :
    GivesValue (acts ++ [act]) x := ⟨acts, act, [], rfl, h⟩

theorem GivesValue.after {acts : List (Act σ)} {x : String} (h : GivesValue acts x) (first : List (Act σ)) :
    GivesValue (first ++ acts) x := by
  obtain ⟨before, act, since, rfl, is⟩ := h
  exact ⟨first ++ before, act, since, (List.append_assoc _ _ _).symm, is⟩

theorem GivesValue.before {acts : List (Act σ)} {x : String} (h : GivesValue acts x) (last : List (Act σ)) :
    GivesValue (acts ++ last) x := by
  obtain ⟨before, act, since, rfl, is⟩ := h
  exact ⟨before, act, since ++ last, by simp, is⟩

theorem gives_flat {α : Type _} {l : List α} {f : α → List (Act σ)} {x : String} {a : α} (mem : a ∈ l)
    (h : GivesValue (f a) x) : GivesValue (l.flatMap f) x := by
  induction l with
  | nil => cases mem
  | cons b l ih =>
    rw [List.flatMap_cons]
    rcases List.mem_cons.1 mem with rfl | mem
    · exact h.before _
    · exact (ih mem).after _

/-- The acts that form a run give the value its reference is. -/
theorem run_gives (rd : ActReads σ) (fuel : Nat) (name : String) (run : RunBorrow) (e : Tree) :
    Gives (runActs rd name fuel run e) fun x => GivesValue x.1 name := by
  cases fuel with
  | zero => unfold runActs; exact gives_none
  | succ fuel =>
    unfold runActs
    refine gives_bind (gives_any _) fun ⟨_, _⟩ _ => ?_
    refine gives_bind (gives_any _) fun ⟨_, _⟩ _ => ?_
    refine gives_bind (gives_any _) fun ⟨_, _⟩ _ => ?_
    refine gives_bind (gives_any _) fun _ _ => ?_
    refine gives_bind (gives_any _) fun _ _ => ?_
    dsimp only
    split
    · exact gives_bind (Q := fun form => GivesValue form name) (gives_some (gives_last (acts := []) rfl))
        fun form h => gives_some (h.after _)
    · split
      · exact gives_bind (Q := fun form => GivesValue form name) (gives_some (gives_last (acts := []) rfl))
          fun form h => gives_some (h.after _)
      · exact gives_bind (Q := fun form => GivesValue form name)
          (gives_map (gives_any _) fun _ _ => gives_last (acts := [_]) rfl) fun form h => gives_some (h.after _)
    · exact gives_bind (Q := fun form => GivesValue form name) gives_none fun form h => gives_some (h.after _)

theorem measure_gives (rd : ActReads σ) (fuel : Nat) (name : String) (p b : Tree) (how : MeasureRead) :
    Gives (measureActs rd name fuel p b how) fun x => GivesValue x name := by
  cases fuel with
  | zero => unfold measureActs; exact gives_none
  | succ fuel =>
    cases how with
    | elements | entries =>
      unfold measureActs
      split
      · exact gives_map (gives_any _) fun _ _ => gives_last rfl
      · refine gives_bind (gives_any _) fun ⟨_, _⟩ _ => ?_
        refine gives_bind (gives_any _) fun _ _ => ?_
        exact gives_bind (gives_any _) fun _ _ => gives_some (gives_last rfl)
    | _ =>
      unfold measureActs
      refine gives_bind (gives_any _) fun _ _ => ?_
      refine gives_bind (gives_any _) fun ⟨_, _⟩ _ => ?_
      dsimp only
      split
      · exact gives_some (gives_last rfl)
      · exact gives_bind (gives_any _) fun _ _ => gives_some (gives_last rfl)

theorem reading_gives (q : PlaceAt) (name : String) :
    Gives (q.reading (σ := σ) name) fun a => valueName? a = some name := by
  unfold PlaceAt.reading
  split
  · exact gives_some rfl
  · exact gives_map (gives_any _) fun _ _ => rfl

theorem forming_gives (q : PlaceAt) (name : String) (ty : σ.Ty) (how : Option (Tree × MeasureRead)) :
    Gives (q.forming (σ := σ) name ty how) fun a => valueName? a = some name := by
  unfold PlaceAt.forming
  split
  · exact gives_some rfl
  · exact gives_map (gives_any _) fun _ _ => rfl

/-- The acts that select entries end in the one that gives the reference to them. -/
theorem selecting_gives (rd : ActReads σ) (name : String) (m set e : Tree) (as bs : List (Act σ)) (p q : PlaceAt) :
    Gives (selectingActs rd name m set e as p bs q) fun x => GivesValue x name := by
  unfold selectingActs
  refine gives_bind (gives_any _) fun _ _ => ?_
  refine gives_bind (gives_any _) fun _ _ => ?_
  refine gives_bind (gives_any _) fun _ _ => ?_
  refine gives_bind (gives_any _) fun _ _ => ?_
  refine gives_bind (gives_any _) fun _ _ => ?_
  refine gives_bind (gives_any _) fun _ _ => ?_
  exact gives_some (GivesValue.after (gives_last (acts := [_]) rfl) _)

/-- The acts that evaluate an atom give the value it is. -/
theorem atom_gives (rd : ActReads σ) (fuel : Nat) (name : String) (a : Tree) :
    Gives (atomActs rd name fuel a) fun x => GivesValue x.1 x.2 := by
  cases fuel with
  | zero => unfold atomActs; exact gives_none
  | succ fuel =>
    unfold atomActs
    split
    · split
      · exact gives_map (gives_any _) fun _ _ => gives_last (acts := []) rfl
      · exact gives_none
    · split
      · exact gives_map (run_gives _ _ _ _ _) fun ⟨_, _⟩ h => h
      · split
        · refine gives_bind (gives_any _) fun ⟨_, _⟩ _ => ?_
          refine gives_bind (gives_any _) fun ⟨_, _⟩ _ => ?_
          exact gives_bind (selecting_gives _ _ _ _ _ _ _ _ _) fun _ h => gives_some h
        · refine gives_bind (gives_any _) fun ⟨_, _⟩ _ => ?_
          refine gives_bind (gives_any _) fun _ _ => ?_
          dsimp only
          split
          · refine gives_bind (gives_any _) fun ⟨_, _⟩ _ => ?_
            refine gives_bind (gives_any _) fun ⟨_, _⟩ _ => ?_
            exact gives_some (GivesValue.after ⟨[_], _, [], rfl, rfl⟩ _)
          · exact gives_bind (forming_gives _ _ _ _) fun _ h => gives_some (gives_last h)
    · exact gives_none
    · refine gives_bind (gives_any _) fun ⟨_, _⟩ _ => ?_
      dsimp only
      split
      · split
        · exact gives_some ⟨_, _, [_], rfl, rfl⟩
        · exact gives_none
      · exact gives_none
    · split
      · exact gives_map (measure_gives _ _ _ _ _ _) fun _ h => h
      · refine gives_bind (gives_any _) fun ⟨_, _⟩ _ => ?_
        exact gives_bind (reading_gives _ name) fun _ h => gives_some (gives_last h)
    · exact gives_none

/-- The evaluation `value` of an argument is by acts of an evaluation, one of
which gives the value. -/
def EvaluatesArguments (value : String → Tree → Option (List (Act σ) × String)) : Prop :=
  ∀ name a, Gives (value name a) fun x => ArgumentActs x.1 ∧ GivesValue x.1 x.2

theorem atoms_evaluate (rd : ActReads σ) (fuel : Nat) : EvaluatesArguments fun name a => atomActs rd name fuel a :=
  fun name a x h => ⟨(argument_walks rd fuel).atom name a x h, atom_gives rd fuel name a x h⟩

/-- So is that of an in-place update's arguments, the first a read of the
target. -/
theorem update_evaluates {rd : ActReads σ} {fuel : Nat} {acts : List (Act σ)} {take : Act σ} {old : String}
    (h : ArgumentActs acts) (is : argumentAct take = true) (named : valueName? take = some old) :
    EvaluatesArguments fun name a => if name == old then some (acts ++ [take], old) else atomActs rd name fuel a := by
  intro name a
  dsimp only
  split
  · exact gives_some ⟨argument_append h (argument_one is), gives_last named⟩
  · exact atoms_evaluate rd fuel name a

theorem argument_flat {α : Type _} {l : List α} {f : α → List (Act σ)} (h : ∀ x ∈ l, ArgumentActs (f x)) :
    ArgumentActs (l.flatMap f) := by
  intro a mem
  obtain ⟨x, hx, mem⟩ := List.mem_flatMap.1 mem
  exact h x hx a mem

/-- A call's arguments are evaluated by acts of an evaluation, one of which
gives each reference it is passed. -/
theorem call_evaluates {value : String → Tree → Option (List (Act σ) × String)} (each : EvaluatesArguments value)
    {dc : DeclaredCall σ} {nm : String → String} {result site : String} {acts : List (Act σ)} {info : CallInfo σ}
    (h : callInfoBy value dc nm result site = some (acts, info)) :
    ArgumentActs acts ∧ ∀ x r, (x, r) ∈ info.refs → GivesValue acts r := by
  unfold callInfoBy at h
  obtain ⟨parts, made, e⟩ := Option.map_eq_some_iff.1 h
  cases e
  have all := gives_mapM
    (P := fun y : String × List (Act σ) × String × Bool => ArgumentActs y.2.1 ∧ GivesValue y.2.1 y.2.2.1) dc.args
    (fun x _ => gives_bind (gives_any _) fun _ _ => gives_bind (each _ _) fun _ h' => gives_some h') parts made
  refine ⟨argument_flat fun y mem => (all y mem).1, fun x r mem => ?_⟩
  obtain ⟨⟨n, as, v, b⟩, memp, is⟩ := List.mem_filterMap.1 mem
  cases b with
  | false => simp at is
  | true =>
    obtain ⟨rfl, rfl⟩ : n = x ∧ v = r := by simpa using is
    exact gives_flat (f := fun y : String × List (Act σ) × String × Bool => y.2.1) memp (all _ memp).2

end Kernel.DescribeProof.Formed

namespace Kernel

namespace DescribeProof

open StateProof.ValueActs StateProof.Extend

namespace BindingKeys

variable {σ : StateSetting}

private theorem rooted_fold {α : Type} {g : State σ → α → State σ} (each : ∀ s x, Rooted s (g s x)) :
    ∀ (xs : List α) (s : State σ), Rooted s (xs.foldl g s)
  | [], s => .refl s
  | x :: xs, s => (each s x).trans (rooted_fold each xs (g s x))

private theorem write_rooted (st : State σ) {act : Act σ} (changes : act.quiet = false)
    (kept : Formed.rooting act = false) : Rooted st (st.perform act) := by
  cases act with
  | write =>
    rw [State.perform, State.write]
    split
    · split
      · exact (addNode_rooted _ _ _ _).trans (setRoot_rooted _ _ _)
      · exact .refl _
    · exact .refl _
  | through =>
    rw [State.perform, State.writeThrough]
    refine rooted_fold (fun s x => ?_) _ _
    obtain ⟨t, i⟩ := x
    dsimp only
    split
    · split
      · exact ((addNode_rooted _ _ _ _).trans (addNode_rooted _ _ _ _)).trans (setRoot_rooted _ _ _)
      · exact .refl _
    · exact .refl _
  | _ => simp [Act.quiet, Formed.rooting] at changes kept

theorem formal_after (laws : StateLaws σ) (r : String) : ∀ {acts : List (Act σ)} {st : State σ},
    st.WellFormed = true → st.actsFormed acts = true → Formed.Rootless acts →
    (st.applyAll acts).formal? r = st.formal? r
  | [], _, _, _, _ => rfl
  | act :: acts, st, wf, formed, roots => by
    simp only [State.actsFormed, Bool.and_eq_true] at formed
    have tail : Formed.Rootless acts := fun x mem => roots x (List.mem_cons_of_mem _ mem)
    have next := (perform_wf transfersExtend laws wf formed.1).2
    refine (formal_after laws r next formed.2 tail).trans ?_
    cases quiet : act.quiet with
    | true => exact (perform_quiet laws (wellFormed_iff.1 wf) act formed.1 quiet).1.formal? r
    | false =>
      have kept := write_rooted st quiet (roots act List.mem_cons_self)
      unfold State.formal?
      rw [kept.known, kept.names]

end BindingKeys

end DescribeProof

end Kernel
