import Whitefoot.DescribeProof.Forms.Coded

/-!
# The acts of an evaluation let no root leave (part L8, #2000)

An expression, a place and a write's target give acts among which no root
leaves the state, so an edge that passes an invariant statement has them all in
the list that starts at its point (`Begins`).
-/

namespace Kernel.DescribeProof.Formed

variable {σ : StateSetting}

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

theorem plain_one {a : Act σ} (h : lets a = false) : Plain [a] := plain_cons h plain_nil

theorem plain_flat {α : Type _} {l : List α} {f : α → List (Act σ)} (h : ∀ x ∈ l, Plain (f x)) :
    Plain (l.flatMap f) := by
  intro a mem
  obtain ⟨x, hx, mem⟩ := List.mem_flatMap.1 mem
  exact h x hx a mem

theorem reading_plain (q : PlaceAt) (name : String) : Gives (q.reading (σ := σ) name) fun a => lets a = false := by
  unfold PlaceAt.reading
  split
  · exact gives_some rfl
  · exact gives_map (gives_any _) fun _ _ => rfl

theorem writing_plain (q : PlaceAt) (v ver : String) :
    Gives (q.writing (σ := σ) v ver) fun a => lets a = false := by
  unfold PlaceAt.writing
  split
  · exact gives_some rfl
  · exact gives_map (gives_any _) fun _ _ => rfl

/-- What the acts of the walks within `fuel` are. -/
structure WalksPlain (rd : ActReads σ) (fuel : Nat) : Prop where
  atom : ∀ name a, Gives (atomActs rd name fuel a) fun x => Plain x.1
  run : ∀ name run e, Gives (runActs rd name fuel run e) fun x => Plain x.1
  measure : ∀ name p b how, Gives (measureActs rd name fuel p b how) Plain
  place : ∀ name p, Gives (placeActs rd name fuel p) fun x => Plain x.1
  steps : ∀ name j ss, Gives (stepsActs rd name fuel j ss) fun x => Plain x.1

theorem walks_plain (rd : ActReads σ) : ∀ fuel, WalksPlain rd fuel
  | 0 => by
    refine ⟨fun _ _ => ?_, fun _ _ _ => ?_, fun _ _ _ _ => ?_, fun _ _ => ?_, fun _ _ _ => ?_⟩
    · unfold atomActs; exact gives_none
    · unfold runActs; exact gives_none
    · unfold measureActs; exact gives_none
    · unfold placeActs; exact gives_none
    · unfold stepsActs; exact gives_none
  | fuel + 1 => by
    have ih := walks_plain rd fuel
    refine ⟨fun name a => ?_, fun name run e => ?_, fun name p b how => ?_, fun name p => ?_, fun name j ss => ?_⟩
    · unfold atomActs
      split
      · split
        · exact gives_map (gives_any _) fun _ _ => plain_one rfl
        · exact gives_none
      · split
        · exact gives_map (ih.run ..) fun _ h => h
        · refine gives_bind (ih.place ..) fun ⟨as, q⟩ h => ?_
          refine gives_bind (gives_any _) fun ty _ => ?_
          refine gives_bind (Q := fun a => lets a = false) ?_ fun form h' => ?_
          · split
            · exact gives_some rfl
            · exact gives_map (gives_any _) fun _ _ => rfl
          · exact gives_some (plain_append h (plain_one h'))
      · exact gives_none
      · refine gives_bind (ih.place ..) fun ⟨as, q⟩ h => ?_
        dsimp only
        split
        · split
          · exact gives_some (plain_append h (plain_cons rfl (plain_one rfl)))
          · exact gives_none
        · exact gives_none
      · split
        · exact gives_map (ih.measure ..) fun _ h => h
        · refine gives_bind (ih.place ..) fun ⟨as, q⟩ h => ?_
          exact gives_bind (reading_plain q name) fun act h' => gives_some (plain_append h (plain_one h'))
      · exact gives_none
    · unfold runActs
      refine gives_bind (ih.place ..) fun ⟨as, q⟩ ha => ?_
      refine gives_bind (ih.atom ..) fun ⟨ls, lo⟩ hl => ?_
      refine gives_bind (ih.atom ..) fun ⟨us, hi⟩ hu => ?_
      refine gives_bind (gives_any _) fun ty _ => ?_
      refine gives_bind (gives_any _) fun src _ => ?_
      refine gives_bind (Q := fun a => lets a = false) ?_ fun form h' => ?_
      · split
        · exact gives_some rfl
        · exact gives_some rfl
        · exact gives_none
      · exact gives_some (plain_append (plain_append (plain_append ha hl) hu) (plain_one h'))
    · cases how with
      | elements =>
        unfold measureActs
        split
        · exact gives_map (ih.run ..) fun _ h => plain_append h (plain_one rfl)
        · refine gives_bind (ih.place ..) fun ⟨as, q⟩ h => ?_
          refine gives_bind (gives_any _) fun _ _ => ?_
          exact gives_bind (gives_any _) fun _ _ => gives_some (plain_append h (plain_one rfl))
      | _ =>
        unfold measureActs
        refine gives_bind (gives_any _) fun m _ => ?_
        refine gives_bind (ih.place ..) fun ⟨as, q⟩ h => ?_
        dsimp only
        split
        · exact gives_some (plain_append h (plain_one rfl))
        · exact gives_bind (gives_any _) fun _ _ => gives_some (plain_append h (plain_one rfl))
    · unfold placeActs
      split
      · refine gives_bind (gives_any _) fun r _ => ?_
        dsimp only
        split
        · refine gives_bind (gives_any _) fun _ _ => ?_
          refine gives_bind (ih.run ..) fun ⟨as, src⟩ h => ?_
          exact gives_bind (ih.steps ..) fun ⟨bs, path⟩ h' => gives_some (plain_append h h')
        · split
          · split
            · exact gives_map (ih.steps ..) fun _ h => plain_cons rfl h
            · exact gives_map (ih.steps ..) fun _ h => h
          · exact gives_some plain_nil
      · exact gives_none
    · cases ss with
      | nil => unfold stepsActs; exact gives_some plain_nil
      | cons s rest =>
        unfold stepsActs
        split
        · split
          · split
            · rename_i one two
              exact gives_some (plain_append (ih.atom _ _ _ one) (ih.steps _ _ _ _ two))
            · exact gives_none
          · split
            · exact gives_none
            · exact gives_none
            · exact gives_map (ih.steps ..) fun _ h => h
        · exact gives_none

theorem place_plain {rd : ActReads σ} {fuel : Nat} {name : String} {p : Tree} {acts : List (Act σ)} {q : PlaceAt}
    (h : placeActs rd name fuel p = some (acts, q)) : Plain acts :=
  (walks_plain rd fuel).place name p _ h

theorem atom_plain {rd : ActReads σ} {fuel : Nat} {name x : String} {a : Tree} {acts : List (Act σ)}
    (h : atomActs rd name fuel a = some (acts, x)) : Plain acts :=
  (walks_plain rd fuel).atom name a _ h

theorem target_plain {rd : ActReads σ} {fuel : Nat} {name v : String} {p : Tree} {acts : List (Act σ)}
    (h : targetActs rd fuel name v p = some acts) : Plain acts := by
  have : Gives (targetActs rd fuel name v p) Plain := by
    unfold targetActs
    refine gives_bind ((walks_plain rd fuel).place ..) fun ⟨as, q⟩ h => ?_
    exact gives_bind (writing_plain q v name) fun act h' => gives_some (plain_append h (plain_one h'))
  exact this _ h

theorem expr_plain {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {rd : ActReads σ} {truth : σ.Ty}
    {fuel : Nat} {name x : String} {e : Tree} {acts : List (Act σ)}
    (h : exprActs prm sp src rd truth fuel name e = some (acts, x)) : Plain acts := by
  have walks := walks_plain rd fuel
  have operands : ∀ (as : List Tree),
      Gives ((as.zipIdx).mapM fun (a, i) => atomActs rd s!"{name} operand {i}" fuel a)
        fun parts => ∀ y ∈ parts, Plain y.1 := fun as => gives_mapM _ fun (a, i) _ => walks.atom ..
  suffices Gives (exprActs prm sp src rd truth fuel name e) fun x => Plain x.1 from this _ h
  unfold exprActs
  dsimp only
  split
  · refine gives_bind (walks.atom ..) fun ⟨as, x⟩ ha => ?_
    refine gives_bind (walks.atom ..) fun ⟨bs, y⟩ hb => ?_
    exact gives_bind (gives_any _) fun ty _ => gives_some (plain_append (plain_append ha hb) (plain_one rfl))
  · exact walks.atom ..
  · exact gives_bind (operands _) fun parts h => gives_some (plain_append (plain_flat h) (plain_one rfl))
  · split
    · split
      · exact gives_none
      · refine gives_bind (operands _) fun parts h => ?_
        exact gives_bind (gives_any _) fun ty _ => gives_some (plain_append (plain_flat h) (plain_one rfl))
    · refine gives_bind (gives_any _) fun ⟨p, q⟩ _ => ?_
      dsimp only
      unfold exchangeActs
      refine gives_bind (walks.place ..) fun ⟨as, p⟩ ha => ?_
      refine gives_bind (walks.place ..) fun ⟨bs, q⟩ hb => ?_
      refine gives_bind (gives_any _) fun ty _ => ?_
      refine gives_bind (reading_plain p _) fun _ h1 => ?_
      refine gives_bind (reading_plain q _) fun _ h2 => ?_
      refine gives_bind (writing_plain p _ _) fun _ h3 => ?_
      refine gives_bind (writing_plain q _ _) fun _ h4 => ?_
      exact gives_some (plain_append (plain_append ha hb)
        (plain_cons h1 (plain_cons h2 (plain_cons h3 (plain_cons h4 (plain_one rfl))))))
    · exact gives_bind (gives_any _) fun ty _ => gives_some (plain_one rfl)
    · refine gives_bind (operands _) fun parts h => ?_
      refine gives_bind (gives_any _) fun ty _ => ?_
      exact gives_bind (gives_any _) fun values _ => gives_some (plain_append (plain_flat h) (plain_one rfl))
    · exact gives_none
  · exact gives_none

end Kernel.DescribeProof.Formed
