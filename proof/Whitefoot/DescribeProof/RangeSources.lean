module

public import Whitefoot.DescribeProof.Forms.Evaluating

/-!
# Where the reference a run is formed of comes from (part L8, #2162)

An act that forms a run of what another reference names, at a place the code
knows, names that reference as its parent. The walks that evaluate an argument
take the parent from a binding the code knows the place of, read whole before, or
from a run they formed before (`Sourced`, `call_sourced`).
-/

@[expose] public section


namespace Kernel.DescribeProof.Formed

variable {σ : StateSetting}

/-- One of the acts reads the whole of a binding `known` speaks of as `ref`, or
forms the run `ref`. -/
def Sources (known : String → Prop) (acts : List (Act σ)) (ref : String) : Prop :=
  (∃ r, Act.read ref r [] ∈ acts ∧ known r) ∨
    (∃ len root path ty sel e, Act.formRange ref len root path ty sel e ∈ acts) ∨
      ∃ len parent mode lo hi ty e, Act.slice ref len parent mode lo hi ty e ∈ acts

/-- Each run the acts form at a known place of what a reference names has that
reference from an act before. -/
def Sourced (known : String → Prop) (acts : List (Act σ)) : Prop :=
  ∀ first rest name len root path ty mode lo hi ref e,
    acts = first ++ .formRange name len root path ty (.interval mode lo hi (some ref)) e :: rest → Sources known first ref

/-- An act that forms a run at a known place of what a reference names. -/
def rangeParent? : Act σ → Option String
  | .formRange _ _ _ _ _ (.interval _ _ _ (some ref)) _ => some ref
  | _ => none

variable {known : String → Prop}

theorem Sources.mono {xs ys : List (Act σ)} {ref : String} (h : Sources known xs ref) (sub : ∀ a ∈ xs, a ∈ ys) :
    Sources known ys ref :=
  h.imp (fun ⟨r, mem, is⟩ => ⟨r, sub _ mem, is⟩) (.imp
    (fun ⟨len, root, path, ty, sel, e, mem⟩ => ⟨len, root, path, ty, sel, e, sub _ mem⟩)
    fun ⟨len, parent, mode, lo, hi, ty, e, mem⟩ => ⟨len, parent, mode, lo, hi, ty, e, sub _ mem⟩)

theorem sourced_nil : Sourced known ([] : List (Act σ)) := by
  intro first _ _ _ _ _ _ _ _ _ _ _ h
  cases first <;> cases h

theorem sourced_append {xs ys : List (Act σ)} (h : Sourced known xs) (h' : Sourced known ys) :
    Sourced known (xs ++ ys) := by
  intro first rest name len root path ty mode lo hi ref e eq
  rcases List.append_eq_append_iff.1 eq with ⟨more, e1, e2⟩ | ⟨more, e1, e2⟩
  · exact (h' _ _ _ _ _ _ _ _ _ _ _ _ e2).mono fun a mem => by rw [e1]; exact List.mem_append_right _ mem
  · cases more with
    | nil =>
      rw [List.append_nil] at e1
      have none_ := h' [] rest name len root path ty mode lo hi ref e e2.symm
      exact none_.mono fun a mem => by cases mem
    | cons act more =>
      rw [List.cons_append] at e2
      obtain ⟨e3, _⟩ := List.cons.inj e2
      subst e3
      exact h _ _ _ _ _ _ _ _ _ _ _ _ e1

theorem sourced_one {act : Act σ} (h : rangeParent? act = none) : Sourced known [act] := by
  intro first rest name len root path ty mode lo hi ref e eq
  exfalso
  cases first with
  | nil =>
    cases eq
    cases h
  | cons _ first => simp at eq

theorem sourced_cons {act : Act σ} {xs : List (Act σ)} (h : rangeParent? act = none) (h' : Sourced known xs) :
    Sourced known (act :: xs) := sourced_append (sourced_one h) h'

theorem sourced_flat {α : Type _} {l : List α} {f : α → List (Act σ)} (h : ∀ x ∈ l, Sourced known (f x)) :
    Sourced known (l.flatMap f) := by
  induction l with
  | nil => exact sourced_nil
  | cons x l ih =>
    rw [List.flatMap_cons]
    exact sourced_append (h x List.mem_cons_self) (ih fun y mem => h y (List.mem_cons_of_mem _ mem))

/-- A run formed after its parent. -/
theorem sourced_last {xs : List (Act σ)} {name len root : String} {path : SPath} {ty : σ.Ty} {mode : RangeMode}
    {lo hi : String} {parent : Option String} {e : Term} (h : Sourced known xs)
    (from_ : ∀ ref, parent = some ref → Sources known xs ref) :
    Sourced known (xs ++ [.formRange name len root path ty (.interval mode lo hi parent) e]) := by
  intro first rest name' len' root' path' ty' mode' lo' hi' ref e' eq
  rcases List.append_eq_append_iff.1 eq with ⟨more, e1, e2⟩ | ⟨more, e1, e2⟩
  · cases more with
    | nil =>
      rw [List.nil_append] at e2
      cases e2
      exact (from_ ref rfl).mono fun a mem => by rw [e1, List.append_nil]; exact mem
    | cons act more => simp at e2
  · cases more with
    | nil =>
      rw [List.nil_append] at e2
      cases e2
      exact (from_ ref rfl).mono fun a mem => by rw [e1, List.append_nil] at mem; exact mem
    | cons act more =>
      rw [List.cons_append] at e2
      obtain ⟨e3, _⟩ := List.cons.inj e2
      subst e3
      exact h _ _ _ _ _ _ _ _ _ _ _ _ e1

theorem reading_parentless (q : PlaceAt) (name : String) :
    Gives (q.reading (σ := σ) name) fun a => rangeParent? a = none := by
  unfold PlaceAt.reading
  split
  · exact gives_some rfl
  · exact gives_map (gives_any _) fun _ _ => rfl

theorem forming_parentless (q : PlaceAt) (name : String) (ty : σ.Ty) (how : Option (Tree × MeasureRead)) :
    Gives (q.forming (σ := σ) name ty how) fun a => rangeParent? a = none := by
  unfold PlaceAt.forming
  split
  · exact gives_some rfl
  · exact gives_map (gives_any _) fun _ _ => rfl

/-- Selecting entries forms no run at a known place. -/
theorem selecting_sourced (rd : ActReads σ) (name : String) (m set e : Tree) {as bs : List (Act σ)}
    (p q : PlaceAt) (h : Sourced known as) (h' : Sourced known bs) :
    Gives (selectingActs rd name m set e as p bs q) (Sourced known) := by
  unfold selectingActs
  refine gives_bind (gives_any _) fun _ _ => ?_
  refine gives_bind (gives_any _) fun _ _ => ?_
  refine gives_bind (forming_parentless _ _ _ _) fun _ one => ?_
  refine gives_bind (gives_any _) fun _ _ => ?_
  refine gives_bind (forming_parentless _ _ _ _) fun _ two => ?_
  refine gives_bind (gives_any _) fun _ _ => ?_
  exact gives_some (sourced_append (sourced_append (sourced_append h (sourced_one one))
    (sourced_append h' (sourced_one two))) (sourced_cons rfl (sourced_one rfl)))

/-- What a run is formed of at a known place is what its base is reached
through, where the code knows the place that names. -/
theorem source_through (rd : ActReads σ) (run : RunBorrow) (q : PlaceAt) (ty : σ.Ty) :
    Gives (runSource rd run q ty) fun s => s.place.isSome = true → ∀ ref, s.parent = some ref →
      q.through = some ref ∧ q.referent.isSome = true := by
  unfold runSource
  refine gives_bind (gives_any _) fun _ _ => ?_
  refine gives_bind (gives_any _) fun _ _ => ?_
  refine gives_bind (gives_any _) fun _ _ => ?_
  dsimp only
  split
  · refine gives_bind (gives_any _) fun _ _ => ?_
    refine gives_bind (Q := fun ref => q.through = some ref) (fun _ h => h) fun ref through =>
      gives_some fun at_ ref' is => ?_
    refine ⟨through.trans is, ?_⟩
    cases there : q.referent with
    | some _ => rfl
    | none => simp [there] at at_
  · split
    · exact gives_some fun _ _ is => by cases is
    · split
      · exact gives_some fun _ _ is => by cases is
      · exact gives_bind (gives_any _) fun _ _ => gives_some fun at_ => by cases at_

/-- What the acts of the walks within `fuel` are: runs with their parents, and a
place reached through a reference the code knows the place of has it from an act. -/
structure WalksSourced (rd : ActReads σ) (fuel : Nat) : Prop where
  atom : ∀ name a, Gives (atomActs rd name fuel a) fun x => Sourced (fun r => (rd.place r).isSome = true) x.1
  run : ∀ name run e, Gives (runActs rd name fuel run e) fun x => Sourced (fun r => (rd.place r).isSome = true) x.1 ∧
    Sources (fun r => (rd.place r).isSome = true) x.1 name
  measure : ∀ name p b how, Gives (measureActs rd name fuel p b how) (Sourced fun r => (rd.place r).isSome = true)
  place : ∀ name p, Gives (placeActs rd name fuel p) fun x => Sourced (fun r => (rd.place r).isSome = true) x.1 ∧
    ∀ ref, x.2.through = some ref → x.2.referent.isSome = true → Sources (fun r => (rd.place r).isSome = true) x.1 ref
  steps : ∀ name j ss, Gives (stepsActs rd name fuel j ss) fun x => Sourced (fun r => (rd.place r).isSome = true) x.1

theorem walks_sourced (rd : ActReads σ) : ∀ fuel, WalksSourced rd fuel
  | 0 => by
    refine ⟨fun _ _ => ?_, fun _ _ _ => ?_, fun _ _ _ _ => ?_, fun _ _ => ?_, fun _ _ _ => ?_⟩
    · unfold atomActs; exact gives_none
    · unfold runActs; exact gives_none
    · unfold measureActs; exact gives_none
    · unfold placeActs; exact gives_none
    · unfold stepsActs; exact gives_none
  | fuel + 1 => by
    have ih := walks_sourced rd fuel
    refine ⟨fun name a => ?_, fun name run e => ?_, fun name p b how => ?_, fun name p => ?_, fun name j ss => ?_⟩
    · unfold atomActs
      split
      · split
        · exact gives_map (gives_any _) fun _ _ => sourced_one rfl
        · exact gives_none
      · split
        · exact gives_map (ih.run _ _ _) fun _ h => h.1
        · split
          · refine gives_bind (ih.place _ _) fun ⟨_, _⟩ h => ?_
            refine gives_bind (ih.place _ _) fun ⟨_, _⟩ h' => ?_
            exact gives_bind (selecting_sourced _ _ _ _ _ _ _ h.1 h'.1) fun _ all => gives_some all
          · refine gives_bind (ih.place _ _) fun ⟨_, _⟩ h => ?_
            refine gives_bind (gives_any _) fun _ _ => ?_
            dsimp only
            split
            · rename_i d _
              refine gives_bind (gives_any _) fun ⟨_, _⟩ _ => ?_
              refine gives_bind (gives_any _) fun ⟨_, _⟩ _ => ?_
              exact gives_some (sourced_append h.1 (sourced_cons rfl (sourced_one (by cases d.selector <;> rfl))))
            · exact gives_bind (forming_parentless _ _ _ _) fun _ h' => gives_some (sourced_append h.1 (sourced_one h'))
      · exact gives_none
      · refine gives_bind (ih.place _ _) fun ⟨_, _⟩ h => ?_
        dsimp only
        split
        · split
          · exact gives_some (sourced_append h.1 (sourced_cons rfl (sourced_one rfl)))
          · exact gives_none
        · exact gives_none
      · split
        · exact gives_map (ih.measure _ _ _ _) fun _ h => h
        · refine gives_bind (ih.place _ _) fun ⟨_, _⟩ h => ?_
          exact gives_bind (reading_parentless _ name) fun _ h' => gives_some (sourced_append h.1 (sourced_one h'))
      · exact gives_none
    · unfold runActs
      refine gives_bind (ih.place _ _) fun ⟨as, q⟩ ha => ?_
      refine gives_bind (ih.atom _ _) fun ⟨ls, lo⟩ hl => ?_
      refine gives_bind (ih.atom _ _) fun ⟨us, hi⟩ hu => ?_
      refine gives_bind (gives_any _) fun ty _ => ?_
      refine gives_bind (source_through rd run q ty) fun ⟨place, kind, parent, below⟩ from_ => ?_
      have before : Sourced (fun r => (rd.place r).isSome = true) (as ++ ls ++ us) :=
        sourced_append (sourced_append ha.1 hl) hu
      dsimp only at from_ ⊢
      cases place with
      | some at_ =>
        obtain ⟨root, path⟩ := at_
        refine gives_bind (Q := fun form => form = [Act.formRange (σ := σ) name (name ++ " length") root path ty
          (.interval kind lo hi parent) (Term.sub (.name hi) (.name lo))]) (gives_some rfl) fun form h' => ?_
        subst h'
        refine gives_some ⟨sourced_last before fun ref is => ?_, .inr (.inl ⟨_, _, _, _, _, _,
          List.mem_append_right _ (List.mem_singleton_self _)⟩)⟩
        obtain ⟨through, there⟩ := from_ rfl ref is
        exact (ha.2 ref through there).mono fun a mem => List.mem_append_left _ (List.mem_append_left _ mem)
      | none =>
        cases parent with
        | none => exact gives_bind (Q := fun _ => False) gives_none fun _ h' => h'.elim
        | some parent =>
          dsimp only
          split
          · refine gives_bind (Q := fun form => form = [Act.slice (σ := σ) name (name ++ " length") parent kind lo hi ty
              (Term.sub (.name hi) (.name lo))]) (gives_some rfl) fun form h' => ?_
            subst h'
            exact gives_some ⟨sourced_append before (sourced_one rfl), .inr (.inr ⟨_, _, _, _, _, _, _,
              List.mem_append_right _ (List.mem_singleton_self _)⟩)⟩
          · refine gives_bind (Q := fun form => ∃ first len parent mode lo hi ty e, rangeParent? first = none ∧
                form = [first, Act.slice (σ := σ) name len parent mode lo hi ty e])
              (gives_map (gives_any _) fun _ _ => ⟨_, _, _, _, _, _, _, _, rfl, rfl⟩) fun form h' => ?_
            obtain ⟨first, len, parent, mode, lo, hi, ty', e', none_, rfl⟩ := h'
            exact gives_some ⟨sourced_append before (sourced_cons none_ (sourced_one rfl)), .inr (.inr ⟨_, _, _, _, _, _, _,
              List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))⟩)⟩
    · cases how with
      | elements | entries =>
        unfold measureActs
        split
        · exact gives_map (ih.run _ _ _) fun _ h => sourced_append h.1 (sourced_one rfl)
        · split
          · exact gives_map (ih.atom _ _) fun _ h => sourced_append h (sourced_one rfl)
          · refine gives_bind (ih.place _ _) fun ⟨_, _⟩ h => ?_
            refine gives_bind (gives_any _) fun _ _ => ?_
            exact gives_bind (gives_any _) fun _ _ => gives_some (sourced_append h.1 (sourced_one rfl))
      | _ =>
        unfold measureActs
        refine gives_bind (gives_any _) fun _ _ => ?_
        refine gives_bind (ih.place _ _) fun ⟨_, _⟩ h => ?_
        dsimp only
        split
        · exact gives_some (sourced_append h.1 (sourced_one rfl))
        · exact gives_bind (gives_any _) fun _ _ => gives_some (sourced_append h.1 (sourced_one rfl))
    · unfold placeActs
      split
      · refine gives_bind (gives_any _) fun r _ => ?_
        dsimp only
        split
        · refine gives_bind (gives_any _) fun _ _ => ?_
          refine gives_bind (ih.run _ _ _) fun ⟨_, _⟩ h => ?_
          refine gives_bind (ih.steps _ _ _) fun ⟨_, _⟩ h' => gives_some ⟨sourced_append h.1 h', fun ref is _ => ?_⟩
          have is : some _ = some ref := is
          cases is
          exact h.2.mono fun a mem => List.mem_append_left _ mem
        · split
          · split
            · refine gives_map (ih.steps _ _ _) fun ⟨_, _⟩ h => ⟨sourced_cons rfl h, fun ref is there => ?_⟩
              have is : some _ = some ref := is
              cases is
              exact .inl ⟨r, List.mem_cons_self, there⟩
            · exact gives_map (ih.steps _ _ _) fun ⟨_, _⟩ h => ⟨h, fun _ is => by cases is⟩
          · exact gives_some ⟨sourced_nil, fun _ is => by cases is⟩
      · exact gives_none
    · cases ss with
      | nil => unfold stepsActs; exact gives_some sourced_nil
      | cons s rest =>
        unfold stepsActs
        split
        · split
          · split
            · exact gives_none
            · split
              · rename_i one two
                exact gives_some (sourced_append (ih.atom _ _ _ one) (ih.steps _ _ _ _ two))
              · exact gives_none
          · split
            · exact gives_none
            · exact gives_none
            · exact gives_map (ih.steps _ _ _) fun _ h => h
        · exact gives_none

/-- So are the acts that evaluate a call's arguments. -/
theorem call_sourced {value : String → Tree → Option (List (Act σ) × String)}
    (each : ∀ name a, Gives (value name a) fun x => Sourced known x.1)
    {dc : DeclaredCall σ} {nm : String → String} {result site : String} {acts : List (Act σ)} {info : CallInfo σ}
    (h : callInfoBy value dc nm result site = some (acts, info)) : Sourced known acts := by
  unfold callInfoBy at h
  obtain ⟨parts, made, e⟩ := Option.map_eq_some_iff.1 h
  cases e
  exact sourced_flat (gives_mapM (P := fun y : String × List (Act σ) × String × Bool => Sourced known y.2.1) dc.args
    (fun x _ => gives_bind (gives_any _) fun _ _ => gives_bind (each _ _) fun _ h' => gives_some h') parts made)

end Kernel.DescribeProof.Formed
