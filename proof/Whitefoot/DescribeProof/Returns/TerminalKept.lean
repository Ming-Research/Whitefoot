module

public import Whitefoot.DescribeProof.ReferentVersions.Cuts
public import Whitefoot.DescribeProof.ReferencesSelect.Leads
public import Whitefoot.DescribeProof.WaysKept.Walks
public import Whitefoot.StateProof.CallAttributed

/-!
# What a row still writes after the store around a place has changed

A call may change the length of a window on the way to a place, or what other slots
of it hold. A whole row entry then need not stand as it did: an interval may reach past
the new length. The one part of it that the place lies in is still observed, where the
values above the place have the tags and sizes they had and the slots on the way are
still selected (`terminal_kept`). So a place a row writes in the one store is
attributed to that row in the other (`attributed_kept`).
-/

@[expose] public section


namespace Kernel.DescribeProof.Returns

open StateProof StateProof.Writes StateProof.Growing StateProof.CallWrites StateProof.RowPlaces _root_.Kernel.WaysKept
open ReferencesSelect (typeStep_of_part tagsIn_below)

variable {σ : StateSetting} {idx : String → Option Int} {G : σ.Ty → SRowSelection → Prop}

/-- A type whose values are windows with their words beside their slots, as the parts of
a window that a row names are selected in one. -/
def Windowed (σ : StateSetting) (t : σ.Ty) : Prop :=
  (σ.element t).isSome = true ∧ σ.slotsPath t = [Layout.slots] ∧ RegionReads.WordsBesideSlots σ t

/-- What a page, a segment, an interval or a part of a window is selected in. Under `A`,
which says that the observation starts at a type with a cell type, the cells give a page
or a segment the slots the setting gives it (`RegionReads.SlotsAlike`). -/
def Grouped (A : Prop) {T : Type} (tc : TypeCells T) (placeTy : σ.Ty → Option T) (idx : String → Option Int)
    (t : σ.Ty) (sel : SRowSelection) : Prop :=
  Windowed σ t ∧ ((∃ lo hi, sel = .interval lo hi) ∨ (∃ w, sel = .window w) ∨ ∃ b u, (A → placeTy t = some b) ∧
    RegionReads.SlotsAlike σ tc (RegionReads.Shaped tc) b t u ∧
      ((∃ x, ∃ z : Nat, sel = .page x ∧ idx x = some (z : Int)) ∨ tc.segmented b = true))

/-- The types an observation goes through, each group of slots being selected as `G` says. -/
inductive Sequenced (σ : StateSetting) (G : σ.Ty → SRowSelection → Prop) : σ.Ty → ObservationPath → Prop
  | nil (t : σ.Ty) : Sequenced σ G t []
  | field {t u : σ.Ty} {f : String} {i : Nat} {o : ObservationPath} : σ.field t f = some (i, u) →
      Sequenced σ G u o → Sequenced σ G t (.field f :: o)
  | payload {t u : σ.Ty} {vn f : String} {i : Nat} {o : ObservationPath} : σ.payloadField t vn f = some (i, u) →
      Sequenced σ G u o → Sequenced σ G t (.payload vn f :: o)
  | index {t u : σ.Ty} {z : Int} {o : ObservationPath} : σ.element t = some u →
      Sequenced σ G u o → Sequenced σ G t (.index z :: o)
  | group {t u : σ.Ty} {sel : SRowSelection} {o : ObservationPath} : σ.element t = some u → G t sel →
      Sequenced σ G u o → Sequenced σ G t (.group sel :: o)

/-- The same of an observation of what a parameter holds: through a range it is said
below the range's own elements. -/
def Stepped (σ : StateSetting) (G : σ.Ty → SRowSelection → Prop) (range : Bool) (ty : σ.Ty) (o : ObservationPath) : Prop :=
  (range = false → Sequenced σ G ty o) ∧
    (range = true → ∀ s rest el, o = s :: rest → σ.element ty = some el → Sequenced σ G el rest)

theorem sequenced_of_seen {A : Prop} {T : Type} {tc : TypeCells T} {placeTy : σ.Ty → Option T} {val : Valuation}
    (within : StepsWithin σ tc placeTy) {t : σ.Ty} {o : ObservationPath} {ts : List (StepR T)}
    (seen : RegionReads.Seen σ tc (RegionReads.Shaped tc) idx val t o ts) :
    ∀ {b : T}, (A → placeTy t = some b) → RegionReads.PathTyped tc b ts →
      o.length = ts.length → (∀ m, ObservationStep.measure m ∉ o) → Sequenced σ (Grouped A tc placeTy idx) t o := by
  have last : ∀ {s : ObservationStep} {o : ObservationPath} {x : StepR T}, (s :: o).length = [x].length → o = [] :=
    fun h => List.eq_nil_of_length_eq_zero (Nat.succ.inj h)
  induction seen with
  | cut t o =>
    intro _ _ _ len _
    obtain rfl : o = [] := List.eq_nil_of_length_eq_zero len
    exact .nil t
  | @field t u f i o ts hf _ ih =>
    intro b known typed len plain
    cases typed with
    | field _ none_ variants part rest =>
      refine .field hf (ih (fun here => ?_) rest (Nat.succ.inj len) fun m h => plain m (List.mem_cons_of_mem _ h))
      obtain ⟨v, next, _, how⟩ := within t b (some 0) [i] u (known here) (.field f i u hf)
      rcases how with ⟨j, eq, _, at_⟩ | ⟨k, eq, _⟩
      · obtain rfl := (List.cons.inj eq).1
        have got := at_ (.agg false 0 .nil) rfl rfl
        simp only [partTy, variants] at got
        rw [next, ← got, part]
      · cases eq
    | many _ _ _ base => cases base
  | @payload t u vn f vs v i o ts hv hi hf _ ih =>
    intro b known typed len plain
    cases typed with
    | @payload _ _ _ _ fs _ _ none_ variants part rest =>
      refine .payload hf (ih (fun here => ?_) rest (Nat.succ.inj len) fun m h => plain m (List.mem_cons_of_mem _ h))
      obtain ⟨c, next, _, how⟩ := within t b (some v) [i] u (known here) (.payload vn f vs i u hv hf rfl hi)
      rcases how with ⟨j, eq, _, at_⟩ | ⟨k, eq, _⟩
      · obtain rfl := (List.cons.inj eq).1
        have got := at_ (.agg false v .nil) rfl rfl
        unfold partTy at got
        cases listed : tc.variants b with
        | nil => rw [listed] at variants; cases variants
        | cons x xs =>
          rw [listed] at variants
          simp only [listed, variants, Option.getD_some] at got
          rw [next, ← got, part]
      · cases eq
    | many _ _ _ base => cases base
  | @index t u b' s z o ts _ _ alike _ ih =>
    intro b known typed len plain
    cases typed with
    | index _ elem _ rest =>
      refine .index alike.element (ih (fun here => ?_) rest (Nat.succ.inj len) fun m h =>
        plain m (List.mem_cons_of_mem _ h))
      obtain ⟨c, next, _, how⟩ := within t b' none _ u (known here) (.slot 0 u alike.element)
      rcases how with ⟨_, _, none_, _⟩ | ⟨_, _, elem'⟩
      · rw [elem] at none_; cases none_
      · rw [next, ← elem', elem]
    | many _ elem _ _ =>
      obtain rfl := last len
      exact .index alike.element (.nil _)
  | measure => exact fun _ _ _ plain => absurd List.mem_cons_self (plain _)
  | interval _ _ _ alike =>
    intro _ _ _ len _
    obtain rfl := last len
    exact .group alike.element ⟨⟨by rw [alike.element]; rfl, alike.sequence, alike.layout⟩, .inl ⟨_, _, rfl⟩⟩ (.nil _)
  | page _ at_ alike =>
    intro b known typed len _
    obtain rfl := last len
    cases typed with
    | many _ _ _ base =>
      obtain rfl := Option.some.inj base
      exact .group alike.element ⟨⟨by rw [alike.element]; rfl, alike.sequence, alike.layout⟩,
        .inr (.inr ⟨_, _, known, alike, .inl ⟨_, _, rfl, at_⟩⟩)⟩ (.nil _)
  | segment seg _ alike =>
    intro b known typed len _
    obtain rfl := last len
    cases typed with
    | many _ _ _ base =>
      obtain rfl := Option.some.inj base
      exact .group alike.element ⟨⟨by rw [alike.element]; rfl, alike.sequence, alike.layout⟩,
        .inr (.inr ⟨_, _, known, alike, .inr seg⟩)⟩ (.nil _)
  | window _ alike =>
    intro _ _ _ len _
    obtain rfl := last len
    exact .group alike.element ⟨⟨by rw [alike.element]; rfl, alike.sequence, alike.layout⟩, .inr (.inl ⟨_, rfl⟩)⟩ (.nil _)

/-- A slot above or at `r` that a page or a segment of the observation names in `a` is
named by it in `b`, where it names slots there. -/
def GroupsAbove (σ : StateSetting) (G : σ.Ty → SRowSelection → Prop) (idx : String → Option Int) (o : ObservationPath) (ty : σ.Ty) (a b : Owned)
    (r : Path) : Prop :=
  ∀ (u : Path) (el : σ.Ty) (c d : Owned) (sel : SRowSelection) (ks : List Nat) (k : Nat),
    TypeLeads σ (tagsIn a) ty u el → a.at? u = some c → b.at? u = some d → .group sel ∈ o → G el sel →
      (∀ lo hi, sel ≠ .interval lo hi) → σ.rowSlots el c sel idx = some ks → k ∈ ks →
        (u ++ σ.toRelSetting.slotPath el k) <+: r → ∀ ks', σ.rowSlots el d sel idx = some ks' → k ∈ ks'

/-- A part that ends an observation is among others, at the same path. -/
def Shows (parts : List ObservedPart) (x : ObservedPart) : Prop := ∃ y ∈ parts, y.support = false ∧ y.path = x.path

theorem groups_below {s : ObservationStep} {o : ObservationPath} {a b c d : Owned} {ty el : σ.Ty} {t r : Path}
    (groups : GroupsAbove σ G idx (s :: o) ty a b (t ++ r)) (step : TypeStep σ (tagsIn a []) ty t el)
    (here : a.at? t = some c) (there : b.at? t = some d) : GroupsAbove σ G idx o el c d r := by
  intro u el' c' d' sel ks k leads at1 at2 mem window plain slots named pre
  refine groups (t ++ u) el' c' d' sel ks k (.cons t u el el' step (by rw [tagsIn_below here]; exact leads)) ?_ ?_
    (List.mem_cons_of_mem _ mem) window plain slots named ?_
  · rw [rel_at?_append, here, Option.bind_some]
    exact at1
  · rw [rel_at?_append, there, Option.bind_some]
    exact at2
  · rw [List.append_assoc]
    exact (List.prefix_append_right_inj t).2 pre

/-- The rest of an observation below a step, where the step reaches the same part. -/
private theorem child_kept {o : ObservationPath} {base q r : Path} {el : σ.Ty} {a b : Owned} {x : ObservedPart}
    (plain : ∀ m, ObservationStep.measure m ∉ o) (heads : HeadsAbove a b r)
    (mem : x ∈ observePath σ idx o (base ++ q) el (a.at? q) false) (terminal : x.support = false)
    (under : x.path <+: base ++ r)
    (next : ∀ c d r', r = q ++ r' → a.at? q = some c → b.at? q = some d →
      x ∈ observePath σ idx o (base ++ q) el (some c) false → x.path <+: (base ++ q) ++ r' →
        (∀ y ∈ observePath σ idx o (base ++ q) el (some d) false, y.typed = true) →
        Shows (observePath σ idx o (base ++ q) el (some d) false) x)
    (good : ∀ y ∈ observePath σ idx o (base ++ q) el (b.at? q) false, y.typed = true) :
    Shows (observePath σ idx o (base ++ q) el (b.at? q) false) x := by
  obtain ⟨t, path, _, _, whole⟩ := observe_terminal idx o _ _ _ plain x mem terminal
  cases o with
  | nil =>
    rw [observe_nil, List.mem_singleton] at mem
    rw [observe_nil]
    exact ⟨_, List.mem_singleton.2 rfl, rfl, by rw [mem]⟩
  | cons s o =>
    have tne : t ≠ [] := fun e => by cases whole e
    rw [path, List.append_assoc] at under
    obtain ⟨l, split⟩ := (List.prefix_append_right_inj base).1 under
    have eq : r = q ++ (t ++ l) := by rw [← split, List.append_assoc]
    have head := heads q ⟨t ++ l, eq.symm⟩ fun e => by
      rw [eq] at e
      exact tne (List.append_eq_nil_iff.1 (List.self_eq_append_right.1 e)).1
    cases here : a.at? q with
    | none =>
      have gone : (b.at? q).map (fun w => (w.tag?, w.partCount)) = none := by
        refine Eq.trans head ?_
        show (a.at? q).map (fun w => (w.tag?, w.partCount)) = none
        rw [here]
        rfl
      rw [Option.map_eq_none_iff.1 gone]
      rw [here] at mem
      exact ⟨x, mem, terminal, rfl⟩
    | some c =>
      obtain ⟨d, there, _, _⟩ := headIn_some head here
      rw [here] at mem
      rw [there] at good ⊢
      refine next c d (t ++ l) eq here there mem ?_ good
      rw [path, ← List.append_assoc]
      exact List.prefix_append _ _

/-- A part that ends an observation at or above the end of a path is observed in the
later content where the path is kept and the later observation is typed. -/
theorem terminal_kept : ∀ (o : ObservationPath) (base : Path) (ty : σ.Ty) (a b : Owned) (r : Path),
    (∀ m, ObservationStep.measure m ∉ o) → .every ∉ o → HeadsAbove a b r → SlotsAbove σ ty a b r →
    GroupsAbove σ G idx o ty a b r → Sequenced σ G ty o → ∀ x ∈ observePath σ idx o base ty (some a) false, x.support = false →
      x.path <+: base ++ r → (∀ y ∈ observePath σ idx o base ty (some b) false, y.typed = true) →
        Shows (observePath σ idx o base ty (some b) false) x
  | [], base, ty, a, b, r, _, _, _, _, _, _, x, hx, _, _, _ => by
    rw [observe_nil, List.mem_singleton] at hx
    rw [observe_nil]
    exact ⟨_, List.mem_singleton.2 rfl, rfl, by rw [hx]⟩
  | s :: o, base, ty, a, b, r, plain, each, heads, slots, groups, seq, x, hx, terminal, under, good => by
    have plain' : ∀ m, ObservationStep.measure m ∉ o := fun m h => plain m (List.mem_cons_of_mem _ h)
    have each' : .every ∉ o := fun h => each (List.mem_cons_of_mem _ h)
    have no : ∀ y : ObservedPart, y.support = true → x = y → False := by
      intro y hy he
      rw [he, hy] at terminal
      cases terminal
    have rne : r ≠ [] := by
      obtain ⟨t, path, _, _, whole⟩ := observe_terminal idx (s :: o) _ _ _ plain x hx terminal
      intro e
      rw [e, path, List.append_nil] at under
      have len := under.length_le
      rw [List.length_append] at len
      have empty : t = [] := List.eq_nil_of_length_eq_zero (by omega)
      cases whole empty
    have tag : b.tag? = a.tag? := by
      obtain ⟨b', same, tag, _⟩ := headIn_some (heads [] List.nil_prefix rne.symm) (at_nil a)
      obtain rfl : b = b' := Option.some.inj ((at_nil b).symm.trans same)
      exact tag
    have below : ∀ (q : Path) (el : σ.Ty), TypeStep σ (tagsIn a []) ty q el → Sequenced σ G el o →
        x ∈ observePath σ idx o (base ++ q) el (a.at? q) false →
          (∀ y ∈ observePath σ idx o (base ++ q) el (b.at? q) false, y.typed = true) →
          Shows (observePath σ idx o (base ++ q) el (b.at? q) false) x := by
      intro q el step next mem good
      refine child_kept plain' heads mem terminal under (fun c d r' eq here there mem' under' good' => ?_) good
      subst eq
      exact terminal_kept o _ el c d r' plain' each' (heads_below heads here there) (slots_below slots step here there)
        (groups_below groups step here there) next x mem' terminal under' good'
    have slotUnder : ∀ (k : Nat) (el : σ.Ty),
        x ∈ observePath σ idx o (base ++ σ.toRelSetting.slotPath ty k) el (a.at? (σ.toRelSetting.slotPath ty k)) false →
          σ.toRelSetting.slotPath ty k <+: r := fun k el mem =>
      (List.prefix_append_right_inj base).1 ((observe_prefix idx _ _ _ _ x mem).trans under)
    have index : ∀ z, (∀ el, σ.element ty = some el → Sequenced σ G el o) →
        x ∈ observePath σ idx (.index z :: o) base ty (some a) false →
        (∀ y ∈ observePath σ idx (.index z :: o) base ty (some b) false, y.typed = true) →
        Shows (observePath σ idx (.index z :: o) base ty (some b) false) x := by
      intro z next hy good
      cases he : σ.element ty with
      | none =>
        rw [step_index_none idx z o base ty _ _ he, List.mem_singleton] at hy
        exact (no _ rfl hy).elim
      | some el =>
        rw [observe_index idx z o base ty el a he] at hy
        rcases List.mem_append.1 hy with h | h
        · exact (no x (layoutWords_marks base ty a (.slot z) x h).2 rfl).elim
        · cases hk : σ.slot ty a z with
          | none =>
            rw [hk] at h
            exact (no _ rfl (List.mem_singleton.1 h)).elim
          | some k =>
            rw [hk] at h
            rcases List.mem_cons.1 h with h | h
            · exact (no _ rfl h).elim
            · have later := slots [] ty a b z k (.nil _ _) (at_nil a) (at_nil b) (by rw [he]; rfl) hk
                (by rw [List.nil_append]; exact slotUnder k el h)
              have sub : ∀ y ∈ observePath σ idx o (base ++ σ.toRelSetting.slotPath ty k) el
                  (b.at? (σ.toRelSetting.slotPath ty k)) false,
                  y ∈ observePath σ idx (.index z :: o) base ty (some b) false := by
                intro y hy
                rw [observe_index idx z o base ty el b he, later]
                exact List.mem_append_right _ (List.mem_cons_of_mem _ hy)
              obtain ⟨y, hy, sup, path⟩ := below _ el (.slot k el he) (next el he) h fun y hy => good y (sub y hy)
              exact ⟨y, sub y hy, sup, path⟩
    cases s with
    | missing =>
      rw [observe_missing, List.mem_singleton] at hx
      exact (no _ rfl hx).elim
    | field f =>
      cases hf : σ.field ty f with
      | none =>
        rw [step_field_none idx f o base ty _ _ hf, List.mem_singleton] at hx
        exact (no _ rfl hx).elim
      | some e =>
        rw [observe_field idx f o base ty e.2 e.1 _ hf] at hx
        obtain ⟨y, hy, sup, path⟩ := below [e.1] e.2 (.field f e.1 e.2 hf) (by
          cases seq with
          | field hf' rest =>
            obtain rfl := Option.some.inj (hf.symm.trans hf')
            exact rest) hx (fun y hy => good y (by
              rw [observe_field idx f o base ty e.2 e.1 _ hf]
              exact hy))
        refine ⟨y, ?_, sup, path⟩
        rw [observe_field idx f o base ty e.2 e.1 _ hf]
        exact hy
    | payload u f =>
      cases hv : σ.variants ty with
      | none =>
        rw [step_payload, hv] at hx
        exact (no _ rfl (List.mem_singleton.1 hx)).elim
      | some vs =>
        cases hf : σ.payloadField ty u f with
        | none =>
          rw [step_payload, hv, hf] at hx
          exact (no _ rfl (List.mem_singleton.1 hx)).elim
        | some e =>
          rw [observe_payload idx u f o base ty e.2 e.1 vs _ hv hf] at hx
          rcases List.mem_cons.1 hx with h | h
          · exact (no _ rfl h).elim
          · split at h
            · next hc =>
              have hc' : (a.tag?.isSome && indexIn u vs == a.tag?) = true := hc
              have part : ObservationStep.part σ a ty (.payload u f) = some ([e.1], e.2) := by
                simp only [ObservationStep.part, hv, hf]
                exact ite_eq_left hc'
              have hc'' : (((some b).bind Owned.tag?).isSome && indexIn u vs == (some b).bind Owned.tag?) = true := by
                show (b.tag?.isSome && indexIn u vs == b.tag?) = true
                rw [tag]
                exact hc'
              have sub : ∀ y ∈ observePath σ idx o (base ++ [e.1]) e.2 (b.at? [e.1]) false,
                  y ∈ observePath σ idx (.payload u f :: o) base ty (some b) false := by
                intro y hy
                rw [observe_payload idx u f o base ty e.2 e.1 vs _ hv hf, ite_eq_left hc'']
                exact List.mem_cons_of_mem _ hy
              obtain ⟨y, hy, sup, path⟩ := below [e.1] e.2 (typeStep_of_part part) (by
                cases seq with
                | payload hf' rest =>
                  obtain rfl := Option.some.inj (hf.symm.trans hf')
                  exact rest) h fun y hy => good y (sub y hy)
              exact ⟨y, sub y hy, sup, path⟩
            · cases h
    | index z =>
      refine index z (fun el he => ?_) hx good
      cases seq with
      | index he' rest =>
        obtain rfl := Option.some.inj (he.symm.trans he')
        exact rest
    | measure m => exact absurd List.mem_cons_self (plain m)
    | every => exact absurd List.mem_cons_self each
    | group sel =>
      obtain ⟨window, next⟩ : G ty sel ∧ ∀ el, σ.element ty = some el → Sequenced σ G el o := by
        cases seq with
        | group he' window rest =>
          refine ⟨window, fun el he => ?_⟩
          obtain rfl := Option.some.inj (he.symm.trans he')
          exact rest
      by_cases interval : ∃ lo hi, sel = .interval lo hi
      · obtain ⟨lo, hi, rfl⟩ := interval
        rw [observe_interval] at hx
        rw [observe_interval] at good ⊢
        cases offsets : intervalOffsets idx lo hi with
        | none =>
          rw [offsets] at hx
          exact (no _ rfl (List.mem_singleton.1 hx)).elim
        | some l =>
          rw [offsets] at hx good
          rcases List.mem_cons.1 hx with h | h
          · exact (no _ rfl h).elim
          · obtain ⟨j, mem, hj⟩ := List.mem_flatMap.1 h
            obtain ⟨y, hy, sup, path⟩ := index _ next hj fun y hy =>
              good y (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨j, mem, hy⟩))
            exact ⟨y, List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨j, mem, hy⟩), sup, path⟩
      · have other : ∀ lo hi, sel ≠ .interval lo hi := fun lo hi e => interval ⟨lo, hi, e⟩
        rw [observe_group idx sel o base ty a other] at hx
        rw [observe_group idx sel o base ty b other] at good ⊢
        rcases List.mem_append.1 hx with h | h
        · exact (no x (layoutWords_marks base ty a _ x h).2 rfl).elim
        · cases hks : σ.rowSlots ty a sel idx with
          | none =>
            rw [hks] at h
            exact (no _ rfl (List.mem_singleton.1 h)).elim
          | some ks =>
            rw [hks] at h
            rcases List.mem_cons.1 h with h | h
            · exact (no _ rfl h).elim
            · obtain ⟨k, mem, hk⟩ := List.mem_flatMap.1 h
              cases he : σ.element ty with
              | none =>
                rw [stored_none idx o base ty _ _ _ he, List.mem_singleton] at hk
                exact (no _ rfl hk).elim
              | some el =>
                rw [stored_whole idx o base ty el a k he] at hk
                rcases List.mem_cons.1 hk with h | h
                · exact (no _ rfl h).elim
                · cases later : σ.rowSlots ty b sel idx with
                  | none =>
                    rw [later] at good
                    exact (Bool.false_ne_true (good _ (List.mem_append_right _ (List.mem_singleton.2 rfl)))).elim
                  | some ks' =>
                    have named := groups [] ty a b sel ks k (.nil _ _) (at_nil a) (at_nil b)
                      List.mem_cons_self window other hks mem (by rw [List.nil_append]; exact slotUnder k el h) ks' later
                    rw [later] at good
                    obtain ⟨y, hy, sup, path⟩ := below _ el (.slot k el he) (next el he) h fun y hy =>
                      good y (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨k, named, by
                        rw [stored_whole idx o base ty el b k he]
                        exact List.mem_cons_of_mem _ hy⟩)))
                    refine ⟨y, List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨k, named, ?_⟩)), sup,
                      path⟩
                    rw [stored_whole idx o base ty el b k he]
                    exact List.mem_cons_of_mem _ hy

/-! ## Through a range -/

/-- An observation of a range that begins at its elements. -/
def FromElements (o : ObservationPath) : Prop :=
  o = [] ∨ (∃ z rest, o = .index z :: rest) ∨ ∃ lo hi rest, o = .group (.interval lo hi) :: rest

private theorem absent_terminal {x y : ObservedPart} (terminal : x.support = false) (marked : y.support = true)
    (eq : x = y) : False := by
  rw [eq, marked] at terminal
  cases terminal

/-- The part of an element of a range that an observation by an offset ends at. -/
private theorem element_part {z : Int} {o : ObservationPath} {base : Path} {ty : σ.Ty} {a : Owned} {x : ObservedPart}
    (mem : x ∈ observePath σ idx (.index z :: o) base ty (some a) true) (terminal : x.support = false) :
    ∃ el, σ.element ty = some el ∧ 0 ≤ z ∧ z.toNat < a.partCount ∧
      x ∈ observePath σ idx o (base ++ [z.toNat]) el (a.at? [z.toNat]) false := by
  cases he : σ.element ty with
  | none =>
    rw [step_index_none idx z o base ty _ _ he, List.mem_singleton] at mem
    exact (absent_terminal terminal rfl mem).elim
  | some el =>
    rw [observe_slot idx z o base ty el a he] at mem
    by_cases inside : 0 ≤ z ∧ z.toNat < a.partCount
    · rw [ite_eq_left inside] at mem
      rcases List.mem_cons.1 mem with h | h
      · exact (absent_terminal terminal rfl h).elim
      · exact ⟨el, rfl, inside.1, inside.2, h⟩
    · rw [ite_eq_right inside] at mem
      exact (absent_terminal terminal rfl (List.mem_singleton.1 mem)).elim

/-- Each typed part that ends an observation of a range lies in an element of it. -/
theorem range_placed {o : ObservationPath} {base : Path} {ty : σ.Ty} {a : Owned} {x : ObservedPart}
    (front : FromElements o) (mem : x ∈ observePath σ idx o base ty (some a) true) (terminal : x.support = false)
    (typed : x.typed = true) : ∃ k t, x.path = base ++ k :: t ∧ k < a.partCount := by
  have index : ∀ z rest, x ∈ observePath σ idx (.index z :: rest) base ty (some a) true →
      ∃ k t, x.path = base ++ k :: t ∧ k < a.partCount := by
    intro z rest h
    obtain ⟨_, _, _, inside, at_⟩ := element_part h terminal
    obtain ⟨t, path⟩ := observe_prefix idx _ _ _ _ x at_
    exact ⟨z.toNat, t, by rw [← path, List.append_assoc]; rfl, inside⟩
  rcases front with rfl | ⟨z, rest, rfl⟩ | ⟨lo, hi, rest, rfl⟩
  · cases he : σ.element ty with
    | none =>
      rw [elements_untyped idx base ty _ he, List.mem_singleton] at mem
      rw [mem] at typed
      cases typed
    | some el =>
      rw [observe_elements idx base ty el a he] at mem
      obtain ⟨k, inside, rfl⟩ := List.mem_map.1 mem
      exact ⟨k, [], rfl, List.mem_range.1 inside⟩
  · exact index z rest mem
  · rw [observe_interval] at mem
    cases offsets : intervalOffsets idx lo hi with
    | none =>
      rw [offsets] at mem
      exact (absent_terminal terminal rfl (List.mem_singleton.1 mem)).elim
    | some l =>
      rw [offsets] at mem
      rcases List.mem_cons.1 mem with h | h
      · exact (absent_terminal terminal rfl h).elim
      · obtain ⟨j, _, hj⟩ := List.mem_flatMap.1 h
        exact index _ rest hj

/-- `terminal_kept` through a range: its elements are counted by the range itself, and
below one of them the path is an ordinary one. -/
theorem range_terminal_kept {o : ObservationPath} {base : Path} {ty : σ.Ty} {a b : Owned} {i : Nat} {r : Path}
    {x : ObservedPart} (front : FromElements o) (plain : ∀ m, ObservationStep.measure m ∉ o) (each : .every ∉ o)
    (heads : HeadsAbove a b (i :: r))
    (within : ∀ el c d, σ.element ty = some el → a.at? [i] = some c → b.at? [i] = some d →
      SlotsAbove σ el c d r ∧ ∀ s rest, o = s :: rest → GroupsAbove σ G idx rest el c d r)
    (seq : ∀ s rest el, o = s :: rest → σ.element ty = some el → Sequenced σ G el rest)
    (mem : x ∈ observePath σ idx o base ty (some a) true) (terminal : x.support = false)
    (under : x.path <+: base ++ i :: r) (good : ∀ y ∈ observePath σ idx o base ty (some b) true, y.typed = true) :
    Shows (observePath σ idx o base ty (some b) true) x := by
  have count : b.partCount = a.partCount := by
    obtain ⟨b', same, _, count⟩ := headIn_some (heads [] List.nil_prefix (List.cons_ne_nil _ _).symm) (at_nil a)
    obtain rfl : b = b' := Option.some.inj ((at_nil b).symm.trans same)
    exact count
  have index : ∀ z s rest, o = s :: rest → x ∈ observePath σ idx (.index z :: rest) base ty (some a) true →
      (∀ y ∈ observePath σ idx (.index z :: rest) base ty (some b) true, y.typed = true) →
      Shows (observePath σ idx (.index z :: rest) base ty (some b) true) x := by
    intro z s rest eq h good
    obtain ⟨el, he, low, inside, at_⟩ := element_part h terminal
    have first : z.toNat = i := by
      have pre := (List.prefix_append_right_inj base).1 ((observe_prefix idx _ _ _ _ x at_).trans under)
      exact (List.cons_prefix_cons.1 pre).1
    have plain' : ∀ m, ObservationStep.measure m ∉ rest := fun m h => plain m (by rw [eq]; exact List.mem_cons_of_mem _ h)
    have each' : .every ∉ rest := fun h => each (by rw [eq]; exact List.mem_cons_of_mem _ h)
    have sub : ∀ y ∈ observePath σ idx rest (base ++ [z.toNat]) el (b.at? [z.toNat]) false,
        y ∈ observePath σ idx (.index z :: rest) base ty (some b) true := by
      intro y hy
      rw [observe_slot idx z rest base ty el b he, ite_eq_left ⟨low, by rw [count]; exact inside⟩]
      exact List.mem_cons_of_mem _ hy
    suffices found : Shows (observePath σ idx rest (base ++ [z.toNat]) el (b.at? [z.toNat]) false) x by
      obtain ⟨y, hy, sup, path⟩ := found
      exact ⟨y, sub y hy, sup, path⟩
    refine child_kept (b := b) plain' heads at_ terminal under (fun c d r' split here there mem' under' good' => ?_)
      fun y hy => good y (sub y hy)
    · rw [first] at split here there mem' under' good' ⊢
      obtain rfl : r = r' := List.tail_eq_of_cons_eq split
      obtain ⟨slots, groups⟩ := within el c d he here there
      refine terminal_kept rest _ el c d r plain' each' ?_ slots (groups s rest eq) (seq s rest el eq he) x mem' terminal under'
        good'
      exact heads_below (t := [i]) heads here there
  rcases front with rfl | ⟨z, rest, rfl⟩ | ⟨lo, hi, rest, rfl⟩
  · cases he : σ.element ty with
    | none =>
      rw [elements_untyped idx base ty _ he] at mem ⊢
      exact ⟨x, mem, terminal, rfl⟩
    | some el =>
      rw [observe_elements idx base ty el a he] at mem
      rw [observe_elements idx base ty el b he, count]
      obtain ⟨k, inside, rfl⟩ := List.mem_map.1 mem
      exact ⟨_, List.mem_map.2 ⟨k, inside, rfl⟩, rfl, rfl⟩
  · exact index z _ rest rfl mem good
  · rw [observe_interval] at mem good ⊢
    cases offsets : intervalOffsets idx lo hi with
    | none =>
      rw [offsets] at mem
      exact (absent_terminal terminal rfl (List.mem_singleton.1 mem)).elim
    | some l =>
      rw [offsets] at mem good
      rcases List.mem_cons.1 mem with h | h
      · exact (absent_terminal terminal rfl h).elim
      · obtain ⟨j, listed, hj⟩ := List.mem_flatMap.1 h
        obtain ⟨y, hy, sup, path⟩ := index _ _ rest rfl hj fun y hy =>
          good y (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨j, listed, hy⟩))
        exact ⟨y, List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨j, listed, hy⟩), sup, path⟩

/-! ## The write a row is counted for -/

private theorem words_backed {projected : Bool} {base : Path} {ty : σ.Ty} {w : Option Owned} {q : LayoutQuery} :
    ∀ x ∈ layoutWords σ projected base ty w q, x.backed = true := by
  intro x mem
  unfold layoutWords at mem
  split at mem
  · cases mem
  · split at mem
    · cases mem
    · obtain ⟨_, _, rfl⟩ := List.mem_map.1 mem
      rfl

/-- Only the measure of a range has no place to be backed by. -/
theorem unmeasured_backed : ∀ (o : ObservationPath) (base : Path) (ty : σ.Ty) (w : Option Owned) (projected : Bool),
    (∀ m, ObservationStep.measure m ∉ o) → .every ∉ o → ∀ x ∈ observePath σ idx o base ty w projected, x.backed = true
  | [], base, ty, w, projected, _, _, x, mem => by
    cases projected with
    | false =>
      rw [observe_nil, List.mem_singleton] at mem
      rw [mem]
    | true =>
      cases w with
      | none =>
        rw [observe_elements_none, List.mem_singleton] at mem
        rw [mem]
      | some a =>
        cases he : σ.element ty with
        | none =>
          rw [elements_untyped idx base ty _ he, List.mem_singleton] at mem
          rw [mem]
        | some el =>
          rw [observe_elements idx base ty el a he] at mem
          obtain ⟨_, _, rfl⟩ := List.mem_map.1 mem
          rfl
  | s :: o, base, ty, w, projected, plain, each, x, mem => by
    have ih := fun base ty w => unmeasured_backed o base ty w false (fun m h => plain m (List.mem_cons_of_mem _ h))
      fun h => each (List.mem_cons_of_mem _ h)
    have index : ∀ z, x ∈ observePath σ idx (.index z :: o) base ty w projected → x.backed = true := by
      intro z h
      cases he : σ.element ty with
      | none =>
        rw [step_index_none idx z o base ty _ _ he, List.mem_singleton] at h
        rw [h]
        rfl
      | some el =>
        rw [step_index idx z o base ty el w projected he] at h
        rcases List.mem_append.1 h with h | h
        · exact words_backed x h
        · cases slot : StateProof.slotOf σ projected ty w z with
          | none =>
            rw [slot] at h
            rw [List.mem_singleton.1 h]
            rfl
          | some k =>
            rw [slot] at h
            rcases List.mem_cons.1 h with h | h
            · rw [h]
              rfl
            · exact ih _ _ _ x h
    cases s with
    | missing =>
      rw [observe_missing, List.mem_singleton] at mem
      rw [mem]
      rfl
    | field f =>
      cases hf : σ.field ty f with
      | none =>
        rw [step_field_none idx f o base ty _ _ hf, List.mem_singleton] at mem
        rw [mem]
        rfl
      | some e =>
        rw [step_field idx f o base ty e.2 e.1 w projected hf] at mem
        split at mem
        · exact ih _ _ _ x mem
        · rw [List.mem_singleton.1 mem]
          rfl
    | payload u f =>
      rw [step_payload] at mem
      rcases List.mem_cons.1 mem with h | h
      · rw [h]
        rfl
      · split at h
        · split at h
          · exact ih _ _ _ x h
          · cases h
        · cases h
    | index z => exact index z mem
    | measure m => exact absurd List.mem_cons_self (plain m)
    | every => exact absurd List.mem_cons_self each
    | group sel =>
      rw [step_group] at mem
      rcases List.mem_append.1 mem with h | h
      · cases sel with
        | interval => cases h
        | _ => exact words_backed x h
      · split at h
        · rw [List.mem_singleton.1 h]
          rfl
        · rcases List.mem_cons.1 h with h | h
          · rw [h]
            rfl
          · obtain ⟨k, _, h⟩ := List.mem_flatMap.1 h
            have stored : x ∈ storedParts σ idx o base ty w projected k → x.backed = true := by
              intro h
              unfold storedParts at h
              split at h
              · rw [List.mem_singleton.1 h]
                rfl
              · split at h
                · rcases List.mem_cons.1 h with h | h
                  · rw [h]
                    rfl
                  · exact ih _ _ _ x h
                · rw [List.mem_singleton.1 h]
                  rfl
            cases sel with
            | interval => exact index _ h
            | _ => exact stored h

theorem region_each (row : RowRegion) (eval : Term → Option Int) : .every ∉ row.region eval := by
  have steps : ∀ path : SPath, .every ∉ path.map (fun s => match s with
      | .field f => ObservationStep.field f
      | .payload v f => .payload v f
      | .index x => ((eval (.name x)).map ObservationStep.index).getD .missing) := by
    intro path mem
    obtain ⟨s, _, eq⟩ := List.mem_map.1 mem
    cases s with
    | field => cases eq
    | payload => cases eq
    | index x =>
      cases he : eval (.name x) <;> simp [he] at eq
  intro mem
  unfold RowRegion.region at mem
  rcases List.mem_append.1 mem with mem | mem
  · rcases List.mem_append.1 mem with mem | mem
    · exact steps _ mem
    · split at mem
      · cases mem
      · cases List.mem_singleton.1 mem
      · cases List.mem_singleton.1 mem
  · exact steps _ mem

/-- The way to a path of what a parameter holds is kept: the values above its end, and
the slots selected on the way, a range's own element excepted. -/
structure WayKept (σ : StateSetting) (G : σ.Ty → SRowSelection → Prop) (idx : String → Option Int) (o : ObservationPath) (ty : σ.Ty) (h : Held)
    (a b : Owned) (r : Path) : Prop where
  heads : HeadsAbove a b r
  one : heldRange h = false → SlotsAbove σ ty a b r ∧ GroupsAbove σ G idx o ty a b r
  elements : heldRange h = true → ∀ i t el c d, r = i :: t → σ.element ty = some el → a.at? [i] = some c →
    b.at? [i] = some d → SlotsAbove σ el c d t ∧ ∀ s rest, o = s :: rest → GroupsAbove σ G idx rest el c d t

theorem from_elements {T : Type} {tc : TypeCells T} {d : FormalReads} {val : Valuation} {ty : σ.Ty} {t : T}
    {o : ObservationPath} {ts : List (StepR T)} (goes : RegionReads.Goes σ tc d idx val ty t o ts)
    (whole : RegionReads.Whole val o ts) (range : d.mode.isSome = true) : FromElements o := by
  unfold RegionReads.Goes at goes
  cases mode : d.mode with
  | none =>
    rw [mode] at range
    cases range
  | some m =>
    rw [mode] at goes
    obtain ⟨seen, _⟩ := goes
    cases seen with
    | cut => exact .inl (List.eq_nil_of_length_eq_zero whole.1)
    | measure m => exact absurd List.mem_cons_self (whole.2.2.1 m)
    | index => exact .inr (.inl ⟨_, _, rfl⟩)
    | interval => exact .inr (.inr ⟨_, _, _, rfl⟩)

/-- A parameter's type, or that of the elements of its range, has a cell type. -/
def Rooted {T : Type} (tc : TypeCells T) (placeTy : σ.Ty → Option T) (range : Bool) (ty : σ.Ty) (t : T) : Prop :=
  (range = false → placeTy ty = some t) ∧
    (range = true → ∀ el u, σ.element ty = some el → tc.elem t = some u → placeTy el = some u)

theorem stepped_of_goes {T : Type} {tc : TypeCells T} {placeTy : σ.Ty → Option T} (within : StepsWithin σ tc placeTy)
    {d : FormalReads} {val : Valuation} {ty : σ.Ty} {t : T}
    {o : ObservationPath} {ts : List (StepR T)} (goes : RegionReads.Goes σ tc d idx val ty t o ts)
    (whole : RegionReads.Whole val o ts) :
    Stepped σ (Grouped (Rooted tc placeTy d.mode.isSome ty t) tc placeTy idx) d.mode.isSome ty o := by
  obtain ⟨len, _, plain, _⟩ := whole
  unfold RegionReads.Goes at goes
  cases mode : d.mode with
  | none =>
    rw [mode] at goes
    exact ⟨fun _ => sequenced_of_seen within goes.1 (fun rooted => rooted.1 rfl) goes.2 len plain,
      fun no => (Bool.false_ne_true no).elim⟩
  | some m =>
    rw [mode] at goes
    refine ⟨fun no => (Bool.false_ne_true no.symm).elim, fun _ s rest el eq he => ?_⟩
    subst eq
    obtain ⟨seen, ⟨u, elem, run⟩, _⟩ := goes
    cases seen with
    | cut => cases len
    | measure m => exact absurd List.mem_cons_self (plain m)
    | index he' _ seen =>
      obtain rfl := Option.some.inj (he.symm.trans he')
      cases run with
      | index typed =>
        exact sequenced_of_seen within seen (fun rooted => rooted.2 rfl _ _ he elem) typed (Nat.succ.inj len)
          fun m h => plain m (List.mem_cons_of_mem _ h)
    | interval =>
      obtain rfl : rest = [] := List.eq_nil_of_length_eq_zero (Nat.succ.inj len)
      exact .nil el

/-- Where there is no value, only the whole of it is observed at a terminal. -/
theorem observe_vacant {o : ObservationPath} {base : Path} {ty : σ.Ty} {x : ObservedPart}
    (plain : ∀ m, ObservationStep.measure m ∉ o) (mem : x ∈ observePath σ idx o base ty none false)
    (terminal : x.support = false) : o = [] := by
  cases o with
  | nil => rfl
  | cons s rest =>
    exfalso
    have all : ∀ y ∈ observePath σ idx (s :: rest) base ty none false, y.support = true := by
      intro y hy
      cases s with
      | measure m => exact absurd List.mem_cons_self (plain m)
      | payload v f =>
        unfold observePath at hy
        simp only [Option.bind_none, Option.isSome_none, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hy
        split at hy <;> rw [List.mem_singleton.1 hy]
      | field f =>
        unfold observePath at hy
        simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hy
        split at hy <;> rw [List.mem_singleton.1 hy]
      | group sel =>
        unfold observePath at hy
        cases sel <;> simp at hy <;> rw [hy]
      | _ =>
        unfold observePath at hy
        simp at hy
        rw [hy]
    rw [all x mem] at terminal
    cases terminal

/-- A place under one that a row writes in one store is attributed to the row in another,
where the parameter's offsets are the same, what the later store holds is typed, and the way
to the place is kept. The whole of what a parameter refers to has no way to keep, and may be
vacant in the later store. -/
theorem attributed_kept {S T : State σ} {a b : ArrivalAt σ} {root vb : String} {d : FormalReads} {h : Held}
    {ty : σ.Ty} {p : Place} (formal' : T.formal? root = some d)
    (capture' : b.capture d = some h) (version' : T.rootVer root = some vb) (type' : T.tyOf vb = some ty)
    (frozen : frozenIndex T b.entry (b.inputs d) d = frozenIndex S a.entry (a.inputs d) d)
    (mode : heldRange h = d.mode.isSome)
    (typed : ∀ y ∈ observed T d (b.inputs d) b.entry ty (captureContents b.store h), y.typed = true)
    {row : RowRegion} (listed : row ∈ d.writes) (unmeasured : row.measured = false)
    (front : d.mode.isSome = true → FromElements (row.region (frozenIndex S a.entry (a.inputs d) d)))
    (steps : Stepped σ G d.mode.isSome ty (row.region (frozenIndex S a.entry (a.inputs d) d)))
    (kept : ∀ r, placeOf h r = some p → r = [] ∨ ∃ v w, captureContents a.store h = some v ∧
      captureContents b.store h = some w ∧ WayKept σ G (fun x => frozenIndex S a.entry (a.inputs d) d (.name x))
        (row.region (frozenIndex S a.entry (a.inputs d) d)) ty h v w r)
    {ps : List Place} (written : row.places σ (fun x => frozenIndex S a.entry (a.inputs d) d (.name x)) ty h
      (captureContents a.store h) = some ps) (under : ∃ z ∈ ps, z.covers p = true) :
    attributedWrite T b root p true = true := by
  obtain ⟨z, among, covers⟩ := under
  have opened : row.places σ (fun x => frozenIndex S a.entry (a.inputs d) d (.name x)) ty h
      (captureContents a.store h) =
        ((guard ((row.parts σ (fun x => frozenIndex S a.entry (a.inputs d) d (.name x)) ty
          (captureContents a.store h) (heldRange h)).all (fun x => x.typed && x.backed) = true) : Option Unit).bind
            fun _ => ((row.parts σ (fun x => frozenIndex S a.entry (a.inputs d) d (.name x)) ty
              (captureContents a.store h) (heldRange h)).filter fun x => !x.support).mapM (physicalObservation h)) := by
    cases h <;> rfl
  rw [opened] at written
  obtain ⟨_, _, mapped⟩ := Option.bind_eq_some_iff.1 written
  obtain ⟨part, chosen, physical⟩ := Extend.mapM_mem _ mapped z among
  obtain ⟨mem, ends⟩ := List.mem_filter.1 chosen
  have terminal : part.support = false := by simpa using ends
  let eval := frozenIndex S a.entry (a.inputs d) d
  have plain := region_unmeasured unmeasured eval
  have each := region_each row eval
  rw [physical_placeOf] at physical
  have path : ∃ tail, placeOf h (part.path ++ tail) = some p := by
    obtain ⟨sameRoot, tail, eq⟩ := ov_covers_iff.1 covers
    refine ⟨tail, (placeOf_append physical tail).trans ?_⟩
    obtain ⟨pr, pp⟩ := p
    have here : pr = z.root := sameRoot
    have ends : z.path ++ tail = pp := eq
    rw [here, ← ends]
  obtain ⟨tail, at_⟩ := path
  have good : ∀ x ∈ row.parts σ (fun x => eval (.name x)) ty (captureContents b.store h) (heldRange h), x.typed = true := by
    intro x hx
    refine typed x (List.mem_flatten.2 ⟨_, List.mem_map.2 ⟨_, OwnEntry.region_mem listed _, rfl⟩, ?_⟩)
    show x ∈ observePath σ (fun y => frozenIndex T b.entry (b.inputs d) d (.name y))
      (row.region (frozenIndex T b.entry (b.inputs d) d)) [] ty (captureContents b.store h) d.mode.isSome
    rw [frozen, ← mode]
    exact hx
  have shown : Shows (row.parts σ (fun x => eval (.name x)) ty (captureContents b.store h) (heldRange h)) part := by
    rcases kept _ at_ with empty | ⟨v, w, old, new, K⟩
    · have nil := (List.append_eq_nil_iff.1 empty).1
      cases range : heldRange h with
      | true =>
        rw [empty] at at_
        cases h with
        | range => cases at_
        | _ => cases range
      | false =>
        rw [range] at mem
        have region : row.region eval = [] := by
          cases old : captureContents a.store h with
          | none =>
            rw [old] at mem
            exact observe_vacant (o := row.region eval) (base := []) (ty := ty) plain mem terminal
          | some v =>
            rw [old] at mem
            obtain ⟨t, path, _, _, whole⟩ :=
              observe_terminal _ (row.region eval) [] ty (some v) plain part mem terminal
            rw [nil, List.nil_append] at path
            exact whole path.symm
        show Shows (observePath σ (fun x => eval (.name x)) (row.region eval) [] ty (captureContents b.store h) false) part
        rw [region, observe_nil]
        exact ⟨_, List.mem_singleton.2 rfl, rfl, nil.symm⟩
    rw [old] at mem
    rw [new] at good ⊢
    cases range : heldRange h with
    | false =>
      rw [range] at mem good
      obtain ⟨slots, groups⟩ := K.one range
      exact terminal_kept _ [] ty v w (part.path ++ tail) plain each K.heads slots groups
        (steps.1 (mode.symm.trans range)) part mem terminal
        (by rw [List.nil_append]; exact List.prefix_append _ _) good
    | true =>
      rw [range] at mem good
      cases split : part.path ++ tail with
      | nil =>
        rw [split] at at_
        cases h with
        | range => cases at_
        | _ => cases range
      | cons i t =>
        have heads := K.heads
        rw [split] at heads
        exact range_terminal_kept (front (mode.symm.trans range)) plain each heads
          (fun el c d => K.elements range i t el c d split)
          (steps.2 (mode.symm.trans range)) mem terminal
          (by rw [List.nil_append, ← split]; exact List.prefix_append _ _) good
  obtain ⟨y, hy, sup, yp⟩ := shown
  obtain ⟨qs, places, all⟩ := row_placed (row := row) (idx := fun x => eval (.name x)) (ty := ty) (h := h)
    (w := captureContents b.store h) fun x hx => ⟨good x hx, unmeasured_backed _ _ _ _ _ plain each x hx, fun ends => by
      cases h with
      | owned => cases at_
      | ref => rfl
      | range base es ks =>
        have typed := good x hx
        change x ∈ row.parts σ _ ty (some (projectRange b.store es)) true at hx
        obtain ⟨k, t, path, inside⟩ := range_placed (front mode.symm) hx ends typed
        rw [projectRange_count] at inside
        rw [physical_placeOf, path]
        show (es[k]?.map _).isSome = true
        rw [List.getElem?_eq_getElem inside]
        rfl⟩
  refine attributed_of (ty := ty) formal' capture' (by rw [version']; exact type') listed unmeasured (ps := qs) ?_
    ⟨z, all y hy sup z ?_, covers⟩
  · rw [frozen]
    exact places
  · rw [physical_placeOf, yp]
    exact physical

end Kernel.DescribeProof.Returns
