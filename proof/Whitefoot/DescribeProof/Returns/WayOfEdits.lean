module

public import Whitefoot.DescribeProof.Returns.SavedWalk
public import Whitefoot.DescribeProof.Returns.TerminalKept

/-!
# The way to a saved place beside a call's edits

`WayKept` asks that the values above a place keep their heads and that the slots on the way
are still selected. Both follow from where the call edits: nowhere around the place, and on
no layout word that a step above the place is looked up by, but for a length that still
admits the offset (`way_kept`).
-/

@[expose] public section


namespace Kernel.DescribeProof.Returns

open StateProof StateProof.Writes StateProof.CallWrites _root_.Kernel.WaysKept

variable {σ : StateSetting} {before after : Store} {idx : String → Option Int} {Z : Root → Prop} {D : Place → Prop}
  {G : σ.Ty → SRowSelection → Prop}

/-- No edit meets a layout word by which a page or a segment above `r` selects its slots. -/
def SavedGroupWords (σ : StateSetting) (G : σ.Ty → SRowSelection → Prop) (idx : String → Option Int)
    (D : Place → Prop) (o : ObservationPath) (p : Place) (ty : σ.Ty) (a : Owned) (r : Path) : Prop :=
  ∀ (u : Path) (el : σ.Ty) (c : Owned) (sel : SRowSelection) (ks : List Nat) (k : Nat),
    TypeLeads σ (tagsIn a) ty u el → a.at? u = some c → .group sel ∈ o → G el sel →
      (∀ lo hi, sel ≠ .interval lo hi) →
      σ.rowSlots el c sel idx = some ks → k ∈ ks → (u ++ σ.toRelSetting.slotPath el k) <+: r →
        ∀ word ∈ layoutPaths σ el c (.group idx sel), ∀ edit, D edit → edit.overlaps (p.below (u ++ word)) = false

theorem saved_groups {o : ObservationPath} {p : Place} {ty : σ.Ty} {a b : Owned} {r : Path} (laws : StateLaws σ)
    (kept : KeptBeside Z D before after) (root : Z p.root) (here : ownedAt before p = some a)
    (there : ownedAt after p = some b) (heads : HeadsAbove a b r) (words : SavedGroupWords σ G idx D o p ty a r) :
    GroupsAbove σ G idx o ty a b r := by
  intro u el c d sel ks k leads left right mem window plain slots named pre ks' later
  have strict : u ≠ r := by
    intro eq
    have le := pre.length_le
    simp only [RelSetting.slotPath, List.length_append, List.length_singleton] at le
    rw [eq] at le
    omega
  obtain ⟨d', at_, tag, count⟩ := headIn_some (heads u ((List.prefix_append _ _).trans pre) strict) left
  obtain rfl : d' = d := Option.some.inj (at_.symm.trans right)
  have same : SameLayout σ el c d' (.group idx sel) := laws.layout_stable el c d' _ tag.symm count.symm fun word listed =>
    saved_word word kept root here there left right
      (words u el c sel ks k leads left mem window plain slots named pre word listed)
  obtain rfl := Option.some.inj (slots.symm.trans ((group_slots same).trans later))
  exact named

/-- The values above a place below what a store holds at `p` keep their heads. -/
theorem heads_of_edits {p : Place} {a b : Owned} {r : Path} (kept : KeptBeside Z D before after)
    (root : Z p.root) (free : ∀ d, D d → ∀ q, q.covers (p.below r) = true → q ≠ p.below r → d.covers q = false)
    (here : ownedAt before p = some a) (there : ownedAt after p = some b) : HeadsAbove a b r := by
  by_cases empty : r = []
  · subst empty
    intro u pre ne
    exact absurd (List.prefix_nil.1 pre) ne
  · obtain ⟨b', there', heads⟩ := saved_ancestors kept (dest := p.below r) root free here rfl empty
    obtain rfl : b' = b := Option.some.inj (there'.symm.trans there)
    exact heads

/-- The way to a place of what a parameter holds is kept by edits that lie around no value
on it, where the slots selected on it are. A range's own element needs no word. -/
theorem way_from {h : Held} {dest : Place} {r : Path} {o : ObservationPath} {ty : σ.Ty} {a : Owned}
    (kept : KeptBeside Z D before after) (root : Z dest.root)
    (free : ∀ d, D d → ∀ q, q.covers dest = true → q ≠ dest → d.covers q = false)
    (at_ : placeOf h r = some dest) (old : captureContents before h = some a)
    (one : ∀ p ks b, h = .ref p ks → ownedAt after p = some b → HeadsAbove a b r →
      SlotsAbove σ ty a b r ∧ GroupsAbove σ G idx o ty a b r)
    (elements : ∀ base es ks i t e el c d, h = .range base es ks → r = i :: t → es[i]? = some e →
      σ.element ty = some el → ownedAt before e = some c → ownedAt after e = some d →
        HeadsAbove c d t → SlotsAbove σ el c d t ∧ ∀ s rest, o = s :: rest → GroupsAbove σ G idx rest el c d t) :
    r = [] ∨ ∃ b, captureContents after h = some b ∧ WayKept σ G idx o ty h a b r := by
  by_cases empty : r = []
  · exact .inl empty
  refine .inr ?_
  cases h with
  | owned => cases at_
  | ref p ks =>
    obtain rfl : p.below r = dest := Option.some.inj at_
    have here : ownedAt before p = some a := old
    obtain ⟨b, there, heads⟩ := saved_ancestors kept root free here rfl empty
    exact ⟨b, there, heads, fun _ => one p ks b rfl there heads, fun range => by cases range⟩
  | range base es ks =>
    cases r with
    | nil => cases at_
    | cons i t =>
      obtain ⟨e, slot, eq⟩ := Option.map_eq_some_iff.1 (show es[i]?.map (fun p => (⟨p.root, p.path ++ t⟩ : Place)) = some dest from at_)
      obtain rfl : e.below t = dest := eq
      obtain rfl : projectRange before es = a := Option.some.inj old
      have part : ∀ (s : Store) (u : Path), (projectRange s es).at? (i :: u) = ownedAt s (e.below u) := by
        intro s u
        rw [projectRange_at, slot]
        rfl
      have part0 : ∀ s : Store, (projectRange s es).at? [i] = ownedAt s e := by
        intro s
        rw [part s []]
        show ownedAt s ⟨e.root, e.path ++ []⟩ = ownedAt s e
        rw [List.append_nil]
      refine ⟨projectRange after es, rfl, ?_, (fun one => by cases one), ?_⟩
      · intro u pre ne
        cases u with
        | nil =>
          unfold _root_.Kernel.WaysKept.headIn
          rw [at_nil, at_nil, Option.map_some, Option.map_some, projectRange_count, projectRange_count]
          rfl
        | cons j u =>
          obtain ⟨first, below⟩ := List.cons_prefix_cons.1 pre
          subst first
          have tne : t ≠ [] := by
            intro e0
            subst e0
            rw [List.prefix_nil.1 below] at ne
            exact ne rfl
          have strict : e.below u ≠ e.below t := fun e1 => ne (by
            rw [List.append_cancel_left (congrArg Place.path e1)])
          have over : (e.below u).covers (e.below t) = true :=
            ov_covers_iff.2 ⟨rfl, (List.prefix_append_right_inj e.path).2 below⟩
          have same := head_eq (kept.head (q := e.below u) root fun d hd => free d hd _ over strict)
          unfold _root_.Kernel.WaysKept.headIn
          rw [part, part]
          exact same
      · intro _ i' t' el c d split element left right
        obtain ⟨rfl, rfl⟩ := List.cons.inj split
        rw [part0] at left right
        exact elements base es ks i t e el c d rfl rfl slot element left right
          (heads_of_edits (p := e) (r := t) kept root free left right)

/-- The way is kept where no such edit meets a word its slots are looked up by. -/
theorem way_kept {h : Held} {dest : Place} {r : Path} {o : ObservationPath} {ty : σ.Ty} {a : Owned}
    (laws : StateLaws σ) (kept : KeptBeside Z D before after) (root : Z dest.root)
    (free : ∀ d, D d → ∀ q, q.covers dest = true → q ≠ dest → d.covers q = false)
    (at_ : placeOf h r = some dest) (old : captureContents before h = some a)
    (one : ∀ p ks b, h = .ref p ks → ownedAt after p = some b →
      SavedSlotWords σ before after D p ty a b r ∧ SavedGroupWords σ G idx D o p ty a r)
    (elements : ∀ base es ks i t e el c d, h = .range base es ks → r = i :: t → es[i]? = some e →
      σ.element ty = some el → ownedAt before e = some c → ownedAt after e = some d →
        SavedSlotWords σ before after D e el c d t ∧ ∀ s rest, o = s :: rest → SavedGroupWords σ G idx D rest e el c t) :
    r = [] ∨ ∃ b, captureContents after h = some b ∧ WayKept σ G idx o ty h a b r := by
  refine way_from kept root free at_ old (fun p ks b eq there heads => ?_)
    fun base es ks i t e el c d eq split slot element left right heads => ?_
  · obtain ⟨slots, groups⟩ := one p ks b eq there
    subst eq
    obtain rfl : p.below r = dest := Option.some.inj at_
    exact ⟨saved_slots (p := p) laws kept root old there heads slots,
      saved_groups (p := p) laws kept root old there heads groups⟩
  · obtain ⟨slots, groups⟩ := elements base es ks i t e el c d eq split slot element left right
    subst eq
    subst split
    obtain ⟨e', slot', eq⟩ := Option.map_eq_some_iff.1 (show es[i]?.map (fun p => (⟨p.root, p.path ++ t⟩ : Place)) = some dest from at_)
    obtain rfl : e = e' := Option.some.inj (slot.symm.trans slot')
    obtain rfl : e.below t = dest := eq
    exact ⟨saved_slots (p := e) laws kept root left right heads slots,
      fun s rest eq => saved_groups (p := e) laws kept root left right heads (groups s rest eq)⟩

end Kernel.DescribeProof.Returns
