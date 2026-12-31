module

public import Whitefoot.ConcurrencyProof.SerialShared
public import Whitefoot.ConcurrencyProof.ReplayKeep

/-!
# The two stores inside a step of the running member

`MemberSite.Beside` relates the starter's store to the store of the run
`LevelSite.varied` from the start of a member's step to its end. Each edit a
step makes of both stores keeps it:

* `Beside.look`: an access that changes nothing;
* `Beside.put`: the same value written at a place and at the place it stands
  for on the starter's stack, or both left empty;
* `Beside.begin`: an activation begun with the same arguments;
* `Beside.drop`: the end of an activation that holds no copy;
* `Beside.free`: the root of a cleaned object emptied below alone.

So a control is compared by the edits it makes, in their order. `projects_put`
says that a write keeps what two places have in common, for the places the step
accesses later.
-/

@[expose] public section


namespace Kernel.SerialBeside

open ReplayEdits ReplayRows ReplayKeep
open StorePut (agreesPut apartAgrees)

variable {P : Type} {b : MemberSite P} {parts : List CellPart} {z : StrandId} {base s t s' t' : Store} {acts : ActId → Prop}
  {log : List Access} {freed : Root → Prop}

/-! ## What two places have in common below them -/

theorem exists_under : ∀ (d : Path) {r r' : Root} {l l' : Path},
    s.placeExists ⟨r, l⟩ = t.placeExists ⟨r', l'⟩ → (∀ e, s.get? ⟨r, l ++ e⟩ = t.get? ⟨r', l' ++ e⟩) →
    s.placeExists ⟨r, l ++ d⟩ = t.placeExists ⟨r', l' ++ d⟩
  | [], r, r', l, l', ex, _ => by rw [List.append_nil, List.append_nil]; exact ex
  | i :: d, r, r', l, l', ex, get => by
    have step : s.placeExists ⟨r, l ++ [i]⟩ = t.placeExists ⟨r', l' ++ [i]⟩ := by
      have g := get []
      rw [List.append_nil, List.append_nil] at g
      rw [PlaceFrame.exists_snoc, PlaceFrame.exists_snoc, ex]
      congr 1
      unfold PlaceFrame.hasPart
      rw [g]
    have rest := exists_under d (l := l ++ [i]) (l' := l' ++ [i]) step (fun e => by
      rw [List.append_assoc, List.append_assoc]
      exact get ([i] ++ e))
    rwa [List.append_assoc, List.append_assoc, List.singleton_append] at rest

theorem projects_below {p q : Place} (h : PlaceProjects s p t q) (d : Path) :
    PlaceProjects s ⟨p.root, p.path ++ d⟩ t ⟨q.root, q.path ++ d⟩ :=
  ⟨exists_under d h.1 h.2, fun e => by
    show s.get? ⟨p.root, (p.path ++ d) ++ e⟩ = t.get? ⟨q.root, (q.path ++ d) ++ e⟩
    rw [List.append_assoc, List.append_assoc]
    exact h.2 (d ++ e)⟩

theorem projects_of_agrees {p : Place} (h : PlaceAgrees s t p) : PlaceProjects s p t p :=
  projects_iff.mpr ⟨h.1, h.2 _ (ov_covers_refl p)⟩

theorem agrees_of_projects {p : Place} (h : PlaceProjects s p t p) : PlaceAgrees s t p := by
  refine ⟨h.1, ?_⟩
  rintro ⟨r, l⟩ cover
  obtain ⟨er, d, hd⟩ := ov_covers_iff.mp cover
  dsimp only at er hd
  subst er hd
  exact h.2 d

/-! ## What a step's edits rest on -/

/-- The parts of the site's cells in question lie apart from each other and
from the member's activations. -/
structure Near (b : MemberSite P) (parts : List CellPart) (z : StrandId) (acts : ActId → Prop) : Prop where
  inside : ∀ x ∈ parts, x.In b.cells
  apart : ∀ x ∈ parts, ∀ y ∈ parts, x ≠ y →
    (b.starter.reached x.cell).overlaps (b.starter.reached y.cell) = false
  cells : ∀ x ∈ parts, ∀ a name, (b.starter.reached x.cell).root = .binding a name → ¬ z <+: a.1
  under : ∀ a, acts a → z <+: a.1

/-- The member may access the place: it keeps off the cells, and a copy it is
under is of a part in `parts` and stands for that part's place. -/
def Lands (b : MemberSite P) (parts : List CellPart) (z : StrandId) (p : Place) : Prop :=
  OnSite b (· ∈ parts) z p ∧ (p.root.copyOf z → ∃ i, i < b.cells.length ∧ p.root = (copyPlace (z, 0) i).root)

theorem copy_is_copy (z : StrandId) (i : Nat) : (copyPlace (z, 0) i).root.copyOf z :=
  ⟨rfl, Segments.copyStarts i⟩

theorem Near.cell_not_copy (near : Near b parts z acts) {cl : CellPart} (mem : cl ∈ parts) {r : Root}
    (copy : r.copyOf z) : r ≠ (b.starter.reached cl.cell).root := by
  intro eq
  cases r with
  | binding a name =>
    refine near.cells cl mem a name eq.symm ?_
    rw [copy.1]
    exact List.prefix_refl _
  | _ => exact copy

theorem Near.cell_not_own (near : Near b parts z acts) {cl : CellPart} (mem : cl ∈ parts) {a : ActId}
    (own : acts a) (name : String) : Root.binding a name ≠ (b.starter.reached cl.cell).root :=
  fun eq => near.cells cl mem a name eq.symm (near.under a own)

/-! ## A write of both stores -/

/-- Where the cells hold what the copies hold, they do after the same write at a
place and at the one it stands for. -/
theorem cells_put (near : Near b parts z acts) {x : Place} {h : Option Held} (site : OnSite b (· ∈ parts) z x)
    (cells : ∀ X ∈ parts, PlaceProjects t (b.starter.reached X.cell) s (X.copy (z, 0)))
    (ps : s.put x h = some s') (pt : t.put (b.onStack z x) h = some t') :
    ∀ X ∈ parts, PlaceProjects t' (b.starter.reached X.cell) s' (X.copy (z, 0)) := by
  intro Y hY
  rcases placeCases near.inside site with ⟨X, rest, hX, at', stands⟩ | ⟨off, stands⟩
  · rw [stands] at pt
    rw [at'] at ps
    by_cases same : X = Y
    · subst same
      exact projectPut (C := X.copy (z, 0)) (cells X hX) ps pt
    · obtain ⟨ex, get⟩ := apartTop (p := b.starter.reached Y.cell) pt
        (ov_apart_of_covers (near.apart X hX Y hY same) (covers_under _ _) (ov_covers_refl _))
      obtain ⟨ex', get'⟩ := apartTop (p := Y.copy (z, 0)) ps
        (ov_apart_of_covers (copiesApart (near.inside X hX) (near.inside Y hY) same) (covers_under _ _)
          (ov_covers_refl _))
      exact projectKeep (cells Y hY) ex' get' ex get
  · rw [stands] at pt
    have ne : (Y.copy (z, 0)).root ≠ x.root := fun e => off Y.index (near.inside Y hY).bound e.symm
    obtain ⟨ex, get⟩ := apartTop (p := b.starter.reached Y.cell) pt (site.apart (near.inside Y hY))
    exact projectKeep (projects_right (put_root_other ps ne) (put_rootExists ps _) (cells Y hY))
      rfl rfl ex get

/-- The same write keeps what a place and the one it stands for have in common,
at any place the member may access. -/
theorem projects_put (near : Near b parts z acts) {x y : Place} {h : Option Held} (site : OnSite b (· ∈ parts) z x)
    (other : OnSite b (· ∈ parts) z y)
    (cells : ∀ X ∈ parts, PlaceProjects t (b.starter.reached X.cell) s (X.copy (z, 0)))
    (es : s.placeExists x = true) (et : t.placeExists (b.onStack z x) = true)
    (ps : s.put x h = some s') (pt : t.put (b.onStack z x) h = some t')
    (same : PlaceProjects t (b.onStack z y) s y) : PlaceProjects t' (b.onStack z y) s' y := by
  rcases placeCases near.inside other with ⟨Y, rest, hY, at', stands⟩ | ⟨off, stands⟩
  · have := projects_below (cells_put near site cells ps pt Y hY) rest
    rw [stands]
    rw [at']
    exact this
  · rw [stands] at same ⊢
    rcases placeCases near.inside site with ⟨X, rest, hX, atX, standsX⟩ | ⟨_, standsX⟩
    · rw [standsX] at pt
      have ne : y.root ≠ x.root := by
        rw [atX]
        exact off X.index (near.inside X hX).bound
      obtain ⟨ex, get⟩ := apartTop (p := y) pt (ov_apart_of_covers
        (overlaps_symm (other.apart (near.inside X hX))) (covers_under _ _) (ov_covers_refl _))
      exact projectKeep (projects_right (put_root_other ps ne) (put_rootExists ps _) same) rfl rfl ex get
    · rw [standsX] at pt et
      exact projects_of_agrees (agreesPut (agrees_of_projects same) pt ps et es)

/-- The place a write changes holds the same in both stores after it. -/
theorem projects_written (near : Near b parts z acts) {x : Place} {h : Option Held} (site : OnSite b (· ∈ parts) z x)
    (cells : ∀ X ∈ parts, PlaceProjects t (b.starter.reached X.cell) s (X.copy (z, 0)))
    (es : s.placeExists x = true) (et : t.placeExists (b.onStack z x) = true)
    (ps : s.put x h = some s') (pt : t.put (b.onStack z x) h = some t') :
    PlaceProjects t' (b.onStack z x) s' x := by
  rcases placeCases near.inside site with ⟨X, rest, hX, at', stands⟩ | ⟨_, stands⟩
  · have := projects_below (cells_put near site cells ps pt X hX) rest
    rw [stands]
    rw [at']
    exact this
  · rw [stands] at pt et ⊢
    exact projects_of_agrees (agreesWritten pt ps et es (ov_covers_refl x))

end Kernel.SerialBeside

namespace Kernel.MemberSite.Beside

open ReplayEdits ReplayRows ReplayKeep SerialBeside

variable {P : Type} {b : MemberSite P} {parts : List CellPart} {z : StrandId} {base s t s' t' : Store} {acts : ActId → Prop}
  {log : List Access} {freed : Root → Prop}

/-- An access that changes neither store, of a place that holds the same in
both. -/
theorem look (S : b.Beside parts z base acts log freed t s) {x : Access}
    (same : PlaceProjects t (b.onStack z x.place) s x.place) :
    b.Beside parts z base acts (log ++ [x]) freed t s where
  cells := S.cells
  own := S.own
  copies := S.copies
  accessed := fun y hy => by
    rcases List.mem_append.mp hy with old | new
    · exact S.accessed y old
    · rw [List.mem_singleton.mp new]
      exact same
  kept := fun p own free off => S.kept p own free fun y hy => off y (List.mem_append_left _ hy)
  others := S.others

/-- The same value written at a place and at the one it stands for on the
starter's stack, or both left empty. -/
theorem put (S : b.Beside parts z base acts log freed t s) (near : Near b parts z acts)
    (sites : ∀ y ∈ log, OnSite b (· ∈ parts) z y.place) {x : Access} {h : Option Held} (lands : Lands b parts z x.place)
    (writes : x.writes = true) (es : s.placeExists x.place = true)
    (et : t.placeExists (b.onStack z x.place) = true) (ps : s.put x.place h = some s')
    (pt : t.put (b.onStack z x.place) h = some t') :
    b.Beside parts z base acts (log ++ [x]) freed t' s' where
  cells := cells_put near lands.1 S.cells ps pt
  own := by
    intro a ha
    refine ⟨by rw [FrameStep.put_acts ps, FrameStep.put_acts pt]; exact (S.own a ha).1, fun name plain => ?_⟩
    have old := (S.own a ha).2 name plain
    rcases placeCases near.inside lands.1 with ⟨X, rest, hX, at', stands⟩ | ⟨_, stands⟩
    · rw [stands] at pt
      have ne : Root.binding a name ≠ x.place.root := by
        rw [at']
        intro e
        refine plain ?_
        rw [e]
        exact copy_is_copy z X.index
      rw [put_root_other ps ne, put_root_other pt (near.cell_not_own hX ha name)]
      exact old
    · rw [stands] at pt
      exact StorePut.pairedPut (q := ⟨.binding a name, []⟩) pt ps old
  copies := by
    intro r copy
    rcases placeCases near.inside lands.1 with ⟨X, rest, hX, _, stands⟩ | ⟨off, stands⟩
    · rw [stands] at pt
      rw [put_root_other pt (near.cell_not_copy hX copy)]
      exact S.copies r copy
    · rw [stands] at pt
      have ne : r ≠ x.place.root := by
        rintro rfl
        obtain ⟨i, hi, eq⟩ := lands.2 copy
        exact off i hi eq
      rw [put_root_other pt ne]
      exact S.copies r copy
  accessed := by
    intro y hy
    rcases List.mem_append.mp hy with old | new
    · exact projects_put near lands.1 (sites y old) S.cells es et ps pt (S.accessed y old)
    · rw [List.mem_singleton.mp new]
      exact projects_written near lands.1 S.cells es et ps pt
  kept := by
    intro p own free off
    rw [← S.kept p own free fun y hy => off y (List.mem_append_left _ hy)]
    exact (PlaceFrame.put_observe pt (off x (List.mem_append_right _ (List.mem_singleton_self _)) writes)).symm
  others := by
    rw [FrameStep.put_acts pt]
    exact S.others

/-- The member begins an activation with the same arguments on both sides, new
to both. -/
theorem begin (S : b.Beside parts z base acts log freed t s) {act : ActId} {args : List (String × Held)}
    (near : Near b parts z acts) (sites : ∀ y ∈ log, OnSite b (· ∈ parts) z y.place) (first : act ≠ (z, 0))
    (under : z <+: act.1) (fresh : ∀ name, s.root? (.binding act name) = none ∧ t.root? (.binding act name) = none) :
    b.Beside parts z base (fun a => acts a ∨ a = act) log freed (bindArgs t act args) (bindArgs s act args) := by
  have keep : ∀ (u : Store) (r : Root), (∀ n, r ≠ .binding act n) →
      (bindArgs u act args).root? r = u.root? r ∧ (bindArgs u act args).rootExists r = u.rootExists r :=
    fun u r ne => ⟨PlaceFrame.bind_root u act args r ne, bind_exists u act args ne⟩
  have mem : ∀ (u : Store) a, a ∈ (bindArgs u act args).acts ↔ a = act ∨ a ∈ u.acts := by
    intro u a
    rw [PlaceFrame.bind_acts, List.mem_cons]
  have new : ∀ name, (bindArgs t act args).root? (.binding act name) =
      (bindArgs s act args).root? (.binding act name) :=
    bind_same act args fun name => (fresh name).2.trans (fresh name).1.symm
  have cellRoot : ∀ cl ∈ parts, ∀ n, (b.starter.reached cl.cell).root ≠ .binding act n :=
    fun cl hc n e => near.cells cl hc act n e under
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro X hX
    have ks := keep s (X.copy (z, 0)).root fun n e => first (Root.binding.inj e).1.symm
    have kt := keep t _ (cellRoot X hX)
    exact projects_right ks.1 ks.2 (projects_left kt.1 kt.2 (S.cells X hX))
  · intro a ha
    by_cases eq : a = act
    · subst eq
      exact ⟨by rw [mem, mem]; simp, fun name _ => new name⟩
    · have old := S.own a (ha.resolve_right eq)
      have ne : ∀ name n, Root.binding a name ≠ .binding act n := fun _ _ e => eq (Root.binding.inj e).1
      refine ⟨by rw [mem, mem, old.1], fun name plain => ?_⟩
      rw [(keep t _ (ne name)).1, (keep s _ (ne name)).1]
      exact old.2 name plain
  · intro r copy
    rw [(keep t r ?_).1]
    · exact S.copies r copy
    · rintro n rfl
      exact first copy.1
  · intro y hy
    rcases placeCases near.inside (sites y hy) with ⟨X, rest, hX, at', stands⟩ | ⟨_, stands⟩
    · have ks := keep s y.place.root fun n e => first (by
        rw [at'] at e
        exact (Root.binding.inj e).1.symm)
      have kt := keep t (b.onStack z y.place).root (by
        rw [stands]
        exact cellRoot X hX)
      exact projects_right ks.1 ks.2 (projects_left kt.1 kt.2 (S.accessed y hy))
    · have old := S.accessed y hy
      rw [stands] at old ⊢
      by_cases at' : ∃ n, y.place.root = .binding act n
      · obtain ⟨n, e⟩ := at'
        refine projects_of_agrees (agrees_of_root ?_ ?_)
        · rw [e]
          exact new n
        · have live : ∀ u : Store, (bindArgs u act args).rootExists (.binding act n) = true := fun u =>
            List.contains_iff_mem.mpr ((mem u act).mpr (.inl rfl))
          rw [e, live, live]
      · have ks := keep s y.place.root fun n e => at' ⟨n, e⟩
        have kt := keep t y.place.root fun n e => at' ⟨n, e⟩
        exact projects_right ks.1 ks.2 (projects_left kt.1 kt.2 old)
  · intro p own free off
    have kt := keep t p.root fun n e => own act n e (.inr rfl)
    exact (observe_of_root kt.1 kt.2).trans (S.kept p (fun a n e h => own a n e (.inl h)) free off)
  · intro a ha
    rw [mem]
    exact ⟨fun h => (S.others a fun k => ha (.inl k)).mp (h.resolve_left fun e => ha (.inr e)),
      fun h => .inr ((S.others a fun k => ha (.inl k)).mpr h)⟩

/-- Both sides end an activation of the member that holds no copy: it is not
the member's first, or the site has no cell. -/
theorem drop (S : b.Beside parts z base acts log freed t s) (near : Near b parts z acts)
    (sites : ∀ y ∈ log, OnSite b (· ∈ parts) z y.place) {act : ActId} (own : acts act)
    (first : act ≠ (z, 0) ∨ b.cells = []) :
    b.Beside parts z base acts log freed (t.dropActivation act) (s.dropActivation act) := by
  have keep : ∀ (u : Store) (r : Root), (∀ n, r ≠ .binding act n) →
      (u.dropActivation act).root? r = u.root? r ∧ (u.dropActivation act).rootExists r = u.rootExists r := by
    intro u r ne
    refine ⟨FrameStep.root?_drop_other _ _ ne, ?_⟩
    cases r with
    | binding a name =>
      have ne : a ≠ act := fun e => ne name (by rw [e])
      have mem : a ∈ (u.dropActivation act).acts ↔ a ∈ u.acts :=
        ReplaySteps.memDrop.trans ⟨fun h => h.1, fun h => ⟨h, ne⟩⟩
      show (u.dropActivation act).acts.contains a = u.acts.contains a
      exact Bool.eq_iff_iff.mpr (by rw [List.contains_iff_mem, List.contains_iff_mem]; exact mem)
    | _ => rfl
  have gone : ∀ (u : Store) name, (u.dropActivation act).root? (.binding act name) = none ∧
      (u.dropActivation act).rootExists (.binding act name) = false := by
    intro u name
    refine ⟨FrameStep.root?_drop_self _ _ _, ?_⟩
    show (u.dropActivation act).acts.contains act = false
    rw [← Bool.not_eq_true, List.contains_iff_mem]
    exact fun h => (ReplaySteps.memDrop.mp h).2 rfl
  have cellRoot : ∀ cl ∈ parts, ∀ n, (b.starter.reached cl.cell).root ≠ .binding act n :=
    fun cl hc n e => near.cells cl hc act n e (near.under act own)
  have copyRoot : ∀ i, i < b.cells.length → ∀ n, (copyPlace (z, 0) i).root ≠ .binding act n := by
    intro i hi n e
    rcases first with ne | none
    · exact ne (Root.binding.inj e).1.symm
    · rw [none] at hi
      exact Nat.not_lt_zero _ hi
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro X hX
    have ks := keep s (X.copy (z, 0)).root (copyRoot X.index (near.inside X hX).bound)
    have kt := keep t _ (cellRoot X hX)
    exact projects_right ks.1 ks.2 (projects_left kt.1 kt.2 (S.cells X hX))
  · intro a ha
    refine ⟨?_, fun name plain => ?_⟩
    · show a ∈ t.acts.filter _ ↔ a ∈ s.acts.filter _
      rw [ReplaySteps.memDrop, ReplaySteps.memDrop, (S.own a ha).1]
    · by_cases eq : a = act
      · subst eq
        rw [(gone t name).1, (gone s name).1]
      · have ne : ∀ n, Root.binding a name ≠ .binding act n := fun _ e => eq (Root.binding.inj e).1
        rw [(keep t _ ne).1, (keep s _ ne).1]
        exact (S.own a ha).2 name plain
  · intro r copy
    by_cases at' : ∃ n, r = .binding act n
    · obtain ⟨n, rfl⟩ := at'
      exact (gone t n).1
    · rw [(keep t r fun n e => at' ⟨n, e⟩).1]
      exact S.copies r copy
  · intro y hy
    have old := S.accessed y hy
    rcases placeCases near.inside (sites y hy) with ⟨X, rest, hX, at', stands⟩ | ⟨_, stands⟩
    · have ks := keep s y.place.root (by
        rw [at']
        exact copyRoot X.index (near.inside X hX).bound)
      have kt := keep t (b.onStack z y.place).root (by
        rw [stands]
        exact cellRoot X hX)
      exact projects_right ks.1 ks.2 (projects_left kt.1 kt.2 old)
    · rw [stands] at old ⊢
      by_cases at' : ∃ n, y.place.root = .binding act n
      · obtain ⟨n, e⟩ := at'
        refine projects_of_agrees (agrees_of_root ?_ ?_)
        · rw [e, (gone t n).1, (gone s n).1]
        · rw [e, (gone t n).2, (gone s n).2]
      · have ks := keep s y.place.root fun n e => at' ⟨n, e⟩
        have kt := keep t y.place.root fun n e => at' ⟨n, e⟩
        exact projects_right ks.1 ks.2 (projects_left kt.1 kt.2 old)
  · intro p notOwn free off
    have kt := keep t p.root fun n e => notOwn act n e own
    exact (observe_of_root kt.1 kt.2).trans (S.kept p notOwn free off)
  · intro a ha
    show a ∈ t.acts.filter _ ↔ _
    rw [ReplaySteps.memDrop, S.others a ha]
    exact ⟨fun h => h.1, fun h => ⟨h, fun e => ha (e ▸ own)⟩⟩

/-- The root of a cleaned object is emptied below, where no cell, binding or
access of the step is. -/
theorem free (S : b.Beside parts z base acts log freed t s) {r : Root} (object : ∀ a name, r ≠ .binding a name)
    (cells : ∀ cl ∈ parts, (b.starter.reached cl.cell).root ≠ r)
    (off : ∀ y ∈ log, (b.onStack z y.place).root ≠ r) :
    b.Beside parts z base acts log (fun q => freed q ∨ q = r) (t.setRoot r none) s := by
  have keep : ∀ q, q ≠ r → (t.setRoot r none).root? q = t.root? q ∧
      (t.setRoot r none).rootExists q = t.rootExists q :=
    fun q ne => ⟨Store.root?_setRoot_other _ _ ne, rootExists_acts rfl q⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, S.others⟩
  · intro X hX
    have kt := keep _ (cells X hX)
    exact projects_left kt.1 kt.2 (S.cells X hX)
  · intro a ha
    refine ⟨(S.own a ha).1, fun name plain => ?_⟩
    rw [(keep _ (object a name).symm).1]
    exact (S.own a ha).2 name plain
  · intro q copy
    rw [(keep q ?_).1]
    · exact S.copies q copy
    · rintro rfl
      cases q with
      | binding a name => exact object a name rfl
      | _ => exact copy
  · intro y hy
    have kt := keep _ (off y hy)
    exact projects_left kt.1 kt.2 (S.accessed y hy)
  · intro p own free off
    have kt := keep p.root fun e => free (.inr e)
    exact (observe_of_root kt.1 kt.2).trans (S.kept p own (fun h => free (.inl h)) off)

end Kernel.MemberSite.Beside
