import Whitefoot.OwnProofs.Interface
import Whitefoot.OwnProofs.Overlap
import Whitefoot.OwnProofs.Store

/-!
# Part L4, block F, part 3 (#930): a call and a return keep the frame invariant

The proofs of `CallEntryAgrees` and `ReturnAgrees`, each a theorem of
namespace `Kernel` whose type is the statement, listed in
`Whitefoot/theorems.txt` under this file. Each may take block D's
`RowEventsAgree`, block E's `EdgeKeepsAgreement`, part 4's
`SuspendedFramesAgree`, block B's `OverlapSound` and the soundness of the
judgment that a write may be a proper prefix of a reference's place for a
call's written paths as premises.
`research/investigations/spec-redesign/LEAN-L4.md`, "Block F's parts", gives
the argument and the corrections of other blocks this part waits for.
-/

namespace Kernel

variable {C P Ty : Type}

/-- A call compares the substituted paths at its running frame. The
node's answers already hold there, with no premise about races. -/
theorem Realized.StepFrom.disjoint [Code C P] [DecidableEq Ty] {R : Realized C P Ty}
    {m m' : Machine P} {s : StrandId} {st : Strand P} {f : Frame P} {rest : List (Frame P)}
    {fn j : Nat} (h : R.StepFrom m s st m') (hp : st.pending = []) (hm : st.mode = .run)
    (hs : st.frames = f :: rest) (hn : R.nodeOf f.point = some (fn, j))
    (p q : RPlace Ty) (hj : judge R.tc (R.pr fn j) p q = .disjoint)
    (hbp : boundsHold R.tc (R.val m f) m.store f.act p = true)
    (hbq : boundsHold R.tc (R.val m f) m.store f.act q = true)
    (hsp : shapedAlong R.tc (R.val m f) m.store f.act p = true)
    (hsq : shapedAlong R.tc (R.val m f) m.store f.act q = true) :
    ∀ a ∈ R.places m f p, ∀ b ∈ R.places m f q, a.overlaps b = false := by
  obtain ⟨⟨hreal, hprov, hreach, _⟩, hagree, hst, hstep⟩ := h
  obtain ⟨_, _, hnext⟩ := stepBy_next hstep
  have hend := (stepStrand_next_shape hnext).1
  have hrun : RunningFrame R.code R.env m s st f := ⟨hreach, hend, hst, hp, hm, rest, hs⟩
  have hstack := hagree.2 hend s st hst
  rw [hs] at hstack
  obtain ⟨_, _, _, _, _, _, _, hf⟩ := hstack.1
  simp only [frameAgrees, Bool.and_eq_true] at hf
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hcells⟩ := hreal
  exact ov_disjoint hcells (hprov m s st f fn j hrun hn) hf.1.2.2 p q hj hbp hbq hsp hsq

/-! ## The names and values bound on entry -/

private theorem entryName_eq (x : String) : entryName x = "$in" ++ x := by
  first | rfl | simp [entryName]

private theorem entryName_inj {x y : String} (h : entryName x = entryName y) : x = y := by
  rw [entryName_eq, entryName_eq, ← String.toList_inj, String.toList_append, String.toList_append] at h
  exact String.toList_inj.mp (List.append_cancel_left h)

private theorem machineName_entry (x : String) : machineName (entryName x) = true := by
  apply Bool.or_eq_true.mpr
  left
  rw [entryName_eq, String.startsWith_string_iff, String.toList_append]
  exact ⟨['i', 'n'] ++ x.toList, rfl⟩

/-- Each parameter and each entry copy has its own binding. Entry names
start with the reserved prefix, and only reference parameters get copies. -/
theorem boundNames_nodup [DecidableEq Ty] {prog : Program Ty} {b : Body Ty}
    (h : namesFormed prog = true) (hb : b ∈ prog) : b.boundNames.Nodup := by
  unfold namesFormed at h
  obtain ⟨hd, hn⟩ := Bool.and_eq_true.mp (List.all_eq_true.mp h b hb)
  have hnames : (b.params.map (·.1)).Nodup := of_decide_eq_true hd
  apply List.nodup_append.mpr
  refine ⟨hnames, ?_, ?_⟩
  · have href : ((b.params.filter (·.2.2 == .ref)).map (·.1)).Nodup :=
      List.Pairwise.sublist (List.Sublist.map _ List.filter_sublist) hnames
    simpa only [List.map_map, Function.comp_def] using
      ov_nodup_map_on entryName _ (fun _ _ _ _ e => entryName_inj e) href
  · intro x hx y hy he
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hy
    rw [List.map_append] at hn
    have hres := List.all_eq_true.mp hn x
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hx)))
    simp [he, machineName_entry] at hres

private theorem fold_bind_other (act : ActId) (r : Root) (args : List (String × Held)) (s : Store)
    (h : ∀ x ∈ args.map Prod.fst, r ≠ .binding act x) :
    (args.foldl (fun st a => st.setRoot (.binding act a.1) (some a.2)) s).root? r = s.root? r := by
  induction args generalizing s with
  | nil => rfl
  | cons a args ih =>
    rw [List.foldl_cons, ih _ (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    exact Store.root?_setRoot_other _ _ (h a.1 List.mem_cons_self)

/-- Binding the arguments preserves every root outside the new activation. -/
theorem bindArgs_other (s : Store) (act : ActId) (args : List (String × Held)) (r : Root)
    (h : ∀ x, r ≠ .binding act x) : (bindArgs s act args).root? r = s.root? r := by
  exact fold_bind_other act r args (s.beginActivation act) (fun x _ => h x)

/-- The fold that binds a parameter or entry copy leaves its own argument
there, since no later binding has the same name. -/
theorem bindArgs_lookup (s : Store) (act : ActId) (args : List (String × Held)) {x : String} {v : Held}
    (hd : (args.map Prod.fst).Nodup) (hv : (x, v) ∈ args) :
    (bindArgs s act args).root? (.binding act x) = some v := by
  change (args.foldl (fun st a => st.setRoot (.binding act a.1) (some a.2))
    (s.beginActivation act)).root? (.binding act x) = some v
  generalize s.beginActivation act = store
  induction args generalizing store with
  | nil => cases hv
  | cons a args ih =>
    rw [List.map_cons, List.nodup_cons] at hd
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hv with he | hm
    · subst a
      rw [fold_bind_other]
      · exact Store.root?_setRoot_self _ _ _
      · intro y hy hxy
        cases hxy
        exact hd.1 hy
    · exact ih _ hd.2 hm

end Kernel
