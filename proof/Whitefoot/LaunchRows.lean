import Whitefoot.LaunchFrames
import Whitefoot.OwnProofs.RowCuts

/-! # Two members below the field paths their caller compared [EFF-5, PAR-2] -/

namespace Kernel.LaunchFrame

open RowComparison Joins

variable {T K : Type} {m : Machine SourcePt} {f : Frame SourcePt}

def image (f : Frame SourcePt) : Sel → Sel
  | .one p => .one (p.renamed (rename f))
  | .elems b es => .elems ⟨b.toPlace.renamed (rename f), b.keyed⟩ (es.map (Place.renamed (rename f)))

private theorem reach (f : Frame SourcePt) (x : Sel) :
    (image f x).reach = x.reach.map (Place.renamed (rename f)) := by
  cases x with
  | one => rfl
  | elems b es => cases h : b.keyed <;> simp [image, Sel.reach, h] <;> rfl

private theorem cover (f : Frame SourcePt) (a b : Place) :
    (a.renamed (rename f)).covers (b.renamed (rename f)) = a.covers b := by
  apply Bool.eq_iff_iff.mpr
  exact ⟨fun h => by simpa only [twice] using Place.renamed_covers (g := rename f) h, Place.renamed_covers⟩

private theorem apart {x y : Sel} (f : Frame SourcePt) (h : x.Apart y) : (image f x).Apart (image f y) := by
  have base {u v : Sel} (a : u.Apart v) :
      ∀ p ∈ (image f u).reach, ∀ b ∈ (image f v).base?, p.covers b = false := by
    rw [reach]
    intro p hp b hb
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hp
    cases v with
    | one => cases hb
    | elems d es =>
      cases hb
      exact (cover f z d).trans (a.2.1 z hz d rfl)
  refine ⟨?_, base h, base h.swap⟩
  rw [reach, reach]
  intro p hp q hq
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hp
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hq
  exact Bool.eq_false_iff.mpr fun bad =>
    Bool.eq_false_iff.mp (h.1 a ha b hb) (Place.renamed_overlaps (inverse f) bad)

private theorem clear {x y : Sel} (f : Frame SourcePt) (h : x.clears y) :
    (image f x).clears (image f y) := by
  have storage : (image f y).storage = y.storage.renamed (rename f) := by cases y <;> rfl
  have ne (a b : Place) : (a.renamed (rename f) != b.renamed (rename f)) = (a != b) := by
    simp [bne, beq_iff_eq, (injective f).eq_iff]
  unfold Sel.clears
  rw [storage]
  cases x with
  | one p => simpa [Sel.clears, Sel.holds, Sel.places, image, cover] using h
  | elems b es =>
    change ((es.map (Place.renamed (rename f))).any (fun p => p.covers (y.storage.renamed (rename f))) ||
      (b.keyed && ((b.below [Layout.lengths]).renamed (rename f)).covers (y.storage.renamed (rename f)) &&
        y.storage.renamed (rename f) != (b.below [Layout.lengths]).renamed (rename f))) = false
    rw [cover, ne, List.any_map]
    simpa [Function.comp_def, cover, Sel.clears, Sel.holds, Sel.places] using h

/-- An entry binding of the enclosing function as seen by the launch. -/
def EntryAt (m : Machine SourcePt) (f : Frame SourcePt) (act : ActId) (x : String) : Prop :=
  m.store.root? (.binding (ownerOf f.point.inside f.act (entryName x)) (entryName x)) =
    m.store.root? (.binding act (entryName x))

private theorem lookup (s : Store) (f : Frame SourcePt) (r : Root) :
    (s.renamed (rename f)).root? (rename f r) = (s.root? r).map (Held.renamed (rename f)) := by
  have eq (x : Root) : (rename f x == rename f r) = (x == r) := by
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq, beq_iff_eq]
    exact (Function.LeftInverse.injective (inverse f)).eq_iff
  simp [Store.root?, Store.renamed, List.find?_map, Function.comp_def, eq]

private theorem root {act : ActId} {x : String} (e : EntryAt m f act x) :
    rootSel (launchStore m f) f.act (.refParam x) = (rootSel m.store act (.refParam x)).map (image f) := by
  have l := lookup m.store f (rename f (.binding f.act (entryName x)))
  rw [inverse] at l
  have g : rename f (.binding f.act (entryName x)) =
      .binding (ownerOf f.point.inside f.act (entryName x)) (entryName x) := by simp [rename, swapOwner]
  rw [g, show _ = _ from e] at l
  unfold rootSel
  rw [show launchStore m f = m.store.renamed (rename f) from rfl, l]
  cases m.store.root? (.binding act (entryName x)) with
  | none => rfl
  | some a => cases a <;> rfl

def fields (T : Type) (x : String) (ns : List Nat) : RPlace T :=
  ⟨.refParam x, ns.map StepR.field⟩

variable [DecidableEq T] {tc : TypeCells T} {val : Valuation} {act : ActId} {x : String} {ns : List Nat}

private theorem noDeref (T : Type) [DecidableEq T] (x : String) (ns : List Nat) :
    (fields T x ns).hasDeref = false := by
  apply Bool.eq_false_iff.mpr
  simp [RPlace.hasDeref, fields, List.contains_iff_mem]

private theorem held (s : Store) : (fields T x ns).heldAt tc val s act = true := by
  simp only [RPlace.heldAt, noDeref, Bool.not_false, Bool.true_and, boundsHold, boundedIn, shapedAlong,
    Bool.and_eq_true, List.all_eq_true, fields, List.getElem?_map]
  constructor <;> intro i _ <;> cases ns[i]? <;> simp [Sel.stepShaped]

private theorem fieldSelection (e : EntryAt m f act x) (v : Valuation) (ns : List Nat) :
    concretize siteCells v (launchStore m f) f.act (fields String x ns) =
      (concretize tc val m.store act (fields T x ns)).map (image f) := by
  unfold concretize fields
  simp only [root e]
  generalize rootSel m.store act (.refParam x) = o
  induction ns generalizing o with
  | nil => rfl
  | cons n ns ih =>
    simp only [List.map_cons, List.foldl_cons]
    have step : ((o.map (image f)).bind fun a => selStep siteCells v (launchStore m f) a (.field n)) =
        (o.bind fun a => selStep tc val m.store a (.field n)).map (image f) := by
      cases o with
      | none => rfl
      | some a => cases a <;> rfl
    rw [step]
    exact ih _

/-- A successful walk below the named fields determines their selection,
including when the final selection is an empty range. -/
private theorem below {p : RPlace String} {v : Valuation} {z : Sel}
    (e : EntryAt m f act x) (hr : p.root = .refParam x)
    (pre : ns.map (StepR.field (Ty := String)) <+: p.steps)
    (hd : StepR.deref ∉ p.steps)
    (hz : concretize siteCells v (launchStore m f) f.act p = some z) :
    ∃ u, (fields T x ns).Stands tc val m.store act u ∧ Encloses (some (image f u)) z.places z.base? := by
  obtain ⟨tail, steps⟩ := pre
  have cut : p.steps = (fields String x ns).steps ++ tail := steps.symm
  unfold concretize at hz
  rw [hr, cut, List.foldl_append] at hz
  change tail.foldl (ovStep siteCells v (launchStore m f))
    (concretize siteCells v (launchStore m f) f.act (fields String x ns)) = some z at hz
  rw [fieldSelection (tc := tc) (val := val) e] at hz
  have enc := enclose_prefix (tc := siteCells) (v := v) (st := launchStore m f) tail
    ((concretize tc val m.store act (fields T x ns)).map (image f))
    (fun a ha eq => hd (by rw [cut]; exact List.mem_append.mpr (.inr (eq ▸ ha))))
    (ts := z.places) (base := z.base?) (by rw [hz]; exact encloses_self z)
  obtain ⟨_, someSel⟩ := present enc
  obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp someSel
  rw [someSel] at enc
  exact ⟨u, ⟨held _, hu⟩, enc⟩

end Kernel.LaunchFrame
