import Whitefoot.RegionReads
import Whitefoot.StateCall

/-!
# Positions in a write after argument substitution

A subscript in an observation is already an integer. A page, segment
or interval still names its positions. Renaming these names preserves
the correspondence with chapter 9 when they have the same values.
-/

namespace Kernel.DescribeProof.Returns.Positions

open RegionReads

variable {σ : StateSetting} {T : Type} {tc : TypeCells T} {val : Valuation}
  {f : String → String} {i j : String → Option Int} {o : ObservationPath}
  {ts : List (StepR T)} {ty : σ.Ty} {Fit : T → Owned → Prop}

def rename (f : String → String) : ObservationStep → ObservationStep
  | .group (.interval a b) => .group (.interval (f a) (f b))
  | .group (.page a) => .group (.page (f a))
  | .group (.segment a) => .group (.segment (f a))
  | s => s

def agrees (f : String → String) (i j : String → Option Int) : ObservationStep → Prop
  | .group (.interval a b) => j (f a) = i a ∧ j (f b) = i b
  | .group (.page a) | .group (.segment a) => j (f a) = i a
  | _ => True

private theorem seen (h : Seen σ tc Fit i val ty o ts)
    (same : ∀ s ∈ o, agrees f i j s) : Seen σ tc Fit j val ty (o.map (rename f)) ts := by
  induction h with
  | cut t _ => exact .cut t _
  | field hf _ ih => exact .field hf (ih fun _ hs => same _ (List.mem_cons_of_mem _ hs))
  | payload hv hi hf _ ih => exact .payload hv hi hf (ih fun _ hs => same _ (List.mem_cons_of_mem _ hs))
  | index plain named alike _ ih => exact .index plain named alike (ih fun _ hs => same _ (List.mem_cons_of_mem _ hs))
  | measure hm words => exact .measure hm words
  | interval plain hl hh alike =>
    obtain ⟨lo, hi⟩ := same _ List.mem_cons_self
    exact .interval plain (lo.trans hl) (hi.trans hh) alike
  | page plain hi alike => exact .page plain (Eq.trans (same _ List.mem_cons_self) hi) alike
  | segment plain hi alike => exact .segment plain (Eq.trans (same _ List.mem_cons_self) hi) alike
  | window plain alike => exact .window plain alike

private theorem run (h : RunSeen σ tc Fit i val ty o ts)
    (same : ∀ s ∈ o, agrees f i j s) : RunSeen σ tc Fit j val ty (o.map (rename f)) ts := by
  cases h with
  | cut => exact .cut _
  | measure m _ _ => exact .measure m _ _
  | index he named h => exact .index he named (seen h fun _ hs => same _ (List.mem_cons_of_mem _ hs))
  | interval he hl hh =>
    obtain ⟨lo, hi⟩ := same _ List.mem_cons_self
    exact .interval he (lo.trans hl) (hi.trans hh)

theorem goes {d : FormalReads} {t : T} (h : RegionReads.Goes σ tc d i val ty t o ts)
    (same : ∀ s ∈ o, agrees f i j s) : RegionReads.Goes σ tc d j val ty t (o.map (rename f)) ts := by
  unfold RegionReads.Goes at h ⊢
  cases hm : d.mode with
  | none =>
    rw [hm] at h
    exact ⟨seen h.1 same, h.2⟩
  | some m =>
    rw [hm] at h
    exact ⟨run h.1 same, h.2⟩

private theorem measure {s : ObservationStep} {m : String} (eq : rename f s = .measure m) : s = .measure m := by
  cases s with
  | group sel => cases sel <;> cases eq
  | _ => exact eq

private theorem index {s : ObservationStep} {z : Int} (eq : rename f s = .index z) : s = .index z := by
  cases s with
  | group sel => cases sel <;> cases eq
  | _ => exact eq

theorem whole (f : String → String) (h : RegionReads.Whole val o ts) :
    RegionReads.Whole val (o.map (rename f)) ts := by
  obtain ⟨len, none_, clear, reads⟩ := h
  refine ⟨by rw [List.length_map, len], none_, fun m hm => ?_, fun k z b s hz hs => ?_⟩
  · obtain ⟨r, hr, eq⟩ := List.mem_map.mp hm
    rw [measure eq] at hr
    exact clear m hr
  · rw [List.getElem?_map] at hz
    obtain ⟨r, hr, eq⟩ := Option.map_eq_some_iff.mp hz
    rw [index eq] at hr
    exact reads k z b s hr hs

/-- The same concrete steps count the substituted region. -/
theorem counted {d : FormalReads} {t : T} {row actual : RowRegion} {eval read : Term → Option Int}
    (h : CountedRow σ tc d eval val ty t row ts)
    (path : actual.region read = (row.region eval).map (rename f))
    (same : ∀ s ∈ row.region eval, agrees f (fun x => eval (.name x)) (fun x => read (.name x)) s)
    (kind : actual.measured = row.measured) : CountedRow σ tc d read val ty t actual ts := by
  obtain ⟨steps, full, ends⟩ := h
  unfold CountedRow
  rw [path, kind]
  exact ⟨goes steps same, fun plain => whole f (full plain), ends⟩

def step (f : String → String) : SStep → SStep
  | .index n => .index (f n)
  | s => s

def selection (f : String → String) : SRowSelection → SRowSelection
  | .interval a b => .interval (f a) (f b)
  | .page a => .page (f a)
  | .segment a => .segment (f a)
  | s => s

def substitute (f : String → String) (row : RowRegion) : RowRegion :=
  ⟨row.path.map (step f), selection f row.selection, row.suffix.map (step f)⟩

private theorem path_map {pos : String → Option String} {p q : SPath}
    (ok : p.mapM (fun s => match s with
      | .index n => (pos n).map SStep.index
      | s => some s) = some q) :
    q = p.map (step fun n => (pos n).getD n) := by
  induction p generalizing q with
  | nil => exact (Option.some.inj ok).symm
  | cons s p ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨a, ha, more⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨b, hb, last⟩ := Option.bind_eq_some_iff.mp more
    have eq : a :: b = q := Option.some.inj last
    rw [← eq, ih hb, List.map_cons]
    congr 1
    cases s with
    | index n =>
      obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp ha
      simp only [step, hu, Option.getD_some]
    | _ => exact (Option.some.inj ha).symm

/-- A successful substitution has replaced every position it uses.
Only a call without an operation row widens the terminal window part. -/
theorem actual_write {info : CallInfo σ} {canon : String → String} {name r : String}
    {row actual : RowRegion} (ok : info.actualWrite canon (name, row) = some (r, actual)) :
    let names := fun n => ((info.values.lookup n).map canon).getD n
    let called := substitute names row
    actual = if (σ.rowOp info.callee).isSome then called else called.reached := by
  obtain ⟨path, part, suffix⟩ := row
  unfold CallInfo.actualWrite at ok
  obtain ⟨_, _, rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨p, hp, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨q, hq, rest⟩ := Option.bind_eq_some_iff.mp rest
  have ep := path_map (pos := fun n => (info.values.lookup n).map canon) (p := path) hp
  have eq := path_map (pos := fun n => (info.values.lookup n).map canon) (p := suffix) hq
  subst p q
  cases part with
  | interval a b =>
    cases ha : info.values.lookup a <;> cases hb : info.values.lookup b <;>
      simp [ha, hb] at rest
    rw [← rest.2]
    simp [substitute, selection, ha, hb, RowRegion.reached]
  | page a | segment a =>
    cases ha : info.values.lookup a <;> simp [ha] at rest
    rw [← rest.2]
    simp [substitute, selection, ha, RowRegion.reached]
  | window w =>
    simp at rest
    rw [← rest.2]
    cases h : (σ.rowOp info.callee).isSome <;> simp [h, substitute, selection, RowRegion.reached]
  | _ =>
    simp at rest
    rw [← rest.2]
    simp [substitute, selection, RowRegion.reached]

end Kernel.DescribeProof.Returns.Positions
