module

public import Whitefoot.RegionReads
public import Whitefoot.StateCall

/-!
# Positions in a write after argument substitution

A subscript in an observation is already an integer. A page, segment
or interval still names its positions. Renaming these names preserves
the correspondence with chapter 9 when they have the same values.
-/

@[expose] public section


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
    cases (σ.rowOp info.callee).isSome <;> simp [substitute, selection, RowRegion.reached]
  | _ =>
    simp at rest
    rw [← rest.2]
    simp [substitute, selection, RowRegion.reached]

def observe (eval : Term → Option Int) (s : SStep) : ObservationStep :=
  match s with
  | .field a => .field a
  | .payload v a => .payload v a
  | .index x => ((eval (.name x)).map ObservationStep.index).getD .missing

def middle (part : SRowSelection) : ObservationPath :=
  match part with
  | .whole => []
  | .measure m => [.measure m]
  | sel => [.group sel]

private theorem observe_map {p : SPath} {eval read : Term → Option Int}
    (same : ∀ n ∈ p.subscripts, read (.name (f n)) = eval (.name n)) :
    (p.map (step f)).map (observe read) = (p.map (observe eval)).map (rename f) := by
  rw [List.map_map, List.map_map]
  refine List.map_congr_left fun s hs => ?_
  cases s with
  | field | payload => rfl
  | index n =>
    have eq := same n (List.mem_filterMap.mpr ⟨.index n, hs, rfl⟩)
    dsimp only [Function.comp_apply, step, observe]
    rw [eq]
    cases eval (.name n) <;> rfl

private theorem observe_agrees {p : SPath} {eval : Term → Option Int} {s : ObservationStep}
    (mem : s ∈ p.map (observe eval)) : agrees f i j s := by
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp mem
  cases a with
  | field | payload => trivial
  | index n =>
    dsimp only [observe]
    cases eval (.name n) <;> trivial

theorem positions (f : String → String) (row : RowRegion) :
    (substitute f row).positions = row.positions.map f := by
  have path (p : SPath) : SPath.subscripts (p.map (step f)) = p.subscripts.map f := by
    induction p with
    | nil => rfl
    | cons s p ih =>
      cases s with
      | field | payload => exact ih
      | index n => exact congrArg (List.cons (f n)) ih
  obtain ⟨p, sel, q⟩ := row
  simp only [substitute, RowRegion.positions, path, List.map_append]
  cases sel <;> rfl

/-- Only names actually used in the row have to be compared. This also
covers the subscripts of fields below a selected element. -/
theorem substituted_counted {d : FormalReads} {t : T} {row : RowRegion} {eval read : Term → Option Int}
    (h : CountedRow σ tc d eval val ty t row ts)
    (same : ∀ n ∈ row.positions, read (.name (f n)) = eval (.name n)) :
    CountedRow σ tc d read val ty t (substitute f row) ts := by
  obtain ⟨p, sel, q⟩ := row
  refine counted (f := f) h ?_ ?_ ?_
  · change (p.map (step f)).map (observe read) ++ middle (selection f sel) ++ (q.map (step f)).map (observe read) =
      (p.map (observe eval) ++ middle sel ++ q.map (observe eval)).map (rename f)
    rw [List.map_append, List.map_append,
      observe_map (f := f) (eval := eval) (read := read) (p := p) (fun n hn =>
        same n (List.mem_append_left _ (List.mem_append_left _ hn))),
      observe_map (f := f) (eval := eval) (read := read) (p := q) (fun n hn =>
        same n (List.mem_append_right _ hn))]
    cases sel <;> rfl
  · intro s mem
    change s ∈ p.map (observe eval) ++ middle sel ++ q.map (observe eval) at mem
    rcases List.mem_append.mp mem with initial | suffix
    · rcases List.mem_append.mp initial with front | group
      · exact observe_agrees front
      cases sel with
      | whole => cases group
      | interval a b =>
        rw [List.mem_singleton.mp group]
        exact ⟨same a (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)),
          same b (List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)))⟩
      | page a | segment a =>
        rw [List.mem_singleton.mp group]
        exact same a (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))
      | _ => rw [List.mem_singleton.mp group]; trivial
    · exact observe_agrees suffix
  · cases sel <;> rfl

private theorem lookup_index (idx : String → Option Int) {ns : List String} {n : String} (mem : n ∈ ns) :
    ((ns.map fun x => (x, idx x)).lookup n).join = idx n := by
  induction ns with
  | nil => cases mem
  | cons a ns ih =>
    by_cases eq : n = a
    · subst a
      simp
    · have miss : (n == a) = false := by simp [eq]
      simpa only [List.map_cons, List.lookup, miss] using ih ((List.mem_cons.mp mem).resolve_left eq)

private theorem reached_positions (row : RowRegion) : row.reached.positions = row.positions := by
  obtain ⟨p, sel, q⟩ := row
  cases sel <;> rfl

/-- The caller saves a list of position values. Its lookup agrees on
every name of the substituted row, even if several formals were given
the same actual. Widening a window part leaves that list unchanged. -/
theorem actual_counted {info : CallInfo σ} {canon : String → String} {name r : String}
    {row actual : RowRegion} {d : FormalReads} {t : T} {eval : Term → Option Int}
    (idx : String → Option Int) (body : σ.rowOp info.callee = none)
    (ok : info.actualWrite canon (name, row) = some (r, actual))
    (h : CountedRow σ tc d eval val ty t row ts)
    (nat : ∀ n ∈ row.positions, ∃ k : Nat, eval (.name n) = some (k : Int))
    (same : ∀ n ∈ row.positions, idx (((info.values.lookup n).map canon).getD n) = eval (.name n)) :
    let read := fun term : Term => match term with
      | .name x => ((actual.positions.map fun y => (y, idx y)).lookup x).join
      | _ => none
    ∃ called, actual = called.reached ∧ CountedRow σ tc d read val ty t called ts ∧
      ∀ n ∈ called.positions, ∃ k : Nat, read (.name n) = some (k : Int) := by
  let names := fun n => ((info.values.lookup n).map canon).getD n
  have eq : actual = (substitute names row).reached := by
    have a := actual_write ok
    rw [body] at a
    exact a
  have values : ∀ n ∈ row.positions,
      ((actual.positions.map fun y => (y, idx y)).lookup (names n)).join = eval (.name n) := by
    intro n hn
    refine (lookup_index idx ?_).trans (same n hn)
    rw [eq, reached_positions, positions]
    exact List.mem_map.mpr ⟨n, hn, rfl⟩
  refine ⟨substitute names row, eq, substituted_counted (f := names) h values, ?_⟩
  rw [positions]
  intro y hy
  obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hy
  obtain ⟨k, hk⟩ := nat n hn
  exact ⟨k, (values n hn).trans hk⟩

end Kernel.DescribeProof.Returns.Positions
