module

public import Whitefoot.RegionReads
public import Whitefoot.RegionSteps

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

def agrees (f : String → String) (i j : String → Option Int) : ObservationStep → Prop
  | .group (.interval a b) _ => j (f a) = i a ∧ j (f b) = i b
  | .group (.page a) _ | .group (.segment a) _ => j (f a) = i a
  | _ => True

private theorem group_renamed {t u : σ.Ty} {sel : SRowSelection} {r : StepR T} {picks : List (RunPick (Option Int))}
    (h : GroupSeen σ tc Fit i val t u sel r) (same : agrees f i j (.group sel picks)) :
    GroupSeen σ tc Fit j val t u (sel.rename f) r := by
  cases h with
  | interval plain hl hh alike =>
    obtain ⟨lo, hi⟩ := same
    exact .interval plain (lo.trans hl) (hi.trans hh) alike
  | page plain hi alike => exact .page plain (Eq.trans same hi) alike
  | segment plain hi alike => exact .segment plain (Eq.trans same hi) alike
  | window plain alike => exact .window plain alike

private theorem seen (h : Seen σ tc Fit i val ty o ts)
    (same : ∀ s ∈ o, agrees f i j s) : Seen σ tc Fit j val ty (o.map (ObservationStep.rename f)) ts := by
  induction h with
  | cut t _ => exact .cut t _
  | field hf _ ih => exact .field hf (ih fun _ hs => same _ (List.mem_cons_of_mem _ hs))
  | payload hv hi hf _ ih => exact .payload hv hi hf (ih fun _ hs => same _ (List.mem_cons_of_mem _ hs))
  | index plain named alike _ ih => exact .index plain named alike (ih fun _ hs => same _ (List.mem_cons_of_mem _ hs))
  | measure hm words => exact .measure hm words
  | group seen front narrows => exact .group (group_renamed seen (same _ List.mem_cons_self)) front narrows
  | picked seen ordered narrows reads _ ih =>
    exact .picked (group_renamed seen (same _ List.mem_cons_self)) ordered narrows reads
      (ih fun _ hs => same _ (List.mem_cons_of_mem _ hs))
  | counted ts seen ordered narrows =>
    exact .counted ts (group_renamed seen (same _ List.mem_cons_self)) ordered narrows
  | each plain alike one read more _ ih =>
    exact .each plain alike one read more (ih fun _ hs => same _ (List.mem_cons_of_mem _ hs))

private theorem run (h : RunSeen σ tc Fit i val ty o ts)
    (same : ∀ s ∈ o, agrees f i j s) : RunSeen σ tc Fit j val ty (o.map (ObservationStep.rename f)) ts := by
  cases h with
  | cut => exact .cut _
  | measure m _ _ => exact .measure m _ _
  | index he named h => exact .index he named (seen h fun _ hs => same _ (List.mem_cons_of_mem _ hs))
  | group he hl hh narrows =>
    obtain ⟨lo, hi⟩ := same _ List.mem_cons_self
    exact .group he (lo.trans hl) (hi.trans hh) narrows
  | picked he hl hh narrows reads h =>
    obtain ⟨lo, hi⟩ := same _ List.mem_cons_self
    exact .picked he (lo.trans hl) (hi.trans hh) narrows reads
      (seen h fun _ hs => same _ (List.mem_cons_of_mem _ hs))
  | counted ts he hl hh narrows =>
    obtain ⟨lo, hi⟩ := same _ List.mem_cons_self
    exact .counted ts he (lo.trans hl) (hi.trans hh) narrows

theorem goes {d : FormalReads} {t : T} (h : RegionReads.Goes σ tc d i val ty t o ts)
    (same : ∀ s ∈ o, agrees f i j s) : RegionReads.Goes σ tc d j val ty t (o.map (ObservationStep.rename f)) ts := by
  unfold RegionReads.Goes at h ⊢
  cases hm : d.mode with
  | none =>
    rw [hm] at h
    exact ⟨seen h.1 same, h.2⟩
  | some m =>
    rw [hm] at h
    exact ⟨run h.1 same, h.2⟩

private theorem measure {s : ObservationStep} {m : String} (eq : ObservationStep.rename f s = .measure m) : s = .measure m := by
  cases s with
  | group sel picks => cases eq
  | _ => exact eq

private theorem offsets (s : ObservationStep) : observedOffsets (ObservationStep.rename f s) = observedOffsets s := by
  cases s <;> rfl

theorem whole (f : String → String) (h : RegionReads.Whole o ts) :
    RegionReads.Whole (o.map (ObservationStep.rename f)) ts := by
  obtain ⟨len, none_, clear, nat, runs⟩ := h
  have same := offsets_map (g := ObservationStep.rename f) offsets o
  refine ⟨by rw [same, len], none_, fun m hm => ?_, fun z hz => nat z (by rw [same] at hz; exact hz), fun sel picks hg => ?_⟩
  · obtain ⟨r, hr, eq⟩ := List.mem_map.mp hm
    rw [measure eq] at hr
    exact clear m hr
  · obtain ⟨r, hr, eq⟩ := List.mem_map.mp hg
    cases r with
    | group sel' picks' =>
      cases eq
      exact runs sel' picks hr
    | _ => cases eq

/-- The same concrete steps count the substituted region. -/
theorem counted {d : FormalReads} {t : T} {row actual : RowRegion} {eval read : Term → Option Int}
    (h : CountedRow σ tc d eval val ty t row ts)
    (path : actual.region read = (row.region eval).map (ObservationStep.rename f))
    (same : ∀ s ∈ row.region eval, agrees f (fun x => eval (.name x)) (fun x => read (.name x)) s)
    (kind : actual.measured = row.measured) : CountedRow σ tc d read val ty t actual ts := by
  obtain ⟨steps, full, ends⟩ := h
  unfold CountedRow
  rw [path, kind]
  exact ⟨goes steps same, fun plain => whole f (full plain), ends⟩

private theorem path_map {pos : String → Option String} {p q : SPath} (ok : p.placed pos = some q) :
    q = p.map (SStep.rename fun n => (pos n).getD n) := by
  unfold SPath.placed at ok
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
      simp only [SStep.rename, hu, Option.getD_some]
    | _ => exact (Option.some.inj ha).symm

private theorem selection_map {pos : String → Option String} {s t : SRowSelection} (ok : s.placed pos = some t) :
    t = s.rename fun n => (pos n).getD n := by
  cases s with
  | interval a b =>
    obtain ⟨l, hl, ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp ok
    simp only [SRowSelection.rename, hl, hu, Option.getD_some]
  | page a | segment a =>
    obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp ok
    simp only [SRowSelection.rename, hu, Option.getD_some]
  | _ => exact (Option.some.inj ok).symm

private theorem rest_map {pos : String → Option String} : ∀ {l m : List (SRowSelection × SPath)},
    l.mapM (fun x => (x.1.placed pos).bind fun s => (x.2.placed pos).map (s, ·)) = some m →
      m = l.map fun x => (x.1.rename fun n => (pos n).getD n, x.2.map (SStep.rename fun n => (pos n).getD n))
  | [], _, ok => (Option.some.inj ok).symm
  | x :: l, m, ok => by
    rw [List.mapM_cons] at ok
    obtain ⟨a, ha, more⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨b, hb, last⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨s, hs, ha⟩ := Option.bind_eq_some_iff.mp ha
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp ha
    have eq : (s, p) :: b = m := Option.some.inj last
    rw [← eq, rest_map hb, selection_map hs, path_map hp, List.map_cons]

/-- A successful substitution has replaced every position it uses.
Only a call without an operation row reaches more by a window part. -/
theorem actual_write {info : CallInfo σ} {canon : String → String} {name r : String}
    {row actual : RowRegion} (ok : info.actualWrite canon (name, row) = some (r, actual)) :
    let names := fun n => ((info.values.lookup n).map canon).getD n
    let called := row.rename names
    actual = if (σ.rowOp info.callee).isSome then called else called.reached := by
  unfold CallInfo.actualWrite at ok
  obtain ⟨_, _, ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨p, hp, ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨q, hq, ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨s, hs, ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨m, hm, ok⟩ := Option.bind_eq_some_iff.mp ok
  have e := (Prod.mk.inj (Option.some.inj ok)).2
  rw [← e, path_map hp, path_map hq, selection_map hs, rest_map hm]
  rfl

private theorem step_agrees {eval : Term → Option Int} (a : SStep) : agrees f i j (a.observed eval) := by
  cases a with
  | field | payload => trivial
  | index n =>
    show agrees f i j (((eval (.name n)).map ObservationStep.index).getD .missing)
    cases eval (.name n) <;> trivial

/-- Only names actually used in the row have to be compared. This also
covers the subscripts of fields below a selected element. -/
theorem substituted_counted {d : FormalReads} {t : T} {row : RowRegion} {eval read : Term → Option Int}
    (h : CountedRow σ tc d eval val ty t row ts)
    (same : ∀ n ∈ row.positions, read (.name (f n)) = eval (.name n)) :
    CountedRow σ tc d read val ty t (row.rename f) ts := by
  refine counted (f := f) h (RowRegion.region_rename same) (fun s mem => ?_) (RowRegion.measured_rename f row)
  rcases List.mem_append.mp mem with front | tail
  · obtain ⟨a, _, rfl⟩ := List.mem_map.mp front
    exact step_agrees a
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp tail
    cases a with
    | step a => exact step_agrees a
    | measure => trivial
    | select sel picks =>
      have at_ : ∀ n ∈ sel.positions, read (.name (f n)) = eval (.name n) := fun n hn =>
        same n (RowRegion.positions_tail ha (List.mem_append_left _ hn))
      cases sel with
      | interval a b => exact ⟨at_ a List.mem_cons_self, at_ b (List.mem_cons_of_mem _ List.mem_cons_self)⟩
      | page a | segment a => exact at_ a List.mem_cons_self
      | _ => trivial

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
  have eq : actual = (row.rename names).reached := by
    have a := actual_write ok
    rw [body] at a
    exact a
  have values : ∀ n ∈ row.positions,
      ((actual.positions.map fun y => (y, idx y)).lookup (names n)).join = eval (.name n) := by
    intro n hn
    refine (lookup_index idx ?_).trans (same n hn)
    rw [eq, RowRegion.positions_reached, RowRegion.positions_rename]
    exact List.mem_map.mpr ⟨n, hn, rfl⟩
  refine ⟨row.rename names, eq, substituted_counted (f := names) h values, ?_⟩
  rw [RowRegion.positions_rename]
  intro y hy
  obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hy
  obtain ⟨k, hk⟩ := nat n hn
  exact ⟨k, (values n hn).trans hk⟩

end Kernel.DescribeProof.Returns.Positions
