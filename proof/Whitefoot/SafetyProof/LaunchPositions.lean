import Whitefoot.SafetyProof.LaunchBindings
import Whitefoot.CallProof.MemberStart

namespace Kernel.MemberEntry

open CallProof

/-- A repeated statement or an equal pair of argument lists must not
allow a different occurrence to supply this member. -/
theorem mappedAt {A B E : Type} {f : A → Except E B} {xs : List A} {ys : List B}
    (made : xs.mapM f = .ok ys) (i : Nat) (hi : i < ys.length) :
    ∃ x, xs[i]? = some x ∧ f x = .ok ys[i] := by
  induction xs generalizing ys i with
  | nil =>
    simp only [List.mapM_nil] at made
    cases made
    simp at hi
  | cons x xs ih =>
    simp only [List.mapM_cons] at made
    cases h : f x with
    | error e => rw [h] at made; cases made
    | ok y =>
      cases t : xs.mapM f with
      | error e => rw [h, t] at made; cases made
      | ok zs =>
        rw [h, t] at made
        cases made
        cases i with
        | zero => exact ⟨x, rfl, h⟩
        | succ i => exact ih t i (Nat.lt_of_succ_lt_succ hi)

abbrev Entries := List (SourcePt × List (String × Held))

/-- The values saved by the loop header, before the implementation
chooses any iteration. The index comes from the actual batch. -/
theorem iterationAt {prm : RowParams} {src : Source} {s : SourceSite} {pt : SourcePt} {act : ActId}
    {es : Entries} {cs : List Cell} {q : SourcePt} {f : SourceFn} {pi : PosInfo}
    {lo hi : Int} {refs : List (String × Held)} {inside : Option MemberAt}
    (fn : src.fn? s.fn = some f) (info : posInfo f s.first = some pi)
    (loop : s.form ≠ .run) (saved : pt.caller = some (.launch (some (lo, hi)) refs inside))
    (row : siteRow prm src s pt act = .finish (.overlap es cs q))
    (i : Nat) (index : i < es.length) :
    let w := loopMember s.fn f pt.inside act s.first pi (pt.refs.map (·.1))
    i < (hi - lo).toNat ∧
    es[i].2 = (loopBinder pi.stmt s.first, Held.owned (.int 64 false (lo + i))) ::
      (w.inputs ++ pt.refs) := by
  cases into : enterWith f.body s.first 0 with
  | none =>
    cases form : s.form with
    | run => exact absurd form loop
    | loop | certified => simp [siteRow, fn, info, form, into, saved] at row
  | some first =>
    obtain ⟨⟨pos, phase⟩, passed⟩ := first
    cases form : s.form with
    | run => exact absurd form loop
    | loop | certified =>
      simp only [siteRow, fn, info, form, into, saved] at row
      cases row
      exact ⟨by simpa using index, by simp⟩

variable {code : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
  {p j : Nat} {st : Strand SourcePt} {g : Frame SourcePt} {es : Entries}
  {cs : List Cell} {q : SourcePt} {y : StrandId} {k : MemberKey}

theorem sourceLaunchRow (L : MemberLaunch code env ms p j st g es cs q y k) :
    ∃ s, code.code.siteAt g.point = some s ∧
      s.Launches code.code.base.params code.code.base.source g.point g.act es ∧
      cs = s.launchCells code.code.base.params code.code.base.source g.point g.act ∧
      siteRow code.code.base.params code.code.base.source s g.point g.act = .finish (.overlap es cs q) := by
  obtain ⟨_, _, _, ready⟩ := L.running
  obtain ⟨s, site, made, cells, finish⟩ := SiteCode.launch_row (c := code.code) ready.row
  refine ⟨s, site, made, cells, ?_⟩
  change code.code.rowAt g.point g.act = _ at finish
  simpa only [SiteCode.rowAt, site] using finish

theorem installedLast (L : MemberLaunch code env ms p j st g es cs q y k)
    (prior : List (String × Held)) (x : String) (v : Held) (rest : List (String × Held))
    (args : (es[k.index]'L.index).2 = prior ++ (x,v) :: rest)
    (last : x ∉ rest.map Prod.fst) (plain : x.startsWith copyPrefix = false) :
    (ms (j+1)).store.root? (.binding (y,0) x) = some v := by
  have apart : ∀ arg ∈ Launch.copies cs, arg.1 ≠ x := by
    intro arg mem eq
    have h := Launch.copyNames cs arg mem
    rw [eq, plain] at h
    contradiction
  rw [L.argument x apart, args]
  exact lastArgument _ _ _ _ _ _ last

theorem installedIteration (L : MemberLaunch code env ms p j st g es cs q y k)
    {s : SourceSite} {f : SourceFn} {pi : PosInfo}
    {lo hi : Int} {refs : List (String × Held)} {inside : Option MemberAt}
    (site : code.code.siteAt g.point = some s)
    (fn : code.code.base.source.fn? s.fn = some f) (info : posInfo f s.first = some pi)
    (loop : s.form ≠ .run) (saved : g.point.caller = some (.launch (some (lo, hi)) refs inside))
    (low : 0 ≤ lo) (high : hi < 2 ^ 64)
    (plain : (loopBinder pi.stmt s.first).startsWith copyPrefix = false)
    (distinct : loopBinder pi.stmt s.first ∉
      ((loopMember s.fn f g.point.inside g.act s.first pi (g.point.refs.map (·.1))).inputs ++
        g.point.refs).map Prod.fst) :
    (ms (j+1)).store.root? (.binding (y,0) (loopBinder pi.stmt s.first)) =
        some (.owned (.int 64 false (lo + k.index))) ∧
    lo ≤ lo + k.index ∧ lo + k.index < hi ∧ 0 ≤ lo + k.index ∧ lo + k.index < 2 ^ 64 := by
  obtain ⟨s', atSite, _, _, row⟩ := sourceLaunchRow L
  obtain rfl := Option.some.inj (atSite.symm.trans site)
  obtain ⟨index, args⟩ := iterationAt fn info loop saved row k.index L.index
  exact ⟨installedLast L [] _ _ _ args distinct plain, indexedBounds _ _ _ low high index⟩

end Kernel.MemberEntry
