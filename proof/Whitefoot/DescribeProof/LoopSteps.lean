module

public import Whitefoot.DescribeProof.LoopLaunch
public import Whitefoot.ConcurrencyProof.FrameStep
public import Whitefoot.DescribeProof.WaysKept.Stack
public import Whitefoot.SafetyProof.PrefixInduction

/-! The stack at the first exposure of an iteration, including after calls
and nested launches. Depth is measured on the selected execution. -/

@[expose] public section


namespace Kernel.DescribeProof.Loop

open ReadyArrivalsProof

variable {b : Started SiteCode} {env : Env} {ms : History} {n j k : Nat}
  {st x : Strand SourcePt} {g : Frame SourcePt} {next : SourcePt}
  {fs : List (Frame SourcePt)} {d : Range}

theorem Origin.installation {es : Entries} {cells : List Cell} {y : StrandId} {key : MemberKey}
    (h : Origin b env ms j st g es cells next y key)
    (run : RunTo b env ms n) (ordered : NoneTaken (ms n)) (lt : j < n)
    {s : SourceSite} {fn : SourceFn} {pi : PosInfo} {first : Arrival}
    {lo hi : Int} {refs : Launch.Args} {inside : Option MemberAt}
    (site : b.code.siteAt g.point = some s) (form : s.form ≠ .run)
    (body : b.code.base.source.fn? s.fn = some fn) (info : posInfo fn s.first = some pi)
    (enter : enterWith fn.body s.first 0 = some first)
    (role : g.point.caller = some (.launch (some (lo, hi)) refs inside)) :
    let r := rangeOf s fn g pi first lo hi
    b.code.loopStep g.point = true ∧ lo < hi ∧ key.index < r.size ∧
    next = resume g.point.inside s.fn s.first ∧
    ∃ callers, Installed r (ms j) (ms (j+1)) st g next callers := by
  have row := siteRow_eq (b := b) (g := g) site form body info enter role
  obtain ⟨t, evs, exec⟩ := h.site.2.2.2.2
  rw [row, execRow] at exec
  cases exec
  have index := h.index
  rw [Range.length] at index
  have strict : lo < hi := by
    change key.index < (hi - lo).toNat at index
    omega
  refine ⟨?_, strict, index, rfl, install run ordered lt h.site h.step strict row⟩
  simp [SiteCode.loopStep, site, form]

namespace Range

variable (r : Range) (o : StrandId) (base : Nat) (tail : List (Frame SourcePt))

def remaining (i : Nat) := (r.stack o base).drop i ++ tail

theorem splitAt (lt : k < r.size) :
    r.remaining o base tail k = r.child o base k :: r.remaining o base tail (k+1) := by
  obtain ⟨pos, eq⟩ := List.getElem?_eq_some_iff.mp (r.stackAt o base lt)
  unfold remaining
  rw [List.drop_eq_getElem_cons pos, eq]
  rfl

theorem last (end_ : k+1 = r.size) :
    r.remaining o base tail (k+1) = tail ∧ r.lo + (k : Int) + 1 = r.hi := by
  constructor
  · rw [remaining, List.drop_eq_nil_of_le (by rw [stack, Launch.columnSize, r.length, end_]; exact Nat.le_refl _), List.nil_append]
  · unfold size at end_
    omega

theorem first : r.value 0 = .owned (.int 64 false r.lo) := by simp [value]

theorem successor (lt : k+1 < r.size) :
    r.value (k+1) = .owned (.int 64 false (r.lo + (k : Int) + 1)) ∧
    r.remaining o base tail (k+1) = r.child o base (k+1) :: r.remaining o base tail (k+2) := by
  exact ⟨by simp [value, Int.add_assoc], r.splitAt o base tail lt⟩

theorem fits (lo : 0 ≤ r.lo) (hi : r.hi ≤ 18446744073709551615) (lt : k < r.size) :
    0 ≤ r.lo + (k : Int) ∧ r.lo + (k : Int) + 1 ≤ r.hi ∧
    r.lo + (k : Int) + 1 ≤ 18446744073709551615 := by
  unfold size at lt
  omega

end Range

/-- Until this depth first runs, steps can change the stack above it only. -/
theorem waiting {a : Nat} {s : StrandId} (run : RunTo b env ms n) (live : (ms n).ended = none)
    (le : a ≤ n) (first : ∃ z, (ms a).strand? s = some z ∧ fs <:+ z.frames)
    (deeper : ∀ i, a ≤ i → i < n → ∀ z, (ms i).strand? s = some z → fs.length < z.frames.length) :
    ∃ z, (ms n).strand? s = some z ∧ fs <:+ z.frames := by
  induction le with
  | refl => exact first
  | @step p le ih =>
    obtain ⟨src, step⟩ := run.2 p (Nat.lt_succ_self p)
    obtain ⟨z, get, sub⟩ := ih (run.before (Nat.le_succ p)) (running_of_stepAt step)
      (fun i l h => deeper i l (Nat.lt_succ_of_lt h))
    obtain ⟨u, found, kept⟩ := WaysKept.step_frames (run.started (Nat.le_succ p)) step live get
    refine ⟨u, found, (List.suffix_of_suffix_length_le sub (List.tail_suffix _) ?_).trans kept.1⟩
    have := deeper p le (Nat.lt_succ_self p) z get
    rw [List.length_tail]
    omega

/-- The only store input between installation and entry concerns one
parked root per step. No assumptions on the values of the other bindings. -/
theorem Installed.entry (h : Installed d (ms j) (ms (j+1)) st g next fs)
    (run : RunTo b env ms n) (live : (ms n).ended = none) (lt : j < n)
    (apart : ∀ arg ∈ d.args, arg.1 ≠ d.binder) (index : k < d.size)
    (get : (ms n).strand? st.id = some x) :
    let base := ((ms j).counts g.origin).started
    let tail := {g with point := next} :: fs
    let rest := d.remaining g.origin base tail k
    let f := d.child g.origin base k
    let root := Root.binding f.act d.binder
    (∀ i, j < i → i < n → ∀ z, (ms i).strand? st.id = some z → rest.length < z.frames.length) →
    x.frames.length = rest.length →
    (∀ i, j < i → i < n → (ms (i+1)).store.root? root = (ms i).store.root? root) →
    Execution b env (ms n :: PrefixInduction.prior ms n) ∧
    x.frames = f :: d.remaining g.origin base tail (k+1) ∧
    (f.origin, ⟨g.origin, ((ms j).counts g.origin).sites, k, false⟩) ∈ (ms n).members ∧
    (ms n).store.root? root = some (d.value k) := by
  intro base tail rest f root deeper depth keeps
  have start : ∃ z, (ms (j+1)).strand? st.id = some z ∧ rest <:+ z.frames := by
    refine ⟨_, h.left, (d.stack g.origin base).take k, ?_⟩
    change _ ++ ((d.stack g.origin base).drop k ++ tail) = d.stack g.origin base ++ tail
    rw [← List.append_assoc, List.take_append_drop]
  obtain ⟨z, found, sub⟩ := waiting run live (show j+1 ≤ n from lt) start deeper
  obtain rfl := Option.some.inj (get.symm.trans found)
  refine ⟨PrefixInduction.actual run, (sub.eq_of_length depth.symm).symm.trans
    (d.splitAt g.origin base tail index), ?_⟩
  obtain ⟨mem, _, _, bound⟩ := h.childAt apart index
  have parked : ∀ i, j+1 ≤ i → i ≤ n → ∃ z ∈ (ms i).strands, f ∈ z.frames := by
    intro i lo hi
    have open_ : (ms i).ended = none := by
      rcases Nat.eq_or_lt_of_le hi with rfl | lt'
      · exact live
      obtain ⟨_, step⟩ := run.2 i lt'
      exact running_of_stepAt step
    obtain ⟨w, here, suffix⟩ := waiting (run.before hi) open_ lo start
      (fun p l u => deeper p l (Nat.lt_of_lt_of_le u hi))
    refine ⟨w, List.mem_of_find?_eq_some here, suffix.subset ?_⟩
    change f ∈ d.remaining g.origin base tail k
    rw [d.splitAt g.origin base tail index]
    exact List.mem_cons_self
  clear sub found get depth deeper live
  have le : j+1 ≤ n := lt
  clear lt
  induction le with
  | refl => exact ⟨mem, bound⟩
  | @step p le ih =>
    obtain ⟨src, step⟩ := run.2 p (Nat.lt_succ_self p)
    obtain ⟨known, value⟩ := ih (run.before (Nat.le_succ p))
      (fun i l h' => keeps i l (Nat.lt_succ_of_lt h'))
      (fun i l u => parked i l (Nat.le_succ_of_le u))
    obtain ⟨w, here, frame⟩ := parked (p+1) (Nat.le_succ_of_le le) (Nat.le_refl _)
    have records := frameRecords _ _ b env _ _ src (run.started (Nat.le_succ p)) step
    exact ⟨records.frameKey known here frame (List.prefix_refl _),
      (keeps p le (Nat.lt_succ_self p)).trans value⟩

theorem arguments (s : SourceSite) (fn : SourceFn) (pi : PosInfo) (first : Arrival) (lo hi : Int)
    (private_ : ∀ name, "%arg." ++ name ≠ loopBinder pi.stmt s.first)
    (refs : loopBinder pi.stmt s.first ∉ g.point.refs.map Prod.fst) :
    let r := rangeOf s fn g pi first lo hi
    ∀ x ∈ r.args, x.1 ≠ r.binder := by
  intro r x mem
  let w := loopMember s.fn fn g.point.inside g.act s.first pi (g.point.refs.map Prod.fst)
  change x ∈ w.inputs ++ g.point.refs at mem
  rcases List.mem_append.mp mem with input | ref
  · obtain ⟨y, _, rfl⟩ := List.mem_map.mp input
    exact private_ y.1
  · exact fun eq => refs (List.mem_map.mpr ⟨x, ref, eq⟩)

theorem Installed.first {m u : Machine SourcePt} (h : Installed d m u st g next fs)
    (apart : ∀ arg ∈ d.args, arg.1 ≠ d.binder) (strict : d.lo < d.hi) :
    let base := (m.counts g.origin).started
    let f := d.child g.origin base 0
    let tail := {g with point := next} :: fs
    u.strand? st.id = some {Launch.tick st with frames := f :: d.remaining g.origin base tail 1} ∧
    u.store.root? (.binding f.act d.binder) = some (.owned (.int 64 false d.lo)) := by
  intro base f tail
  have pos : 0 < d.size := by unfold Range.size; omega
  have eq := d.splitAt g.origin base tail pos
  simp only [Range.remaining, List.drop_zero] at eq
  have bound := (h.childAt apart pos).2.2.2
  rw [d.first] at bound
  refine ⟨?_, bound⟩
  rw [h.left]
  change some {Launch.tick st with frames := d.stack g.origin base ++ tail} = _
  rw [eq]
  rfl

#print axioms origin
#print axioms Origin.installation
#print axioms Installed.entry

end Kernel.DescribeProof.Loop
