module

public import Whitefoot.SafetyProof.SourceFirst
public import Whitefoot.ConcurrencyProof.Redirects
public import Whitefoot.CallProof.CopyOrigins
public import Whitefoot.OwnProofs.HostLands
public import Whitefoot.OwnProofs.CallFill
public import Whitefoot.OwnProofs.CallWaits

@[expose] public section


namespace Kernel.MemberEntry

/-- At a row cut an occupied target has a live root. An update may
instead have left its final component empty. The same physical type
walk checks what a keyed parent can receive in either case. -/
theorem Edge.writableAtCut {code : Started SiteCode} {env : Env} {Q : Type} {J : Judges Q}
    {views : SourcePt → SiteView Q} {m u b : Machine SourcePt} {s y : StrandId} {k : MemberKey}
    (edge : Edge code env J views m u b s y k)
    {T : Type} {σ : StateSetting} {tc : TypeCells T}
    {reach : StrandReach} {row next : Row SourcePt} {t : Store} {events : List RowEvent}
    {q : Place} {allowed : List ObjId} {rootTy ty : T} {holes : List Place}
    {a : σ.Ty} {v : Owned}
    (path : RowPrefix reach row b.store next t events)
    (present : (∃ old, t.get? q = some (.owned old)) ∨
      (t.rootExists q.root = true ∧ lastPart t q = true))
    (home : (∃ act x, q.root = .binding act x) ∨ ∃ o ∈ allowed, q.root = .state o)
    (walk : RowKept.walk tc t ⟨q.root, []⟩ rootTy q.path = some ty)
    (fits : holdsFitExcept tc t rootTy ⟨q.root, []⟩ holes = true)
    (off : ∀ p ∈ holes, p.covers q = true → p = q)
    (same : ∀ w, σ.typed w a = fitsTy tc ty w)
    (typed : typedHeld σ (.owned v) a = true) :
    Writable t allowed q (.owned v) := by
  refine ⟨?_, ?_, ?_⟩
  · rcases present with ⟨old, get⟩ | ⟨live, last⟩
    · have reached := edge.reached.tail (s := .strand s) edge.step
      have bound := (FrameStep.inv_reaches reached (FrameStep.inv_start code)).bound
      exact StorePut.existsOfGet (path.boundAt bound) get
    · exact CallFill.exists_of_last live last
  · rcases home with ⟨act, x, eq⟩ | ⟨o, mem, eq⟩
    · simp [Access.admitted, eq]
    · simp [Access.admitted, eq, mem]
  · have value : σ.typed v a = true := (Bool.and_eq_true_iff.mp typed).2
    exact HostLands.takes_at (q := q) walk fits off ((same v).symm.trans value)

/-- A later write needs the shape of its proper ancestors. Replacing the
slot itself, even by a different value, does not change those ancestors. -/
theorem Writable.afterPut {s u : Store} {p q : Place} {allowed : List ObjId}
    {h : Option Held} {v : Owned} (ready : Writable s allowed q (.owned v))
    (put : s.put p h = some u)
    (kept : p.covers q = true → q.path.length ≤ p.path.length) :
    Writable u allowed q (.owned v) := by
  refine ⟨(PlaceFrame.put_exists_of_not_above put kept).trans ready.1, ready.2.1, ?_⟩
  have same : s.selectsEntry q = u.selectsEntry q := by
    by_cases empty : q.path = []
    · simp [Store.selectsEntry, empty]
    apply StorePut.entryKept put
    cases above : p.covers ⟨q.root, q.path.dropLast⟩ with
    | false => rfl
    | true =>
      have le := kept (ov_covers_trans above (StorePut.parentCovers q))
      have len : p.path.length ≤ q.path.dropLast.length := (ov_covers_iff.mp above).2.length_le
      rw [List.length_dropLast] at len
      have pos := List.length_pos_iff.mpr empty
      omega
  change u.takesAt q v = true
  rw [Store.takesAt, ← same]
  exact ready.2.2

/-- The earlier writes are compared with the remaining places after
redirection. No comparison of the values of two writes is needed. -/
theorem HostSlots.ofOrdered {σ : StateSetting} {child : Strand SourcePt} {dest : Place}
    {result : σ.Ty} {targets : List (Place × σ.Ty)} {t : Store}
    (last : ∀ v, typedHeld σ (.owned v) result = true → Writable t child.writes dest (.owned v))
    (initial : ∀ x ∈ targets, ∀ v, typedHeld σ (.owned v) x.2 = true →
      Writable t child.writes (child.reached x.1) (.owned v))
    (preserve : ∀ x ∈ targets, (child.reached x.1).covers dest = true →
      dest.path.length ≤ (child.reached x.1).path.length)
    (order : targets.Pairwise fun x y => (child.reached x.1).covers (child.reached y.1) = true →
      (child.reached y.1).path.length ≤ (child.reached x.1).path.length) :
    HostSlots σ child dest result targets t := by
  induction targets generalizing t with
  | nil => exact last
  | cons x xs ih =>
    obtain ⟨p, ty⟩ := x
    obtain ⟨front, tail⟩ := List.pairwise_cons.mp order
    refine ⟨last, fun v fit => ⟨initial _ List.mem_cons_self v fit, ?_⟩⟩
    intro u put
    exact ih (fun w hw => (last w hw).afterPut put (preserve _ List.mem_cons_self))
      (fun y hy w hw => (initial y (List.mem_cons_of_mem _ hy) w hw).afterPut put (front y hy))
      (fun y hy => preserve y (List.mem_cons_of_mem _ hy)) tail

/-- Two elements captured from the same range never replace a proper
ancestor of one another. Equal addresses are allowed by this conclusion. -/
theorem sameRangeCover {base : Place} {es : List Place} (slots : SlotsOf base es)
    {p q : Place} (hp : p ∈ es) (hq : q ∈ es) (cover : p.covers q = true) : p = q := by
  obtain ⟨i, rfl⟩ := slots p hp
  obtain ⟨j, rfl⟩ := slots q hq
  rcases ov_slots_eq_or_apart base i j with eq | apart
  · exact eq
  · rw [(StorePut.not_covers_of_overlaps apart).1] at cover
    cases cover

/-- Compare the source addresses of the control. Redirection can be
inherited from a surrounding member and need not be injective. -/
theorem Edge.hostSlots {code : Started SiteCode} {env : Env} {Q : Type} {J : Judges Q}
    {views : SourcePt → SiteView Q} {m u b : Machine SourcePt} {s y : StrandId} {k : MemberKey}
    (edge : Edge code env J views m u b s y k)
    (names : ReaderNames code.code.base.params code.code.base.source)
    {child : Strand SourcePt} (lookup : b.strand? y = some child) {f : Frame SourcePt}
    {fn args dest ps next t events}
    (path : RowPrefix child.reach (Code.rowAt code f.point f.act) b.store
      (.finish (.host fn args false dest ps next)) t events)
    {σ : StateSetting} {result : σ.Ty} {targets : List (Place × σ.Ty)}
    (places : targets.map Prod.fst = ps)
    (last : ∀ v, typedHeld σ (.owned v) result = true →
      Writable t child.writes (child.reached dest) (.owned v))
    (initial : ∀ x ∈ targets, ∀ v, typedHeld σ (.owned v) x.2 = true →
      Writable t child.writes (child.reached x.1) (.owned v))
    (preserve : ∀ p ∈ ps, p.covers dest = true → p = dest)
    (order : ps.Pairwise fun p q => p.covers q = true → p = q) :
    HostSlots σ child (child.reached dest) result targets t := by
  obtain ⟨ms, p, j, run, lastAt, lt, cut, post⟩ := edge.history
  obtain ⟨_, _, _, _, _, _, _, _, batch⟩ := edge.indexed ms p j run lastAt lt cut post
  have success : execRow child.reach (Code.rowAt code f.point f.act) b.store [] =
      .ok t events (.host fn args false dest ps next) :=
    (CutRow.path_runs path).trans (by rw [execRow])
  have plain := ((SiteCode.rowAt_plain (c := code.code) names f.point f.act).checked
    _ _ _ _ _ batch.batch.resources.plain (by simp) success).2.2.2.1
  have outside : ∀ q ∈ dest :: ps, q.outsideCopies = true := by
    intro q hq
    exact List.all_eq_true.mp (Bool.and_eq_true_iff.mp plain).1 q (List.mem_append_left _ hq)
  have valid := (CallProof.copy_origins (edge.reached.tail (s := .strand s) edge.step) child
    (List.mem_of_find?_eq_some lookup)).valid
  have kept : ∀ a ∈ ps, ∀ z ∈ dest :: ps, (a.covers z = true → a = z) →
      (child.reached a).covers (child.reached z) = true →
      (child.reached z).path.length ≤ (child.reached a).path.length := by
    intro a ha z hz same cover
    unfold Strand.reached at cover
    rw [Strand.reach_redirect] at cover
    have eq := same (JoinProtection.original valid
      (outside a (List.mem_cons_of_mem _ ha)) (outside z hz) cover)
    exact Nat.le_of_eq (congrArg (fun p => (child.reached p).path.length) eq.symm)
  apply HostSlots.ofOrdered last initial
  · intro x hx
    have mem : x.1 ∈ ps := places ▸ List.mem_map_of_mem (f := Prod.fst) hx
    exact kept _ mem dest List.mem_cons_self (preserve _ mem)
  · rw [← places] at order
    apply (List.pairwise_map.mp order).imp_of_mem
    intro a z ha hz same
    have mem : ∀ x ∈ targets, x.1 ∈ ps := by
      intro x hx
      rw [← places]
      exact List.mem_map_of_mem hx
    exact kept _ (mem a ha) _ (List.mem_cons_of_mem _ (mem z hz)) same

#print axioms HostSlots.ofOrdered
#print axioms Edge.writableAtCut
#print axioms Edge.hostSlots

end Kernel.MemberEntry
