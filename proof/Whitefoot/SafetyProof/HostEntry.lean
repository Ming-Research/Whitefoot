import Whitefoot.DescribeProof.EntryRecords
import Whitefoot.OwnStatements
import Whitefoot.StartTyped
import Whitefoot.SafetyProof.SourceBirth
import Whitefoot.SafetyProof.LaunchInputs
import Whitefoot.OwnProofs.CallEntry

namespace Kernel.MemberEntry

variable {C P : Type} [Code C P]

/-- The start admits targets and support separately. In particular, the
base of an empty range and its selectors are outside the entry activation. -/
theorem entryPassedOutside (c : C) :
    passedRefsOutside (Machine.start c : Machine P).store (Code.entryStart (P := P) c).act = true := by
  apply List.all_eq_true.mpr
  rintro ⟨r,h⟩ mem
  cases refs : h.targets with
  | none =>
    cases h with
    | owned => cases r <;> simp [passedOutside, Held.targets, Held.support, RefSupport.places,
        Held.base, Held.selectors]
    | ref | range => cases refs
  | some ts =>
    obtain ⟨x, rfl, _⟩ := Machine.start_reference mem refs
    have outside : ∀ q : Place, q ∈ ts ∨ q ∈ h.support.places →
        outsideAct (Code.entryStart (P := P) c).act q = true :=
      fun _ hq => DescribeProof.EntryRecords.admitted_outside (Machine.start_admits mem refs hq)
    have targets : ts.all (outsideAct (Code.entryStart (P := P) c).act) = true :=
      List.all_eq_true.mpr (fun q hq => outside q (.inl hq))
    have support : h.support.places.all (outsideAct (Code.entryStart (P := P) c).act) = true :=
      List.all_eq_true.mpr (fun q hq => outside q (.inr hq))
    simp [passedOutside, refs, targets, support]

/-- At the initial machine the only ranges to check are the actual
arguments. Caller storage, object states and code constants are owned. -/
theorem entryRanges (c : C) :
    rangesWellFormed (Machine.start c : Machine P).store = true ↔
      ∀ x h, (x,h) ∈ (Code.entryStart (P := P) c).args →
        rangeHeldOk (.binding (Code.entryStart (P := P) c).act x, h) = true := by
  constructor
  · intro all x h arg
    have held : (Code.entryStart (P := P) c).Holds
        (.binding (Code.entryStart (P := P) c).act x) h := .arg arg
    apply List.all_eq_true.mp all
    exact List.mem_append_left _ (EntryStart.mem_of_holds held)
  · intro args
    apply List.all_eq_true.mpr
    rintro ⟨r,h⟩ mem
    cases h with
    | owned | ref => rfl
    | range b es ks =>
      obtain ⟨x, rfl, arg⟩ := Machine.start_reference mem (ts := es) rfl
      exact args x _ arg

/-- Only the constant branch bypasses the storage layout test.
The same shape applies to the entry alias and the current binding. -/
theorem startRangeShape {T : Type} [DecidableEq T] {tc : TypeCells T}
    {start : EntryStart} {caller : String → T} {objects : Nat → T} {b : Body T}
    {x : String} {ty : T} {base : RunBase} {es keys : List Place}
    (typed : StartTyped tc (some b) start caller objects)
    (param : (x, ty, BindMode.ref) ∈ b.params)
    (arg : (x, Held.range base es keys) ∈ start.args)
    (ordinary : ∀ n, base.root ≠ .constant n) (r : Root) :
    rangeHeldOk (r, .range base es keys) = true := by
  have test := (Bool.and_eq_true_iff.mp (typed.refs b rfl x ty param _ arg)).1
  have placed : argPlaced tc { roots := start.roots } (startRootTy caller objects)
      b x ty (.elems base es) = true := by
    simp only [Held.sel?, Option.any_some] at test
    cases root : base.root with
    | constant n => exact False.elim (ordinary n root)
    | _ => exact test
  have sel : RowEdit.selectionTyped tc { roots := start.roots } (startRootTy caller objects)
      ty (.elems base es) = true := by
    rcases Bool.or_eq_true_iff.mp placed with good | read
    · exact good
    · have h := (Bool.and_eq_true_iff.mp read).2
      simpa [RowEdit.selectionPlaced] using h
  exact (Bool.and_eq_true_iff.mp sel).2

/-- SiteCode gives rows a constant lookup but supplies no constant
roots to Machine.start. A captured nonempty range therefore has an
ordinary base. An empty capture needs no root lookup for its shape. -/
theorem startCapturedRange {T : Type} [DecidableEq T] {tc : TypeCells T}
    {c : Started SiteCode} {caller : String → T} {objects : Nat → T} {b : Body T}
    {x : String} {ty : T} {base : RunBase} {es keys : List Place}
    {σ : StateSetting} {a : σ.Ty} {mode : Option RangeMode} {p : Place}
    (typed : StartTyped tc (some b) c.start caller objects)
    (param : (x, ty, BindMode.ref) ∈ b.params)
    (arg : (x, Held.range base es keys) ∈ c.start.args)
    (captured : captureTyped σ a mode (Machine.start c : Machine SourcePt).store p
      (.range base es keys) = true) (r : Root) :
    rangeHeldOk (r, .range base es keys) = true := by
  cases es with
  | nil => rfl
  | cons q qs =>
    refine startRangeShape typed param arg ?_ r
    intro name eq
    simp only [captureTyped, Bool.and_eq_true] at captured
    obtain ⟨_, _, all⟩ := (Option.any_eq_true _ _).mp captured.2
    obtain ⟨cover, value⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp all q List.mem_cons_self)
    have same := (ov_covers_iff.mp cover).1.trans eq
    have absent : (Machine.start c : Machine SourcePt).store.root? q.root = none := by
      cases get : (Machine.start c : Machine SourcePt).store.root? q.root with
      | none => rfl
      | some h =>
        rcases Machine.start_root?_some get with held | ⟨_, _, mem, _⟩
        · exact False.elim (held.ne_constant name same)
        · cases mem
    cases path : q.path <;> simp [ownedAt, Store.get?, path, absent] at value

#print axioms startCapturedRange
#print axioms startRangeShape
#print axioms entryPassedOutside
#print axioms entryRanges

end Kernel.MemberEntry

namespace Kernel.MemberEntry
open CallProof

private def Ranged (args : Launch.Args) : Prop :=
  ∀ x ∈ args, ∀ r : Root, rangeHeldOk (r, x.2) = true

private theorem launchArgsRanged {prm : RowParams} {src : Source} {s : SourceSite}
    {pt : SourcePt} {act : ActId} {es : Launch.Entries SourcePt}
    (made : s.Launches prm src pt act es) (saved : Ranged pt.refs) :
    ∀ e ∈ es, Ranged e.2 := by
  intro e mem x hx r
  obtain ⟨f, _, made⟩ := made
  cases form : s.form with
  | run =>
    simp only [form] at made
    obtain ⟨_, _, h⟩ := SourceCopies.mapM_ok_mem made e mem
    unfold siteMember at h
    repeat' split at h
    all_goals first
      | (cases h; done)
      | (cases h
         rcases List.mem_append.mp hx with fresh | old
         · simp only [memberBindings, MemberAt.inputs, List.mem_map] at fresh
           obtain ⟨_, _, rfl⟩ := fresh
           rfl
         · exact saved x old r)
  | loop | certified =>
    simp only [form] at made
    obtain ⟨_, _, each⟩ := made
    obtain ⟨_, eq⟩ := each e mem
    rw [eq] at hx
    rcases List.mem_cons.mp hx with rfl | hx
    · rfl
    rcases List.mem_append.mp hx with fresh | old
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp fresh
      rfl
    · exact saved x old r

private theorem startRanges (s z : StrandId) (site : Nat) (cs : List Cell) (r : StrandReach)
    (extra : Ranged (Launch.copies cs)) (es : Launch.Entries SourcePt)
    (m : Machine SourcePt) (k : Nat) (args : ∀ e ∈ es, Ranged e.2)
    (old : rangesWellFormed m.store = true) :
    rangesWellFormed (startMembers m s z site cs r k es).1.store = true := by
  induction es generalizing m k with
  | nil => exact old
  | cons e es ih =>
    obtain ⟨pt, xs⟩ := e
    rw [startMembers_cons]
    apply ih _ _ (fun a ha => args a (List.mem_cons_of_mem _ ha))
    let act : ActId := (z ++ [(m.counts z).started], 0)
    have bound : (startNext m s z site cs r k pt xs).store =
        bindArgs m.store act (xs ++ Launch.copies cs) := by
      unfold startNext
      rw [Machine.emit_store]
      rfl
    rw [bound]
    apply List.all_eq_true.mpr
    intro a ha
    rcases Kernel.bindArgs_roots m.store act (xs ++ Launch.copies cs) a ha with before | ⟨x, h, mem, rfl⟩
    · exact List.all_eq_true.mp old a before
    rcases List.mem_append.mp mem with input | copy
    · exact args _ List.mem_cons_self (x,h) input _
    · exact extra (x,h) copy _

/-- At any launch on the prefix, including an enclosing one, the only
new ranges come from the saved references. Check all siblings, even
when their bindings are absent from the selected member's row. -/
theorem rangesAtLaunch {code : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
    {p j : Nat} {st : Strand SourcePt} {g : Frame SourcePt} {es : Launch.Entries SourcePt}
    {cs : List Cell} {q : SourcePt} {y : StrandId} {k : MemberKey}
    (run : RunTo code env ms p) (L : MemberLaunch code env ms p j st g es cs q y k)
    (names : ReaderNames code.code.base.params code.code.base.source)
    (past : PrefixInduction.Before code env (fun v => ¬ Race v.trace ∧ Prior v) (ms p))
    (prep : Preparation code env ms j st g)
    (earlier : ∀ i, i ≤ j → rangesWellFormed (ms i).store = true) :
    rangesWellFormed (ms (j+1)).store = true := by
  have old := earlier j (Nat.le_refl _)
  have saved : Ranged g.point.refs := by
    rintro ⟨x, v⟩ mem r
    obtain ⟨n, root, read, get, _⟩ := prep.lookup mem
    obtain ⟨_, _, _, _, _, _, _, _, lt, _⟩ := read
    have atRoot : (ms n).store.root? root = some v := get
    have shape := List.all_eq_true.mp (earlier n (Nat.le_of_lt lt)) _ (StrandLocal.mem_of_root? atRoot)
    cases v <;> exact shape
  have step := L.begins.begins.step
  have lt := L.begins.lt
  have prior := (past _ _ (.strand st.id) (run.started (Nat.le_of_lt lt)) step
    (run.reaches lt (Nat.le_refl _))).2
  have batch := sourceBatch L names prior
  obtain ⟨_, _, made, _, finish⟩ := batch.source
  have extra : Ranged (Launch.copies cs) := by
    intro x hx r
    obtain ⟨⟨i, cl⟩, listed, h⟩ := List.mem_filterMap.mp hx
    change cl.initialCopy.map (fun v => (copyName i, v)) = some x at h
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [batch.initial cl (List.of_mem_zip listed).2] at hv
    cases eq : cl.family with
    | mark _ => rw [eq] at hv; cases hv
    | op identity _ => rw [eq] at hv; cases hv; rfl
  obtain ⟨fs, store, evs, ready⟩ := L.running
  have row := ready.row
  change execRow st.reach (Code.rowAt code.code g.point g.act) (ms j).store [] = _ at row
  rw [finish] at row
  change RowResult.ok (ms j).store [] (.overlap es cs q) = _ at row
  cases row
  let base := Launch.prepare (ms j) st.id g.origin (ms j).store []
  let site := (((ms j).afterRow st.id (ms j).store []).counts g.origin).sites
  have same : base.store = (ms j).store := Machine.afterRow_store _ _ _ _
  rw [Launch.takenCommit ready L.choice step]
  exact startRanges st.id g.origin site cs st.reach extra es base 0
    (launchArgsRanged made saved) (by rw [same]; exact old)

#print axioms rangesAtLaunch

end Kernel.MemberEntry
