module

public import Whitefoot.DescribeProof.Forms.SecondStatement
public import Whitefoot.DescribeProof.Expressions.ReadingRoots
public import Whitefoot.DescribeProof.HeldReferences.Edges
public import Whitefoot.DescribeProof.TupleResult
public import Whitefoot.DescribeProof.InPlaceStore
public import Whitefoot.DescribeProof.Forms.AsideParts
public import Whitefoot.DescribeProof.Forms.Returning.Aside
public import Whitefoot.DescribeProof.Forms.Returning.Packing
public import Whitefoot.DescribeProof.InPlaceReturn
public import Whitefoot.DescribeProof.InPlaceFollowing
public import Whitefoot.DescribeProof.WaysKept.CallActs

/-!
# Propagating a call made in place (#2192)

The two edges evaluate the same operation. The success binds its
payload. The failure constructs the enclosing function's error before
returning or going to the row that completes the return.
-/

@[expose] public section


-- Share the continuation, payload acts and exit name with #2124.
namespace Kernel

namespace FormsProof

open DescribeProof DescribeProof.Formed StateProof StateProof.Growing

/-! ## The acts of the two edges -/

section Edges

variable {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {fn : SourceFn}
  {name : String} {pos : SPos} {caller : Option SiteCaller} {s e : Tree} {rd : ActReads σ} {fuel : Nat}

/-- The binding only the acts have. -/
abbrev outcomeName (pos : SPos) : String := binderName "%outcome" pos

/-- What the edge of a success does with the outcome `v`: its payload, read
while the binding `%outcome` holds the outcome, is bound to `x`. -/
def succeeding (pos : SPos) (phase : Nat) (x v : String) : List (Act σ) :=
  [.arm v [.variant "Ok", .variant "Err"] 0 s!"{pos}.{phase} {"success"}",
    .declare (outcomeName pos) (outcomeName pos) v s!"{pos}.{phase} {"outcome"}",
    .read s!"{pos}.{phase} {"payload"}" (outcomeName pos) [.payload "Ok" "value"],
    .declare x (binderName x pos) s!"{pos}.{phase} {"payload"}" s!"{pos}.{phase} {"version"}",
    .leave (outcomeName pos)]

/-- The arm, temporary, payload read and binding always occur at the
call. The walk may take the temporary's leave at a later header. -/
def successPrefix (pos : SPos) (phase : Nat) (x v : String) : List (Act σ) :=
  (succeeding pos phase x v).dropLast

theorem succeeding_split (pos : SPos) (phase : Nat) (x v : String) :
    succeeding (σ := σ) pos phase x v =
      successPrefix pos phase x v ++ [.leave (outcomeName pos)] := rfl

theorem success_within (pos : SPos) (x v : String) :
    Within (successPrefix (σ := σ) pos 0 x v) := by
  intro act member
  rcases List.mem_cons.1 member with rfl | rest
  · rfl
  rcases List.mem_cons.1 rest with rfl | rest
  · rfl
  rcases List.mem_cons.1 rest with rfl | rest
  · rfl
  rw [List.mem_singleton.1 rest]
  rfl

/-- The type a function returns and its failure's tag, where it has one. -/
def failureOf (sp : SourceStateParams σ) (fn : SourceFn) : Option (σ.Ty × Nat) := do
  let ty ← (sp.declared fn.name).map (·.resultTy)
  let k ← indexIn "Err" (← σ.variants ty)
  return (ty, k)

/-- What the edge of a failure does with the outcome `v`: its payload makes the
value the function returns. -/
def failing (pos : SPos) (phase : Nat) (failure : Option (σ.Ty × Nat)) (v : String) : List (Act σ) :=
  .arm v [.variant "Ok", .variant "Err"] 1 s!"{pos}.{phase} {"failure"}" ::
    match failure with
    | some (ty, k) =>
      [.declare (outcomeName pos) (outcomeName pos) v s!"{pos}.{phase} {"failed outcome"}",
        .read s!"{pos}.{phase} {"error"}" (outcomeName pos) [.payload "Err" "error"], .leave (outcomeName pos),
        .construct s!"{pos}.0 {"failed"}" k [(.payload "Err" "error", s!"{pos}.{phase} {"error"}")] ty]
    | none => []

/-- The temporary ends before constructing the outer error (#2124). -/
theorem failed_roots {st : State σ} (laws : StateLaws σ) (wf : st.WellFormed = true) {o v ver site pay failed : String}
    {pats : List ArmPattern} {i k : Nat} {path : SPath} {fields : List (SStep × String)} {ty : σ.Ty}
    (formed : st.actsFormed [.arm v pats i site, .declare o o v ver, .read pay o path, .leave o,
      .construct failed k fields ty] = true) (y : String) :
    HasRoot (st.applyAll [.arm v pats i site, .declare o o v ver, .read pay o path, .leave o,
      .construct failed k fields ty]) y ↔ y ≠ o ∧ HasRoot st y := by
  unfold State.actsFormed at formed
  obtain ⟨arms, formed⟩ := Bool.and_eq_true_iff.1 formed
  unfold State.actsFormed at formed
  obtain ⟨declares, formed⟩ := Bool.and_eq_true_iff.1 formed
  unfold State.actsFormed at formed
  obtain ⟨reads, formed⟩ := Bool.and_eq_true_iff.1 formed
  have wf1 := (ValueActs.perform_wf transfersExtend laws wf arms).2
  have wf2 := (ValueActs.perform_wf transfersExtend laws wf1 declares).2
  have one : (st.perform (.arm v pats i site)).roots = st.roots := by
    obtain ⟨facts, shape⟩ := (arm_addsFacts st v pats i site).shape
    show (st.arm v pats i site).roots = _
    rw [shape]
  have three := (Extend.perform_quiet laws (Extend.wellFormed_iff.1 wf2) _ reads rfl).1.roots
  have five : ∀ S : State σ, (S.perform (.construct failed k fields ty)).roots = S.roots := fun S =>
    StateProof.addValue_roots _ _ _ _
  have four : ∀ S : State σ, (S.perform (.leave o)).roots = S.roots.filter (·.1 != o) := fun _ => rfl
  show HasRoot (((((st.perform (.arm v pats i site)).perform (.declare o o v ver)).perform (.read pay o path)).perform
    (.leave o)).perform (.construct failed k fields ty)) y ↔ _
  unfold HasRoot
  rw [five, four, three]
  constructor
  · rintro ⟨r, mem, is⟩
    obtain ⟨mem, ne⟩ := List.mem_filter.1 mem
    have ne : r.1 ≠ o := bne_iff_ne.1 ne
    rcases declare_roots _ _ _ _ _ r mem with new | old
    · exact absurd new ne
    · exact ⟨is ▸ ne, r, by rw [← one]; exact old, is⟩
  · rintro ⟨ne, r, mem, is⟩
    have before : r ∈ (st.perform (.arm v pats i site)).roots := by rw [one]; exact mem
    obtain ⟨r', mem', is'⟩ := declare_keeps (y := o) (root := o) (x := v) (ver := ver) before
    exact ⟨r', List.mem_filter.2 ⟨mem', bne_iff_ne.2 fun same => ne (is.symm.trans (is'.symm.trans same))⟩,
      is'.trans is⟩

/-- After error construction the outcome binding is the only deleted name. -/
theorem failing_names {st : State σ} {result : σ.Ty} {tag : Nat} {v : String}
    (laws : StateLaws σ) (wf : st.WellFormed = true)
    (formed : st.actsFormed (failing pos 0 (some (result, tag)) v) = true) (x : String) :
    HasRoot (st.applyAll (failing pos 0 (some (result, tag)) v)) x ↔
      x ∉ [outcomeName pos] ∧ HasRoot st x := by
  rw [List.mem_singleton]
  unfold failing at formed ⊢
  exact failed_roots laws wf formed x

/-- The value a propagation returns: the failure it passes on. -/
def failedExit (sp : SourceStateParams σ) (fn : SourceFn) (pos : SPos) : Option SymExit :=
  (failureOf sp fn).map fun (_, k) => { value := s!"{pos}.0 {"failed"}", info := .propagated k }

theorem failureOf_some {ty : σ.Ty} {k : Nat} (result : (sp.declared fn.name).map (·.resultTy) = some ty)
    (tag : (σ.variants ty).bind (indexIn "Err") = some k) : failureOf sp fn = some (ty, k) := by
  obtain ⟨vs, variants, index⟩ := Option.bind_eq_some_iff.1 tag
  unfold failureOf
  rw [result]
  show (σ.variants ty >>= fun vs => indexIn "Err" vs >>= fun k => pure (ty, k)) = _
  rw [variants]
  show (indexIn "Err" vs >>= fun k => pure (ty, k)) = _
  rw [index]
  rfl

/-- What the row does once it has the outcome `h`: it binds a success's payload
to `x` and goes on at `next`, or returns a failure. -/
def settling (prm : RowParams) (src : Source) (fn : SourceFn) (pt : SourcePt) (act : ActId) (s : Tree) (x : String)
    (next : Option Arrival) (h : Held) : Row SourcePt :=
  propagateCont (prm.outcome src)
    (fun w => .write (Place.binding act (binderName x pt.pos)) (.owned w)
      ((if pt.phase == 1 then
          edge (fun q _ => q) prm posInfo fn act pt.pos pt.phase (takenNames prm src pt.fn s pt.pos)
        else edge (fun q _ => q) prm posInfo fn act pt.pos pt.phase []) next))
    (fun h => returningRow prm src fn pt act s [h]) h

theorem propagating_row {act : ActId} {pi : PosInfo} (kind : pi.stmt.prod = "let_stmt")
    (form : formOf pi.stmt = none) (noValue : valueForm? pi.stmt = none) {k : Tree} {x : Tok} {rest : List Tree}
    (kids : pi.stmt.kids = k :: .leaf x :: rest) {rhs : Tree}
    (ordinary : (k :: .leaf x :: rest).find? (·.prod == "ordinary_let_rhs") = none)
    (right : (k :: .leaf x :: rest).find? (·.prod == "propagate_let_rhs") = some rhs)
    (expr : rhs.kids.find? (·.prod == "expr") = some e) (call : callOf prm src e = none)
    (object : objectOf prm src e = none) (library : instanceOf? prm src name none e = none) :
    stmtRow (fun q _ => q) prm src posInfo ⟨name, pos, 0, caller⟩ act fn pi =
      withExpr prm src act pi.scope pi.fuel e fun h =>
        settling prm src fn ⟨name, pos, 0, caller⟩ act pi.stmt x.text pi.next h := by
  have first : (0 == 1) = false := rfl
  unfold settling returningRow
  first
    | (simp only [stmtRow, early0, kind, form, noValue, kids, ordinary, right, expr, call, object, library, first,
        beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]; done)
    | (simp only [stmtRow, early0, kind, form, noValue, kids, ordinary, right, expr, call, object, library, first,
        beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]; rfl)

end Edges

section Payload

variable {R : Reader} {src : SourceProgram} {env : Env} {entryStart : EntryStart}
  {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {st0 : State (R.setting src)} {inputs held : SValuation → Prop}
  {done : List (Act (R.setting src))} {a : ArrivalAt (R.setting src)} {strand : Strand SourcePt}
  {acc : List RowEvent}

/-- The read of a binding of the function's own leaves it one. -/
theorem read_own_from (laws : StateLaws (R.setting src)) (wf0 : st0.WellFormed = true)
    {pay o : String} {path : SPath} (formed : st0.actsFormed (done ++ [.read pay o path]) = true) {x : String}
    (plain : (st0.applyAll done).formal? x = none) :
    (st0.applyAll (done ++ [.read pay o path])).formal? x = none := by
  rw [actsFormed_append, Bool.and_eq_true] at formed
  have wf := acts_wellFormed laws wf0 formed.1
  have reads : (Act.read pay o path : Act (R.setting src)).formedIn (st0.applyAll done) = true := by
    have reads := formed.2
    unfold State.actsFormed at reads
    exact (Bool.and_eq_true_iff.1 reads).1
  rw [State.applyAll_append]
  exact ((Extend.perform_quiet laws (Extend.wellFormed_iff.1 wf) _ reads rfl).1.formal? x).trans plain

/-- The binding only the acts have leaves, and what was read from it makes a
value. -/
theorem failure_suffix_taken
    (laws : StateLaws (R.setting src)) (wf0 : st0.WellFormed = true)
    {o pay failed : String} {k : Nat} {step : SStep} {ty : (R.setting src).Ty} {y : Owned}
    (formed : st0.actsFormed (done ++ [.leave o] ++ [.construct failed k [(step, pay)] ty]) = true)
    (at_ : a.place o = some (Place.binding f.readAct o)) (spares : Spares (st0.applyAll done) f.readAct a o)
    (typed : (R.setting src).typed (.agg false k (Parts.ofList [some y])) ty = true)
    (value : ∀ w, held w → CoversUnder (R.setting src) (st0.applyAll done) a w →
      contentIn (evalAll (R.setting src) w (st0.applyAll done)) ((st0.applyAll done).canon pay) = some (.owned y)) :
    ∃ out, ActsTaken (R.setting src) (st0.applyAll done) [.leave o, .construct failed k [(step, pay)] ty] a a held out ∧
      ∀ w, out w →
        contentIn (evalAll (R.setting src) w
            (st0.applyAll (done ++ [.leave o] ++ [.construct failed k [(step, pay)] ty])))
          ((st0.applyAll (done ++ [.leave o] ++ [.construct failed k [(step, pay)] ty])).canon failed) =
            some (.owned (.agg false k (Parts.ofList [some y]))) := by
  rw [actsFormed_append, Bool.and_eq_true] at formed
  obtain ⟨before, constructs⟩ := formed
  have before' := before
  rw [actsFormed_append, Bool.and_eq_true] at before'
  have wf := acts_wellFormed laws wf0 before'.1
  have wf' := acts_wellFormed laws wf0 before
  unfold State.actsFormed at constructs
  have constructs := (Bool.and_eq_true_iff.1 constructs).1
  have left := leave_aside at_ spares held
  have value1 : ∀ w, FromAct (st0.applyAll done) (.leave o) a a held w →
      CoversUnder (R.setting src) (st0.applyAll (done ++ [.leave o])) a w →
        contentIn (evalAll (R.setting src) w (st0.applyAll (done ++ [.leave o])))
          ((st0.applyAll (done ++ [.leave o])).canon pay) = some (.owned y) := by
    rw [State.applyAll_append]
    refine FormsProof.value_kept laws left wf before'.2 (fun act mem => ?_) value
    rw [List.mem_singleton.1 mem]
    rfl
  obtain ⟨taken, content⟩ := construct_taken (a := a) (prior := FromAct (st0.applyAll done) (.leave o) a a held)
    (ws := [y]) laws wf' constructs typed fun w holds covers => by
      have here := contentValue_of (value1 w holds covers)
      simp only [List.map_cons, List.map_nil, List.mapM_cons, List.mapM_nil, here] <;> rfl
  rw [State.applyAll_append] at taken content
  refine ⟨_, left.append taken, fun w from_ => ?_⟩
  have last : st0.applyAll (done ++ [.leave o] ++ [.construct failed k [(step, pay)] ty]) =
      (st0.applyAll (done ++ [.leave o])).perform (.construct failed k [(step, pay)] ty) := by
    rw [State.applyAll_append]
    rfl
  rw [last, State.applyAll_append]
  exact content w from_

/-- The binding only the acts have leaves, and what was read from it makes a
value. -/
theorem outcome_failed_from {origin : Option (ArrivalAt (R.setting src))}
    (laws : StateLaws (R.setting src)) (wf0 : st0.WellFormed = true)
    {o pay failed : String} {k : Nat} {step : SStep} {ty : (R.setting src).Ty} {y : Owned}
    (formed : st0.actsFormed (done ++ [.leave o] ++ [.construct failed k [(step, pay)] ty]) = true)
    (along : AlongFrom R src m prior s f st0 inputs origin done a held)
    (at_ : a.place o = some (Place.binding f.readAct o)) (spares : Spares (st0.applyAll done) f.readAct a o)
    (typed : (R.setting src).typed (.agg false k (Parts.ofList [some y])) ty = true)
    (value : ∀ w, held w → CoversUnder (R.setting src) (st0.applyAll done) a w →
      contentIn (evalAll (R.setting src) w (st0.applyAll done)) ((st0.applyAll done).canon pay) = some (.owned y)) :
    ∃ out, AlongFrom R src m prior s f st0 inputs origin (done ++ [.leave o] ++ [.construct failed k [(step, pay)] ty]) a out ∧
      ∀ w, out w →
        contentIn (evalAll (R.setting src) w
            (st0.applyAll (done ++ [.leave o] ++ [.construct failed k [(step, pay)] ty])))
          ((st0.applyAll (done ++ [.leave o] ++ [.construct failed k [(step, pay)] ty])).canon failed) =
            some (.owned (.agg false k (Parts.ofList [some y]))) := by
  obtain ⟨out, taken, content⟩ := failure_suffix_taken (held := held) laws wf0 formed at_ spares typed value
  refine ⟨out, ?_, content⟩
  rw [List.append_assoc]
  exact along.step taken fun _ => rfl

variable {pos : SPos} {phase : Nat} {v : String} {tag i : Nat} {parts : Parts} {names : List String}
  {ty el : (R.setting src).Ty} {y : Owned}

/-- On the actual failure transfer the error read from the operation is
packed with the enclosing function's tag. The resulting name has that
value for all valuations left by the transfer, including at an exit. -/
theorem failed_after_call (accepts : R.Accepts src) (reads : R.Reads src)
    (laws : StateLaws (R.setting src)) (wf : st0.WellFormed = true)
    (writes : WritesTake R src env entryStart m prior) (ready : Ready m s f) (running : m.strand? s = some strand)
    (history : ReadsTrace (R.setting src) (R.history src)) {result : (R.setting src).Ty} {k : Nat}
    (edge : OnEdge R src f st0 (failing pos phase (some (result, k)) v))
    (along : AlongFrom R src m prior s f st0 inputs (some a) [] a inputs)
    (typed : st0.tyOf (st0.canon v) = some ty)
    (variants : (R.setting src).variants ty = some names) (index : indexIn "Err" names = some tag)
    (field : (R.setting src).payloadField ty "Err" "error" = some (i, el)) (part : parts.get? i = some (some y))
    (value : ∀ w, inputs w → CoversUnder (R.setting src) st0 a w →
      contentIn (evalAll (R.setting src) w st0) (st0.canon v) = some (.owned (.agg false tag parts)))
    (fits : typedHeld (R.setting src) (.owned (.agg false tag parts)) ty = true)
    (at_ : a.place (outcomeName pos) = some (Place.binding f.readAct (outcomeName pos)))
    (spares : Spares st0 f.readAct a (outcomeName pos)) (valid : ValidAs m s f.readAct acc st0 a)
    (packed : (R.setting src).typed (.agg false k (Parts.ofList [some y])) result = true) :
    let acts := failing (σ := R.setting src) pos phase (some (result, k)) v
    ∃ b out, AlongFrom R src m prior s f st0 inputs (some a) acts b out ∧
      b.place = a.place ∧
      b.store = a.store.setRoot (.binding f.readAct (outcomeName pos)) (some (.owned (.agg false tag parts))) ∧
      b.history = R.history src (m.emit s (acc.map RowEvent.toEvKind)).trace ∧
      ∀ w, out w → contentIn (evalAll (R.setting src) w (st0.applyAll acts))
        ((st0.applyAll acts).canon s!"{pos}.0 {"failed"}") = some (.owned (.agg false k (Parts.ofList [some y]))) := by
  have full : OnEdge R src f st0 ([] ++
      [.arm v [.variant "Ok", .variant "Err"] 1 s!"{pos}.{phase} {"failure"}"] ++
      [.declare (outcomeName pos) (outcomeName pos) v s!"{pos}.{phase} {"failed outcome"}"] ++
      [.read s!"{pos}.{phase} {"error"}" (outcomeName pos) [.payload "Err" "error"]] ++
      [.leave (outcomeName pos)] ++
      [.construct s!"{pos}.0 {"failed"}" k [(.payload "Err" "error", s!"{pos}.{phase} {"error"}")] result]) := edge
  obtain ⟨b, out, read, placed, store, past, spare, says⟩ :=
    outcome_read_from (fun _ on => on.formed_prefix accepts reads) laws wf writes ready running history
      (heap := false)
      full.before.before along rfl typed variants index field part value fits (binder_own _ _) at_ spares valid
  obtain ⟨last, taken, content⟩ := outcome_failed_from laws wf (full.formed_prefix accepts reads)
    read (by rw [placed]; exact at_) spare packed fun w holds covers => (says w holds covers).1
  exact ⟨b, last, taken, placed, store, past, content⟩

/-- The binding of an arrival's store that only the acts have is one more where
the row's store may differ. -/
theorem beside_set {act : ActId} {aside : List String} {s t : Store} (h : Beside act aside s t) (o : String)
    (w : Option Held) : Beside act (o :: aside) (s.setRoot (.binding act o) w) t := by
  refine ⟨fun r off => ?_, fun n x off => ?_⟩
  · rw [Store.root?_setRoot_other _ _ (off o List.mem_cons_self)]
    exact h.root r fun x mem => off x (List.mem_cons_of_mem _ mem)
  · have acts : (s.setRoot (.binding act o) w).acts = s.acts := by cases w <;> rfl
    rw [acts]
    exact h.act n x fun y mem => off y (List.mem_cons_of_mem _ mem)

/-- Write the decoded payload. Only the symbolic outcome binding is
absent from the row store. Its leave remains with the continuation. -/
theorem success_after_call (accepts : R.Accepts src) (reads : R.Reads src)
    (laws : StateLaws (R.setting src)) (wf : st0.WellFormed = true)
    (writes : WritesTake R src env entryStart m prior) (ready : Ready m s f) (running : m.strand? s = some strand)
    (history : ReadsTrace (R.setting src) (R.history src)) (plain : strand.reach.redirect = [])
    {x : String} {next : Row SourcePt} {Post : Store → List RowEvent → Control SourcePt → Prop}
    (edge : OnEdge R src f st0 (successPrefix pos phase x v))
    (along : AlongFrom R src m prior s f st0 inputs (some a) [] a inputs)
    (typed : st0.tyOf (st0.canon v) = some ty)
    (variants : (R.setting src).variants ty = some names) (index : indexIn "Ok" names = some tag)
    (field : (R.setting src).payloadField ty "Ok" "value" = some (i, el)) (part : parts.get? i = some (some y))
    (value : ∀ w, inputs w → CoversUnder (R.setting src) st0 a w →
      contentIn (evalAll (R.setting src) w st0) (st0.canon v) = some (.owned (.agg false tag parts)))
    (fits : typedHeld (R.setting src) (.owned (.agg false tag parts)) ty = true)
    (at_ : a.place (outcomeName pos) = some (Place.binding f.readAct (outcomeName pos)))
    (spares : Spares st0 f.readAct a (outcomeName pos)) (valid : ValidAs m s f.readAct acc st0 a)
    (path : RowPrefix strand.reach (Code.rowAt (R.code src) f.point f.act) m.store
      (.write (Place.binding f.readAct (binderName x pos)) (.owned y) next) a.store acc)
    (rest : ∀ b out t es,
      AlongFrom R src m prior s f st0 inputs (some a) (successPrefix pos phase x v) b out →
      b.place = a.place →
      RowLeaves m s f.readAct es t (st0.applyAll (successPrefix pos phase x v)) b
        [outcomeName pos] [outcomeName pos] [] → Does strand.reach Post True next t es) :
    Does strand.reach Post True
      (.write (Place.binding f.readAct (binderName x pos)) (.owned y) next) a.store acc := by
  have full : OnEdge R src f st0 ([] ++
      [.arm v [.variant "Ok", .variant "Err"] 0 s!"{pos}.{phase} {"success"}"] ++
      [.declare (outcomeName pos) (outcomeName pos) v s!"{pos}.{phase} {"outcome"}"] ++
      [.read s!"{pos}.{phase} {"payload"}" (outcomeName pos) [.payload "Ok" "value"]] ++
      [.declare x (binderName x pos) s!"{pos}.{phase} {"payload"}" s!"{pos}.{phase} {"version"}"]) := edge
  obtain ⟨b, out, read, placed, store, past, _, says⟩ :=
    outcome_read_from (fun _ on => on.formed_prefix accepts reads) laws wf writes ready running history
      (heap := false)
      full.before along rfl typed variants index field part value fits (binder_own _ _) at_ spares valid
  have beside : Beside f.readAct [outcomeName pos] b.store a.store := by
    rw [store]
    exact beside_set (aside := []) ⟨fun _ _ => rfl, fun _ _ _ => Iff.rfl⟩ _ _
  refine does_declare_from writes ready running plain read full (binder_own _ _) says path beside
    ?_ ?_ ?_
  · intro z mem
    right
    intro h got
    rw [List.mem_singleton.1 mem, store, Store.root?_setRoot_self] at got
    cases got
    rfl
  · intro r _
    rw [past]
    exact (history _ _).1
  · intro c last t es more _ _ same kept written good
    refine rest c last t es more (kept.trans placed) ⟨by rw [List.append_nil]; exact good, same, ?_, ?_⟩
    · intro z mem
      exact .inl ⟨⟨pos, .inr (.inl (List.mem_singleton.1 mem))⟩, mem⟩
    · intro z _ mem h got
      rw [List.mem_singleton.1 mem, written] at got
      by_cases eq : Root.binding f.readAct (outcomeName pos) = .binding f.readAct (binderName x pos)
      · rw [eq, Store.root?_setRoot_self] at got
        cases got
        rfl
      · rw [Store.root?_setRoot_other _ _ eq, store, Store.root?_setRoot_self] at got
        cases got
        rfl

end Payload

end FormsProof

namespace DescribeProof.InPlaceCalls

open FormsProof
open _root_.Kernel.DescribeProof.Formed (early0)

variable {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {fn : SourceFn}
  {pt : SourcePt} {s e : Tree} {rd : ActReads σ} {fuel : Nat} {dc : DeclaredCall σ}

/-- The edge carrying the constructed error, with exactly the cleanup
acts used for a single return if the activation continues. -/
def failureEdges (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (fn : SourceFn) (pt : SourcePt)
    (s : Tree) (acts : List (Act σ)) (info : CallInfo σ) (applies : Option String) : List (SymEdge σ) :=
  let after := failing pt.pos 0 (failureOf sp fn) info.result
  match leavesVia prm fn s pt (takenAt prm src fn.name fn.body s pt.pos pt.phase) with
  | none => (failedExit sp fn pt.pos).toList.map fun x =>
      { src := pt, k := 1, dst := pt, passed := [], acts, call := some { info, after, applies }, exit := some x }
  | some p => mkEdge fn pt [] 1 (some ((pt.pos, p), [])) acts
      (some { info, after := after ++ returnRest σ prm fn pt s p, applies }) []

theorem propagation_edges (phase : pt.phase = 0) (kind : s.prod = "let_stmt") (form : formOf s = none)
    (noValue : valueForm? s = none) (passed : propagated? s = some e) {x : String} (binds : bindsAfter s = [x])
    (decl : declaredCall? prm sp src fn.name e = some dc) (inside : dc.endsRow = false)
    (nonempty : stmtEdges prm sp src fn pt s rd fuel ≠ []) :
    ∃ (acts : List (Act σ)) (info : CallInfo σ), info.resultTy = dc.decl.resultTy ∧
      stmtEdges prm sp src fn pt s rd fuel =
        mkEdge fn pt [] 0 (followingWith fn.body pt.pos) acts
          (some { info, after := succeeding pt.pos 0 x info.result, applies := dc.applies }) [] ++
        failureEdges prm sp src fn pt s acts info dc.applies := by
  obtain ⟨name, pos, ph, caller⟩ := pt
  obtain rfl : ph = 0 := phase
  have test : testKind? s = none := by simp [testKind?, noValue, kind]
  have other : ("let_stmt" == "return_stmt") = false := by decide +kernel
  cases built : callInfoOf rd fuel dc (fun tag => s!"{pos}.{0} {tag}") s!"{pos}.0 {"result"}" s!"{pos}.0 {"call"}" with
  | none =>
    apply False.elim
    apply nonempty
    cases via : leavesVia prm fn s ⟨name, pos, 0, caller⟩ (takenAt prm src fn.name fn.body s pos 0) <;>
      simp only [stmtEdges, early0, test, kind, form, passed, decl, inside, built, via,
        Option.getD_none, Option.any_none, Option.toList_none, Option.toList_some, List.map_cons, List.map_nil,
        List.isEmpty_cons, List.isEmpty_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        Bool.false_eq_true, ↓reduceIte]
  | some pair =>
    obtain ⟨acts, info⟩ := pair
    have names : info.result = s!"{pos}.0 {"result"}" ∧ info.resultTy = dc.decl.resultTy := by
      unfold callInfoOf callInfoBy at built
      obtain ⟨_, _, eq⟩ := Option.map_eq_some_iff.1 built
      cases eq
      exact ⟨rfl, rfl⟩
    refine ⟨acts, info, names.2, ?_⟩
    cases via : leavesVia prm fn s ⟨name, pos, 0, caller⟩ (takenAt prm src fn.name fn.body s pos 0) <;>
      simp only [stmtEdges, early0, test, kind, form, passed, decl, inside, built, failureEdges, via,
        binds, names.1, other, Option.isSome_some, Option.getD_none, Option.any_none, Option.toList_none,
        Option.toList_some, List.map_cons, List.map_nil, List.isEmpty_cons, List.isEmpty_nil, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, Bool.false_eq_true, ↓reduceIte]
    all_goals rfl

theorem success_edge (phase : pt.phase = 0) (kind : s.prod = "let_stmt") (form : formOf s = none)
    (noValue : valueForm? s = none) (passed : propagated? s = some e) {x : String} (binds : bindsAfter s = [x])
    (decl : declaredCall? prm sp src fn.name e = some dc) (inside : dc.endsRow = false)
    (nonempty : stmtEdges prm sp src fn pt s rd fuel ≠ [])
    {q : Arrival} (next : followingWith fn.body pt.pos = some q) :
    ∃ ed ∈ stmtEdges prm sp src fn pt s rd fuel, ∃ c : SymCall σ,
      ed.call = some c ∧ c.info.resultTy = dc.decl.resultTy ∧ ed.exit = none ∧
      ed ∈ mkEdge fn pt [] 0 (followingWith fn.body pt.pos) ed.acts
        (some { info := c.info, after := succeeding pt.pos 0 x c.info.result, applies := dc.applies }) [] := by
  obtain ⟨acts, info, typed, edges⟩ := propagation_edges phase kind form noValue passed binds decl inside nonempty
  rw [edges, next]
  obtain ⟨ed, mem, c, call, same, live, built⟩ := continuing_call (fn := fn) (pt := pt) (k := 0)
    (q := q) (acts := acts) (info := info) (after := succeeding pt.pos 0 x info.result) (applies := dc.applies)
  subst info
  subst acts
  exact ⟨ed, List.mem_append_left _ mem, c, call, typed, live, mem⟩

/-- Split the selected success edge before replaying its argument
witness. The outcome is the first symbolic leave, even if the walk
takes all the leaves after crossing the header. -/
theorem success_leaves {ed : SymEdge σ} {c : SymCall σ} {x : String}
    (mem : ed ∈ mkEdge fn pt [] 0 (followingWith fn.body pt.pos) ed.acts
      (some { info := c.info, after := succeeding pt.pos 0 x c.info.result, applies := dc.applies }) [])
    (call : ed.call = some c) :
    ∃ (gone : List String), ∃ taken late,
      c.after = successPrefix pt.pos 0 x c.info.result ++ (outcomeName pt.pos :: gone).map Act.leave ∧
      Formed.walkLeaves ed c.after = (late, successPrefix pt.pos 0 x c.info.result ++ taken) ∧
      taken ++ late = (outcomeName pt.pos :: gone).map Act.leave := by
  obtain ⟨gone, shape, _⟩ := resumed_edge mem
  have suffix : c.after = succeeding pt.pos 0 x c.info.result ++ gone.map Act.leave :=
    congrArg SymCall.after (Option.some.inj (call.symm.trans shape))
  rw [suffix, succeeding_split, List.append_assoc]
  obtain ⟨taken, late, split, whole⟩ :=
    split_call_leaves (e := ed) (success_within (σ := σ) pt.pos x c.info.result) (outcomeName pt.pos :: gone)
  exact ⟨gone, taken, late, rfl, split, whole⟩

/-- The propagated exit uses the enclosing result type and its Err tag.
The payload acts are the entire continuation when no cleanup is due. -/
theorem failure_edge (phase : pt.phase = 0) (kind : s.prod = "let_stmt") (form : formOf s = none)
    (noValue : valueForm? s = none) (passed : propagated? s = some e) {x : String} (binds : bindsAfter s = [x])
    (decl : declaredCall? prm sp src fn.name e = some dc) (inside : dc.endsRow = false)
    (nonempty : stmtEdges prm sp src fn pt s rd fuel ≠ [])
    (direct : leavesVia prm fn s pt (takenAt prm src fn.name fn.body s pt.pos pt.phase) = none)
    {ty : σ.Ty} {tag : Nat} (result : (sp.declared fn.name).map (·.resultTy) = some ty)
    (index : (σ.variants ty).bind (indexIn "Err") = some tag) :
    ∃ edge ∈ stmtEdges prm sp src fn pt s rd fuel, ∃ c : SymCall σ,
      edge.exit = some { value := s!"{pt.pos}.0 {"failed"}", info := .propagated tag } ∧
      edge.call = some c ∧ c.info.resultTy = dc.decl.resultTy ∧
      c.after = failing pt.pos 0 (some (ty, tag)) c.info.result := by
  obtain ⟨acts, info, typed, edges⟩ := propagation_edges phase kind form noValue passed binds decl inside nonempty
  simp only [edges, failureEdges, direct, failedExit, failureOf_some result index, Option.map_some,
    Option.toList_some, List.map_cons, List.map_nil]
  refine ⟨_, List.mem_append_right _ (List.mem_cons_self ..), _, rfl, rfl, typed, rfl⟩

/-- Recover the binder and the one operand from the same propagation
child. Both the row and the edge must use this name. -/
theorem propagation_shape (grown : Grown s) (kind : s.prod = "let_stmt")
    (form : formOf s = none) (passed : propagated? s = some e) :
    valueForm? s = none ∧ (rowExprs s).head? = some e ∧
      ∃ k x rest, s.kids = k :: .leaf x :: rest ∧
        (k :: .leaf x :: rest).find? (·.prod == "ordinary_let_rhs") = none ∧ bindsAfter s = [x.text] := by
  obtain ⟨ks, eq⟩ := node_of_prod (by decide) kind
  obtain ⟨a, x, b, v, cs, rfl, _, _, _, right⟩ := FormsProof.let_kids (grown _ _ eq) (by rw [← eq]; exact form)
  subst s
  have side : v = "propagate_let_rhs" := by
    refine Classical.byContradiction fun ne => ?_
    simp [propagated?, Tree.kids, Tree.prod, ne] at passed
  subst v
  have found : cs.find? (·.prod == "expr") = some e := by
    simpa [propagated?, Tree.kids, Tree.prod] using passed
  have kids := RowKids.lets a x b _ cs right found form
  refine ⟨by simp [valueForm?, Tree.kids, Tree.prod], by rw [kids.rows]; rfl,
    .leaf a, x, [.leaf b, .node "propagate_let_rhs" cs], rfl, by simp [Tree.prod], ?_⟩
  simp [bindsAfter, Tree.stmt, Tree.prod, form, Tree.kids]

/-- Read a propagation at its original position. Both outcomes resume
the same expression walk at the concrete settling continuation. -/
theorem propagating_source {s0 : Tree} (caller : pt.caller = none) (named : src.fn? pt.fn = some fn)
    (stands : stmtAt fn.body pt.pos = some s0) (phase : pt.phase = 0)
    (moved : partMove? (scopeAt fn pt.pos) s0.stmt = none)
    (kind : s0.stmt.prod = "let_stmt") (form : formOf s0.stmt = none) (noValue : valueForm? s0.stmt = none)
    {k : Tree} {x : Tok} {rest : List Tree} (kids : s0.stmt.kids = k :: .leaf x :: rest)
    (ordinary : (k :: .leaf x :: rest).find? (·.prod == "ordinary_let_rhs") = none)
    (passed : propagated? s0.stmt = some e)
    (decl : declaredCall? prm sp src fn.name e = some dc) (inside : dc.endsRow = false) (act : ActId) :
    let n := s0.stmt.tokens.length * 4 + 8
    (∃ pi, ReadAt prm sp src fn pt s0 pi (actReads prm sp src fn pt) n id) ∧
    statementRead prm src fn pt = some (s0.stmt, scopeAt fn pt.pos, n) ∧
    sourceRowOf prm src posInfo pt act =
      withExpr prm src act (scopeAt fn pt.pos) n e
        (settling prm src fn pt act s0.stmt x.text (followingWith fn.body pt.pos)) := by
  dsimp only
  have listed : listStage? prm src pt.fn s0.stmt pt.phase = none := by simp [listStage?, kind]
  obtain ⟨pi, info, stmt, scope, fuels, next⟩ := position_info stands
  refine ⟨statement_row caller named stands listed moved, ?_, ?_⟩
  · simp [statementRead, info, stmt, scope, listed, moved, fuels]
  have same : fn.name = pt.fn := by simpa using List.find?_some named
  rw [same] at decl
  obtain ⟨call, object, library⟩ := operation_path decl inside
  unfold propagated? at passed
  rw [kids] at passed
  obtain ⟨rhs, right, expr⟩ := Option.bind_eq_some_iff.1 passed
  unfold sourceRowOf sourceRowWith
  simp only [caller, named, info, stmt, scope, listed, moved]
  obtain ⟨name, pos, ph, site⟩ := pt
  obtain rfl : ph = 0 := phase
  rw [propagating_row (pi := pi) (by rw [stmt, kind]) (by rw [stmt, form]) (by rw [stmt, noValue])
    ((congrArg Tree.kids stmt).trans kids) ordinary right expr call object library, stmt, scope, fuels, next]

/-- A success can only write the payload and continue. A ret therefore
comes from the failure continuation, with no deferred cleanup. -/
theorem settled_failure (each : ReleasesEach prm) (named : pt.fn = fn.name) (phase : pt.phase = 0)
    {act : ActId} {x : String} {next : Option Arrival} {reach : StrandReach} {u store : Store}
    {own events : List RowEvent} {r : Owned} {rs : List Owned}
    (ran : execRow reach (settling prm src fn pt act s x next (.owned r)) u own = .ok store events (.ret rs)) :
    leavesVia prm fn s pt (takenAt prm src fn.name fn.body s pt.pos pt.phase) = none ∧
      ∃ failed, prm.outcome src r = .ok (false, failed) ∧ u = store ∧ own = events ∧ rs = [failed] := by
  unfold settling at ran
  rw [propagateCont] at ran
  cases decoded : prm.outcome src r with
  | error why =>
    rw [decoded] at ran
    cases ran
  | ok pair =>
    obtain ⟨truth, value⟩ := pair
    cases truth with
    | false =>
      simp only [decoded] at ran
      obtain ⟨via, done⟩ := immediate_of_finish (src := src) (stmt := s) (act := act) (rs := rs)
        each named phase (fun off => (own_execRow_finishes reach (off (.owned value)) ran) rfl)
      rw [done, execRow] at ran
      cases ran
      exact ⟨via, value, rfl, rfl, rfl, rfl⟩
    | true =>
      simp only [decoded] at ran
      refine absurd (own_execRow_finishes (Q := fun c => c ≠ .ret rs) reach ?_ ran) (fun ne => ne rfl)
      apply RowFinishes.write
      rw [ite_eq_right (by simp [phase])]
      exact RowFinishes.of_edge (fun _ eq => nomatch eq) (fun _ _ _ _ eq => nomatch eq)

/-- A continuing propagation either writes the success payload on the
ordinary path or saves the constructed error for a later return. In both
cases the continuation runs from the operation's own store and events. -/
theorem settled_continues (each : ReleasesEach prm) (named : pt.fn = fn.name) (phase : pt.phase = 0)
    {act : ActId} {x : String} {next : Option Arrival} {reach : StrandReach} {u store : Store}
    {own events : List RowEvent} {r : Owned} {ctl : Control SourcePt}
    (plain : reach.redirect = []) (later : ∀ rs, ctl ≠ .ret rs)
    (ran : execRow reach (settling prm src fn pt act s x next (.owned r)) u own = .ok store events ctl) :
    (∃ value, prm.outcome src r = .ok (true, value) ∧ (∃ q, next = some q) ∧
      execRow reach (.write (Place.binding act (binderName x pt.pos)) (.owned value)
        (edge (fun q _ => q) prm posInfo fn act pt.pos pt.phase [] next)) u own = .ok store events ctl) ∨
    (∃ failed p, prm.outcome src r = .ok (false, failed) ∧
      leavesVia prm fn s pt (takenAt prm src fn.name fn.body s pt.pos pt.phase) = some p ∧
      store.get? (returnedSlot act pt.pos 0) = some (.owned failed) ∧
      execRow reach (returningRow prm src fn pt act s [.owned failed]) u own = .ok store events ctl) := by
  unfold settling at ran
  rw [propagateCont] at ran
  cases decoded : prm.outcome src r with
  | error why =>
    rw [decoded] at ran
    cases ran
  | ok pair =>
    obtain ⟨truth, value⟩ := pair
    cases truth with
    | false =>
      simp only [decoded] at ran
      obtain ⟨⟨p, via⟩, written⟩ := deferred_written each named plain phase later ran
      exact .inr ⟨value, p, rfl, via, written, ran⟩
    | true =>
      simp only [decoded] at ran
      rw [ite_eq_right (by simp [phase])] at ran
      refine .inl ⟨value, rfl, ?_, ran⟩
      cases next with
      | some q => exact ⟨q, rfl⟩
      | none =>
        exact False.elim (own_execRow_finishes (Q := fun _ => False) reach
          (.write _ _ _ (.outside _)) ran)

/-- Replay the actual argument walk at the propagation continuation.
The row ends with exactly the call's store and event prefix. -/
theorem propagation_walk {R : Reader} {source : SourceProgram} {m : Machine SourcePt}
    {sid : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt} {store : Store}
    {events : List RowEvent} {rs : List Owned} {scope : List (String × String)} {x : String}
    {next : Option Arrival} (each : ReleasesEach (R.params source)) (named : f.point.fn = fn.name)
    (phase : f.point.phase = 0) (found : m.strand? sid = some strand)
    (row : execRow strand.reach (Code.rowAt (R.code source) f.point f.act) m.store [] = .ok store events (.ret rs))
    (resolved : (R.source source).fn? f.point.fn = some fn)
    (read : statementRead (R.params source) (R.source source) fn f.point = some (s, scope, fuel))
    (item : (rowExprs s).head? = some e)
    (shape : Code.rowAt (R.code source) f.point f.act =
      withExpr (R.params source) (R.source source) f.readAct scope fuel e
        (settling (R.params source) (R.source source) fn f.point f.readAct s x next))
    {callee : String} {targs : List String} {u : Store} {own : List RowEvent} {r : Owned}
    (called : CalledInPlace R source m sid f callee targs u own r) :
    leavesVia (R.params source) fn s f.point
      (takenAt (R.params source) (R.source source) fn.name fn.body s f.point.pos f.point.phase) = none ∧
      ∃ failed, (R.params source).outcome (R.source source) r = .ok (false, failed) ∧
        u = store ∧ own = events ∧ rs = [failed] := by
  exact settled_failure each named phase (operation_continuation found row resolved read item shape called)

open RootTypes in
/-- Read the outcome at the type of the expression in this statement,
using the operation declaration that typed its actual value. -/
theorem propagation_outcome {bound : List (String × Owned)} (reads : StateReading src prm sp bound)
    (hf : fn ∈ src.fns) {pos : SPos} (here : pos ∈ fnPositions fn) {s0 : Tree}
    (stands : stmtAt fn.body pos = some s0) (kind : s0.stmt.prod = "let_stmt")
    (passed : propagated? s0.stmt = some e) (decl : declaredCall? prm sp src fn.name e = some dc)
    {r : Owned} (typed : σ.typed r dc.decl.resultTy = true) :
    OutcomeRead σ prm src dc.decl.resultTy ((sp.declared fn.name).map (·.resultTy)) r := by
  have listed : (pos, s0) ∈ statementsOf fn := List.mem_filterMap.2 ⟨pos, here, by rw [stands]; rfl⟩
  refine reads.places.outcomes fn hf (pos, s0) listed e _ passed ?_ r typed
  unfold propagated? at passed
  obtain ⟨rhs, right, expr⟩ := Option.bind_eq_some_iff.1 passed
  have root := root_of (stmt_derived reads hf stands)
  have side : rhs.prod ∈ letRights := by rw [found_prod right]; decide
  have prod := found_prod expr
  have own := (right_own root kind (List.mem_of_find?_eq_some right) side).kid root
    (List.mem_of_find?_eq_some expr) (by rw [prod]; decide)
  have mem := own_expr reads hf here stands (by rw [kind]; decide) (by rw [kind]; decide) own prod
  exact ListCalls.declared_expr_type reads hf mem prod decl

/-- The current row's ret determines a failure even before the symbolic
exit is selected. The outcome and the concrete decoder refer to the
same value returned by the operation. -/
theorem returned_failure {R : Reader} {source : SourceProgram} {w : Witness R} {permits : HostPermits}
    {env : Env} {start : EntryStart} {received : start.Formed} {m : Machine SourcePt}
    {prior : List (Machine SourcePt)} {sid : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt}
    {s0 : Tree} {st : State (R.setting source)} {inputs : SValuation → Prop}
    (pr : DescribePremises w permits source env start received) (covered : StepStaysCovered)
    (formed : AcceptedCodeFormed) (ex : Execution (R.started source start received) env (m :: prior))
    (described : R.Described source env start (m :: prior)) (walks : ExpressionsTake R source env start m prior)
    (h : Here R source m prior sid f strand fn s0 st inputs)
    (call : PassesCall (R.symbolic source) (SPt.of f.point))
    {store : Store} {events : List RowEvent} {rs : List Owned}
    (row : execRow strand.reach (Code.rowAt (R.code source) f.point f.act) m.store [] = .ok store events (.ret rs))
    (phase : f.point.phase = 0) (kind : s0.stmt.prod = "let_stmt")
    (passed : propagated? s0.stmt = some e) (item : (rowExprs s0.stmt).head? = some e)
    {scope : List (String × String)} {x : String} {next : Option Arrival}
    (read : statementRead (R.params source) (R.source source) fn f.point = some (s0.stmt, scope, fuel))
    (shape : Code.rowAt (R.code source) f.point f.act =
      withExpr (R.params source) (R.source source) f.readAct scope fuel e
        (settling (R.params source) (R.source source) fn f.point f.readAct s0.stmt x next)) :
    leavesVia (R.params source) fn s0.stmt f.point
      (takenAt (R.params source) (R.source source) fn.name fn.body s0.stmt f.point.pos f.point.phase) = none ∧
    ∃ dc targs r failed,
      declaredCall? (R.params source) (R.stateParams source) (R.source source) fn.name e = some dc ∧
      dc.endsRow = false ∧ CalledInPlace R source m sid f dc.callee targs store events r ∧
      OutcomeRead (R.setting source) (R.params source) (R.source source) dc.decl.resultTy
        (((R.stateParams source).declared fn.name).map (·.resultTy)) r ∧
      (R.params source).outcome (R.source source) r = .ok (false, failed) ∧ rs = [failed] := by
  obtain ⟨_, _, _, _, dc, targs, u, own, r, read', item', decl, inside, op, typed⟩ :=
    return_operation pr covered formed ex described walks h call row
  cases read.symm.trans read'
  cases item.symm.trans item'
  obtain ⟨direct, failed, decoded, sameStore, sameEvents, result⟩ :=
    propagation_walk pr.reads.places.releases h.named phase h.at_ row h.fn_ read item shape op
  subst u own
  exact ⟨direct, dc, targs, r, failed, decl, inside, op,
    propagation_outcome pr.reads h.mem (h.listed pr.accepts pr.reads).2.2 h.stands kind passed decl typed,
    decoded, result⟩

/-- On success the payload used by the write is exactly the field named
by the source reading, even when it is not the first field. -/
theorem decoded_success {ty : σ.Ty} {result : Option σ.Ty} {r value : Owned}
    (read : OutcomeRead σ prm src ty result r) (decoded : prm.outcome src r = .ok (true, value)) :
    ∃ vs tag parts k, σ.variants ty = some vs ∧ r = .agg false tag parts ∧
      indexIn "Ok" vs = some tag ∧ (σ.payloadField ty "Ok" "value").map (·.1) = some k ∧
      parts.get? k = some (some value) := by
  obtain ⟨vs, tag, parts, variants, shape, cases_⟩ := read
  rcases cases_ with ⟨index, k, y, field, pay, ok⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, bad⟩
  · cases decoded.symm.trans ok
    exact ⟨vs, tag, parts, k, variants, shape, index, field, pay⟩
  · cases decoded.symm.trans bad

/-- The decoder rules out the success alternative. The input payload
and the enclosing error can have different tags and field indices. -/
theorem decoded_failure {ty : σ.Ty} {result : Option σ.Ty} {r failed : Owned}
    (read : OutcomeRead σ prm src ty result r) (decoded : prm.outcome src r = .ok (false, failed)) :
    ∃ vs tag parts k y out n, σ.variants ty = some vs ∧ r = .agg false tag parts ∧
      indexIn "Err" vs = some tag ∧ (σ.payloadField ty "Err" "error").map (·.1) = some k ∧
      parts.get? k = some (some y) ∧ result = some out ∧ (σ.variants out).bind (indexIn "Err") = some n ∧
      (σ.payloadField out "Err" "error").map (·.1) = some 0 ∧
      failed = .agg false n (Parts.ofList [some y]) ∧ σ.typed failed out = true := by
  obtain ⟨vs, tag, parts, variants, value, cases_⟩ := read
  rcases cases_ with ⟨_, _, _, _, _, ok⟩ | ⟨index, k, y, out, n, field, pay, res, err, zero, typed, bad⟩
  · cases ok.symm.trans decoded
  · cases decoded.symm.trans bad
    exact ⟨vs, tag, parts, k, y, out, n, variants, value, index, field, pay, res, err, zero, rfl, typed⟩

/-- A deferred failure constructs the enclosing error before the return
cleanup and the scope ends selected by completion. -/
theorem delayed_failure_edge (phase : pt.phase = 0) (kind : s.prod = "let_stmt") (form : formOf s = none)
    (noValue : valueForm? s = none) (passed : propagated? s = some e) {x : String} (binds : bindsAfter s = [x])
    (decl : declaredCall? prm sp src fn.name e = some dc) (inside : dc.endsRow = false)
    (nonempty : stmtEdges prm sp src fn pt s rd fuel ≠ [])
    {p : Nat} (via : leavesVia prm fn s pt (takenAt prm src fn.name fn.body s pt.pos pt.phase) = some p)
    {r failed : Owned} (read : OutcomeRead σ prm src dc.decl.resultTy ((sp.declared fn.name).map (·.resultTy)) r)
    (decoded : prm.outcome src r = .ok (false, failed)) :
    ∃ ed ∈ stmtEdges prm sp src fn pt s rd fuel, ∃ c : SymCall σ, ∃ ty tag y,
      ed.call = some c ∧ c.info.resultTy = dc.decl.resultTy ∧ ed.exit = none ∧
      ed ∈ mkEdge fn pt [] 1 (some ((pt.pos, p), [])) ed.acts
        (some { info := c.info, applies := dc.applies,
                after := failing pt.pos 0 (some (ty, tag)) c.info.result ++ returnRest σ prm fn pt s p }) [] ∧
      failureOf sp fn = some (ty, tag) ∧ failed = .agg false tag (Parts.ofList [some y]) ∧
      σ.typed failed ty = true := by
  obtain ⟨_, _, _, _, y, ty, tag, _, _, _, _, _, result, index, _, value, typed⟩ := decoded_failure read decoded
  obtain ⟨acts, info, type, edges⟩ := propagation_edges phase kind form noValue passed binds decl inside nonempty
  simp only [edges, failureEdges, via, failureOf_some result index]
  obtain ⟨ed, mem, c, call, same, live, built⟩ := continuing_call (fn := fn) (pt := pt) (k := 1)
    (q := ((pt.pos, p), [])) (acts := acts) (info := info) (applies := dc.applies)
    (after := failing pt.pos 0 (some (ty, tag)) info.result ++ returnRest σ prm fn pt s p)
  subst info
  subst acts
  exact ⟨ed, List.mem_append_right _ mem, c, ty, tag, y, call, type, live, mem, rfl, value, typed⟩

/-- Select the continuing edge from the actual outcome. An error with
cleanup takes the second edge even when both edges reach the same point. -/
theorem settled_edge (each : ReleasesEach prm) (named : pt.fn = fn.name)
    (phase : pt.phase = 0) (kind : s.prod = "let_stmt") (form : formOf s = none)
    (noValue : valueForm? s = none) (passed : propagated? s = some e) {x : String} (binds : bindsAfter s = [x])
    (decl : declaredCall? prm sp src fn.name e = some dc) (inside : dc.endsRow = false)
    (nonempty : stmtEdges prm sp src fn pt s rd fuel ≠ [])
    {act : ActId} {reach : StrandReach} {u store : Store} {own events : List RowEvent}
    {r : Owned} {ctl : Control SourcePt} (plain : reach.redirect = []) (later : ∀ rs, ctl ≠ .ret rs)
    (read : OutcomeRead σ prm src dc.decl.resultTy ((sp.declared fn.name).map (·.resultTy)) r)
    (ran : execRow reach (settling prm src fn pt act s x (followingWith fn.body pt.pos) (.owned r)) u own =
      .ok store events ctl) :
    ∃ ed ∈ stmtEdges prm sp src fn pt s rd fuel, ∃ c : SymCall σ,
      ed.call = some c ∧ c.info.resultTy = dc.decl.resultTy ∧ ed.exit = none ∧
      ((∃ value, prm.outcome src r = .ok (true, value) ∧
        ed ∈ mkEdge fn pt [] 0 (followingWith fn.body pt.pos) ed.acts
          (some { info := c.info, after := succeeding pt.pos 0 x c.info.result, applies := dc.applies }) []) ∨
      (∃ p ty tag y, prm.outcome src r = .ok (false, .agg false tag (Parts.ofList [some y])) ∧
        store.get? (returnedSlot act pt.pos 0) = some (.owned (.agg false tag (Parts.ofList [some y]))) ∧
        failureOf sp fn = some (ty, tag) ∧ σ.typed (.agg false tag (Parts.ofList [some y])) ty = true ∧
        ed ∈ mkEdge fn pt [] 1 (some ((pt.pos, p), [])) ed.acts
          (some { info := c.info, applies := dc.applies,
                  after := failing pt.pos 0 (some (ty, tag)) c.info.result ++ returnRest σ prm fn pt s p }) [])) := by
  rcases settled_continues each named phase plain later ran with
    ⟨value, decoded, ⟨q, next⟩, _⟩ | ⟨failed, p, decoded, via, written, _⟩
  · obtain ⟨ed, mem, c, call, type, live, built⟩ :=
      success_edge phase kind form noValue passed binds decl inside nonempty next
    exact ⟨ed, mem, c, call, type, live, .inl ⟨value, decoded, built⟩⟩
  · obtain ⟨ed, mem, c, ty, tag, y, call, type, live, built, outer, value, typed⟩ :=
      delayed_failure_edge phase kind form noValue passed binds decl inside nonempty via read decoded
    subst failed
    exact ⟨ed, mem, c, call, type, live, .inr ⟨p, ty, tag, y, decoded, written, outer, typed, built⟩⟩

/-- Select the exit and its construction from the decoded result of
this row. Its output type and tag both come from the source reading. -/
theorem decoded_edge (phase : pt.phase = 0) (kind : s.prod = "let_stmt") (form : formOf s = none)
    (noValue : valueForm? s = none) (passed : propagated? s = some e) {x : String} (binds : bindsAfter s = [x])
    (decl : declaredCall? prm sp src fn.name e = some dc) (inside : dc.endsRow = false)
    (nonempty : stmtEdges prm sp src fn pt s rd fuel ≠ [])
    (direct : leavesVia prm fn s pt (takenAt prm src fn.name fn.body s pt.pos pt.phase) = none)
    {r failed : Owned} (read : OutcomeRead σ prm src dc.decl.resultTy ((sp.declared fn.name).map (·.resultTy)) r)
    (decoded : prm.outcome src r = .ok (false, failed)) :
    ∃ edge ∈ stmtEdges prm sp src fn pt s rd fuel, ∃ c : SymCall σ, ∃ ty tag y,
      edge.exit = some { value := s!"{pt.pos}.0 {"failed"}", info := .propagated tag } ∧
      edge.call = some c ∧ c.info.resultTy = dc.decl.resultTy ∧
      c.after = failing pt.pos 0 (some (ty, tag)) c.info.result ∧
      failureOf sp fn = some (ty, tag) ∧ failed = .agg false tag (Parts.ofList [some y]) ∧
      σ.typed failed ty = true := by
  obtain ⟨_, _, _, _, y, ty, tag, _, _, _, _, _, result, index, _, value, typed⟩ := decoded_failure read decoded
  obtain ⟨edge, mem, c, exit, call, type, after⟩ :=
    failure_edge phase kind form noValue passed binds decl inside nonempty direct result index
  exact ⟨edge, mem, c, ty, tag, y, exit, call, type, after, failureOf_some result index, value, typed⟩

section OperationOutcome

open StateProof

variable {R : Reader} {source : SourceProgram} {w : Witness R} {permits : HostPermits}
  {env : Env} {start : EntryStart} {received : start.Formed}
  {m : Machine SourcePt} {prior : List (Machine SourcePt)} {sid : StrandId} {f : Frame SourcePt}
  {strand : Strand SourcePt} {stmt : Tree} {initial : State (R.setting source)}
  {inputs args : SValuation → Prop} {a : ArrivalAt (R.setting source)}
  {q : SPt} {before tail : List (Act (R.setting source))} {info : CallInfo (R.setting source)}
  {own : List RowEvent} {r : Owned} {entry : RootEntry (R.setting source).toRelSetting}

/-- At the exit the declaration follows the measured call point.
It writes only the symbolic store and preserves the prefix history. -/
theorem exit_outcome_declaration {T : State (R.setting source)}
    (laws : StateLaws (R.setting source)) (wf : T.WellFormed = true) (rooted : T.formalsRooted = true)
    {x o v ver : String} (decl : (Act.declare x o v ver : Act (R.setting source)).formedIn T = true)
    (loc : a.place o = some (Place.binding f.readAct o))
    (mine : ∀ y ∈ T.roots, ∀ p, a.place y.1 = some p →
      p.root = .binding f.readAct o → p = Place.binding f.readAct y.1)
    (spares : Spares T f.readAct a o)
    (value : ∀ u, inputs u → CoversUnder (R.setting source) T a u →
      contentIn (evalAll (R.setting source) u T) (T.canon v) = some (.owned r) ∧ ValueTyped T u v) :
    let b := { a with store := a.store.setRoot (.binding f.readAct o) (some (.owned r)) }
    let d : Act (R.setting source) := .declare x o v ver
    ActsTaken (R.setting source) T [d] a b inputs (FromAct T d a b inputs) := by
  intro b d
  have fresh : FreshPlacement T a (Place.binding f.readAct o) := by
    intro y mem p atPlace
    refine FormalsApart.apart_of_root fun eq => ?_
    rw [mine y mem p atPlace eq] at eq
    exact OwnWriteTaken.declared_new decl y mem (Root.binding.inj eq).2
  exact TupleResult.owned_declaration laws wf rooted decl loc fresh value a.history
    (spares.history r fun _ _ => rfl)

/-- At a direct exit the call-point transfer starts after measurement.
Its temporary is local to the symbolic store. No machine step is taken
between entering the failure arm and packing the error. -/
theorem exit_failure_taken {T : State (R.setting source)} {pos : SPos} {phase : Nat}
    {v : String} {ty el result : (R.setting source).Ty} {names : List String}
    {tag i k : Nat} {parts : Parts} {y : Owned}
    (laws : StateLaws (R.setting source)) (wf : T.WellFormed = true) (rooted : T.formalsRooted = true)
    (formed : T.actsFormed (failing pos phase (some (result, k)) v) = true)
    (typed : T.tyOf (T.canon v) = some ty)
    (variants : (R.setting source).variants ty = some names) (index : indexIn "Err" names = some tag)
    (field : (R.setting source).payloadField ty "Err" "error" = some (i, el)) (part : parts.get? i = some (some y))
    (value : ∀ w, inputs w → CoversUnder (R.setting source) T a w →
      contentIn (evalAll (R.setting source) w T) (T.canon v) = some (.owned (.agg false tag parts)))
    (fits : typedHeld (R.setting source) (.owned (.agg false tag parts)) ty = true)
    (loc : a.place (outcomeName pos) = some (Place.binding f.readAct (outcomeName pos)))
    (mine : ∀ z ∈ T.roots, ∀ p, a.place z.1 = some p →
      p.root = .binding f.readAct (outcomeName pos) → p = Place.binding f.readAct z.1)
    (spares : Spares T f.readAct a (outcomeName pos))
    (packed : (R.setting source).typed (.agg false k (Parts.ofList [some y])) result = true) :
    let acts := failing (σ := R.setting source) pos phase (some (result, k)) v
    let b := { a with
      store := a.store.setRoot (.binding f.readAct (outcomeName pos)) (some (.owned (.agg false tag parts))) }
    ∃ out, ActsTaken (R.setting source) T acts a b inputs out ∧
      ∀ w, out w → contentIn (evalAll (R.setting source) w (T.applyAll acts))
        ((T.applyAll acts).canon s!"{pos}.0 {"failed"}") = some (.owned (.agg false k (Parts.ofList [some y]))) := by
  intro acts b
  let o := outcomeName pos
  let ver := s!"{pos}.{phase} {"failed outcome"}"
  let pay := s!"{pos}.{phase} {"error"}"
  let site := s!"{pos}.{phase} {"failure"}"
  let pats : List ArmPattern := [.variant "Ok", .variant "Err"]
  let arm : Act (R.setting source) := .arm v pats 1 site
  let decl : Act (R.setting source) := .declare o o v ver
  let read : Act (R.setting source) := .read pay o [.payload "Err" "error"]
  let U := T.perform arm
  let V := U.perform decl
  have full : T.actsFormed ([arm, decl, read] ++ [.leave o] ++
      [.construct s!"{pos}.0 {"failed"}" k [(.payload "Err" "error", pay)] result]) = true := formed
  have formedPrefix := full
  rw [actsFormed_append, Bool.and_eq_true, actsFormed_append, Bool.and_eq_true] at formedPrefix
  have first := formedPrefix.1.1
  change (arm.formedIn T && (decl.formedIn U && (read.formedIn V && true))) = true at first
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at first
  obtain ⟨armed, declared, reads, _⟩ := first
  have armForm : T.actsFormed [.arm v pats 1 site] = true := by
    exact Bool.and_eq_true_iff.2 ⟨armed, rfl⟩
  have declForm : U.actsFormed [.declare o o v ver] = true := by
    exact Bool.and_eq_true_iff.2 ⟨declared, rfl⟩
  have wfU : U.WellFormed = true := acts_wellFormed laws wf armForm
  have wfV : V.WellFormed = true := acts_wellFormed laws wfU declForm
  obtain ⟨mid, enter, roots, typeU, content⟩ :=
    outcome_arm_taken (variant := "Err") laws wf armForm rfl typed variants index value
  have rootedU : U.formalsRooted = true := by
    obtain ⟨_, shape⟩ := (arm_addsFacts T v pats 1 site).shape
    change (T.arm v pats 1 site).formalsRooted = true
    rw [shape]
    exact rooted
  have spareU : Spares U f.readAct a o := fun z mem => spares z (by rw [← roots]; exact mem)
  have put := exit_outcome_declaration (a := a) (f := f) (inputs := mid) (x := o) (ver := ver) (v := v)
    (r := .agg false tag parts) laws wfU rootedU declared loc
    (fun z mem => mine z (by rw [← roots]; exact mem)) spareU
    (fun w h covers => valued_at (content w h covers) typeU fits)
  have fresh : U.has ver = false := by
    simp only [State.actsFormed, Act.formedIn, Bool.and_eq_true] at declForm
    exact (Growing.fresh_parts declForm.1.1.1).1
  obtain ⟨plain, now, typeV⟩ := declared_root (y := o) (root := o) typeU fresh
  have spareV : Spares V f.readAct b o :=
    spares_declared (b := b) (y := o) (x := v) (ver := ver) (w := .agg false tag parts) loc spareU rfl rfl
  let prior := FromAct U decl a b mid
  obtain ⟨took, same, got⟩ := outcome_payload_taken (out := prior) (pay := pay) (b := b)
    (act := f.readAct) laws wfV reads plain now typeV loc (Store.root?_setRoot_self a.store (.binding f.readAct o) (some (.owned (.agg false tag parts)))) variants index field part
  have spare : Spares (V.perform read) f.readAct b o := fun z mem => spareV z (by rw [← same]; exact mem)
  obtain ⟨out, pack, final⟩ := failure_suffix_taken (f := f) (a := b) (held := FromAct V read b b prior)
    laws wf full loc spare packed fun w h _ => (got w h).1
  exact ⟨out, ((enter.append put).append took).append pack, final⟩

/-- A propagated error returned by this row. The operation produces the
inner outcome. Its measured continuation constructs the outer result. -/
theorem failure_ends (h : DescribePremises w permits source env start received)
    (covered : StepStaysCovered) (formed : AcceptedCodeFormed) (known : CodeKnown R source)
    (free : RaceFreeRuns (R.started source start received) env)
    (so : DescribedSoFar (R := R) source env start received m prior) (plain : m.Plain)
    (described : R.Described source env start (m :: prior))
    (walks : ExpressionsTake R source env start m prior) (others : OthersKeep R source env m prior)
    (here : Here R source m prior sid f strand fn stmt initial inputs)
    {store : Store} {events : List RowEvent} {rs : List Owned}
    (row : execRow strand.reach (Code.rowAt (R.code source) f.point f.act) m.store [] = .ok store events (.ret rs))
    {e : SymEdge (R.setting source)} {x : SymExit} {c : SymCall (R.setting source)}
    (mem : e ∈ symEdgesOf (R.params source) (R.stateParams source) (R.source source) fn f.point)
    (leaves : e.exit = some x) (called : e.call = some c)
    {outer : (R.setting source).Ty} {tag : Nat}
    (selected : failureOf (R.stateParams source) fn = some (outer, tag))
    {gone : List String}
    (after : c.after = failing f.point.pos 0 (some (outer, tag)) c.info.result ++ gone.map Act.leave)
    (spent : ∀ y ∈ gone, referentBinding y = none ∧
      Unselected (m.emit sid (events.map RowEvent.toEvKind)).trace (.binding f.readAct y))
    (name : x.value = s!"{f.point.pos}.0 {"failed"}")
    (same : ∀ targs u events' val, CalledInPlace R source m sid f c.info.callee targs u events' val →
      (R.setting source).typed val c.info.resultTy = true →
      OutcomeRead (R.setting source) (R.params source) (R.source source) c.info.resultTy
        (((R.stateParams source).declared fn.name).map (·.resultTy)) val ∧
      ∃ failed, (R.params source).outcome (R.source source) val = .ok (false, failed) ∧
        u = store ∧ events' = events ∧ rs = [failed]) :
    R.EndsAt source m prior sid f rs (m.afterRow sid store events) := by
  obtain ⟨into, _, _, _, _, step⟩ := operation_exit here h.accepts h.reads mem leaves called
  have operands := (WaysKept.call_operands h.reads into).operands
  obtain ⟨a1, vs, ev, val, ts, params, res, at_, op, _, post, held, _, returned⟩ :=
    direct_arguments h covered formed so.execution described walks here row into
  obtain ⟨_, _, _, eq, fits⟩ := post.typed
  cases held.symm.trans eq
  obtain ⟨read, failed, decoded, storeEq, eventsEq, rsEq⟩ := same _ _ _ _ op fits
  subst store events rs
  obtain ⟨_, innerTag, parts, _, _, _, _, variants, shape, index, field, part, result, err, _, value, packed⟩ :=
    decoded_failure read decoded
  cases Option.some.inj (selected.symm.trans (failureOf_some (sp := R.stateParams source) (fn := fn) result err))
  obtain ⟨⟨_, _⟩, found, rfl⟩ := Option.map_eq_some_iff.1 field
  subst val failed
  obtain ⟨state, pre, good, _⟩ := Arrivals.continuation_formed h.accepts h.reads known at_
  have wf := acts_wellFormed h.laws here.wellFormed pre
  have well := (Extend.callContinuation_wf h.laws (Extend.wellFormed_iff.1 wf) good).2.wellFormed
  let S := callContinuation (R.setting source) (initial.applyAll e.acts) c.info
  change R.stateAt source e.callPoint = some S.readMeasures at state
  have more := Grows.measures h.laws well
  have rooted := HeldReferences.rooted_at known.formed state
  have full := exit_suffix_formed h.accepts h.reads step state
  rw [after, actsFormed_append, Bool.and_eq_true] at full
  obtain ⟨canon, ty⟩ := ResultDeclaration.result_type h.laws wf good
  have measured : S.readMeasures.tyOf (S.readMeasures.canon c.info.result) = some c.info.resultTy := by
    obtain ⟨n, is, key⟩ := node_of_has (has_of_tyOf ty)
    have kept := more.nodes n is
    rw [← key, Growing.wf_canon more.two n kept, tyOf_of_mem (wf_parts more.two).1 kept]
    rw [← key, tyOf_of_mem (wf_parts well).1 is] at ty
    exact ty
  obtain ⟨st, next, running, path⟩ := op.prefix
  obtain rfl := Option.some.inj (running.symm.trans here.at_)
  obtain ⟨loc, spare⟩ := operation_spares h known plain here others at_ operands path
    (name := "%outcome") (by decide +kernel) f.point.pos
  let b := { a1 with history := R.history source (m.afterRow sid a1.store ev).trace }
  have mine : ∀ z ∈ S.readMeasures.roots, ∀ p, b.place z.1 = some p →
      p.root = .binding f.readAct (outcomeName f.point.pos) → p = Place.binding f.readAct z.1 := by
    intro z hz p place sameRoot
    rw [(readMeasures_kept S).roots] at hz
    obtain ⟨old, member, key⟩ := caller_roots h.laws operands.rootless wf good z hz
    change a1.place z.1 = some p at place
    rw [at_.place, ← key] at place
    rw [← key]
    exact others.placed sid f here.ready initial here.state old member p place (.inl ⟨_, sameRoot⟩)
  let r := Owned.agg false innerTag parts
  let fromCall := FromCall (initial.applyAll e.acts) c.info a1 b (.owned r) vs
  have content : ∀ u, fromCall u → CoversUnder (R.setting source) S.readMeasures b u →
      contentIn (evalAll (R.setting source) u S.readMeasures) (S.readMeasures.canon c.info.result) =
        some (.owned r) := by
    intro u hv _
    apply more.holds (v := u) (fun _ _ => rfl)
    exact (congrArg (contentIn (evalAll (R.setting source) u S)) canon).trans hv.2.1
  have spare' : Spares S.readMeasures f.readAct b (outcomeName f.point.pos) := by
    intro z hz
    rw [(readMeasures_kept S).roots] at hz
    exact spare z hz
  obtain ⟨out, taken, resultValue⟩ := exit_failure_taken (a := b) (inputs := fromCall)
    (f := f) h.laws more.two rooted full.1 measured variants index found part content
    (typedHeld_of_typed h.laws fits) loc mine spare' packed
  let last := { b with store := b.store.setRoot (.binding f.readAct (outcomeName f.point.pos)) (some (.owned r)) }
  have logged := row_logged (h.runsAt free (newest_reached so.execution)) here.ready here.at_ row
  let T := S.readMeasures.applyAll (failing f.point.pos 0 (some (outer, tag)) c.info.result)
  have roots : FormsProof.RootsFrom S.readMeasures T := by
    intro z mem
    exact ((failing_names h.laws more.two full.1 z.1).1 ⟨z, mem, rfl⟩).2
  have each : ∀ y ∈ gone, historyLeft T last last y = true := by
    intro y mem
    obtain ⟨plainName, off⟩ := spent y mem
    refine exit_spent_history (b := last) h known here others at_ logged rfl rfl ?_ roots plainName off
    intro p v get ref
    change (a1.store.setRoot (.binding f.readAct (outcomeName f.point.pos)) (some (.owned r))).get? p =
      some v at get
    have ne : p.root ≠ .binding f.readAct (outcomeName f.point.pos) := by
      intro eq
      have whole := root_of_reference get ref
      rw [eq, Store.root?_setRoot_self] at whole
      cases whole
      simp [Held.targets] at ref
    rwa [Store.get?_setRoot_other _ _ ne] at get
  obtain ⟨final, rest⟩ := direct_leaves gone each out
  refine direct_ends here h.laws h.accepts h.reads row mem leaves called at_.taken op held state more.two
    (last := last) (out := final) post returned ?_ ?_ ?_
  · rw [after]
    exact taken.append rest
  · refine failure_end_reads h covered free so here.ready (tmp := outcomeName f.point.pos)
      (r := r) at_.entry at_.place rfl ?_
    exact congrArg (R.history source) (afterRow_events m sid a1.store ev)
  · rw [after, name, State.applyAll_append]
    refine FormsProof.value_kept h.laws rest (acts_wellFormed h.laws more.two full.1) full.2 ?_
      (fun u hv _ => resultValue u hv)
    intro act member
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 member
    rfl

/-- Select the failure edge before introducing its argument valuations.
The second walk must agree with the first on the store, events and value. -/
theorem propagated_ends (h : DescribePremises w permits source env start received)
    (covered : StepStaysCovered) (formed : AcceptedCodeFormed) (known : CodeKnown R source)
    (free : RaceFreeRuns (R.started source start received) env)
    (so : DescribedSoFar (R := R) source env start received m prior) (plain : m.Plain)
    (described : R.Described source env start (m :: prior))
    (walks : ExpressionsTake R source env start m prior) (others : OthersKeep R source env m prior)
    (here : Here R source m prior sid f strand fn stmt initial inputs)
    {store : Store} {events : List RowEvent} {rs : List Owned}
    (row : execRow strand.reach (Code.rowAt (R.code source) f.point f.act) m.store [] = .ok store events (.ret rs))
    (passes : PassesCall (R.symbolic source) (SPt.of f.point))
    (phase : f.point.phase = 0) (kind : stmt.stmt.prod = "let_stmt")
    (form : formOf stmt.stmt = none) (noValue : valueForm? stmt.stmt = none)
    {expr : Tree} {x : String} (passed : propagated? stmt.stmt = some expr)
    (item : (rowExprs stmt.stmt).head? = some expr) (binds : bindsAfter stmt.stmt = [x])
    {scope : List (String × String)} {next : Option Arrival} {pi : PosInfo}
    {rd : ActReads (R.setting source)} {n : Nat}
    (atRow : ReadAt (R.params source) (R.stateParams source) (R.source source) fn f.point stmt pi rd n id)
    (read : statementRead (R.params source) (R.source source) fn f.point = some (stmt.stmt, scope, n))
    (shape : Code.rowAt (R.code source) f.point f.act =
      withExpr (R.params source) (R.source source) f.readAct scope n expr
        (settling (R.params source) (R.source source) fn f.point f.readAct stmt.stmt x next)) :
    R.EndsAt source m prior sid f rs (m.afterRow sid store events) := by
  obtain ⟨direct, dc, ts, val, failed, decl, inside, op, outcome, decoded, result⟩ :=
    returned_failure h covered formed so.execution described walks here passes row phase kind passed item read shape
  have edges := atRow.edges
  rw [(atRow.whole phase).1] at edges
  obtain ⟨one, listed, _⟩ := operation_edge h.reads here passes
  rw [edges] at listed
  obtain ⟨edge, mem, c, _, _, _, leaves, called, ty, after, selected, _⟩ :=
    decoded_edge phase kind form noValue passed binds decl inside
      (List.ne_nil_of_mem listed) direct outcome decoded
  rw [← edges] at mem
  refine failure_ends (gone := []) h covered formed known free so plain described walks others here row
    mem leaves called selected (by simpa only [List.map_nil, List.append_nil] using after)
    (fun _ mem => nomatch mem) rfl ?_
  intro targs u ev r called' _
  obtain ⟨_, sameStore, sameEvents, sameValue⟩ := called'.same op
  rw [sameValue, ty]
  exact ⟨outcome, failed, decoded, sameStore, sameEvents, result⟩

/-- Dispatch the unrewritten propagation directly from the statement
reading and the actual return control. -/
theorem propagation_return_ends (h : DescribePremises w permits source env start received)
    (covered : StepStaysCovered) (formed : AcceptedCodeFormed) (known : CodeKnown R source)
    (free : RaceFreeRuns (R.started source start received) env)
    (so : DescribedSoFar (R := R) source env start received m prior) (plain : m.Plain)
    (described : R.Described source env start (m :: prior))
    (walks : ExpressionsTake R source env start m prior) (others : OthersKeep R source env m prior)
    (here : Here R source m prior sid f strand fn stmt initial inputs)
    {store : Store} {events : List RowEvent} {rs : List Owned}
    (row : execRow strand.reach (Code.rowAt (R.code source) f.point f.act) m.store [] = .ok store events (.ret rs))
    (passes : PassesCall (R.symbolic source) (SPt.of f.point))
    (phase : f.point.phase = 0) (kind : stmt.stmt.prod = "let_stmt")
    (form : formOf stmt.stmt = none) {expr : Tree} (passed : propagated? stmt.stmt = some expr)
    {dc : DeclaredCall (R.setting source)}
    (decl : declaredCall? (R.params source) (R.stateParams source) (R.source source) fn.name expr = some dc)
    (inside : dc.endsRow = false) (moved : partMove? (scopeAt fn f.point.pos) stmt.stmt = none) :
    R.EndsAt source m prior sid f rs (m.afterRow sid store events) := by
  obtain ⟨noValue, item, _, _, _, kids, ordinary, binds⟩ :=
    propagation_shape (grown_at h.reads here.mem here.stands) kind form passed
  obtain ⟨⟨_, atRow⟩, read, shape⟩ := propagating_source here.caller here.fn_ here.stands phase moved kind
    form noValue kids ordinary passed decl inside f.readAct
  have startRow : Code.rowAt (R.code source) f.point f.act =
      sourceRowOf (R.params source) (R.source source) posInfo f.point f.readAct := by
    rw [here.own]
    exact (here.row row (fun _ eq => nomatch eq)).resolve_right (by simp [phase])
  exact propagated_ends h covered formed known free so plain described walks others here row passes phase kind
    form noValue passed item binds atRow read (startRow.trans shape)

/-- The temporary holds the result at the operation
cut. No later write or release enters its validity history. -/
theorem temporary_at_call {tmp : String} (reserved : tmp ∈ temporaryStarts)
    (h : DescribePremises w permits source env start received)
    (known : CodeKnown R source) (plain : m.Plain)
    (here : Here R source m prior sid f strand fn stmt initial inputs)
    (others : OthersKeep R source env m prior)
    (at_ : ArgumentsAt R source m prior sid f q before info tail initial inputs a args)
    (operands : Formed.OperandActs before) (typed : ResultEntry (R.setting source) info entry)
    (held : entry.held = .owned r) {next : Row SourcePt} :
    let b := { a with history := R.history source (m.afterRow sid a.store own).trace }
    let S := callContinuation (R.setting source) (initial.applyAll before) info
    let vs := FromCall (initial.applyAll before) info a b (.owned r) args
    let o := binderName tmp f.point.pos
    EdgeFrom R source m prior sid f S b vs →
    Stood R source m sid f S strand next own [] b →
    S.WellFormed = true ∧ AlongFrom R source m prior sid f S vs (some b) [] b vs ∧
    S.tyOf (S.canon info.result) = some info.resultTy ∧
    (∀ v, vs v → contentIn (evalAll (R.setting source) v S) (S.canon info.result) = some (.owned r)) ∧
    typedHeld (R.setting source) (.owned r) info.resultTy = true ∧
    b.place o = some (Place.binding f.readAct o) ∧ Spares S f.readAct b o := by
  intro b S vs o origin stood
  obtain ⟨_, _, wf, good, _⟩ := call_continues_of_reads h.accepts h.reads h.laws at_.into at_.state
  have formed := (call_transfer h.accepts h.reads at_.into at_.state).2.2
  obtain ⟨canon, ty⟩ := ResultDeclaration.result_type h.laws wf formed
  refine ⟨good, after_call origin at_.place, ?_, ?_, ?_,
    operation_spares h known plain here others at_ operands stood.path
      reserved f.point.pos⟩
  · unfold S
    rw [canon, ty]
  · intro v from_
    exact (congrArg (contentIn (evalAll (R.setting source) v S)) canon).trans from_.2.1
  · obtain ⟨_, _, value, eq, fits⟩ := typed
    cases held.symm.trans eq
    exact typedHeld_of_typed h.laws fits

/-- Read the selected error field and construct the function's error.
This is the continuing edge. A direct return uses failure_ends. -/
theorem operation_failure (h : DescribePremises w permits source env start received)
    (known : CodeKnown R source) (plain : m.Plain)
    (here : Here R source m prior sid f strand fn stmt initial inputs)
    (others : OthersKeep R source env m prior) (writes : WritesTake R source env start m prior)
    {outer : (R.setting source).Ty} {tag : Nat} {failed : Owned}
    (selected : failureOf (R.stateParams source) fn = some (outer, tag))
    (read : OutcomeRead (R.setting source) (R.params source) (R.source source) info.resultTy
      (((R.stateParams source).declared fn.name).map (·.resultTy)) r)
    (decoded : (R.params source).outcome (R.source source) r = .ok (false, failed))
    (at_ : ArgumentsAt R source m prior sid f q before info
      (failing f.point.pos 0 (some (outer, tag)) info.result ++ tail) initial inputs a args)
    (operands : Formed.OperandActs before) (typed : ResultEntry (R.setting source) info entry)
    (held : entry.held = .owned r) {next : Row SourcePt} :
    let b := { a with history := R.history source (m.afterRow sid a.store own).trace }
    let S := callContinuation (R.setting source) (initial.applyAll before) info
    let vs := FromCall (initial.applyAll before) info a b (.owned r) args
    let acts := failing (σ := R.setting source) f.point.pos 0 (some (outer, tag)) info.result
    EdgeFrom R source m prior sid f S b vs →
    Stood R source m sid f S strand next own [] b →
    ∃ d out, AlongFrom R source m prior sid f S vs (some b) acts d out ∧
      d.place = b.place ∧
      d.store = b.store.setRoot (.binding f.readAct (outcomeName f.point.pos)) (some (.owned r)) ∧
      d.history = R.history source (m.emit sid (own.map RowEvent.toEvKind)).trace ∧
      ∀ v, out v → contentIn (evalAll (R.setting source) v (S.applyAll acts))
        ((S.applyAll acts).canon s!"{f.point.pos}.0 {"failed"}") = some (.owned failed) := by
  intro b S vs acts origin stood
  obtain ⟨wf, along, ty, content, fits, loc, spare⟩ :=
    temporary_at_call (tmp := "%outcome") (by decide +kernel) h known plain here others at_ operands typed held origin stood
  obtain ⟨_, _, _, _, _, _, _, variants, shape, index, field, part, result, err, _, value, packed⟩ :=
    decoded_failure read decoded
  have same := selected.symm.trans (failureOf_some (sp := R.stateParams source) (fn := fn) result err)
  cases Option.some.inj same
  obtain ⟨⟨i, el⟩, found, rfl⟩ := Option.map_eq_some_iff.1 field
  subst r
  subst failed
  have edge : FormsProof.OnEdge R source f S acts := ⟨tail, after_listed at_⟩
  exact failed_after_call h.accepts h.reads h.laws wf writes here.ready here.at_ h.validity
    edge along ty variants index found part (fun v hv _ => content v hv) fits loc spare stood.valid packed

/-- On the success edge the machine writes the decoded payload before
the symbolic outcome leaves scope. -/
theorem operation_success {ph : Nat} (h : DescribePremises w permits source env start received)
    (known : CodeKnown R source) (plain : m.Plain)
    (here : Here R source m prior sid f strand fn stmt initial inputs)
    (others : OthersKeep R source env m prior) (writes : WritesTake R source env start m prior)
    {x : String} {value : Owned}
    (read : OutcomeRead (R.setting source) (R.params source) (R.source source) info.resultTy
      (((R.stateParams source).declared fn.name).map (·.resultTy)) r)
    (decoded : (R.params source).outcome (R.source source) r = .ok (true, value))
    (at_ : ArgumentsAt R source m prior sid f q before info
      (successPrefix f.point.pos 0 x info.result ++ tail) initial inputs a args)
    (operands : Formed.OperandActs before) (typed : ResultEntry (R.setting source) info entry)
    (held : entry.held = .owned r) :
    let b := { a with history := R.history source (m.afterRow sid a.store own).trace }
    let S := callContinuation (R.setting source) (initial.applyAll before) info
    let vs := FromCall (initial.applyAll before) info a b (.owned r) args
    let dest := Place.binding f.readAct (binderName x f.point.pos)
    let target := followingWith fn.body f.point.pos
    let next := edge (fun q _ => q) (R.params source) posInfo fn f.readAct f.point.pos ph [] target
    let first := successPrefix (σ := R.setting source) f.point.pos 0 x info.result
    let es := mkEdge fn { f.point with phase := ph } [] 0 target (succeeding (σ := R.setting source) f.point.pos 0 x info.result) none []
    EdgeFrom R source m prior sid f S b vs →
    Stood R source m sid f S strand (.write dest (.owned value) next) own [] b →
    Does strand.reach (WentBy R source m prior sid f S vs (some b) strand.reach es first [] [outcomeName f.point.pos])
      True (.write dest (.owned value) next) b.store own := by
  intro b S vs dest target next first es origin stood
  obtain ⟨wf, along, ty, content, fits, loc, spare⟩ :=
    temporary_at_call (tmp := "%outcome") (by decide +kernel) h known plain here others at_ operands typed held origin stood
  obtain ⟨_, _, _, _, variants, shape, index, field, part⟩ := decoded_success read decoded
  obtain ⟨⟨i, el⟩, found, rfl⟩ := Option.map_eq_some_iff.1 field
  subst r
  have edge : FormsProof.OnEdge R source f S (successPrefix f.point.pos 0 x info.result) := ⟨tail, after_listed at_⟩
  refine success_after_call h.accepts h.reads h.laws wf writes here.ready here.at_ h.validity here.reach_plain
    edge along ty variants index found part (fun v hv _ => content v hv) fits loc spare stood.valid stood.path ?_
  intro d out t acc more placed left
  refine does_edge (pt := { f.point with phase := ph }) (k := 0) (owns := []) (hidden := []) (established := [])
    (extra := [outcomeName f.point.pos]) (first := []) (target := target) here.named rfl
    (fun pt gone _ member => h.reads.places.releases.leaving pt f.readAct gone member)
    (fun _ mem => by cases mem) (fun _ mem => by cases mem)
    (fun q destPhase z mem => (leaving_own (params_own h.reads here.mem) f.point.pos ph q destPhase z mem).1)
    (fun z mem => ⟨f.point.pos, .inr (.inl (List.mem_singleton.1 mem))⟩)
    (success_within _ _ _) (congrFun (placed.trans at_.place)) more left ?_
  intro ed mem
  exact mem

theorem success_closed (pos : SPos) (x v : String) :
    Opening.Closed (successPrefix (σ := σ) pos 0 x v) :=
  Opening.closed_cons rfl (Opening.closed_cons (Opening.opening_binder _ _ _ _ _)
    (Opening.closed_cons rfl (Opening.closed_cons (Opening.opening_binder _ _ _ _ _) Opening.closed_nil)))

/-- The success walk keeps the scope ends of the actual control separate
from the outcome, which exists only in the symbolic state. -/
theorem success_walk (h : DescribePremises w permits source env start received)
    (known : CodeKnown R source) (plain : m.Plain)
    (here : Here R source m prior sid f strand fn stmt initial inputs)
    (others : OthersKeep R source env m prior) (writes : WritesTake R source env start m prior)
    {ed : SymEdge (R.setting source)} {c : SymCall (R.setting source)} {x : String}
    {dc : DeclaredCall (R.setting source)} {value : Owned}
    (mem : ed ∈ mkEdge fn f.point [] 0 (followingWith fn.body f.point.pos) ed.acts
      (some { info := c.info, after := succeeding f.point.pos 0 x c.info.result, applies := dc.applies }) [])
    (call : ed.call = some c)
    (read : OutcomeRead (R.setting source) (R.params source) (R.source source) c.info.resultTy
      (((R.stateParams source).declared fn.name).map (·.resultTy)) r)
    (decoded : (R.params source).outcome (R.source source) r = .ok (true, value))
    (at_ : ArgumentsAt R source m prior sid f ed.callPoint ed.acts c.info
      (Formed.walkLeaves ed c.after).2 initial inputs a args)
    (operands : Formed.OperandActs ed.acts) (typed : ResultEntry (R.setting source) c.info entry)
    (held : entry.held = .owned r)
    {store : Store} {events : List RowEvent} {ctl : Control SourcePt} :
    let b := { a with history := R.history source (m.afterRow sid a.store own).trace }
    let S := callContinuation (R.setting source) (initial.applyAll ed.acts) c.info
    let vs := FromCall (initial.applyAll ed.acts) c.info a b (.owned r) args
    let next := edge (fun q _ => q) (R.params source) posInfo fn f.readAct f.point.pos f.point.phase []
      (followingWith fn.body f.point.pos)
    let row := Row.write (Place.binding f.readAct (binderName x f.point.pos)) (.owned value) next
    let first := successPrefix (σ := R.setting source) f.point.pos 0 x c.info.result
    EdgeFrom R source m prior sid f S b vs →
    Stood R source m sid f S strand row own [] b →
    execRow strand.reach row b.store own = .ok store events ctl →
    (∃ v, vs v ∧ CoversUnder (R.setting source) S b v) →
    (∀ v, vs v → CoversUnder (R.setting source) S b v → versionsFollow (R.setting source) S v b = true) →
    Opening.Closed first ∧ ∃ (d : SymEdge (R.setting source)), ∃ roots taken late aside last out,
      d.dst = ed.dst ∧ d.passed = ed.passed ∧
      Formed.walkLeaves ed c.after = (late, first ++ taken) ∧
      taken ++ late = (outcomeName f.point.pos :: roots).map Act.leave ∧
      GoingFrom R source m prior sid f S vs (some b) strand.reach d store events ctl
        first [] [outcomeName f.point.pos] roots aside last out ∧
      b.sameBut last ∧ ∀ v, out v → CoversUnder (R.setting source) (S.applyAll first) last v →
        versionsFollow (R.setting source) (S.applyAll first) v last = true := by
  intro b S vs next row first origin stood ran admits follow
  obtain ⟨gone, taken, late, suffix, split, whole⟩ := success_leaves (dc := dc) mem call
  have arg := at_
  rw [split] at arg
  change ArgumentsAt R source m prior sid f ed.callPoint ed.acts c.info (first ++ taken) initial inputs a args at arg
  have went := (operation_success (ph := f.point.phase) (x := x) h known plain here others writes read decoded arg operands typed held
    origin stood).1 _ _ _ ran
  obtain ⟨d, roots, aside, last, out, dst, passed, ends, going⟩ := resumed_walk mem call went
  have closed : Opening.Closed first := success_closed _ _ _
  have onEdge : FormsProof.OnEdge R source f S first := ⟨taken, after_listed arg⟩
  obtain ⟨_, _, _, wf, _⟩ := call_continues_of_reads h.accepts h.reads h.laws arg.into arg.state
  exact ⟨closed, d, roots, taken, late, aside, last, out, dst, passed, split,
    whole.trans (List.append_cancel_left (suffix.symm.trans ends)), going,
    write_keeps h.accepts h.reads h.laws writes here.ready wf admits follow going.along onEdge
      (success_within _ _ _) closed at_.place⟩

/-- Replay the same operation on the selected success edge. The machine
writes the payload. Only the symbolic store has the outcome binding. -/
theorem success_receives (h : DescribePremises w permits source env start received)
    (known : CodeKnown R source) (plain : m.Plain)
    (free : RaceFreeRuns (R.started source start received) env)
    {later : Machine SourcePt} {past : List (Machine SourcePt)} {g : Frame SourcePt}
    (ex : Execution (R.started source start received) env (later :: past))
    (ready : Ready later sid g) (arrives : Reader.Arrives (later :: past) sid g)
    {store : Store} {events : List RowEvent} {ctl : Control SourcePt}
    (row : CallRow R source past sid g.readAct m prior f strand store events ctl)
    (here : Here R source m prior sid f strand fn stmt initial inputs)
    (others : OthersKeep R source env m prior) (writes : WritesTake R source env start m prior)
    {expr : Tree} {x : String} {scope : List (String × String)}
    (statement : statementRead (R.params source) (R.source source) fn f.point = some (stmt.stmt, scope, fuel))
    (item : (rowExprs stmt.stmt).head? = some expr)
    (shape : Code.rowAt (R.code source) f.point f.act =
      withExpr (R.params source) (R.source source) f.readAct scope fuel expr
        (settling (R.params source) (R.source source) fn f.point f.readAct stmt.stmt x
          (followingWith fn.body f.point.pos)))
    (phase : f.point.phase = 0)
    {ed : SymEdge (R.setting source)} {c : SymCall (R.setting source)}
    {dc : DeclaredCall (R.setting source)} {value : Owned}
    (live : ed ∈ Formed.liveEdges (R.params source) (R.stateParams source) (R.source source) fn)
    (mem : ed ∈ mkEdge fn f.point [] 0 (followingWith fn.body f.point.pos) ed.acts
      (some { info := c.info, after := succeeding f.point.pos 0 x c.info.result, applies := dc.applies }) [])
    (call : ed.call = some c)
    {callee : String} {ts : List String} {u : Store}
    (op : CalledInPlace R source m sid f callee ts u own r)
    (read : OutcomeRead (R.setting source) (R.params source) (R.source source) c.info.resultTy
      (((R.stateParams source).declared fn.name).map (·.resultTy)) r)
    (decoded : (R.params source).outcome (R.source source) r = .ok (true, value))
    (at_ : ArgumentsAt R source m prior sid f ed.callPoint ed.acts c.info
      (Formed.walkLeaves ed c.after).2 initial inputs a args)
    (empty : hiddenSlots (R.params source) (R.stateParams source) (R.source source) (R.symbolic source)
      (Code.rowAt (R.code source) g.point g.act) g.point g.readAct = []) :
    Receives R source later past sid g m prior f ed c initial a args := by
  intro ev result targs called b S vs T origin entry typed held admits follow
  obtain ⟨_, _, _, same⟩ := called.same op
  subst result
  obtain ⟨exec, stood⟩ := stood_after_call (a := a) (st := S) h.validity here.at_ here.fn_
    statement item shape called
  have ran := row.row
  rw [exec] at ran
  have notResume : (f.point.phase == 1) = false := by rw [phase]; rfl
  simp only [settling, propagateCont, decoded, notResume, Bool.false_eq_true, ↓reduceIte] at ran stood
  have operands := (WaysKept.call_operands h.reads at_.into).operands
  obtain ⟨closed, d, roots, taken, late, aside, last, out, dst, _, split, whole, going, kept, versions⟩ :=
    success_walk (dc := dc) (x := x) h known plain here others writes mem call read decoded at_
      operands typed held origin stood ran admits follow
  have from_ : ed.src = f.point ∧ ed.dst.caller = none := by
    obtain ⟨⟨⟨pos, ph⟩, passed⟩, _, eq⟩ := List.mem_map.mp mem
    rw [← eq]
    exact ⟨rfl, rfl⟩
  exact operation_walk (extra := [outcomeName f.point.pos]) h free known ex ready arrives row here others live
    from_.1 dst (by rw [dst, from_.2, here.caller]) call at_ split whole (SlotsAfterLeaves.empty empty)
    going closed kept versions

/-- The successful branch of a phase-zero propagation continues along
the actual following edge, for every valuation of the argument walk. -/
theorem success_returns (h : DescribePremises w permits source env start received)
    (covered : StepStaysCovered) (formed : AcceptedCodeFormed)
    (free : RaceFreeRuns (R.started source start received) env)
    (known : CodeKnown R source) (parts : ∀ p q, PartsFollow (R.symbolic source) (R.derives source) p q)
    {later : Machine SourcePt} {past : List (Machine SourcePt)} {g : Frame SourcePt}
    (so : DescribedSoFar (R := R) source env start received later past)
    (reads : ReadsThere R source later past)
    (ready : Ready later sid g) (arrives : Reader.Arrives (later :: past) sid g)
    {store : Store} {events : List RowEvent} {ctl : Control SourcePt}
    (row : CallRow R source past sid g.readAct m prior f strand store events ctl)
    (here : Here R source m prior sid f strand fn stmt initial inputs)
    (plain : m.Plain) (others : OthersKeep R source env m prior)
    (writes : WritesTake R source env start m prior)
    (phase : f.point.phase = 0) (kind : stmt.stmt.prod = "let_stmt")
    (form : formOf stmt.stmt = none) {expr : Tree} (passed : propagated? stmt.stmt = some expr)
    (moved : partMove? (scopeAt fn f.point.pos) stmt.stmt = none)
    {dc : DeclaredCall (R.setting source)}
    (decl : declaredCall? (R.params source) (R.stateParams source) (R.source source) fn.name expr = some dc)
    (inside : dc.endsRow = false)
    {ts : List String} {u : Store} {value : Owned}
    (op : CalledInPlace R source m sid f dc.callee ts u own r)
    (typed : (R.setting source).typed r dc.decl.resultTy = true)
    (decoded : (R.params source).outcome (R.source source) r = .ok (true, value))
    (ordinaryJump : ∀ q, ctl = .goto q → q.caller = none)
    (passes : PassesCall (R.symbolic source) (SPt.of f.point)) :
    OperationReturns R source later past sid g m prior f store events ctl := by
  obtain ⟨noValue, item, _, x, _, kids, ordinary, binds⟩ :=
    propagation_shape (grown_at h.reads here.mem here.stands) kind form passed
  obtain ⟨⟨_, atRow⟩, statement, shape⟩ := propagating_source here.caller here.fn_ here.stands phase moved kind
    form noValue kids ordinary passed decl inside f.readAct
  have startRow : Code.rowAt (R.code source) f.point f.act =
      sourceRowOf (R.params source) (R.source source) posInfo f.point f.readAct := by
    rw [here.own]
    exact (here.row row.row ordinaryJump).resolve_right (by simp [phase])
  have actual := startRow.trans shape
  have ran := operation_continuation here.at_ row.row here.fn_ statement item actual op
  have edges := atRow.edges
  rw [(atRow.whole phase).1] at edges
  obtain ⟨_, listed, _⟩ := operation_edge h.reads here passes
  rw [edges] at listed
  have outcome := propagation_outcome h.reads here.mem (here.listed h.accepts h.reads).2.2
    here.stands kind passed decl typed
  obtain ⟨ed, mem, c, call, ty, _, choice⟩ := settled_edge h.reads.places.releases here.named phase kind form
    noValue passed binds decl inside (List.ne_nil_of_mem listed) here.reach_plain
    (continuing_control (h.lands free so.execution) so.execution ready arrives row).1 outcome ran
  rw [← edges] at mem
  rcases choice with ⟨payload, ok, built⟩ | ⟨_, _, _, _, failed, _⟩
  · have next : FollowsAt ed.dst ctl := by
      have notResume : (f.point.phase == 1) = false := by rw [phase]; rfl
      simp only [settling, propagateCont, ok, notResume, Bool.false_eq_true, ↓reduceIte] at ran
      refine own_execRow_finishes strand.reach (.write _ _ _ ?_) ran
      rw [phase]
      exact following_finishes here.named phase built f.readAct []
    refine following_returns h covered formed free known parts so reads ready arrives row here phase
      (by simp [kind]) (by simp [kind]) (.inr rfl) moved mem call built next ?_
    intro live domain a args at_ current empty
    exact success_receives (dc := dc) h known plain free so.execution ready arrives row current others writes
      statement item actual phase live built call op (by rw [ty]; exact outcome)
      decoded at_ empty
  · rw [decoded] at failed
    cases failed

end OperationOutcome

end DescribeProof.InPlaceCalls
end Kernel
