module

public import Whitefoot.DescribeProof.Forms.Returning.OutcomeActs
public import Whitefoot.DescribeProof.Forms.Returning.Packing
public import Whitefoot.DescribeProof.Forms.Returning.Single

/-!
# A propagation (part L8, #2124)

Once a propagation has its operand's value, its row binds a success's payload
and goes on, or returns the failure [ERR-3]. The two edges of its point put the
value into a binding that only the acts have, `%outcome`, and read the payload
there (`outcome_read`). `settles` says that the row goes on, or ends the
activation, by the edge of the value's variant, from any point where it has the
value, and `propagates` that a propagation whose operand enters no function
does so from its start.
-/

@[expose] public section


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

theorem propagating_edges (kind : s.prod = "let_stmt") (form : formOf s = none) (noValue : valueForm? s = none)
    (passed : propagated? s = some e) {x : String} (binds : bindsAfter s = [x])
    (declared : declaredCall? prm sp src fn.name e = none) {acts : List (Act σ)} {v : String}
    (gives : exprActs prm sp src rd σ.truth fuel s!"{pos}.{0} {"value"}" e = some (acts, v)) :
    stmtEdges prm sp src fn ⟨name, pos, 0, caller⟩ s rd fuel =
      mkEdge fn ⟨name, pos, 0, caller⟩ [] 0 (followingWith fn.body pos) (acts ++ succeeding pos 0 x v) none [] ++
        returningEdges prm src fn ⟨name, pos, 0, caller⟩ s (failedExit sp fn pos)
          (acts ++ failing pos 0 (failureOf sp fn) v) 1 := by
  have test : testKind? s = none := by simp [testKind?, noValue, kind]
  have twelve : (12 == 4) = false := rfl
  have fourteen : (14 == 4) = false := rfl
  have four : (4 == 4) = true := rfl
  have other : ("let_stmt" == "return_stmt") = false := by decide +kernel
  unfold returningEdges
  by_cases atomic : (atomicAround fn.body pos).isSome = true
  · simp only [stmtEdges, early0, test, kind, form, passed, binds, declared, gives, leavesVia, routeReturn, atomic, twelve,
      Option.getD_none, Option.any_none, Option.toList_some, List.map_cons, List.map_nil, List.isEmpty_cons,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, Bool.false_eq_true, ↓reduceIte]
    all_goals rfl
  · by_cases joins : startsWhole fn.body = true
    · simp only [stmtEdges, early0, test, kind, form, passed, binds, declared, gives, leavesVia, routeReturn, atomic, joins, fourteen,
        Option.getD_none, Option.any_none, Option.toList_some, List.map_cons, List.map_nil, List.isEmpty_cons,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, Bool.false_eq_true, ↓reduceIte]
      all_goals rfl
    · by_cases owes : (prm.release ⟨name, pos, 0, caller⟩ ([], 0) (returnScope posInfo fn s pos 0
          (takenAt prm src fn.name fn.body s pos 0))).isEmpty = true
      · simp only [stmtEdges, early0, test, kind, form, passed, binds, declared, gives, leavesVia, routeReturn, atomic, joins, owes,
          other, Option.getD_none, Option.any_none, Option.toList_none, Option.isSome_some, List.map_nil,
          List.isEmpty_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil, Bool.false_eq_true, ↓reduceIte]
        all_goals rfl
      · simp only [stmtEdges, early0, test, kind, form, passed, binds, declared, gives, leavesVia, routeReturn, atomic, joins, owes,
          four, Option.getD_none, Option.any_none, Option.toList_some, List.map_cons, List.map_nil, List.isEmpty_cons,
          List.flatMap_cons, List.flatMap_nil, List.append_nil, Bool.false_eq_true, ↓reduceIte]
        all_goals rfl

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

/-! ## The state after the acts of a failure -/

section Roots

variable {σ : StateSetting} {st : State σ}

/-- The acts of a failure leave the names of the roots as they were: the
binding they had leaves. -/
theorem failed_roots (laws : StateLaws σ) (wf : st.WellFormed = true) {o v ver site pay failed : String}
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
    obtain ⟨r', mem', is'⟩ := act_root laws (Extend.wellFormed_iff.1 wf1) declares rfl
      (show HasRoot (st.perform (.arm v pats i site)) y from ⟨r, by rw [one]; exact mem, is⟩)
    exact ⟨r', List.mem_filter.2 ⟨mem', bne_iff_ne.2 fun same => ne (is'.symm.trans same)⟩, is'⟩

end Roots

section Stores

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

/-- A write after which the row goes nowhere. -/
theorem does_write_outside {P : Type} {r : StrandReach} {Post : Store → List RowEvent → Control P → Prop} {Site : Prop}
    {p : Place} {h : Held} {why : String} {t : Store} {acc : List RowEvent}
    (apart : stuckOwner why ≠ some .operations) : Does r Post Site (.write p h (.outside why)) t acc := by
  have unowned : ∀ why, whyWriteUndefined = why → stuckOwner why = some .operations → Site := by
    intro why eq owner
    rw [← eq, ownership_owns.2.2.2] at owner
    cases owner
  cases hd : ({ kind := .write, place := p.redirectBy r.redirect } : Access).defined t r.writeHolding with
  | false =>
    refine ⟨fun t' events c eq => ?_, fun why eq => ?_⟩ <;> simp only [execRow, hd] at eq
    · cases eq
    · exact unowned why (RowResult.stuck.inj eq)
  | true =>
    cases hp : t.put (p.redirectBy r.redirect) (some h) with
    | none =>
      refine ⟨fun t' events c eq => ?_, fun why eq => ?_⟩ <;> simp only [execRow, hd, hp] at eq
      · cases eq
      · exact unowned why (RowResult.stuck.inj eq)
    | some store =>
      refine ⟨fun t' events c eq => ?_, fun why' eq owner => ?_⟩ <;> simp only [execRow, hd, hp] at eq
      · cases eq
      · rw [← RowResult.stuck.inj eq] at owner
        exact absurd owner apart

end Stores

variable {R : Reader} {src : SourceProgram} {env : Env} {entryStart : EntryStart} {received : entryStart.Formed}
  {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {st0 : State (R.setting src)} {inputs held : SValuation → Prop}
  {done : List (Act (R.setting src))} {a : ArrivalAt (R.setting src)} {strand : Strand SourcePt} {fn : SourceFn}
  {pi : PosInfo} {rd : ActReads (R.setting src)} {fuel : Nat} {written : Tree → Tree} {name : String} {pos : SPos}
  {phase : Nat} {acc : List RowEvent} {s0 : Tree}

/-! ## A binding written from beside the arrival's store -/

/-- The write of a binding a declaration makes, where the row's store `t`
differs from the arrival's at the bindings `aside`, none of which holds a
reference in it. -/
theorem does_declare {stmt : Tree} {Post : Store → List RowEvent → Control SourcePt → Prop}
    (row : AtReads R src env entryStart m prior s f st0 strand fn stmt rd fuel written) {x root v ver : String}
    {aside : List String} {t : Store} {w : Owned} {next : Row SourcePt}
    (along : Along R src m prior s f st0 inputs done a held)
    (edge : OnEdge R src f st0 (done ++ [.declare x root v ver]))
    (own : referentBinding root = none) (at_ : a.place root = some (Place.binding f.readAct root))
    (value : ∀ u, held u → CoversUnder (R.setting src) (st0.applyAll done) a u →
      contentIn (evalAll (R.setting src) u (st0.applyAll done)) ((st0.applyAll done).canon v) = some (.owned w) ∧
        ValueTyped (st0.applyAll done) u v)
    (path : RowPrefix strand.reach (Code.rowAt (R.code src) f.point f.act) m.store
      (.write (Place.binding f.readAct root) (.owned w) next) t acc)
    (beside : Beside f.readAct aside a.store t)
    (vacant : ∀ y ∈ aside, ∀ h, a.store.root? (.binding f.readAct y) = some h → h.targets.isNone = true)
    (valid : ValidAs m s f.readAct acc (st0.applyAll done) a)
    (rest : ∀ b out t' acc', Along R src m prior s f st0 inputs (done ++ [.declare x root v ver]) b out →
      Beside f.readAct aside b.store t' → b.place = a.place →
      b.store = a.store.setRoot (.binding f.readAct root) (some (.owned w)) →
      ValidAs m s f.readAct acc' (st0.applyAll (done ++ [.declare x root v ver])) b →
      Does strand.reach Post (R.SiteReached src) next t' acc') :
    Does strand.reach Post (R.SiteReached src) (.write (Place.binding f.readAct root) (.owned w) next) t acc := by
  have same : (Place.binding f.readAct root).redirectBy strand.reach.redirect = Place.binding f.readAct root := by
    rw [row.plain]
    rfl
  have unowned : ∀ why, whyWriteUndefined = why → stuckOwner why = some .operations → R.SiteReached src := by
    intro why eq owner
    rw [← eq, ownership_owns.2.2.2] at owner
    cases owner
  cases hd : ({ kind := .write, place := Place.binding f.readAct root } : Access).defined t
      strand.reach.writeHolding with
  | false =>
    refine ⟨fun t' events c eq => ?_, fun why eq => ?_⟩ <;> simp only [execRow, same, hd] at eq
    · cases eq
    · exact unowned why (RowResult.stuck.inj eq)
  | true =>
    have hp : t.put (Place.binding f.readAct root) (some (.owned w)) =
        some (t.setRoot (.binding f.readAct root) (some (.owned w))) := rfl
    have move : RowAdvance strand.reach (.write (Place.binding f.readAct root) (.owned w) next) t
        { kind := .write, place := Place.binding f.readAct root }
        (RowEvent.ofWrite { kind := .write, place := Place.binding f.readAct root } (Place.binding f.readAct root)
          (.owned w)) next (t.setRoot (.binding f.readAct root) (some (.owned w))) := .write (by rw [same]) hd hp
    have quiet : (Act.declare x root v ver : Act (R.setting src)).writes = true → False := fun no => by cases no
    obtain ⟨b, out, taken, store, placed, left⟩ := row.writes.takes s f strand row.ready row.at_
      (.declare x root v ver) (st0.applyAll done) a held acc (along.inRow valid.validWith edge) trivial
      (Place.binding f.readAct root) (some (.owned w)) (a.store.setRoot (.binding f.readAct root) (some (.owned w)))
      (fun u holds covers => ⟨⟨own, at_, (value u holds covers).1.symm, rfl⟩, (value u holds covers).2⟩)
      (fun no => (quiet no).elim) rfl
    have beside' := sameOn_setRoot beside (.binding f.readAct root) (some (.owned w))
    have keeps : KeepsReferences ((st0.applyAll done).perform (.declare x root v ver)) f.readAct
        (t.setRoot (.binding f.readAct root) (some (.owned w)))
        (a.store.setRoot (.binding f.readAct root) (some (.owned w))) := by
      intro r _ h got refers
      by_cases inside : r.1 ∈ aside
      · exfalso
        by_cases is : Root.binding f.readAct r.1 = .binding f.readAct root
        · rw [is, Store.root?_setRoot_self] at got
          cases got
          simp [Held.targets] at refers
        · rw [Store.root?_setRoot_other _ _ is] at got
          rw [vacant r.1 inside h got] at refers
          cases refers
      · refine (beside'.root (.binding f.readAct r.1) fun y mem is => ?_).trans got
        rw [(Root.binding.inj is).2] at inside
        exact inside mem
    have valid' := left _ (Or.inl ⟨_, _, _, _, path, move⟩) keeps
    have rest := rest b out _ (acc ++ RowEvent.ofWrite { kind := .write, place := Place.binding f.readAct root }
      (Place.binding f.readAct root) (.owned w)) (along.step taken fun _ => placed) (by rw [store]; exact beside') placed store
      (by rw [State.applyAll_append]; exact valid'.2.1 valid)
    refine ⟨fun t' events c eq => ?_, fun why eq => ?_⟩ <;> simp only [execRow, same, hd, hp] at eq
    · exact rest.1 t' events c eq
    · exact rest.2 why eq

/-- The read of a binding of the function's own leaves it one. -/
theorem read_own {stmt : Tree} (row : AtReads R src env entryStart m prior s f st0 strand fn stmt rd fuel written)
    {pay o : String} {path : SPath} (edge : OnEdge R src f st0 (done ++ [.read pay o path])) {x : String}
    (plain : (st0.applyAll done).formal? x = none) :
    (st0.applyAll (done ++ [.read pay o path])).formal? x = none := by
  have formed : st0.actsFormed (done ++ [.read pay o path]) = true := by
    obtain ⟨after, there⟩ := edge
    exact row.formed _ after there
  rw [actsFormed_append, Bool.and_eq_true] at formed
  have wf := acts_wellFormed row.laws row.wellFormed formed.1
  have reads : (Act.read pay o path : Act (R.setting src)).formedIn (st0.applyAll done) = true := by
    have reads := formed.2
    unfold State.actsFormed at reads
    exact (Bool.and_eq_true_iff.1 reads).1
  rw [State.applyAll_append]
  exact ((Extend.perform_quiet row.laws (Extend.wellFormed_iff.1 wf) _ reads rfl).1.formal? x).trans plain

/-! ## The edges of a failure -/

/-- An edge a return takes passes no statement on its way, so its acts are on
an edge of the point whichever roots they let leave. -/
theorem returning_onEdge_any {k : Nat} {exit : Option SymExit}
    (listed : ∀ e ∈ returningEdges (R.params src) (R.source src) fn ⟨name, pos, phase, none⟩ pi.stmt exit done k,
      EdgeListed R src f st0 e)
    (some_ : returningEdges (R.params src) (R.source src) fn ⟨name, pos, phase, none⟩ pi.stmt exit done k ≠ []) :
    OnEdge R src f st0 done := by
  obtain ⟨e, mem⟩ := List.exists_mem_of_ne_nil _ some_
  have through : ∀ (q : SPos × Nat) (r : Arrival),
      r ∈ ((some (q, []) : Option Arrival).map (throughCompletion fn.body pos phase)).toList → r.2 = [] := by
    intro q r mem
    obtain rfl := List.mem_singleton.1 mem
    unfold throughCompletion
    split <;> rfl
  have begins : e.passed = [] ∧ ∃ more, e.acts = done ++ more := by
    unfold returningEdges at mem
    split at mem
    · obtain ⟨⟨⟨_, _⟩, _⟩, there, rfl⟩ := List.mem_map.1 mem
      exact ⟨through _ _ there, _, rfl⟩
    · split at mem
      · obtain ⟨⟨⟨_, _⟩, _⟩, there, rfl⟩ := List.mem_map.1 mem
        exact ⟨through _ _ there, _, rfl⟩
      · split at mem
        · obtain ⟨x, _, rfl⟩ := List.mem_map.1 mem
          exact ⟨rfl, [], (List.append_nil _).symm⟩
        · obtain ⟨⟨⟨_, _⟩, _⟩, there, rfl⟩ := List.mem_map.1 mem
          exact ⟨through _ _ there, _, List.append_assoc _ _ _⟩
  obtain ⟨passed, more, acts⟩ := begins
  obtain ⟨acts', starts, _, there⟩ := listed e mem
  obtain ⟨after, same⟩ := starts.2 passed
  rw [same, acts, List.append_assoc] at there
  exact ⟨more ++ after, there⟩

/-- A return with a value has an edge. -/
theorem returningEdges_some {σ : StateSetting} {prm : RowParams} {src : Source} {pt : SourcePt} {stmt : Tree}
    {exit : SymExit} {acts : List (Act σ)} {k : Nat} :
    returningEdges prm src fn pt stmt (some exit) acts k ≠ [] := by
  unfold returningEdges mkEdge
  repeat' split
  all_goals exact List.cons_ne_nil _ _

/-- The acts of an edge that begin with `acts`, none of which lets a root
leave, are on an edge of the point. -/
theorem onEdge_begins {pt : SourcePt} {established : List String} {k : Nat} {target : Option Arrival}
    {acts more : List (Act (R.setting src))} {owns : List (String × String)}
    (listed : ∀ e ∈ mkEdge fn pt established k target (acts ++ more) none owns, EdgeListed R src f st0 e)
    (some_ : mkEdge fn pt established k target (acts ++ more) none owns ≠ [])
    (plain : DescribeProof.Formed.Plain acts) : OnEdge R src f st0 acts := by
  unfold mkEdge at listed some_
  cases h : target.map (throughCompletion fn.body pt.pos pt.phase) with
  | none =>
    rw [h] at some_
    exact absurd rfl some_
  | some q =>
    rw [h] at listed
    obtain ⟨acts', begins, _, mem⟩ := listed _ (List.mem_singleton.2 rfl)
    obtain ⟨after, eq⟩ := begins.1 acts _ (List.append_assoc _ _ _) plain
    exact ⟨after, eq ▸ mem⟩

/-- The last two acts of a failure, wherever they are taken: the binding only
the acts have leaves, and what was read from it makes a value. -/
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

/-- `failure_suffix_taken` after the acts `done`, from any origin. -/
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

/-- The binding only the acts have leaves, and what was read from it makes a
value. -/
theorem outcome_failed {stmt : Tree} (row : AtReads R src env entryStart m prior s f st0 strand fn stmt rd fuel written)
    {o pay failed : String} {k : Nat} {step : SStep} {ty : (R.setting src).Ty} {y : Owned}
    (edge : OnEdge R src f st0 (done ++ [.leave o] ++ [.construct failed k [(step, pay)] ty]))
    (along : Along R src m prior s f st0 inputs done a held)
    (at_ : a.place o = some (Place.binding f.readAct o)) (spares : Spares (st0.applyAll done) f.readAct a o)
    (typed : (R.setting src).typed (.agg false k (Parts.ofList [some y])) ty = true)
    (value : ∀ w, held w → CoversUnder (R.setting src) (st0.applyAll done) a w →
      contentIn (evalAll (R.setting src) w (st0.applyAll done)) ((st0.applyAll done).canon pay) = some (.owned y)) :
    ∃ out, Along R src m prior s f st0 inputs (done ++ [.leave o] ++ [.construct failed k [(step, pay)] ty]) a out ∧
      ∀ w, out w →
        contentIn (evalAll (R.setting src) w
            (st0.applyAll (done ++ [.leave o] ++ [.construct failed k [(step, pay)] ty])))
          ((st0.applyAll (done ++ [.leave o] ++ [.construct failed k [(step, pay)] ty])).canon failed) =
            some (.owned (.agg false k (Parts.ofList [some y]))) := by
  have formed : st0.actsFormed (done ++ [.leave o] ++ [.construct failed k [(step, pay)] ty]) = true := by
    obtain ⟨after, there⟩ := edge
    exact row.formed _ after there
  exact outcome_failed_from row.laws row.wellFormed formed along at_ spares typed value

/-! ## The row once it has the outcome -/

theorem forwarded_apart : stuckOwner whyForwarded ≠ some .operations := by decide +kernel

/-- **A propagation that has its outcome goes on, or ends the activation, by
the edge of the outcome's variant.** The acts `done` gave the outcome `w` the
name `v`, and the row holds it, its store `t` differing from the arrival's at
most at the binding it took the outcome from.

- `read`: the variants the row and the setting read are the same [ERR-3].
- `spares`: the state's references are apart from the binding `%outcome`, which
  no statement has in scope (`late`).
- `vacant`: a slot the outcome came from holds no reference in the arrival.
  Its name differs from those of the payload and the outcome (`fresh`). -/
theorem settles (h : Returns R src m prior s f st0 inputs strand fn pi rd fuel name pos phase s0)
    (row : AtRow R src env entryStart m prior s f st0 strand fn ⟨name, pos, phase, none⟩ pi rd fuel written)
    (low : phase = 0 ∨ phase = 1 ∨ phase = 17) (kind : pi.stmt.prod = "let_stmt")
    (passed : (propagated? pi.stmt).isSome = true) {x v : String}
    (edges : stmtEdges (R.params src) (R.stateParams src) (R.source src) fn ⟨name, pos, phase, none⟩ pi.stmt rd fuel =
      mkEdge fn ⟨name, pos, phase, none⟩ [] 0 pi.next (done ++ succeeding pos phase x v) none [] ++
        returningEdges (R.params src) (R.source src) fn ⟨name, pos, phase, none⟩ pi.stmt
          (failedExit (R.stateParams src) fn pos) (done ++ failing pos phase (failureOf (R.stateParams src) fn) v) 1)
    (rootless : Rootless done) (edge : OnEdge R src f st0 done)
    (along : Along R src m prior s f st0 inputs done a held) {aside : List String} {t : Store} {w : Owned}
    (among : ∀ y ∈ aside, y ∈ takenNames (R.params src) (R.source src) name pi.stmt pos)
    (path : RowPrefix strand.reach (Code.rowAt (R.code src) f.point f.act) m.store
      (settling (R.params src) (R.source src) fn ⟨name, pos, phase, none⟩ f.readAct pi.stmt x pi.next (.owned w)) t acc)
    (beside : Beside f.readAct aside a.store t) (valid : ValidAs m s f.readAct acc (st0.applyAll done) a)
    {ty : (R.setting src).Ty} (typed : (st0.applyAll done).tyOf ((st0.applyAll done).canon v) = some ty)
    (value : ∀ u, held u → CoversUnder (R.setting src) (st0.applyAll done) a u →
      contentIn (evalAll (R.setting src) u (st0.applyAll done)) ((st0.applyAll done).canon v) = some (.owned w))
    (fits : typedHeld (R.setting src) (.owned w) ty = true)
    (read : OutcomeRead (R.setting src) (R.params src) (R.source src) ty
      (((R.stateParams src).declared fn.name).map (·.resultTy)) w)
    (spares : Spares (st0.applyAll done) f.readAct a (outcomeName pos))
    (late : ∀ pos', outcomeName pos ∉ rootsBefore fn pos')
    (vacant : ∀ y ∈ aside, ∀ h, a.store.root? (.binding f.readAct y) = some h → h.targets.isNone = true)
    (fresh : ∀ y ∈ takenNames (R.params src) (R.source src) name pi.stmt pos,
      y ≠ binderName x pos ∧ y ≠ outcomeName pos) :
    Does strand.reach
      (Reached R src m prior s f st0 inputs strand.reach
        (stmtEdges (R.params src) (R.stateParams src) (R.source src) fn ⟨name, pos, phase, none⟩ pi.stmt rd fuel))
      (R.SiteReached src)
      (settling (R.params src) (R.source src) fn ⟨name, pos, phase, none⟩ f.readAct pi.stmt x pi.next (.owned w)) t
      acc := by
  have at_ : a.place (outcomeName pos) = some (Place.binding f.readAct (outcomeName pos)) :=
    (row.places along edge rootless _).trans (reading_place (binder_own _ _))
  have listed := row.listed
  rw [edges] at listed ⊢
  obtain ⟨vs, tag, parts, variants, rfl, ⟨index, i, y, payload, part, goes⟩ |
    ⟨index, i, y, result, k, payload, part, isResult, tagged, _, failedTyped, goes⟩⟩ := read
  · -- A success is bound, and the row goes on.
    obtain ⟨⟨i, el⟩, field, rfl⟩ := Option.map_eq_some_iff.1 payload
    have is : settling (R.params src) (R.source src) fn ⟨name, pos, phase, none⟩ f.readAct pi.stmt x pi.next
        (.owned (.agg false tag parts)) = .write (Place.binding f.readAct (binderName x pos)) (.owned y)
          ((if phase == 1 then
              Kernel.edge (fun q _ => q) (R.params src) posInfo fn f.readAct pos phase
                (takenNames (R.params src) (R.source src) name pi.stmt pos)
            else Kernel.edge (fun q _ => q) (R.params src) posInfo fn f.readAct pos phase []) pi.next) := by
      simp only [settling, propagateCont, goes]
    rw [is] at path ⊢
    obtain ⟨hidden, isHidden⟩ : ∃ hidden : List String, (if phase == 1 then
        takenNames (R.params src) (R.source src) name pi.stmt pos else []) = hidden := ⟨_, rfl⟩
    have ofTaken : ∀ z ∈ hidden, z ∈ takenNames (R.params src) (R.source src) name pi.stmt pos := by
      intro z mem
      rw [← isHidden] at mem
      split at mem
      · exact mem
      · cases mem
    have jumps : (if phase == 1 then
          Kernel.edge (fun (q : SourcePt) _ => q) (R.params src) posInfo fn f.readAct pos phase
            (takenNames (R.params src) (R.source src) name pi.stmt pos)
        else Kernel.edge (fun q _ => q) (R.params src) posInfo fn f.readAct pos phase []) pi.next =
        Kernel.edge (fun q _ => q) (R.params src) posInfo fn f.readAct pos phase (hidden ++ []) pi.next := by
      rw [← isHidden, List.append_nil]
      split <;> rfl
    rw [jumps] at path ⊢
    cases next : pi.next with
    | none =>
      have nowhere : Kernel.edge (fun (q : SourcePt) _ => q) (R.params src) posInfo fn f.readAct pos phase (hidden ++ [])
          none = .outside whyNormalExit := rfl
      rw [nowhere]
      exact does_write_outside normalExit_apart
    | some q =>
      rw [next] at path listed
      -- The acts up to the binding's declaration, and the leaving after it.
      have split_ : done ++ succeeding pos phase x v =
          (done ++ [.arm v [.variant "Ok", .variant "Err"] 0 s!"{pos}.{phase} {"success"}"] ++
            [.declare (outcomeName pos) (outcomeName pos) v s!"{pos}.{phase} {"outcome"}"] ++
            [.read s!"{pos}.{phase} {"payload"}" (outcomeName pos) [.payload "Ok" "value"]] ++
            [.declare x (binderName x pos) s!"{pos}.{phase} {"payload"}" s!"{pos}.{phase} {"version"}"]) ++
              [outcomeName pos].map Act.leave := by
        simp only [succeeding, List.map_cons, List.map_nil, List.append_assoc, List.cons_append, List.nil_append]
      have within : Within (done ++ [.arm v [.variant "Ok", .variant "Err"] 0 s!"{pos}.{phase} {"success"}"] ++
          [.declare (outcomeName pos) (outcomeName pos) v s!"{pos}.{phase} {"outcome"}"] ++
          [.read s!"{pos}.{phase} {"payload"}" (outcomeName pos) [.payload "Ok" "value"]] ++
          [.declare x (binderName x pos) s!"{pos}.{phase} {"payload"}" s!"{pos}.{phase} {"version"}"]) :=
        within_append (within_append (within_append (within_append rootless.within (within_one rfl)) (within_one rfl))
          (within_one rfl)) (within_one rfl)
      rw [split_] at listed ⊢
      have edge4 := onEdge_begins (pt := ⟨name, pos, phase, none⟩) (established := []) (k := 0) (target := some q)
        (more := [outcomeName pos].map Act.leave) (owns := [])
        (fun e mem => listed e (List.mem_append_left _ mem)) (List.cons_ne_nil _ _)
        within.plain
      obtain ⟨b, out, along1, placed, store, past, _, says⟩ := outcome_read row.atReads h.history (heap := false)
        edge4.before along rfl typed variants index field part value fits (binder_own _ _) at_ spares valid
      have beside1 : Beside f.readAct (outcomeName pos :: aside) b.store t := by
        rw [store]
        exact beside_set beside _ _
      have own : b.place (binderName x pos) = some (Place.binding f.readAct (binderName x pos)) := by
        rw [placed]
        exact (row.places along edge rootless _).trans (reading_place (binder_own _ _))
      have noRef : ∀ z ∈ outcomeName pos :: aside, ∀ u,
          b.store.root? (.binding f.readAct z) = some u → u.targets.isNone = true := by
        intro z mem u got
        rw [store] at got
        rcases List.mem_cons.1 mem with rfl | mem
        · rw [Store.root?_setRoot_self] at got
          cases got
          rfl
        · have ne := (fresh z (among z mem)).2
          rw [Store.root?_setRoot_other _ _ fun eq => ne (Root.binding.inj eq).2] at got
          exact vacant z mem u got
      refine does_declare row.atReads along1 edge4 (binder_own _ _) own says path beside1 noRef
        (valid_of_trace h.history past f.readAct _).1 fun c out' t' acc' along2 beside2 placed2 store2 valid2 => ?_
      -- No binding the outcome was taken from is a root after these acts.
      have off : ∀ z ∈ takenNames (R.params src) (R.source src) name pi.stmt pos, ∀ r ∈
          (st0.applyAll (done ++ [.arm v [.variant "Ok", .variant "Err"] 0 s!"{pos}.{phase} {"success"}"] ++
            [.declare (outcomeName pos) (outcomeName pos) v s!"{pos}.{phase} {"outcome"}"] ++
            [.read s!"{pos}.{phase} {"payload"}" (outcomeName pos) [.payload "Ok" "value"]] ++
            [.declare x (binderName x pos) s!"{pos}.{phase} {"payload"}" s!"{pos}.{phase} {"version"}"])).roots,
          r.1 ≠ z := by
        intro z mem r there same
        have step : ∀ (xs : List (Act (R.setting src))) (act : Act (R.setting src)),
            st0.applyAll (xs ++ [act]) = (st0.applyAll xs).perform act := fun xs act => by
          rw [State.applyAll_append]
          rfl
        rw [step] at there
        rcases declare_roots _ _ _ _ _ r there with new | there
        · exact (fresh z mem).1 (same.symm.trans new)
        rw [State.applyAll_append] at there
        obtain ⟨r1, there, is1⟩ := rootless_roots (rootless_one rfl) _ r there
        rw [step] at there
        rcases declare_roots _ _ _ _ _ r1 there with new | there
        · exact (fresh z mem).2 (same.symm.trans (is1.symm.trans new))
        rw [State.applyAll_append] at there
        obtain ⟨r2, there, is2⟩ := rootless_roots (rootless_one rfl) _ r1 there
        exact h.absent rootless z (List.mem_append_right _ mem) ⟨r2, there, is2.trans (is1.trans same)⟩
      refine Does.weaken ?_ fun _ _ _ went =>
        .inl (h.here.following_slots (phase := phase) h.reads h.stands row.named (row.next.symm.trans next) went _)
      refine does_edge (pt := ⟨name, pos, phase, none⟩) (k := 0) (owns := []) (hidden := hidden) (established := [])
        (extra := [outcomeName pos]) (first := []) (aside := outcomeName pos :: aside) row.named rfl row.released
        (fun z mem => ⟨(kept_own (List.mem_append_right (slotNames fn pos) (ofTaken z mem))).reserved,
          off z (ofTaken z mem)⟩) (fun _ h => by cases h)
        (fun q ph z mem => (row.bindings q ph z mem).1)
        (fun z mem => ⟨pos, .inr (.inl (List.mem_singleton.1 mem))⟩) within
        (fun r => by rw [placed2, placed]; exact row.places along edge rootless r) along2
        ⟨show ValidAs m s f.readAct (acc' ++ []) _ _ by rw [List.append_nil]; exact valid2, beside2, fun z mem => ?_,
          fun z _ mem held at_ => ?_⟩
        fun _ mem => mem
      rotate_left
      · -- The binding only the acts have holds the outcome, or the payload if it were the one bound.
        rw [List.mem_singleton.1 mem, store2] at at_
        by_cases is : Root.binding f.readAct (outcomeName pos) = .binding f.readAct (binderName x pos)
        · rw [is, Store.root?_setRoot_self] at at_
          cases at_
          rfl
        · rw [Store.root?_setRoot_other _ _ is, store, Store.root?_setRoot_self] at at_
          cases at_
          rfl
      rcases List.mem_cons.1 mem with is | mem
      · exact .inl ⟨⟨pos, .inr (.inl is)⟩, List.mem_singleton.2 is⟩
      · exact .inr ⟨(kept_own (List.mem_append_right (slotNames fn pos) (among z mem))).reserved, off z (among z mem)⟩
  · -- A failure is returned.
    obtain ⟨⟨i, el⟩, field, rfl⟩ := Option.map_eq_some_iff.1 payload
    have failure := failureOf_some (sp := R.stateParams src) (fn := fn) isResult tagged
    have exits : failedExit (R.stateParams src) fn pos =
        some { value := s!"{pos}.0 {"failed"}", info := .propagated k } := by
      unfold failedExit
      rw [failure]
      rfl
    have is : settling (R.params src) (R.source src) fn ⟨name, pos, phase, none⟩ f.readAct pi.stmt x pi.next
        (.owned (.agg false tag parts)) = returningRow (R.params src) (R.source src) fn ⟨name, pos, phase, none⟩
          f.readAct pi.stmt [.owned (.agg false k (Parts.ofList [some y]))] := by
      simp only [settling, propagateCont, goes]
    rw [is] at path ⊢
    have split_ : done ++ failing pos phase (some (result, k)) v =
        done ++ [.arm v [.variant "Ok", .variant "Err"] 1 s!"{pos}.{phase} {"failure"}"] ++
          [.declare (outcomeName pos) (outcomeName pos) v s!"{pos}.{phase} {"failed outcome"}"] ++
          [.read s!"{pos}.{phase} {"error"}" (outcomeName pos) [.payload "Err" "error"]] ++
          [.leave (outcomeName pos)] ++
          [.construct s!"{pos}.0 {"failed"}" k [(.payload "Err" "error", s!"{pos}.{phase} {"error"}")] result] := by
      simp only [failing, List.append_assoc, List.cons_append, List.nil_append]
    have whole : done ++ failing pos phase (some (result, k)) v = done ++
        [.arm v [.variant "Ok", .variant "Err"] 1 s!"{pos}.{phase} {"failure"}",
          .declare (outcomeName pos) (outcomeName pos) v s!"{pos}.{phase} {"failed outcome"}",
          .read s!"{pos}.{phase} {"error"}" (outcomeName pos) [.payload "Err" "error"], .leave (outcomeName pos),
          .construct s!"{pos}.0 {"failed"}" k [(.payload "Err" "error", s!"{pos}.{phase} {"error"}")] result] := rfl
    rw [failure, exits] at listed ⊢
    have edge5 : OnEdge R src f st0 (done ++ failing pos phase (some (result, k)) v) :=
      returning_onEdge_any (fun e mem => listed e (List.mem_append_right _ mem)) returningEdges_some
    have formed : st0.actsFormed (done ++ failing pos phase (some (result, k)) v) = true := by
      obtain ⟨after, there⟩ := edge5
      exact row.formed _ after there
    rw [whole, actsFormed_append, Bool.and_eq_true] at formed
    have wf := acts_wellFormed row.laws row.wellFormed formed.1
    have roots : ∀ z, HasRoot (st0.applyAll (done ++ failing pos phase (some (result, k)) v)) z ↔
        z ≠ outcomeName pos ∧ HasRoot (st0.applyAll done) z := fun z => by
      rw [whole, State.applyAll_append]
      exact failed_roots row.laws wf formed.2 z
    have edge5' := edge5
    rw [split_] at edge5'
    obtain ⟨b, out, along1, placed, store, past, spares1, says⟩ := outcome_read row.atReads h.history (heap := false)
      edge5'.before.before along rfl typed variants index field part value fits (binder_own _ _) at_ spares valid
    obtain ⟨out', along2, failed⟩ := outcome_failed row.atReads edge5' along1 (by rw [placed]; exact at_) spares1
      failedTyped fun u holds covers => (says u holds covers).1
    rw [← split_] at along2 failed
    have back := valid_of_trace h.history past f.readAct
      (st0.applyAll (done ++ failing pos phase (some (result, k)) v))
    have stayed : ∀ act ∈ done ++ failing pos phase (some (result, k)) v,
        (∀ root, act = .leave root → root = outcomeName pos) ∧ opening act = false ∧
          ∀ z, FormsProof.placed act = some z → z = outcomeName pos := by
      intro act mem
      rcases List.mem_append.1 mem with mem | mem
      · refine ⟨fun root is => ?_, rootless.within.unopened act mem, fun z is => ?_⟩
        · rw [is] at mem
          exact (rootless.within.leaves mem).elim
        · exact absurd is (unplaced rootless z act mem)
      · simp only [failing, List.mem_cons, List.not_mem_nil, or_false] at mem
        rcases mem with rfl | rfl | rfl | rfl | rfl
        · exact ⟨fun _ is => (by cases is), rfl, fun _ is => by cases is⟩
        · exact ⟨fun _ is => (by cases is), rfl, fun _ is => (Option.some.inj is).symm⟩
        · exact ⟨fun _ is => (by cases is), rfl, fun _ is => by cases is⟩
        · exact ⟨fun _ is => by cases is; rfl, rfl, fun _ is => by cases is⟩
        · exact ⟨fun _ is => (by cases is), rfl, fun _ is => by cases is⟩
    have among' : ∀ z ∈ (outcomeName pos :: (slotNames fn pos ++
        takenNames (R.params src) (R.source src) name pi.stmt pos)) ++
          takenNames (R.params src) (R.source src) name pi.stmt pos, Kept pos z := fun z mem => by
      rcases List.mem_append.1 mem with mem | mem
      · rcases List.mem_cons.1 mem with is | mem
        · exact .inr (.inr (.inl is))
        · exact kept_own mem
      · exact kept_own (List.mem_append_right (slotNames fn pos) mem)
    refine returning_does (k := 1) (aside := outcomeName pos ::
        (slotNames fn pos ++ takenNames (R.params src) (R.source src) name pi.stmt pos))
      h.here row h.reads h.stands h.kind low h.each
      (by have ends := h.ends; rw [edges, failure, exits] at ends; exact ends) listed
      (by
        rw [h.statement, ← exits]
        simp only [statementExit, kind, passed, ↓reduceIte]
        rfl)
      (fun e mem => List.mem_append_right _ mem) returningEdges_some
      ⟨edge5, fun root mem fn' found pos' => ?_, fun pre root post eq => ?_, fun act mem => (stayed act mem).2.1, fun r => ?_,
        fun start sig begins same z param => ?_⟩
      (fun z mem => List.mem_cons_of_mem _ (List.mem_append_left _ mem)) h.apart (fun z mem has => ?_)
      (fun z mem => (among' z mem).reserved)
      (fun z mem => (roots z).2 ⟨fun is => late pos (is ▸ h.before z mem), h.scope row edge rootless z mem⟩)
      (h.outer _ fun z mem => among' z (List.mem_append_left _ mem)) h.names
      (fun outside z mem has => h.stays outside done edge rootless z mem ((roots z).1 has).2) along2 path ?_ back.1 back.2
      fun z isExit u holds _ => ?_
    · rw [(stayed _ mem).1 root rfl]
      obtain rfl := Option.some.inj (h.here.fn_.symm.trans found)
      exact late pos'
    · -- The binding only the acts have was declared, so it is the function's own.
      obtain ⟨_, _, _, _, _, _, _, plain, _, _⟩ := outcome_held row.atReads h.history (heap := false)
        edge5'.before.before.before along rfl typed variants index value fits (binder_own _ _) at_ spares valid
      rw [split_, List.append_assoc] at eq
      obtain ⟨rfl, rfl⟩ := leave_only (fun act mem root is => by
        subst is
        rcases List.mem_append.1 mem with mem | mem
        · rcases List.mem_append.1 mem with mem | mem
          · rcases List.mem_append.1 mem with mem | mem
            · exact (rootless.within.leaves mem).elim
            · cases List.mem_singleton.1 mem
          · cases List.mem_singleton.1 mem
        · cases List.mem_singleton.1 mem) (fun act mem root is => by
        subst is
        cases List.mem_singleton.1 mem) eq
      exact read_own row.atReads edge5'.before.before plain
    · rw [placed]
      exact row.places along edge rootless r
    · have ne : z ≠ outcomeName pos := fun is => by
        rw [h.paramNames start sig begins same] at param
        exact RootTypes.param_binder h.reads h.here.mem param "%outcome" pos is
      refine ⟨fun act mem is => ne ((stayed act mem).2.2 z is), (roots z).2 ⟨ne, ?_⟩⟩
      exact acts_root row.laws done row.wellFormed (by
        obtain ⟨after, there⟩ := edge
        exact row.formed _ after there) (rootless_stays rootless) (h.params start sig begins same z param)
    · obtain ⟨ne, has⟩ := (roots z).1 has
      rcases List.mem_append.1 mem with mem | mem
      · rcases List.mem_cons.1 mem with is | mem
        · exact ne is
        · exact h.absent rootless z mem has
      · exact h.absent rootless z (List.mem_append_right _ mem) has
    · rw [store]
      exact sameOn_fewer (beside_set beside _ _) fun r off z mem => off z ((List.mem_cons.1 mem).elim
        (fun is => is ▸ List.mem_cons_self) fun mem => List.mem_cons_of_mem _ (List.mem_append_right _ (among z mem)))
    · obtain rfl := Option.some.inj isExit
      exact .single (failed u holds)

/-! ## A propagation whose operand enters no function -/

/-- **A propagation of an expression evaluated where it stands.**

- `read`: what the row and the setting read of a value of that type is the same
  [ERR-3].
- `spares`, `late`: nothing refers to the binding only the
  acts have, and the binding is outside every source scope. -/
theorem propagates (h : Returns R src m prior s f st0 inputs strand fn pi rd fuel name pos 0 s0)
    (row : AtRow R src env entryStart m prior s f st0 strand fn ⟨name, pos, 0, none⟩ pi rd fuel written)
    (kind : pi.stmt.prod = "let_stmt") (form : formOf pi.stmt = none) (noValue : valueForm? pi.stmt = none)
    {k : Tree} {x : Tok} {rest : List Tree} (kids : pi.stmt.kids = k :: .leaf x :: rest) {rhs e : Tree}
    (ordinary : (k :: .leaf x :: rest).find? (·.prod == "ordinary_let_rhs") = none)
    (right : (k :: .leaf x :: rest).find? (·.prod == "propagate_let_rhs") = some rhs)
    (expr : rhs.kids.find? (·.prod == "expr") = some e) (binds : bindsAfter pi.stmt = [x.text])
    (inside : (f.point.pos, written e) ∈ typedExprs fn)
    (origin : RowOrigin R src f fn rd f.point.pos written e) (call : callOf (R.params src) (R.source src) e = none)
    (declared : declaredCall? (R.params src) (R.stateParams src) (R.source src) fn.name e = none)
    (object : objectOf (R.params src) (R.source src) e = none)
    {ty : (R.setting src).Ty} (type : rd.exprTy e = some ty)
    (read : ∀ w, (R.setting src).typed w ty = true → OutcomeRead (R.setting src) (R.params src) (R.source src) ty
      (((R.stateParams src).declared fn.name).map (·.resultTy)) w)
    (spares : Spares st0 f.readAct (R.reading src m prior s f) (outcomeName pos))
    (late : ∀ pos', outcomeName pos ∉ rootsBefore fn pos')
    (fresh : ∀ y ∈ takenNames (R.params src) (R.source src) name pi.stmt pos,
      y ≠ binderName x.text pos ∧ y ≠ outcomeName pos)
    (begun : Begun R src m prior s f st0 inputs strand fn ⟨name, pos, 0, none⟩ pi acc a held) :
    Does strand.reach
      (Reached R src m prior s f st0 inputs strand.reach
        (stmtEdges (R.params src) (R.stateParams src) (R.source src) fn ⟨name, pos, 0, none⟩ pi.stmt rd fuel))
      (R.SiteReached src)
      (stmtRow (fun q _ => q) (R.params src) (R.source src) posInfo ⟨name, pos, 0, none⟩ f.readAct fn pi) a.store
      acc := by
  have next : pi.next = followingWith fn.body pos := row.next
  have passed : propagated? pi.stmt = some e := by
    unfold propagated?
    rw [kids, right]
    exact expr
  cases gives : exprActs (R.params src) (R.stateParams src) (R.source src) rd (R.setting src).truth fuel
      s!"{pos}.{0} {"value"}" e with
  | none =>
    have test : testKind? pi.stmt = none := by simp [testKind?, noValue, kind]
    refine absurd ?_ row.some_
    simp only [stmtEdges, early0, test, kind, form, passed, declared, gives, Option.getD_none, Option.any_none,
      Bool.false_eq_true, ↓reduceIte]
  | some found =>
    obtain ⟨acts, v⟩ := found
    have edges := propagating_edges (fn := fn) (name := name) (caller := none) kind form noValue passed binds declared
      gives
    rw [← next] at edges
    have rootless := expr_rootless gives
    -- One of the two edges begins with the evaluation's acts.
    have edge : OnEdge R src f st0 acts := by
      have listed := row.listed
      have some_ := row.some_
      rw [edges] at listed some_
      by_cases goes : mkEdge fn ⟨name, pos, 0, none⟩ [] 0 pi.next (acts ++ succeeding pos 0 x.text v) none [] = []
      · rw [goes, List.nil_append] at some_
        exact (returning_onEdge_any (fun e mem => listed e (List.mem_append_right _ mem)) some_).before
      · exact onEdge_begins (fun e mem => listed e (List.mem_append_left _ mem)) goes rootless.plain
    have stood := begun.stood
    rw [propagating_row kind form noValue kids ordinary right expr call object (no_instance gives name none),
      row.scope, row.fuels] at stood ⊢
    -- No failure is read out of a reference, so the row leaves the source there.
    by_cases ref : ∃ t events p keys, Walks (Q := SourcePt) strand.reach a.store
        (withExpr (R.params src) (R.source src) f.readAct rd.names fuel e) (.gives t events (.ref p keys))
    · obtain ⟨_, _, _, _, walk⟩ := ref
      refine does_walk walk ?_ (fun _ eq => nomatch eq)
      intro _ _ _ eq
      cases eq
      exact does_outside fun owner => absurd owner forwarded_apart
    refine does_expr_typed row.expressions row.ordinary row.ready row.at_ row.fn_ row.reads inside origin gives begun.along edge stood
      (fun _ t events p keys walk => (ref ⟨t, events, p, keys, walk⟩).elim) ?_
    intro o b out acc along _ stood says
    have typed := (row.expressions.values s f strand row.ready row.at_ fn row.fn_ _ _ _ _ _ row.reads e inside origin _ acts v
      gives _ _ _ _ (begun.along.inRow begun.stood.valid.validWith edge)).1 ty type
    cases o with
    | owned w =>
      obtain ⟨after, there⟩ := edge
      have formed := row.formed _ after there
      obtain ⟨_, u, holds, covers⟩ := acts_covered row.laws along.taken row.wellFormed formed along.admits
      have fits : typedHeld (R.setting src) (.owned w) ty = true := (says u holds covers).2 ty type
      have outcome := read w (Bool.and_eq_true_iff.1 fits).2
      have eating := outcome_eats row.laws row.wellFormed gives formed (says u holds covers).1 outcome
      have edge : OnEdge R src f st0 acts := ⟨after, there⟩
      exact settles h row (.inl rfl) kind (by rw [passed]; rfl) edges rootless edge along (aside := []) (fun _ mem => by cases mem) stood.path
        (.refl _) stood.valid typed
        (fun u holds covers => (says u holds covers).1) fits outcome
        (spares.after_eating row.laws along.taken row.wellFormed formed along.admits eating) late
        (fun _ mem => by cases mem) fresh
    | _ => exact does_outside fun owner => absurd owner forwarded_apart

end FormsProof

end Kernel
