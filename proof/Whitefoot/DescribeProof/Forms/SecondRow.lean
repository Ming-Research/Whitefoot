module

public import Whitefoot.DescribeProof.Expressions.HeldOrigins
public import Whitefoot.DescribeProof.InstanceArguments
public import Whitefoot.DescribeProof.Forms.ReferencesHome
public import Whitefoot.DescribeProof.Forms.SecondStatement
public import Whitefoot.DescribeProof.Forms.Formals
public import Whitefoot.DescribeProof.Forms.ObjectEnd
public import Whitefoot.DescribeProof.Forms.Plain

/-!
# The row that opens a statement (part L8, #2123)

A statement's own row is executed at its first phase, or, where it moves a part of
a binding, at the phase after that move, over the values the first row held
[WIN-3]. In both cases the row and the edges are those of one statement at phase 0
(`OpenAt`), whose edges at the later phase also let the bindings leave scope that
held values (`leaving`). The row consumes each of them (`Spent`), so no reference
selects a place of one once the step is taken (`spent_left`). What the row reads
stands for what the source wrote (`object_restated`, `start_restated`).
-/

@[expose] public section


namespace Kernel

namespace FormsProof

open DescribeProof DescribeProof.Formed DescribeProof.RootTypes StateProof

/-! ## The row and the edges -/

/-- The point the statement at `pt` is read at. -/
def opening (pt : SourcePt) : SourcePt := { pt with phase := 0 }

/-- The edge `e` of a statement as the edge of the point `pt`, on which the
bindings `gone` leave scope last. -/
def leaving {σ : StateSetting} (pt : SourcePt) (gone : List String) (e : SymEdge σ) : SymEdge σ :=
  match e.call with
  | some c => { e with src := pt, call := some { c with after := c.after ++ gone.map .leave } }
  | none => { e with src := pt, acts := e.acts ++ gone.map .leave }

section Open

variable {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {fn : SourceFn}
  {pt : SourcePt} {s0 : Tree} {pi : PosInfo} {rd : ActReads σ} {fuel : Nat} {written : Tree → Tree}
  {gone : List String}

/-- The row and the edges of the point `pt` are those of the statement `pi.stmt` at
phase 0. `rd`, `fuel` and `written` are as `ReadAt` has them, and the bindings `gone`
leave scope on each edge. -/
structure OpenAt (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (fn : SourceFn) (pt : SourcePt)
    (s0 : Tree) (pi : PosInfo) (rd : ActReads σ) (fuel : Nat) (written : Tree → Tree) (gone : List String) : Prop where
  row : ∀ act, sourceRowOf prm src posInfo pt act =
    stmtRow (fun q _ => q) prm src posInfo (opening pt) act fn pi
  edges : ∀ es, stmtEdges prm sp src fn (opening pt) pi.stmt rd fuel = es →
    (∀ e ∈ es, e.src = opening pt ∧ (e.call = none → e.dst.phase ≠ 16)) →
    symEdgesOf prm sp src fn pt = es.map (leaving pt gone)
  calls : ∀ e ∈ stmtEdges prm sp src fn (opening pt) pi.stmt rd fuel, e.src = opening pt → e.call ≠ none →
    leaving pt gone e ∈ symEdgesOf prm sp src fn pt
  some_ : symEdgesOf prm sp src fn pt ≠ [] → stmtEdges prm sp src fn (opening pt) pi.stmt rd fuel ≠ []
  scope : pi.scope = rd.names
  fuels : pi.fuel = fuel
  next : pi.next = followingWith fn.body pt.pos
  reads : (pi.stmt, rd, fuel, pt.pos, written) ∈ rowReads prm sp src fn pt
  types : ∀ e, rd.exprTy e = sp.exprTy fn pt.pos (written e)
  kind : pi.stmt.prod = s0.stmt.prod
  listed : listStage? prm src pt.fn s0.stmt pt.phase = none
  either : (pt.phase = 0 ∧ gone = [] ∧ written = id ∧ pi.stmt = s0.stmt ∧
      partMove? (scopeAt fn pt.pos) s0.stmt = none) ∨
    ∃ m, pt.phase = afterPartMove ∧ partMove? (scopeAt fn pt.pos) s0.stmt = some m ∧
      gone = m.held.map (fun x => binderName x.1 pt.pos) ∧ written = m.written ∧ pi.stmt = m.stmt ∧
      rd.names = m.names pt.pos ++ scopeAt fn pt.pos

/-- The start that this row evaluates is also the one counted by the
instance reading, including after the first row moves a part. -/
theorem OpenAt.start_site (row : OpenAt prm sp src fn pt s0 pi rd fuel written gone)
    (stands : stmtAt fn.body pt.pos = some s0) {e : Tree} (starts : RowStart pi.stmt e) :
    ∃ orig, posInfo fn pt.pos = some orig ∧ InstanceExpression prm src pt orig (some "spawn") e := by
  obtain ⟨orig, info, stmt, scope, _⟩ := position_info (pt := pt) stands
  refine ⟨orig, info, ?_⟩
  unfold InstanceExpression
  rw [stmt, row.listed]
  dsimp only
  refine ⟨pi.stmt, ?_, .inr ⟨rfl, starts⟩⟩
  rw [scope]
  rcases row.either with ⟨phase, _, _, same, none_⟩ | ⟨mv, phase, moved, _, _, same, _⟩
  · exact .inl ⟨phase, none_, same⟩
  · exact .inr ⟨phase, mv, moved, same⟩

theorem OpenAt.classify {R : Reader} {source : SourceProgram} {m : Machine SourcePt}
    {prior : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt}
    {st0 : State (R.setting source)} {inputs : SValuation → Prop} {reads : ActReads (R.setting source)}
    (op : OpenAt (R.params source) (R.stateParams source) (R.source source) fn f.point s0 pi reads fuel written gone)
    (H : Here R source m prior s f strand fn s0 st0 inputs) :
    ((R.code source).preparationNames f.point = none ∧ Code.rowAt (R.code source) f.point f.act =
      sourceRowOf (R.params source) (R.source source) posInfo f.point f.act) ∨
      Prepares f.point (Code.rowAt (R.code source) f.point f.act) := by
  cases role : (R.code source).preparationNames f.point
  case some names => exact .inr (H.preparing names role).2
  rcases H.shape with sourceRow | ⟨_, prep⟩ | ⟨header, _⟩
  · exact .inl ⟨rfl, sourceRow⟩
  · exact .inr prep
  · rcases op.either with ⟨first, _⟩ | ⟨_, second, _⟩
    · omega
    · unfold afterPartMove at second
      omega

/-- A statement that moves no part is read so at its first row. -/
theorem open_first (caller : pt.caller = none) (fn_ : src.fn? pt.fn = some fn)
    (stands : stmtAt fn.body pt.pos = some s0) (first : pt.phase = 0)
    (listed : listStage? prm src pt.fn s0.stmt pt.phase = none)
    (moved : partMove? (scopeAt fn pt.pos) s0.stmt = none) :
    ∃ pi, OpenAt prm sp src fn pt s0 pi (actReads prm sp src fn pt) (s0.stmt.tokens.length * 4 + 8) id [] := by
  obtain ⟨pi, read⟩ := statement_row (sp := sp) caller fn_ stands listed moved
  have at_ : opening pt = pt := by
    cases pt with
    | mk name pos phase from_ =>
      obtain rfl : phase = 0 := first
      rfl
  have same : ∀ e : SymEdge σ, e.src = opening pt → leaving pt [] e = e := by
    intro e source
    have from_ := source.trans at_
    unfold leaving
    split
    · next c called =>
      have whole : { c with after := c.after ++ ([] : List String).map .leave } = c := by
        rw [List.map_nil, List.append_nil]
      rw [whole, ← called, ← from_]
    · rw [List.map_nil, List.append_nil, ← from_]
  refine ⟨pi, {
    row := fun act => by rw [at_]; exact read.row act
    edges := fun es eq own => ?_
    calls := fun e mem source _ => by
      rw [same e source, read.edges]
      rw [at_] at mem
      exact mem
    some_ := fun some_ => by rw [at_, ← read.edges]; exact some_
    scope := read.scope
    fuels := read.fuels
    next := read.next
    reads := read.reads
    types := fun _ => rfl
    kind := read.kind
    listed := listed
    either := .inl ⟨first, rfl, rfl, (read.whole first).1, moved⟩ }⟩
  have eq : stmtEdges prm sp src fn pt pi.stmt (actReads prm sp src fn pt) (s0.stmt.tokens.length * 4 + 8) = es := by
    rw [at_] at eq
    exact eq
  rw [read.edges, eq]
  exact ((List.map_congr_left fun e mem => same e (own e mem).1).trans (List.map_id' es)).symm

theorem second_choice (stands : stmtAt fn.body pt.pos = some s0) (named : pt.fn = fn.name)
    (second : pt.phase = afterPartMove) (listed : listStage? prm src pt.fn s0.stmt pt.phase = none)
    {m : PartMove} (moved : partMove? (scopeAt fn pt.pos) s0.stmt = some m)
    (edges : symEdgesOf prm sp src fn pt ≠ []) :
    statementMove? prm src pt.fn (scopeAt fn pt.pos) s0.stmt = some m := by
  rw [named] at listed ⊢
  have ordinary := CallEdges.ordinary_at_row (s := m.stmt) stands listed (.inr ⟨second, m, moved, rfl⟩) edges
  simp [statementMove?, ordinary, moved]

/-- A statement that moves a part is read so at its second row, by what its
first row reads with the held values in scope. -/
theorem open_second_held (caller : pt.caller = none) (fn_ : src.fn? pt.fn = some fn)
    (stands : stmtAt fn.body pt.pos = some s0) (second : pt.phase = afterPartMove)
    (listed : listStage? prm src pt.fn s0.stmt pt.phase = none) {m : PartMove}
    (chosen : statementMove? prm src pt.fn (scopeAt fn pt.pos) s0.stmt = some m) :
    ∃ pi, OpenAt prm sp src fn pt s0 pi
        { actReads prm sp src fn pt with
          names := m.names pt.pos ++ scopeAt fn pt.pos
          exprTy := fun e => sp.exprTy fn pt.pos (m.written e) }
        (s0.stmt.tokens.length * 4 + 8) m.written (m.held.map fun x => binderName x.1 pt.pos) ∧
      pi.stmt = m.stmt ∧ pi.scope = m.names pt.pos ++ scopeAt fn pt.pos ∧
      statementRead prm src fn pt =
        some (m.stmt, m.names pt.pos ++ scopeAt fn pt.pos, s0.stmt.tokens.length * 4 + 8) := by
  have moved := statementMove_some chosen
  have ordinary : stagedList? prm src pt.fn s0.stmt = none := by
    cases st : stagedList? prm src pt.fn s0.stmt with
    | none => rfl
    | some es => simp [statementMove?, st] at chosen
  obtain ⟨pi, info, stmt, scope, fuels, next⟩ := position_info stands
  have named : pt.fn = fn.name := (by simpa using List.find?_some fn_ : fn.name = pt.fn).symm
  have first : pt.phase ≠ 0 := by rw [second]; decide
  have zero : (pt.phase == 0) = false := beq_eq_false_iff_ne.2 first
  have after : (pt.phase == afterPartMove) = true := beq_iff_eq.2 second
  have leaves : ((m.names pt.pos).map fun (_, r) => Act.leave (σ := σ) r) =
      (m.held.map fun x => binderName x.1 pt.pos).map .leave := by
    unfold PartMove.names
    rw [List.map_map, List.map_map]
    rfl
  have edges : ∀ es, stmtEdges prm sp src fn (opening pt) m.stmt
        { actReads prm sp src fn pt with
          names := m.names pt.pos ++ scopeAt fn pt.pos
          exprTy := fun e => sp.exprTy fn pt.pos (m.written e) }
        (s0.stmt.tokens.length * 4 + 8) = es → (∀ e ∈ es, e.call = none → e.dst.phase ≠ 16) →
      symEdgesOf prm sp src fn pt = es.map (leaving pt (m.held.map fun x => binderName x.1 pt.pos)) := by
    intro es eq off
    unfold symEdgesOf
    simp only [stands, ← named, listed, chosen, zero, after, Bool.false_eq_true, ↓reduceIte]
    refine (congrArg (List.map _) eq).trans (List.map_congr_left fun e mem => ?_)
    obtain ⟨from_, k, dst, passed, acts, call, owns, start, object, exit⟩ := e
    cases call with
    | some c =>
      have same := congrArg (fun l => (⟨pt, k, dst, passed, acts, some { c with after := c.after ++ l }, owns, start,
        object, exit⟩ : SymEdge σ)) leaves
      exact same
    | none =>
      have stays : (if dst.phase == 16 then [] else m.names pt.pos) = m.names pt.pos :=
        ite_eq_right fun is => off _ mem rfl (beq_iff_eq.1 is)
      have same := congrArg (fun l => (⟨pt, k, dst, passed, acts ++ l, none, owns, start, object, exit⟩ : SymEdge σ))
        leaves
      rw [← stays] at same
      exact same
  refine ⟨{ pi with stmt := m.stmt, scope := m.names pt.pos ++ pi.scope }, {
    row := fun act => ?_
    edges := fun es eq own => edges es eq fun e mem => (own e mem).2
    calls := fun e mem _ called => by
      unfold symEdgesOf
      simp only [stands, ← named, listed, chosen, zero, after, Bool.false_eq_true, ↓reduceIte]
      refine List.mem_map.2 ⟨e, mem, ?_⟩
      obtain ⟨from_, k, dst, passed, acts, call, owns, start, object, exit⟩ := e
      cases call with
      | none => exact absurd rfl called
      | some c =>
        have same := congrArg (fun l => (⟨pt, k, dst, passed, acts, some { c with after := c.after ++ l }, owns, start,
          object, exit⟩ : SymEdge σ)) leaves
        exact same
    some_ := fun some_ none_ => some_ (edges [] none_ fun _ mem => absurd mem List.not_mem_nil)
    scope := by rw [scope]
    fuels := fuels
    next := next
    reads := ?_
    types := fun _ => rfl
    kind := Formed.partMove_prod moved
    listed := listed
    either := .inr ⟨m, second, moved, rfl, rfl, rfl, rfl⟩ }, rfl, by rw [scope], ?_⟩
  · unfold sourceRowOf sourceRowWith opening
    rw [second] at listed
    simp only [caller, fn_, info, stmt, scope, second, listed, chosen]
    simp only [show afterPartMove ≠ 0 by decide, ↓reduceIte]
  · unfold rowReads
    have index : saveIndex prm src fn pt.pos (SPt.of pt).phase = none := by
      simp [saveIndex, stands, SPt.of_plain caller, ← named, listed]
    rw [stands, index]
    refine List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_map.2 ⟨m, ?_, rfl⟩))
    unfold heldMoves
    rw [stands]
    simp [SPt.of_plain caller, ← named, listed, chosen]
  · simp [statementRead, info, stmt, scope, listed, ordinary, moved, fuels]

/-- A statement that moves a part is read so at its second row. -/
theorem open_second_read (caller : pt.caller = none) (fn_ : src.fn? pt.fn = some fn)
    (stands : stmtAt fn.body pt.pos = some s0) (second : pt.phase = afterPartMove)
    (listed : listStage? prm src pt.fn s0.stmt pt.phase = none) {m : PartMove}
    (chosen : statementMove? prm src pt.fn (scopeAt fn pt.pos) s0.stmt = some m) :
    ∃ pi rd fuel, OpenAt prm sp src fn pt s0 pi rd fuel m.written (m.held.map fun x => binderName x.1 pt.pos) ∧
      pi.stmt = m.stmt ∧ pi.scope = m.names pt.pos ++ scopeAt fn pt.pos ∧
      statementRead prm src fn pt = some (m.stmt, m.names pt.pos ++ scopeAt fn pt.pos, fuel) := by
  obtain ⟨pi, opened⟩ := open_second_held (sp := sp) caller fn_ stands second listed chosen
  exact ⟨pi, _, _, opened⟩

/-- A statement that moves a part is read so at its second row. -/
theorem open_second (caller : pt.caller = none) (fn_ : src.fn? pt.fn = some fn)
    (stands : stmtAt fn.body pt.pos = some s0) (second : pt.phase = afterPartMove)
    (listed : listStage? prm src pt.fn s0.stmt pt.phase = none) {m : PartMove}
    (chosen : statementMove? prm src pt.fn (scopeAt fn pt.pos) s0.stmt = some m) :
    ∃ pi rd fuel, OpenAt prm sp src fn pt s0 pi rd fuel m.written (m.held.map fun x => binderName x.1 pt.pos) := by
  obtain ⟨pi, rd, fuel, row, _⟩ := open_second_read (sp := sp) caller fn_ stands second listed chosen
  exact ⟨pi, rd, fuel, row⟩

theorem OpenAt.first (o : OpenAt prm sp src fn pt s0 pi rd fuel written gone) (first : pt.phase = 0) :
    pi.stmt = s0.stmt ∧ partMove? (scopeAt fn pt.pos) s0.stmt = none := by
  rcases o.either with ⟨_, _, _, stmt, moved⟩ | ⟨m, second, _⟩
  · exact ⟨stmt, moved⟩
  · rw [first] at second
    exact absurd second (by decide)

/-- The call of the statement that is read is that of the source's, and it moves
each binding that leaves scope, or borrows with what one holds. -/
theorem OpenAt.restated (o : OpenAt prm sp src fn pt s0 pi rd fuel written gone) {e e' : Tree}
    (kids : RowKids e s0.stmt) (W : RootTypes.Written e) (mem : e' ∈ rowExprs pi.stmt) {ck' : List Tree}
    (call : e'.kids = [.node "call" ck']) :
    ∃ ck, Restated prm src written s0.stmt pi.stmt e e' ck ck' ∧
      ∀ y ∈ gone, ∃ x, y = binderName x pt.pos ∧ rd.names.lookup x = some y ∧
        (∃ a ∈ argumentsOf ck, (movedPart? a).isSome = true) ∧
        (moveOf x ∈ argumentsOf ck' ∨
          (∃ b ∈ argumentsOf ck', Borrowing b) ∧ ∃ a ∈ argumentsOf ck, Borrowing a) := by
  rcases o.either with ⟨_, rfl, rfl, stmt, _⟩ | ⟨m, _, moved, rfl, rfl, stmt, names⟩
  · rw [stmt] at mem ⊢
    exact ⟨ck', restated_own prm src kids W mem call, fun _ mem => absurd mem List.not_mem_nil⟩
  · rw [stmt] at mem ⊢
    obtain ⟨ck, same, part, held⟩ := restated_moved prm src moved kids W mem call
    refine ⟨ck, same, fun y there => ?_⟩
    obtain ⟨z, inside, rfl⟩ := List.mem_map.1 there
    refine ⟨z.1, rfl, ?_, part, held z inside⟩
    rw [names]
    have found : ∀ l : List (String × Tree), z ∈ l →
        (l.map fun (x, _) => (x, binderName x pt.pos)).lookup z.1 = some (binderName z.1 pt.pos) := by
      intro l
      induction l with
      | nil => exact fun mem => absurd mem List.not_mem_nil
      | cons w l ih =>
        intro mem
        show List.lookup z.1 ((w.1, binderName w.1 pt.pos) :: _) = _
        rw [List.lookup_cons]
        by_cases same : z.1 = w.1
        · rw [show (z.1 == w.1) = true from beq_iff_eq.2 same, same]
        · rw [show (z.1 == w.1) = false from beq_eq_false_iff_ne.2 same]
          rcases List.mem_cons.1 mem with rfl | mem
          · exact absurd rfl same
          · exact ih mem
    unfold PartMove.names
    rw [List.lookup_append, found m.held inside]
    rfl

end Open

/-! ## What the statement's calls state -/

section Calls

variable {prm : RowParams} {src : Source} {written : Tree → Tree} {s t e e' : Tree} {ck ck' : List Tree} {op : ObjectOp}

theorem object_call {as : List Tree} (object : objectOf prm src e = some (op, as)) :
    ∃ ck, e.kids = [.node "call" ck] ∧ as = argumentsOf ck := by
  unfold objectOf at object
  split at object
  · next ck kids =>
    split at object
    · cases object
    · split at object
      · cases object
        exact ⟨ck, kids, rfl⟩
      · cases object
  · cases object

/-- The source's call makes the object that the statement read makes. -/
theorem Restated.object (same : Restated prm src written s t e e' ck ck')
    (object : objectOf prm src e' = some (op, argumentsOf ck')) : objectOf prm src e = some (op, argumentsOf ck) := by
  rw [same.call] at object
  rw [same.source]
  unfold objectOf at object ⊢
  simp only [Tree.kids, same.leaf, same.resolved] at object ⊢
  split at object
  · cases object
  · next plain =>
    rw [ite_eq_right plain]
    split at object
    · cases object
      rfl
    · cases object

/-- Both ways of resolving a start require the same marker. -/
theorem started_marked {caller callee : String} {as : List (String × Tree)}
    (h : startedCall? prm src caller e = some (callee, as)) : ∃ ck, spawnCall? e = some ck := by
  unfold startedCall? at h
  split at h
  · rename_i g args body
    exact SourceStarts.spawnOf_marked body
  · obtain ⟨⟨t, args⟩, inst, _⟩ := Option.map_eq_some_iff.1 h
    exact SourceStarts.instance_call inst

/-- An instance start evaluates all the operands of its external call. -/
theorem instance_start_call {caller : String} {t : CallTarget} {as : List Tree}
    (h : instanceOf? prm src caller (some "spawn") e = some (t, as)) :
    ∃ ck g, spawnCall? e = some ck ∧ resolveCall prm src (.node "call" ck) = .external g ∧
      as = (callArgs ck).map (·.2) := by
  unfold instanceOf? at h
  split at h
  · rename_i ck kids
    split at h
    · cases h
    · rename_i marks
      split at h
      · rename_i g callee
        obtain ⟨t', _, eq⟩ := Option.map_eq_some_iff.1 h
        cases eq
        refine ⟨ck, g, SourceStarts.spawnCall_of kids ?_, callee, rfl⟩
        cases m : hasLeaf ck "spawn" with
        | true => rfl
        | false => exact absurd (by simp [m]) marks
      · cases h
  · cases h

/-- A call that starts a function gives each of its parameters an argument. -/
theorem start_call {g : SourceFn} {as : List (String × Tree)} (spawn : spawnOf prm src e = some (g, as)) :
    ∃ ck name, e.kids = [.node "call" ck] ∧ hasLeaf ck "spawn" = true ∧
      resolveCall prm src (.node "call" ck) = .function name ∧ src.fn? name = some g ∧
      as = ((callArgs ck).zip g.params).map fun ((n, a), p) => (n.getD p, a) := by
  obtain ⟨ck, call⟩ := SourceStarts.spawnOf_marked spawn
  obtain ⟨kids, marked⟩ := SourceStarts.spawnCall_shape call
  unfold spawnOf at spawn
  rw [call] at spawn
  dsimp only at spawn
  split at spawn
  · next name resolved =>
    obtain ⟨g', found, eq⟩ := Option.map_eq_some_iff.1 spawn
    cases eq
    exact ⟨ck, name, kids, marked, resolved, found, rfl⟩
  · cases spawn

end Calls

/-! ## The strand -/

section Strand

variable {R : Reader} {src : SourceProgram} {env : Env} {entryStart : EntryStart} {received : entryStart.Formed}
  {m m1 : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {st0 : State (R.setting src)} {inputs held : SValuation → Prop}
  {strand : Strand SourcePt} {fn : SourceFn} {s0 stmt : Tree} {pi : PosInfo} {rd : ActReads (R.setting src)}
  {fuel : Nat} {written : Tree → Tree} {gone : List String} {done : List (Act (R.setting src))}
  {a : ArrivalAt (R.setting src)} {t : Store} {events : List RowEvent} {c : Control SourcePt}

/-- What a row that evaluates atoms of the statement `stmt` is read by. -/
structure Evaluates (R : Reader) (src : SourceProgram) (env : Env) (entryStart : EntryStart) (m : Machine SourcePt)
    (prior : List (Machine SourcePt)) (s : StrandId) (f : Frame SourcePt) (st0 : State (R.setting src))
    (strand : Strand SourcePt) (fn : SourceFn) (stmt : Tree) (rd : ActReads (R.setting src)) (fuel : Nat)
    (written : Tree → Tree) : Prop where
  ordinary : (R.code src).preparationNames f.point = none
  ready : Ready m s f
  at_ : m.strand? s = some strand
  fn_ : (R.source src).fn? f.point.fn = some fn
  laws : StateLaws (R.setting src)
  wellFormed : st0.WellFormed = true
  formed : ∀ acts after, (SPt.of f.point, some st0, acts ++ after) ∈ (R.symbolic src).transfers (R.derives src) →
    st0.actsFormed acts = true
  expressions : ExpressionsTake R src env entryStart m prior
  reads : (stmt, rd, fuel, f.point.pos, written) ∈
    rowReads (R.params src) (R.stateParams src) (R.source src) fn f.point

theorem Evaluates.places (row : Evaluates R src env entryStart m prior s f st0 strand fn stmt rd fuel written)
    (along : Along R src m prior s f st0 inputs done a held) (edge : OnEdge R src f st0 done)
    (rootless : Rootless done) (r : String) : a.place r = (R.reading src m prior s f).place r := by
  obtain ⟨after, mem⟩ := edge
  have formed := row.formed done after mem
  exact (acts_keep row.laws along.taken row.wellFormed formed along.admits).2.2 r (unplaced rootless r)

theorem Here.evaluates (H : Here R src m prior s f strand fn s0 st0 inputs) (ordinary : (R.code src).preparationNames f.point = none) (laws : StateLaws (R.setting src))
    (expressions : ExpressionsTake R src env entryStart m prior)
    {tree : Tree} (listed : (tree, rd, fuel, f.point.pos, written) ∈
      rowReads (R.params src) (R.stateParams src) (R.source src) fn f.point) :
    Evaluates R src env entryStart m prior s f st0 strand fn tree rd fuel written where
  ordinary := ordinary
  ready := H.ready
  at_ := H.at_
  fn_ := H.fn_
  laws := laws
  wellFormed := H.wellFormed
  formed := fun acts after mem => by
    have all := H.formed _ mem
    rw [actsFormed_append, Bool.and_eq_true] at all
    exact all.1
  expressions := expressions
  reads := listed

/-- The strand stands at the start of the statement's row. -/
theorem Here.opened (H : Here R src m prior s f strand fn s0 st0 inputs)
    (validity : ReadsTrace (R.setting src) (R.history src))
    (row : Code.rowAt (R.code src) f.point f.act = sourceRowOf (R.params src) (R.source src) posInfo f.point f.act)
    (open_ : OpenAt (R.params src) (R.stateParams src) (R.source src) fn f.point s0 pi rd fuel written gone) :
    Begun R src m prior s f st0 inputs strand fn (opening f.point) pi [] (R.reading src m prior s f) inputs := by
  refine ⟨H.along, ?_⟩
  have stood := Stood.start (m := m) (prior := prior) (s := s) (f := f) (st0 := st0) (strand := strand) validity
  rw [row, open_.row f.act, ← H.own] at stood
  exact stood

/-! ## The bindings that leave scope -/

variable (R src f strand gone) in
/-- The strand's row consumes each binding of `gone`, a binding of the statement's
own, and then puts no reference anywhere. -/
structure Spent : Prop where
  own : ∀ x ∈ gone, referentBinding x = none
  spends : ∀ x ∈ gone, Spends strand.reach (.binding f.readAct x) (Code.rowAt (R.code src) f.point f.act)

/-- So after the step no reference selects a place of one. -/
theorem spent_left {w : Witness R} {permits : HostPermits} (h : DescribePremises w permits src env entryStart received)
    (H : Here R src m prior s f strand fn s0 st0 inputs) (spent : Spent R src f strand gone)
    (free : RaceFreeRuns (R.started src entryStart received) env)
    (reach : Reaches (R.started src entryStart received) env (Machine.start (R.started src entryStart received)) m)
    (ran : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok t events c)
    (ends : EndsQuiet m m1 s events) (formed : st0.actsFormed done = true)
    (places : ∀ r, a.place r = (R.reading src m prior s f).place r) :
    ∀ x ∈ gone, a.place x = some (.binding f.readAct x) ∧ (st0.applyAll done).formal? x = none ∧
      Unselected m1.trace (.binding f.readAct x) := by
  intro x mem
  refine ⟨(places x).trans (reading_place (spent.own x mem)), ?_, ends.unselected ?_⟩
  · exact ((states_referents h.laws (acceptedCodeFormed R src h.accepts h.reads)
      (accepted_wellFormed R src h.accepts h.reads h.laws) _ _ H.state).acts h.laws
        (Extend.wellFormed_iff.1 H.wellFormed) formed).own (spent.own x mem)
  · obtain ⟨pre, v, more, rfl, quiet⟩ := spent.spends x mem _ _ _ _ _ ran
    exact unselected_emit (ExitHistory.recording (h.runsAt free reach).source) rfl rfl rfl rfl quiet

/-! ## The arguments -/

/-- A single call in the rewritten statement is still a call of that row. -/
private theorem row_call_of_kids {e t : Tree} (kids : RowKids e t) : RowCall t e := by
  cases kids with
  | bare c b is => subst is; exact .alone (rest := [.leaf b]) rfl rfl
  | sets x p y z he => exact .assigned rfl (by simpa [Tree.kids, Tree.prod] using he)
  | gives x y he => exact .given rfl (by simpa [Tree.kids, Tree.prod] using he)
  | lets x y z v cs right found _ =>
    simp only [letRights, List.mem_cons, List.not_mem_nil, or_false] at right
    rcases right with rfl | rfl | rfl | rfl
    · exact .bound (rhs := .node "ordinary_let_rhs" cs) rfl rfl rfl found
    · exact .passed (rhs := .node "propagate_let_rhs" cs) rfl rfl rfl found
    · exact .value (v := .node "value_match" cs) rfl rfl found
    · exact .value (v := .node "value_if" cs) rfl rfl found
  | returns ks one => exact .returned rfl one
  | tests p ks is found =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at is
    rcases is with rfl | rfl | rfl
    · exact .tested (.inl rfl) found
    · exact .tested (.inr (.inl rfl)) found
    · exact .tested (.inr (.inr (.inl rfl))) found

private theorem argument_origin
    (op : OpenAt (R.params src) (R.stateParams src) (R.source src) fn f.point s0 pi rd fuel written gone)
    (stands : stmtAt fn.body f.point.pos = some s0)
    {e a : Tree} {ck : List Tree} (kids : RowKids e pi.stmt) (call : e.kids = [.node "call" ck])
    (mem : a ∈ argumentsOf ck) : RowOrigin R src f fn rd f.point.pos written (atomExpr a) := by
  have source : HeldOrigin.FromRow (R.params src) (R.source src) fn f.point pi.stmt written e := by
    rcases op.either with ⟨_, _, back, _⟩ | ⟨move, _, moved, _, back, stmt, _⟩
    · exact .inl back
    · rw [back, stmt]
      rw [stmt] at kids
      exact HeldOrigin.ordinary stands moved (row_call_of_kids kids) call
  exact (source.argument (by rw [operandsOf, call]; exact mem)).origin op.reads

/-- What the row of a statement that makes an object evaluates is typed as the
source's argument, and is the one binding that leaves scope, moved, if one does. -/
theorem object_restated {w : Witness R} {permits : HostPermits}
    (h : DescribePremises w permits src env entryStart received) (H : Here R src m prior s f strand fn s0 st0 inputs)
    (open_ : OpenAt (R.params src) (R.stateParams src) (R.source src) fn f.point s0 pi rd fuel written gone)
    {e e' : Tree}
    (kids : RowKids e s0.stmt) (mem : e' ∈ rowExprs pi.stmt) {op : ObjectOp} {as : List Tree}
    (object : objectOf (R.params src) (R.source src) e' = some (op, as)) :
    RowKids e' pi.stmt ∧ ∀ a, as = [a] →
      (∃ ak, a = .node "atom" ak) ∧ (f.point.pos, written (atomExpr a)) ∈ typedExprs fn ∧
      RowOrigin R src f fn rd f.point.pos written (atomExpr a) ∧
      (∀ ty, rd.exprTy e' = some ty → ∀ o, (R.setting src).typed (.handle o) ty = true) ∧
      ∀ y ∈ gone, ∃ x, y = binderName x f.point.pos ∧ rd.names.lookup x = some y ∧ a = moveOf x := by
  have here := (H.listed h.accepts h.reads).2.2
  have inside : e ∈ rowExprs s0.stmt := by rw [kids.rows]; exact List.mem_singleton.2 rfl
  obtain ⟨named, other⟩ := row_named inside
  have W := row_written (root_of (stmt_derived h.reads H.mem H.stands)) inside
  obtain ⟨ck', call, rfl⟩ := object_call object
  obtain ⟨ck, same, left⟩ := open_.restated kids W mem call
  have made := same.object object
  obtain ⟨typed, operands⟩ := object_argument h.reads H.mem here H.stands named other inside made
  refine ⟨same.kids, fun a one => ?_⟩
  have args := same.args
  rw [one, List.map_singleton] at args
  refine ⟨node_of (same.atoms a (by rw [one]; exact List.mem_cons_self)) (by decide), ?_,
    argument_origin open_ H.stands same.kids call (by rw [one]; exact List.mem_cons_self), fun ty is => ?_,
    fun y gone_ => ?_⟩
  · rw [same.exprs]
    exact (operands _ (by rw [← args]; exact List.mem_cons_self)).2
  · rw [open_.types, same.back] at is
    rw [← args] at made
    exact (h.reads.types.objects fn H.mem _ typed op _ ty made is).1
  · obtain ⟨x, eq, found, ⟨p, part, moved⟩, what⟩ := left y gone_
    refine ⟨x, eq, found, ?_⟩
    rcases what with moves | ⟨_, b, borrows, borrow⟩
    · rw [one] at moves
      exact (List.mem_singleton.1 moves).symm
    · rw [← args] at part borrows
      rw [List.mem_singleton.1 part] at moved
      rw [List.mem_singleton.1 borrows] at borrow
      obtain ⟨amp, q, kids⟩ := borrow
      simp [movedPart?, kids] at moved

/-- What the row of a statement that starts a function evaluates is typed as the
source's arguments are. Each binding that leaves scope is moved by one, or one is a
borrow. -/
theorem start_restated {w : Witness R} {permits : HostPermits}
    (h : DescribePremises w permits src env entryStart received) (H : Here R src m prior s f strand fn s0 st0 inputs)
    (open_ : OpenAt (R.params src) (R.stateParams src) (R.source src) fn f.point s0 pi rd fuel written gone)
    {e e' : Tree}
    (kids : RowKids e s0.stmt) (mem : e' ∈ rowExprs pi.stmt) {g : String} {as : List (String × Tree)}
    (starts : RowStart pi.stmt e')
    (spawn : startedCall? (R.params src) (R.source src) f.point.fn e' = some (g, as)) :
      (∀ z ∈ as, (∃ ak, z.2 = .node "atom" ak) ∧ (f.point.pos, written (atomExpr z.2)) ∈ typedExprs fn ∧
      RowOrigin R src f fn rd f.point.pos written (atomExpr z.2)) ∧
      ∀ y ∈ gone, ∃ x, y = binderName x f.point.pos ∧ rd.names.lookup x = some y ∧
        (moveOf x ∈ as.map (·.2) ∨ ∃ b ∈ as.map (·.2), Borrowing b) := by
  have here := (H.listed h.accepts h.reads).2.2
  have inside : e ∈ rowExprs s0.stmt := by rw [kids.rows]; exact List.mem_singleton.2 rfl
  obtain ⟨named, other⟩ := row_named inside
  have W := row_written (root_of (stmt_derived h.reads H.mem H.stands)) inside
  obtain ⟨ck', marker⟩ := started_marked spawn
  have call := (SourceStarts.spawnCall_shape marker).1
  obtain ⟨ck, same, left⟩ := open_.restated kids W mem call
  have own : e.kids = [.node "call" ck] := by rw [same.source]; rfl
  have operands := (call_operands h.reads H.mem here H.stands named other inside own).2.2
  have args : as.map (·.2) = argumentsOf ck' := by
    unfold startedCall? at spawn
    split at spawn
    · rename_i g0 as0 body
      cases spawn
      obtain ⟨ck1, name, call1, _, resolved, found, rfl⟩ := start_call body
      have sameCall : ck1 = ck' := by simpa using call1.symm.trans call
      subst ck1
      have statement : (f.point.pos, s0) ∈ statementsOf fn :=
        List.mem_filterMap.2 ⟨f.point.pos, here, by rw [H.stands]; rfl⟩
      have arity : (callArgs ck).length = g0.params.length :=
        h.reads.arguments fn H.mem _ statement e inside ck own name g0 (same.resolved.symm.trans resolved) found
      have count : (callArgs ck').length = (callArgs ck).length := by
        have := congrArg List.length same.args
        simpa [argumentsOf] using this
      show (((callArgs ck').zip g0.params).map fun ((n, a), p) => (n.getD p, a)).map (·.2) = argumentsOf ck'
      rw [List.map_map]
      have first : ((fun x : String × Tree => x.2) ∘
            fun (x : (Option String × Tree) × String) => (x.1.1.getD x.2, x.1.2)) =
            (fun x : Option String × Tree => x.2) ∘ Prod.fst := rfl
      show List.map ((fun x : String × Tree => x.2) ∘ fun (x : (Option String × Tree) × String) =>
          (x.1.1.getD x.2, x.1.2)) _ = _
      rw [first, ← List.map_map, List.map_fst_zip (by omega)]
    · obtain ⟨⟨t, vals⟩, inst, eq⟩ := Option.map_eq_some_iff.1 spawn
      cases eq
      obtain ⟨orig, info, site⟩ := open_.start_site H.stands starts
      obtain ⟨ck1, _, mark, _, valsEq⟩ := instance_start_call inst
      obtain rfl := Option.some.inj (mark.symm.trans marker)
      exact (CallTaken.start_operands_of_reading h.reads.instanceArguments H.fn_ info site inst).1.trans valsEq
  refine ⟨fun z there => ?_, fun y gone_ => ?_⟩
  · have there : z.2 ∈ argumentsOf ck' := by
      rw [← args]
      exact List.mem_map_of_mem there
    refine ⟨node_of (same.atoms _ there) (by decide), ?_, argument_origin open_ H.stands same.kids call there⟩
    rw [same.exprs]
    have written : written z.2 ∈ argumentsOf ck := by
      rw [← same.args]
      exact List.mem_map_of_mem there
    exact (operands _ written).2
  · obtain ⟨x, eq, looked, _, what⟩ := left y gone_
    rw [args]
    exact ⟨x, eq, looked, what.imp_right And.left⟩

end Strand

end FormsProof

end Kernel
