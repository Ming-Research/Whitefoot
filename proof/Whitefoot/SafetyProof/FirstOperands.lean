module

public import Whitefoot.SafetyProof.SourceFirst

/-! # The operands a member's first row has evaluated

An operation and the formation of a run each evaluate their operands before
anything can fail on their values. The structures here are taken at that cut,
so they apply whether or not the operation or the formation then succeeds.
-/

@[expose] public section

namespace Kernel.MemberEntry
open DescribeProof StateProof

/-! ## The runs a transfer forms -/

/-- The base and the selection that a run's formation is checked for. A slice
is checked through the reference it is taken of. -/
def rangeAsk? {σ : StateSetting} : Act σ → Option (String × SPath × Capture)
  | .formRange _ _ root path _ selector _ => some (root, path, selector)
  | .slice _ _ ref mode lo hi _ _ => some ("", [], .interval mode lo hi (some ref))
  | _ => none

/-- The same data read of the action that the program reading compares. -/
def askedRange : ReadProgram.Action → Option (String × SPath × Capture)
  | .range _ _ root path _ selector => some (root, path, selector)
  | .slice _ _ ref mode lo hi _ => some ("", [], .interval mode lo hi (some ref))
  | _ => none

theorem rangeAsk_action {σ : StateSetting} (ty : σ.Ty → MT) (a : Act σ) :
    rangeAsk? a = askedRange (ReadProgram.action ty a) := by
  cases a <;> rfl

/-- A run's formation before its check, with the values of its endpoints, or
of the index of its page or segment. The whole of a segmented storage has no
operand. -/
structure RangeInput (ctx : MemberCtx) where
  point : SPt
  mine : ctx.member.holds ctx.f.name point = true
  start : SiteState ctx.src
  before : List (Act (siteStateSetting ctx.src))
  act : Act (siteStateSetting ctx.src)
  after : List (Act (siteStateSetting ctx.src))
  edge : let c := soloCode ctx.prm ctx.src ctx.f (ctx.outer ++ [ctx.member])
         (point, some start, before ++ act :: after) ∈ siteEdges c (siteStatesOf c (siteDerivationFor ctx.src c))
  root : String
  path : SPath
  selector : Capture
  asks : rangeAsk? act = some (root, path, selector)
  node : Tree
  listed : (point.pos, node) ∈ ctx.nodes
  suffix : node.prod = "psuffix"
  ws : List Owned
  len : selector.positions.length = ws.length

/-- The state in which the formation is checked. -/
abbrev RangeInput.here {ctx : MemberCtx} (d : RangeInput ctx) : SiteState ctx.src :=
  siteActs d.start d.before

/-- A proved member derives the bounds of every run it forms. A written range
or selector already rules out the syntactic branch. -/
theorem RangeInput.judged {ctx : MemberCtx} (d : RangeInput ctx) (ok : ctx.proved = true) :
    judgeRange rowDerives d.here d.root d.path d.selector = [] := by
  by_cases free : ctx.owesNothing = true
  · exact (MemberCtx.noSuffix free d.listed d.suffix).elim
  have owed := Bool.eq_false_iff.mpr free
  simp only [MemberCtx.proved, owed, Bool.and_false, Bool.false_or, Bool.and_eq_true] at ok
  obtain ⟨point, mine, start, before, act, after, edge, root, path, selector, asks, _, _, _, _, _⟩ := d
  cases act with
  | formRange =>
    cases asks
    exact SoloMember.rangeAt ok.2 mine edge
  | slice =>
    cases asks
    exact SoloMember.sliceAt ok.2 mine edge
  | _ => cases asks

section bounds
variable {ctx : MemberCtx} {view : State (siteStateSetting ctx.src)} {i lo : String} {mode : RangeMode}
  {z n : Int} {obj : Owned} {ty : (siteStateSetting ctx.src).Ty} {term base : Term}

/-- The upper endpoint of a run formed directly of a storage. -/
theorem RangeInput.directUpper (d : RangeInput ctx) (ok : ctx.proved = true)
    (laws : StateLaws (siteStateSetting ctx.src)) (selects : d.selector = .interval mode lo i none)
    (len : d.here.lengthAt ⟨.root d.root, d.path⟩ = some (view, term))
    (measure : (siteStateSetting ctx.src).measure ty "len" obj = some n)
    (input : SoloMember.MeasuredInput view base ty obj i z)
    (kind : fixedLen (siteStateSetting ctx.src) ty base = some term ∨ term = .measure base "len")
    (valid : SoloMember.Instances (view.bindOperand "the upper endpoint" "the upper endpoint's version" i).1) :
    z ≤ n :=
  SoloMember.directUpper laws (by rw [← selects]; exact d.judged ok) len measure input kind valid

theorem RangeInput.pageBelow (d : RangeInput ctx) (ok : ctx.proved = true)
    (laws : StateLaws (siteStateSetting ctx.src)) (selects : d.selector = .page i)
    (read : d.here.bindMeasured ⟨.root d.root, d.path⟩ MeasureCell.pageCount.name = some (view, base, ty))
    (measure : (siteStateSetting ctx.src).measure ty MeasureCell.pageCount.name obj = some n)
    (input : SoloMember.MeasuredInput view base ty obj i z)
    (valid : SoloMember.Instances (view.bindOperand "the page" "the page's version" i).1) : z < n :=
  SoloMember.pageBelow laws (by rw [← selects]; exact d.judged ok) read measure input valid

theorem RangeInput.segmentBelow (d : RangeInput ctx) (ok : ctx.proved = true)
    (laws : StateLaws (siteStateSetting ctx.src)) (selects : d.selector = .segment i)
    (len : d.here.lengthAt ⟨.root d.root, d.path⟩ = some (view, term))
    (measure : (siteStateSetting ctx.src).measure ty "len" obj = some n)
    (input : SoloMember.MeasuredInput view base ty obj i z)
    (kind : fixedLen (siteStateSetting ctx.src) ty base = some term ∨ term = .measure base "len")
    (valid : SoloMember.Instances (view.bindOperand "the segment" "the segment's version" i).1) : z < n :=
  SoloMember.segmentBelow laws (by rw [← selects]; exact d.judged ok) len measure input kind valid

end bounds

/-! ## The rows that form a run -/

/-- The instruction that forms a run, with its base already read: a selector
of a descriptor, or an interval. -/
inductive RangeForm where
  | descriptor (d : DescriptorBorrow) (q : KeyedPlace)
  | run (sub : Option Subscript) (base : Held)

/-- The row from the point where the operands have values. The descriptor is
read here, so a failure to form the run lies past this point. -/
def RangeForm.row {Q : Type} : RangeForm → List Held → (Held → Row Q) → Row Q
  | .descriptor d q, [h], k => withDescriptor d q h k
  | .descriptor d q, [], k => withDescriptor d q (.owned (.int 64 false 0)) k
  | .run sub base, [lo, hi], k => withRun sub base lo hi k
  | _, _, _ => .outside "a run with other operands"

/-- The step of the source that this instruction forms its run by, with the
operands the step writes in their order. -/
def RangeForm.Reads (prm : RowParams) (src : Source) (node : Tree) (exprs : List Tree) : RangeForm → Prop
  | .descriptor d _ => ∃ p, descriptorBorrow? (prm.storage src) p = some d ∧
      p.kids.getLast? = some node ∧ exprs = d.index.toList
  | .run sub _ => ∃ lo hi, rangeEnds? node = some (lo, hi) ∧ exprs = [lo, hi] ∧ sub = prm.subscript src node

/-- The selection of the transfer that this instruction stands for. -/
def RangeForm.Selects (c : Capture) : RangeForm → Prop
  | .descriptor d _ => ∃ i, c = d.selector.capture i
  | .run .. => ∃ mode lo hi parent, c = .interval mode lo hi parent

theorem RangeForm.descriptor_row {Q : Type} (prm : RowParams) (src : Source) (act : ActId)
    (scope : List (String × String)) (fuel : Nat) (d : DescriptorBorrow) (q : KeyedPlace) (k : Held → Row Q) :
    (match d.index with
      | some a => withAtom prm src act scope fuel a fun h => withDescriptor d q h k
      | none => withDescriptor d q (.owned (.int 64 false 0)) k) =
    withAtoms prm src act scope fuel d.index.toList fun hs => (RangeForm.descriptor d q).row hs k := by
  cases d.index <;> rfl

theorem RangeForm.run_row {Q : Type} (prm : RowParams) (src : Source) (act : ActId)
    (scope : List (String × String)) (fuel : Nat) (sub : Option Subscript) (base : Held) (lo hi : Tree)
    (k : Held → Row Q) :
    (withAtom prm src act scope fuel lo fun l => withAtom prm src act scope fuel hi fun h =>
      withRun sub base l h k) =
    withAtoms prm src act scope fuel [lo, hi] fun hs => (RangeForm.run sub base).row hs k := rfl

/-! ## The operations a row computes -/

/-- An expression that computes an operation of the table, with its key and
its operands in source order. -/
inductive OperationForm (prm : RowParams) (src : Source) : Tree → String → List String → List Tree → Prop
  | tail {e a op b : Tree} (kids : e.kids = [a, .node "infix_tail" [op, b]]) :
      OperationForm prm src e (String.join (op.tokens.map (·.text))) [] [a, b]
  | truth {e row : Tree} {rest : List Tree} (kids : e.kids = [.node "truth_apply" (row :: rest)]) :
      OperationForm prm src e (String.join (row.tokens.map (·.text))) [] (rest.filter (·.prod == "atom"))
  | call {e : Tree} {ck : List Tree} {row : String} (kids : e.kids = [.node "call" ck])
      (resolved : resolveCall prm src (.node "call" ck) = .operation row) :
      OperationForm prm src e row (callTargs ck) ((callArgs ck).map (·.2))

theorem OperationForm.expr {prm : RowParams} {src : Source} {e : Tree} {name : String} {targs : List String}
    {exprs : List Tree} (form : OperationForm prm src e name targs exprs) {Q : Type} (act : ActId)
    (scope : List (String × String)) (fuel : Nat) (k : Held → Row Q) :
    withExpr prm src act scope fuel e k =
      withAtoms prm src act scope fuel exprs fun hs => operated prm name targs hs k := by
  cases form with
  | tail kids | truth kids =>
    unfold withExpr
    rw [kids] <;> rfl
  | call kids resolved => simp only [withExpr, kids, resolved] <;> rfl

variable {R : Reader} {w : Witness R} {src : SourceProgram} {start : EntryStart} {received : start.Formed}
  {env : Env} {m b : Machine SourcePt} {y : StrandId} {k : MemberKey} {row : Row SourcePt}

/-- The cut at which the operation of the statement's first expression has the
values of its operands. The next instruction computes the operation, and
nothing here says that it succeeds. -/
def FirstCut.operationAt (c : FirstCut w src start received env m b y k row) (ctx : MemberCtx)
    (name : String) (targs : List String) (ws : List Owned) : Prop :=
  ∃ pi e exprs member cont s pre rest hs,
    posInfo ctx.f c.f.point.pos = some pi ∧ hostExpression ctx.prm ctx.src c.f.point pi = some e ∧
    OperationForm ctx.prm ctx.src e name targs exprs ∧ c.events = pre ++ rest ∧
    RowPrefix c.child.reach c.initial b.store
      (MemberAt.row member c.f.act (withAtoms ctx.prm ctx.src c.f.act pi.scope pi.fuel exprs
        fun hs => operated ctx.prm name targs hs cont)) s pre ∧
    RowPrefix c.child.reach (argumentHomes member c.f.act
      (withAtoms ctx.prm ctx.src c.f.act pi.scope pi.fuel exprs fun xs => Row.finish (.goto xs)))
      s (.finish (.goto hs)) c.t rest ∧ ownedAll hs = some ws

/-- The same cut for a run, before its descriptor or its endpoints are
examined. -/
def FirstCut.formsRange (c : FirstCut w src start received env m b y k row) (ctx : MemberCtx)
    (form : RangeForm) (node : Tree) (ws : List Owned) : Prop :=
  ∃ pi exprs fuel member cont s pre rest,
    posInfo ctx.f c.f.point.pos = some pi ∧ form.Reads ctx.prm ctx.src node exprs ∧ c.events = pre ++ rest ∧
    RowPrefix c.child.reach c.initial b.store
      (MemberAt.row member c.f.act (withAtoms ctx.prm ctx.src c.f.act pi.scope fuel exprs
        fun hs => form.row hs cont)) s pre ∧
    RowPrefix c.child.reach (argumentHomes member c.f.act
      (withAtoms ctx.prm ctx.src c.f.act pi.scope fuel exprs fun xs => Row.finish (.goto xs)))
      s (.finish (.goto (ws.map Held.owned))) c.t rest

/-- The operands of a formation in the transfer hold the values the row
evaluated for the same step of the source. -/
def FirstCut.rangeAt (c : FirstCut w src start received env m b y k row)
    (val : CutValuation w src start received env m b y k) {ctx : MemberCtx} (d : RangeInput ctx)
    (form : RangeForm) : Prop :=
  (∀ u x, (u, x) ∈ d.selector.positions.zip d.ws →
    OperandHolds (siteStateSetting ctx.src) d.here (val _ c d.point) u (.owned x)) ∧
  d.point.fn = c.f.point.fn ∧ d.point.pos = c.f.point.pos ∧ form.Selects d.selector ∧
  c.formsRange ctx form d.node d.ws

/-- A transfer's row with the key and the operand values of an evaluated
operation is at that operation's cut. -/
theorem FirstCut.operationAt.arguments {c : FirstCut w src start received env m b y k row}
    {val : CutValuation w src start received env m b y k} {ctx : MemberCtx} {name : String}
    {targs : List String} {ws : List Owned} (here : c.operationAt ctx name targs ws)
    (d : OperationInput ctx) (key : rowKeyParts d.r = (name, targs)) (values : d.ws = ws)
    (fn : d.point.fn = c.f.point.fn) (pos : d.point.pos = c.f.point.pos)
    (held : ∀ u x, (u, x) ∈ d.args.zip d.ws →
      OperandHolds (siteStateSetting ctx.src) d.here (val _ c d.point) u (.owned x)) :
    c.argumentsAt val d := by
  obtain ⟨pi, e, exprs, member, cont, s, pre, rest, hs, _, _, _, parts, before, after, owned⟩ := here
  obtain rfl : (rowKeyParts d.r).1 = name := congrArg Prod.fst key
  obtain rfl : (rowKeyParts d.r).2 = targs := congrArg Prod.snd key
  subst ws
  exact ⟨held, fn, pos, member, c.f.act, pi.scope, pi.fuel, exprs, cont, s, pre, rest, hs,
    parts, before, after, owned⟩

/-- Every operation a member's first row evaluates is a row of the member's
transfer, on the same operand values. The operation's result is no premise, so
this applies to a failure and to a success alike. -/
def OperationReading (w : Witness R) (src : SourceProgram) (start : EntryStart)
    (received : start.Formed) (env : Env) (m b : Machine SourcePt) (y : StrandId) (k : MemberKey)
    (val : CutValuation w src start received env m b y k) : Prop :=
  ∀ row, ∀ c : FirstCut w src start received env m b y k row,
    ∀ s fn member, c.Judged s fn member → ∀ name targs ws,
      c.operationAt (context (R.code src) s fn member) name targs ws →
      ∃ d : OperationInput (context (R.code src) s fn member),
        c.argumentsAt val d ∧ rowKeyParts d.r = (name, targs) ∧ d.ws = ws

/-- Likewise for every run it forms from a step of the statement. -/
def RangeReading (w : Witness R) (src : SourceProgram) (start : EntryStart)
    (received : start.Formed) (env : Env) (m b : Machine SourcePt) (y : StrandId) (k : MemberKey)
    (val : CutValuation w src start received env m b y k) : Prop :=
  ∀ row, ∀ c : FirstCut w src start received env m b y k row,
    ∀ s fn member, c.Judged s fn member → ∀ form node ws,
      (c.f.point.pos, node) ∈ (context (R.code src) s fn member).nodes →
      c.formsRange (context (R.code src) s fn member) form node ws →
      ∃ d : RangeInput (context (R.code src) s fn member), c.rangeAt val d form ∧ d.node = node ∧ d.ws = ws

/-- A row that stops outside does so at an operation of the table that has
its operands. The other ways to stop are excluded here, among them a
selector or a subscript, whose bounds the member's judgment gives. -/
def OutsideOperation (w : Witness R) (src : SourceProgram) (start : EntryStart)
    (received : start.Formed) (env : Env) (m b : Machine SourcePt) (y : StrandId) (k : MemberKey) : Prop :=
  ∀ why, ∀ c : FirstCut w src start received env m b y k (.outside why),
    ∀ s fn member, c.Judged s fn member → ∃ name targs ws,
      c.operationAt (context (R.code src) s fn member) name targs ws ∧
      (R.params src).operation name targs ws = .error why ∧ stuckOwner why = some .operations

/-- The reading of a failed operation is the reading of an evaluated one. -/
theorem expressionReading {val : CutValuation w src start received env m b y k}
    (reading : OperationReading w src start received env m b y k val)
    (outside : OutsideOperation w src start received env m b y k) :
    ExpressionReading w src start received env m b y k val := by
  intro why c s fn member judged
  obtain ⟨name, targs, ws, here, failed, owner⟩ := outside why c s fn member judged
  obtain ⟨d, args, key, values⟩ := reading _ c s fn member judged name targs ws here
  refine ⟨d, args, ?_, owner⟩
  rw [key, values]
  exact failed

theorem outsidePrefix {r : StrandReach} {s t : Store} {events : List RowEvent}
    {row : Row SourcePt} {why : String} (path : RowPrefix r (.outside why) s row t events) :
    row = .outside why ∧ t = s ∧ events = [] := by
  induction path with
  | entry => exact ⟨rfl, rfl, rfl⟩
  | step _ move ih =>
    rw [ih.1] at move
    cases move

/-- Where a row that begins with an operation can stop outside: in an
operand, at a reference among the operand values, at the operation itself, or
in what follows its result. -/
theorem FirstCut.outsideAt {why : String} (c : FirstCut w src start received env m b y k (.outside why))
    {ctx : MemberCtx} {pi : PosInfo} {e : Tree} {name : String} {targs : List String} {exprs : List Tree}
    {member : MemberAt} {cont : Held → Row SourcePt} (at_ : posInfo ctx.f c.f.point.pos = some pi)
    (selected : hostExpression ctx.prm ctx.src c.f.point pi = some e)
    (form : OperationForm ctx.prm ctx.src e name targs exprs)
    (begins : c.initial = member.row c.f.act (withExpr ctx.prm ctx.src c.f.act pi.scope pi.fuel e cont)) :
    let marked := argumentHomes member c.f.act
      (withAtoms ctx.prm ctx.src c.f.act pi.scope pi.fuel exprs fun xs => Row.finish (.goto xs))
    RowPrefix c.child.reach marked b.store (.outside why) c.t c.events ∨
    ∃ hs u pre rest, c.events = pre ++ rest ∧
      RowPrefix c.child.reach marked b.store (.finish (.goto hs)) u pre ∧
      (ownedAll hs = none ∧ why = "an operation on a reference" ∨ ∃ ws, ownedAll hs = some ws ∧
        ((ctx.prm.operation name targs ws = .error why ∧ c.operationAt ctx name targs ws) ∨
         ∃ v, ctx.prm.operation name targs ws = .ok v ∧
          RowPrefix c.child.reach (member.row c.f.act (cont (.owned v))) u (.outside why) c.t rest)) := by
  intro marked
  rw [form.expr] at begins
  have path : RowPrefix c.child.reach c.initial b.store (.outside why) c.t c.events := c.path
  rw [begins] at path
  rcases (arguments.member member c.f.act).outsideCut path with stopped | ⟨hs, u, pre, rest, parts, cut, after⟩
  · exact .inl stopped
  refine .inr ⟨hs, u, pre, rest, parts, cut, ?_⟩
  cases owned : ownedAll hs with
  | none =>
    have result : operated ctx.prm name targs hs cont = .outside "an operation on a reference" := by
      simp only [operated, owned]
    rw [result] at after
    exact .inl ⟨rfl, Row.outside.inj (outsidePrefix after).1⟩
  | some ws =>
    refine .inr ⟨ws, rfl, ?_⟩
    cases computed : ctx.prm.operation name targs ws with
    | ok v =>
      have result : operated ctx.prm name targs hs cont = cont (.owned v) := by
        simp only [operated, owned, computed, fromResult]
      rw [result] at after
      exact .inr ⟨v, rfl, after⟩
    | error other =>
      have result : operated ctx.prm name targs hs cont = .outside other := by
        simp only [operated, owned, computed, fromResult]
      rw [result] at after
      obtain ⟨same, stores, empty⟩ := outsidePrefix after
      cases same
      refine .inl ⟨rfl, pi, e, exprs, member, cont, b.store, [], c.events, hs, at_, selected, form, rfl, ?_, ?_, owned⟩
      · rw [begins]
        exact .entry
      · rw [parts, empty, List.append_nil, stores]
        exact cut

end Kernel.MemberEntry

namespace Kernel.MemberEntry
open ReadProgram

/-- The formation at an ordinal of the independent table is an input of the
judged member at the same ordinal, with the same base, selector and operand
names. -/
theorem BirthJudgment.rangeInput {given : ReadProgram.Given} {src : SourceProgram} {r : Parallel}
    {pt : SourcePt} {k : Nat} {s : SourceSite} {f : SourceFn} {m : SoloMember} {p q : SPt}
    (h : BirthJudgment r pt k s f m) (read : readParallel given src = .ok r) (complete : r.unread = [])
    (inside : m.holds s.fn p = true) {i : Into r.input.chapterSetting SPt}
    {acts : List (Act r.input.chapterSetting)} (row : (q, i) ∈ (r.independent s m).table)
    (edge : (p, acts) ∈ i.edges) {n : Nat} {a : Act r.input.chapterSetting} (pos : acts[n]? = some a)
    {root : String} {path : SPath} {selector : Capture} (asks : rangeAsk? a = some (root, path, selector))
    {st : SiteState r.code.base.source} (lookup : (BirthJudgment.states r s f m).lookup p = some st)
    {node : Tree} (listed : (p.pos, node) ∈ (context r.code s f m).nodes) (suffix : node.prod = "psuffix")
    {ws : List Owned} (len : selector.positions.length = ws.length) :
    ∃ d : RangeInput (context r.code s f m), d.point = p ∧ d.start = st ∧ d.before.length = n ∧
      (d.before ++ d.act :: d.after).map (action (σ := siteStateSetting r.code.base.source) id) =
        acts.map (action encodedMT) ∧
      d.root = root ∧ d.path = path ∧ d.selector = selector ∧ d.node = node ∧ d.ws = ws := by
  obtain ⟨xs, x, atX, eq, all, mem⟩ := h.actionAt read complete inside row edge pos
  have same : rangeAsk? x = some (root, path, selector) :=
    (rangeAsk_action (σ := siteStateSetting r.code.base.source) id x).trans ((congrArg askedRange eq).trans ((rangeAsk_action (σ := r.input.chapterSetting) encodedMT a).symm.trans asks))
  obtain ⟨pre, post, rfl, size⟩ := BirthJudgment.splitAtIndex atX
  have name : f.name = s.fn := by
    have found := h.indexed.fn
    unfold Source.fn? at found
    have hit := List.find?_some found
    exact eq_of_beq hit
  rw [← name] at inside
  rw [lookup] at mem
  let d : RangeInput (context r.code s f m) :=
    { point := p, mine := inside, start := st, before := pre, act := x, after := post, edge := mem
      root := root, path := path, selector := selector, asks := same
      node := node, listed := listed, suffix := suffix, ws := ws, len := len }
  exact ⟨d, rfl, rfl, size, all, rfl, rfl, rfl, rfl, rfl⟩

end Kernel.MemberEntry

#print axioms Kernel.MemberEntry.RangeInput.judged
#print axioms Kernel.MemberEntry.RangeInput.directUpper
#print axioms Kernel.MemberEntry.RangeInput.pageBelow
#print axioms Kernel.MemberEntry.RangeInput.segmentBelow
#print axioms Kernel.MemberEntry.OperationForm.expr
#print axioms Kernel.MemberEntry.expressionReading
#print axioms Kernel.MemberEntry.FirstCut.outsideAt
#print axioms Kernel.MemberEntry.BirthJudgment.rangeInput
