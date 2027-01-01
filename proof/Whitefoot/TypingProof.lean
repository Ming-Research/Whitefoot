module

public import Whitefoot.HandBack
public import Whitefoot.TypingStatements
public import Whitefoot.ConcurrencyProof.OperandRows
public import Whitefoot.StopStatements
public import Whitefoot.SourceRowsProof

/-!
# No strand is stuck on a type or on its form (parts L2 and L3)

The statements of `TypingStatements.lean` judge a code's rows apart from any
run. `stops_at` puts a strand stuck for one of their reasons at a row of a
point the rows lead to, or at the guard of a header such a row begins, so
they exclude those reasons from every execution.
-/

@[expose] public section


namespace Kernel

namespace KeyFormation

/-- Returning from the operand fixes both the answer replayed by the site
and the cut before the continuation's first read. -/
def ReplayCut {P : Type} (k : Held → Row P) (atom : Row Held) (whole : Row P) : Prop :=
  ∀ (r : StrandReach) (s t : Store) (acc mid : List RowEvent) (h : Held),
    execRow r atom s acc = .ok t mid (.goto h) →
    KeySite.replay atom ((Row.keyInputs r atom s).map Prod.snd) = some h ∧
    Row.keyInputs r whole s = Row.keyInputs r atom s ++ Row.keyInputs r (k h) t

private theorem replayCut_relation {P : Type} (k : Held → Row P) :
    OperandRelation (ReplayCut k) where
  outside := by
    intro why r s t acc mid h ran
    simp [execRow] at ran
  read := by
    intro p a b ih r s t acc mid h ran
    simp only [execRow] at ran
    split at ran <;> try contradiction
    rename_i defined got
    obtain ⟨value, cut⟩ := ih _ r s t _ mid h ran
    simp only [Row.keyInputs, defined, got, List.map_cons, KeySite.replay, List.cons_append]
    exact ⟨value, congrArg (List.cons _) cut⟩
  consume := by
    intro p a b mark ih r s t acc mid h ran
    simp only [execRow] at ran
    split at ran <;> try contradiction
    rename_i defined got put
    obtain ⟨value, cut⟩ := ih _ r _ t _ mid h ran
    simp only [Row.keyInputs, defined, got, put, List.map_cons, KeySite.replay, List.cons_append]
    exact ⟨value, congrArg (List.cons _) cut⟩

/-- The answers of the original atom suffice even when the continuation
stops, or starts with another operand taking no inputs. -/
theorem replay_atom {P : Type} (prm : RowParams) (src : Source) (act : ActId)
    (scope : List (String × String)) (fuel : Nat) (a : Tree) (k : Held → Row P)
    (r : StrandReach) (s t : Store) (acc mid : List RowEvent) (h : Held)
    (ran : execRow r (withAtom prm src act scope fuel a Operand.back) s acc = .ok t mid (.goto h)) :
    let atom := withAtom prm src act scope fuel a Operand.back
    KeySite.replay atom ((Row.keyInputs r atom s).map Prod.snd) = some h ∧
    Row.keyInputs r (withAtom prm src act scope fuel a k) s =
      Row.keyInputs r atom s ++ Row.keyInputs r (k h) t := by
  have done_ : ∀ v, ReplayCut k (Operand.back v) (k v) := by
    intro v reach before after prior events result ok
    rw [Operand.back, execRow] at ok
    cases ok
    exact ⟨rfl, rfl⟩
  exact ((replayCut_relation k).operands prm src act scope fuel).1 a Operand.back k done_ r s t acc mid h ran

/-- The operand evaluated alone has the same continuation
as the byte branch in the source row. The continuation may include a guard
result or any dispatch of the value handed on. -/
theorem graft_steps {P : Type} (pt : SourcePt) (ordinal : Nat) (prm : RowParams)
    (src : Source) (act : ActId) (scope : List (String × String)) (fuel : Nat)
    (p : KeyedPlace) (s : Tree) (rest : List Tree) (k : KeyedPlace → Row P)
    (l r : Tok) (args : List Tree)
    (kids : s.kids = [.leaf l, .node "atom" args, .leaf r]) (bytes : prm.key src s = some .bytes) :
    withSteps prm src act scope (fuel + 1) p (s :: rest) k =
      Operand.graft (afterAtom pt ordinal (.node "atom" args) erase fun key =>
        withSteps prm src act scope fuel { p with place := p.place.entry key } rest k)
        (withAtom prm src act scope fuel (.node "atom" args) Operand.back) := by
  rw [erase_steps pt ordinal prm src act scope fuel p s rest k l r args kids bytes]
  exact Operand.withAtom_graft fuel _ _

/-- Once the operand returns its range, execution resumes at precisely its
first byte, or at the selected entry for an empty range. The intermediate
store and events come from the same execution of the atom. -/
theorem exec_steps {P : Type} (pt : SourcePt) (ordinal : Nat) (prm : RowParams)
    (src : Source) (act : ActId) (scope : List (String × String)) (fuel : Nat)
    (p : KeyedPlace) (s : Tree) (rest : List Tree) (k : KeyedPlace → Row P)
    (l r : Tok) (args : List Tree)
    (kids : s.kids = [.leaf l, .node "atom" args, .leaf r]) (bytes : prm.key src s = some .bytes)
    (reach : StrandReach) (before now : Store) (prior events : List RowEvent)
    (base : RunBase) (ps deps : List Place)
    (atom : execRow reach (withAtom prm src act scope fuel (.node "atom" args) Operand.back) before prior =
      .ok now events (.goto (.range base ps deps))) :
    execRow reach (withSteps prm src act scope (fuel + 1) p (s :: rest) k) before prior =
      execRow reach (Row.readKeyBytes ps fun key =>
        withSteps prm src act scope fuel { p with place := p.place.entry key } rest k) now events := by
  rw [graft_steps pt ordinal prm src act scope fuel p s rest k l r args kids bytes]
  exact Operand.execRow_graft atom

end KeyFormation

/-- A test each of whose ends that is no verdict has a reason `out` admits is
stuck for such a reason, or at a read that is not defined, whose reason is
none of the rows' own. -/
theorem TestEnds.stuck {out : String → Prop} {test : Test} (h : TestEnds out test) :
    ∀ {holding : List ObjId} {s : Store} {acc : List Access} {why : String},
      evalTest holding test s acc = .error why → out why ∨ OthersReason why := by
  induction h with
  | read p k _ ih =>
    intro holding s acc why stuck
    unfold evalTest at stuck
    simp only at stuck
    split at stuck
    · cases stuck
      exact .inr (by decide +kernel)
    · exact ih _ stuck
    · cases stuck
      exact .inr (by decide +kernel)
  | outside why hw =>
    intro holding s acc why' stuck
    unfold evalTest at stuck
    cases stuck
    exact .inl hw
  | result b =>
    intro holding s acc why stuck
    unfold evalTest at stuck
    cases stuck

/-- The points a code's rows lead to are the same whatever the entry
receives. -/
theorem Arrives.of_started {b : Started SiteCode} {pt : SourcePt} (h : Arrives b pt) : Arrives b.code pt := by
  induction h with
  | entry => exact .entry
  | next pt act ctl n _ ends mem ih => exact .next pt act ctl n ih ends mem

/-- GRAM rules: no strand of an execution of a formed source's code is stuck
for a reason of a row's form, whatever the entry receives. -/
theorem formStopsExcluded (formed : FormedRowsEnd) {b : Started SiteCode} (env : Env)
    (source : SourceFormed b.code.base.params b.code.base.source)
    (sites : SitesFormed b.code) (permitted : SitesPermitted b.code) : StopsExcluded b env .form := by
  intro m s why reach stuck owner
  have own : ¬ OthersReason why := fun h => h.2 owner
  obtain ⟨x, f, fs, _, _, _, _, _, placed, row | ⟨o, hd, seen, next, _, _, _, may, test⟩⟩ := stops_at reach stuck own
  · rcases (formed b.code f.point f.act source sites permitted placed.of_started).1.stuck row.2 with h | h
    · exact h owner
    · rw [owner] at h
      cases h
  · rcases ((formed b.code f.point f.act source sites permitted placed.of_started).2 o hd next _ may).stuck test with h | h
    · exact h owner
    · exact own h

/-! ## Rows whose reads give what their walks take -/

section
variable {T P : Type} {tc : TypeCells T}

/-- A row that goes on by the kinds of a tape, whose reads give them, is
stuck for no reason of chapter 6's. -/
theorem Goes.stuck {tape : Tape T} {row : Row P} (goes : Goes tc tape row) :
    ∀ {reach : StrandReach} {s : Store} {acc : List RowEvent} {why : String}, RowAnswers tc reach row tape s →
      execRow reach row s acc = .stuck why → stuckOwner why ≠ some .typing := by
  induction goes with
  | read κ tape p k _ ih =>
    intro reach s acc why ans stuck
    unfold RowAnswers at ans
    unfold execRow at stuck
    simp only at stuck
    split at stuck
    · rename_i h defined got
      obtain ⟨admits, rest⟩ := ans h defined got
      exact ih h admits rest stuck
    · cases stuck
      decide +kernel
  | consume κ tape p k _ ih =>
    intro reach s acc why ans stuck
    unfold RowAnswers at ans
    unfold execRow at stuck
    simp only at stuck
    split at stuck
    · rename_i h s' defined got put
      obtain ⟨admits, rest⟩ := ans h s' defined got put
      exact ih h admits rest stuck
    · cases stuck
      decide +kernel
  | write tape p v n _ ih =>
    intro reach s acc why ans stuck
    unfold RowAnswers at ans
    unfold execRow at stuck
    simp only at stuck
    split at stuck
    · rename_i s' defined put
      exact ih (ans s' defined put) stuck
    · cases stuck
      decide +kernel
  | outside tape why hw =>
    intro reach s acc why' _ stuck
    unfold execRow at stuck
    cases stuck
    exact hw
  | finish tape ctl =>
    intro reach s acc why _ stuck
    unfold execRow at stuck
    cases stuck

theorem TestGoes.stuck {tape : Tape T} {test : Test} (goes : TestGoes tc tape test) :
    ∀ {holding : List ObjId} {s : Store} {acc : List Access} {why : String},
      TestAnswers tc holding test tape s → evalTest holding test s acc = .error why →
      stuckOwner why ≠ some .typing := by
  induction goes with
  | read κ tape p k _ ih =>
    intro holding s acc why ans stuck
    unfold TestAnswers at ans
    unfold evalTest at stuck
    simp only at stuck
    split at stuck
    · cases stuck
      decide +kernel
    · rename_i h defined got other
      obtain ⟨admits, rest⟩ := ans h (fun w eq => other w eq) defined got
      exact ih h admits rest stuck
    · cases stuck
      decide +kernel
  | outside tape why hw =>
    intro holding s acc why' _ stuck
    unfold evalTest at stuck
    cases stuck
    exact hw
  | result tape b =>
    intro holding s acc why _ stuck
    unfold evalTest at stuck
    cases stuck

/-- An evaluation that hands on an admitted value by the kinds of a tape,
whose reads give them, hands on such a value, the same to every continuation,
or is stuck, whatever its continuation. -/
theorem Hands.passes {α : Type} {ok : α → Prop} {tape : Tape T} {ev : (α → Row P) → Row P}
    (hands : Hands tc ok tape ev) (k₀ : α → Row P) :
    ∀ {reach : StrandReach} {s : Store} {acc : List RowEvent}, RowAnswers tc reach (ev k₀) tape s →
      (∃ a, ok a ∧ ∃ middle events, ∀ k, execRow reach (ev k) s acc = execRow reach (k a) middle events) ∨
      ∃ why, ∀ k, execRow reach (ev k) s acc = .stuck why := by
  induction hands with
  | here tape a good =>
    intro reach s acc _
    exact .inl ⟨a, good, s, acc, fun _ => rfl⟩
  | read κ tape p ev _ ih =>
    intro reach s acc ans
    have ans : RowAnswers tc reach (.read p fun h => ev h k₀) (κ :: tape) s := ans
    unfold RowAnswers at ans
    cases defined : Access.defined { kind := .read, place := p.redirectBy reach.redirect } s reach.holding with
    | false =>
      exact .inr ⟨"a read of a place that does not exist, holds no value or does not admit it",
        fun k => by simp only [execRow, defined]⟩
    | true =>
      cases got : s.get? (p.redirectBy reach.redirect) with
      | none => exact .inr ⟨"a read of a place that does not exist, holds no value or does not admit it",
        fun k => by simp only [execRow, defined, got]⟩
      | some h =>
        obtain ⟨admits, rest⟩ := ans h defined got
        have run : ∀ k, execRow reach (.read p fun h => ev h k) s acc = execRow reach (ev h k) s
            (acc ++ [.access { kind := .read, place := p.redirectBy reach.redirect } none]) := fun k => by
          simp only [execRow, defined, got]
        rcases ih h admits rest with ⟨a, good, middle, events, eq⟩ | ⟨why, eq⟩
        · exact .inl ⟨a, good, middle, events, fun k => (run k).trans (eq k)⟩
        · exact .inr ⟨why, fun k => (run k).trans (eq k)⟩
  | @consume κ tape p mark ev _ ih =>
    intro reach s acc ans
    have ans : RowAnswers tc reach (.consume p (fun h => ev h k₀) mark) (κ :: tape) s := ans
    unfold RowAnswers at ans
    cases defined : Access.defined
        { kind := .consume, place := p.redirectBy reach.redirect, updateTarget := mark } s reach.writeHolding with
    | false =>
      exact .inr ⟨"a consumption of a place that does not exist, holds no value or does not admit it",
        fun k => by simp only [execRow, defined]⟩
    | true =>
      cases got : s.get? (p.redirectBy reach.redirect) with
      | none => exact .inr ⟨"a consumption of a place that does not exist, holds no value or does not admit it",
        fun k => by simp only [execRow, defined, got]⟩
      | some h =>
        cases put : s.put (p.redirectBy reach.redirect) none with
        | none => exact .inr ⟨"a consumption of a place that does not exist, holds no value or does not admit it",
        fun k => by simp only [execRow, defined, got, put]⟩
        | some s' =>
          obtain ⟨admits, rest⟩ := ans h s' defined got put
          have run : ∀ k, execRow reach (.consume p (fun h => ev h k) mark) s acc = execRow reach (ev h k) s'
              (acc ++ [.access { kind := .consume, place := p.redirectBy reach.redirect, updateTarget := mark }
                (if mark then some h else none)]) := fun k => by
            simp only [execRow, defined, got, put]
          rcases ih h admits rest with ⟨a, good, middle, events, eq⟩ | ⟨why, eq⟩
          · exact .inl ⟨a, good, middle, events, fun k => (run k).trans (eq k)⟩
          · exact .inr ⟨why, fun k => (run k).trans (eq k)⟩
  | write tape p v ev _ ih =>
    intro reach s acc ans
    have ans : RowAnswers tc reach (.write p v (ev k₀)) tape s := ans
    unfold RowAnswers at ans
    cases defined : Access.defined { kind := .write, place := p.redirectBy reach.redirect } s
        reach.writeHolding with
    | false =>
      exact .inr ⟨whyWriteUndefined,
        fun k => by simp only [execRow, defined]⟩
    | true =>
      cases put : s.put (p.redirectBy reach.redirect) (some v) with
      | none => exact .inr ⟨whyWriteUndefined,
        fun k => by simp only [execRow, defined, put]⟩
      | some s' =>
        have run : ∀ k, execRow reach (.write p v (ev k)) s acc = execRow reach (ev k) s'
            (acc ++ RowEvent.ofWrite { kind := .write, place := p.redirectBy reach.redirect }
              (p.redirectBy reach.redirect) v) := fun k => by
          simp only [execRow, defined, put]
        rcases ih (ans s' defined put) with ⟨a, good, middle, events, eq⟩ | ⟨why, eq⟩
        · exact .inl ⟨a, good, middle, events, fun k => (run k).trans (eq k)⟩
        · exact .inr ⟨why, fun k => (run k).trans (eq k)⟩
  | outside tape why _ =>
    intro reach s acc _
    exact .inr ⟨why, fun _ => rfl⟩

/-- An evaluation that reaches a continuation each of whose rows finishes has
no other ends. -/
theorem ReachesWith.ends {α : Type} {ok : α → Prop} {k : α → Row P} {out : String → Prop} {row : Row P}
    (h : ReachesWith ok k out row) (finishes : ∀ a, RowEnds (fun _ => True) out (k a)) :
    RowEnds (fun _ => True) out row := by
  induction h with
  | here a _ => exact finishes a
  | read p j _ ih => exact .read p j ih
  | consume p j _ ih => exact .consume p j ih
  | write p v n _ ih => exact .write p v n ih
  | claim p u j _ ih => exact .claim p u j ih
  | outside why hw => exact .outside why hw

/-- An evaluation stuck whatever its continuation is stuck for no reason of
chapter 9's. -/
theorem Evaluates.stuck {α : Type} {ok : α → Prop} {ev : (α → Row P) → Row P} (h : Evaluates ok ev)
    {reach : StrandReach} {s : Store} {acc : List RowEvent} {why : String}
    (stuck : ∀ k, execRow reach (ev k) s acc = .stuck why) : ¬ L6Stuck why :=
  ((h fun _ => .finish (.ret [])).ends fun _ => .finish _ True.intro).stuck (stuck _) |>.elim id ownership_not_l6

end

/-! ## Executions of typed rows -/

section
variable {T K : Type} [DecidableEq T] {x : SourceTypes T} {b : Started SiteCode} {env : Env} {tc : TypeCells T}
  {pr : Nat → Nat → Query T → Bool} {bodies : OwnProgram T} {nodeOf : SourcePt → Option (Nat × Nat)}
  {fns : Prog T K} {site : SourcePt → Option (String × Nat)}

/-- The empty row needs no tape. A handback reads a declared reference
for each name before deciding whether to write it back. -/
def HandBackReads {T P : Type} [DecidableEq T] (tc : TypeCells T) (bodies : OwnProgram T)
    (runs : Nat → String → Option Bool) (r : StrandReach) (own : ActId) (t : Store) (row : Row P) : Prop :=
  row = .finish (.ret []) ∨
    ∃ owner n ns u es fn b, row = Row.handBackEach own owner (n :: ns) ∧
      r.redirect = [] ∧ HandBack.Steps own owner r (n :: ns) t [] u es ∧
      bodies[fn]? = some b ∧
      (∀ x ∈ n :: ns, ∃ ty, b.decl? x = some (ty, .ref)) ∧
      RowAnswers tc r row ((n :: ns).map (bindingKind b (runs fn))) t

/-- A running frame gives its row reads or a non-dispatching return.
Atomic guards retain the same read obligations. -/
def ReadsWithReturns {T K : Type} [DecidableEq T] (c : Started SiteCode) (env : Env) (tc : TypeCells T)
    (pr : Nat → Nat → Query T → Bool) (bodies : OwnProgram T) (nodeOf : SourcePt → Option (Nat × Nat))
    (types : SourceTypes T) (prog : Prog T K) (whereAt : SourcePt → Option (String × Nat)) : Prop :=
  ∃ (val : Machine SourcePt → Frame SourcePt → Valuation) (origins : KeyOrigins), (∀ (m : Machine SourcePt) (s : StrandId) (x : Strand SourcePt) (f : Frame SourcePt) (fs : List (Frame SourcePt)),
    Reaches c env (Machine.start c) m → m.ended = none → m.strand? s = some x → x.completed = false → x.pending = [] →
    x.frames = f :: fs →
    (x.mode = .run → (∃ fn j cx a node, nodeOf f.point = some (fn, j) ∧
      nodeAt? tc bodies pr fn j = some (cx, a, node) ∧
      RowAnswers tc x.reach (Code.rowAt c f.point f.act) (nodeTape (keyWidths (val m f)).key cx (types.runs fn) a node) m.store) ∨
      (nodeOf f.point = none ∧ HandBackReads tc bodies types.runs x.reach f.act m.store (Code.rowAt c f.point f.act) ∧
        ∀ fn i (g : Fn T K) (body : BodyView T), whereAt f.point = some (fn, i) → prog.fn? fn = some g → g.body = some body →
          i ≠ body.normalExit → i ≠ body.returnSink → operandType (body.node i) = none)) ∧
    ∀ o h seen next, x.mode = .atomic o h seen next → h.words.length ≤ seen.length →
      (h.held o).any (fun i => m.strands.any fun y => y.id != x.id && y.holding.contains i) = false →
      ∃ fn j cx a node, nodeOf f.point = some (fn, j) ∧ nodeAt? tc bodies pr fn j = some (cx, a, node) ∧
        node.beginsAtomic = true ∧ TestAnswers tc (h.held o) (h.test (seen.map (·.1))) (guardTape (keyWidths (val m f)).key cx (types.runs fn) a node) m.store) ∧
    KeysFollowTheirNode c env tc pr bodies nodeOf types val origins

theorem ReadsTyped.withReturns {runs : SourceTypes T} (h : ReadsTyped b env tc pr bodies nodeOf runs) :
    ReadsWithReturns b env tc pr bodies nodeOf runs fns site := by
  obtain ⟨val, origins, h, keys⟩ := h
  refine ⟨val, origins, ?_, keys⟩
  intro m s st f fs reach live lookup active pending frames
  have atFrame := h m s st f fs reach live lookup active pending frames
  exact ⟨fun run => .inl (atFrame.1 run), atFrame.2⟩

/-- TYPE rules: no strand of an execution of a typed source's code is stuck
for a reason of chapter 6's, whatever the entry receives. -/
theorem typingStopsWithReturns (rows : TypedRowsEnd) (typed : SourceTyped x b.code tc pr bodies nodeOf fns site)
    (reads : ReadsWithReturns b env tc pr bodies nodeOf x fns site) : StopsExcluded b env .typing := by
  intro m s why reach stuck owner
  have own : ¬ OthersReason why := fun h => h.1 owner
  obtain ⟨y, f, fs, running, look, live, none', frames, _, ends⟩ := stops_at reach stuck own
  obtain ⟨_, _, reads, keys⟩ := reads
  obtain ⟨row, guard⟩ := reads m s y f fs reach running look live none' frames
  rcases ends with ⟨run, exec⟩ | ⟨o, hd, seen, next, waits, all, others, may, test⟩
  · rcases row run with ⟨fn, j, c, a, node, at_, found, answers⟩ | ⟨_, empty, _⟩
    · have aligned := ((keys m s y f fs fn j c a node reach running look live none' frames at_ found).1 run).1
      exact (rows T x tc b.code f.point f.act _ typed.sound typed.tables).1
        (typed.rows f.point f.act fn j c a node at_ found) _ _ _ _ aligned.expansion answers _ _ exec owner
    · rcases empty with empty | ⟨owner, n, ns, u, es, fn, b, rowEq, plain, steps, _⟩
      · rw [empty] at exec
        cases exec
      · rw [rowEq, HandBack.Steps.run plain steps] at exec
        cases exec
  · obtain ⟨fn, j, c, a, node, at_, found, begins, answers⟩ := guard o hd seen next waits all others
    have aligned := (keys m s y f fs fn j c a node reach running look live none' frames at_ found).2
      o hd seen next waits all others
    exact (rows T x tc b.code f.point f.act _ typed.sound typed.tables).2.1
      (typed.guards f.point fn j c a node at_ found begins) o hd next _ may _ _ _
      aligned.expansion answers _ _ test owner

theorem typingStopsExcluded (rows : TypedRowsEnd) (typed : SourceTyped x b.code tc pr bodies nodeOf fns site)
    (reads : ReadsTyped b env tc pr bodies nodeOf x) : StopsExcluded b env .typing :=
  typingStopsWithReturns rows typed reads.withReturns

omit [DecidableEq T] in
/-- The operand a row dispatches on is of a value kind only where it is an
owned value of the type. -/
theorem Kind.admits_value {t : T} {h : Held} (admits : (Kind.value t).admits tc h) :
    ∃ v, h = .owned v ∧ fitsTy tc t v = true := by
  cases h with
  | owned v => exact ⟨v, rfl, admits⟩
  | ref => exact admits.elim
  | range => exact admits.elim

/-- TYPE rules: the value a match or a forwarding construct dispatches on is
of its operand's type, where the code realizes chapter 9's nodes. -/
theorem valuesWithReturns {r : Realization T SourcePt} (rows : TypedRowsEnd)
    (typed : SourceTyped x b.code tc pr bodies nodeOf fns r.site)
    (reads : ReadsWithReturns b env tc pr bodies nodeOf x fns r.site) (realizes : RealizesCalls b env fns r)
    (operand : r.operand = sourceOperand b.code) : ValuesWellTyped tc b fns r env := by
  intro m s st fr fn i f body t reach running look live none' run head at_ named hasBody notExit notSink dispatches
  obtain ⟨fs, frames⟩ : ∃ fs, st.frames = fr :: fs := by
    cases hf : st.frames with
    | nil => rw [hf] at head; cases head
    | cons g fs => rw [hf] at head; cases head; exact ⟨fs, rfl⟩
  obtain ⟨_, _, reads, keys⟩ := reads
  obtain ⟨n, j, c, a, node, there, found, answers⟩ :=
    ((reads m s st fr fs reach running look live none' frames).1 run).resolve_right (by
      rintro ⟨_, _, noOperand⟩
      rw [noOperand fn i f body at_ named hasBody notExit notSink] at dispatches
      cases dispatches)
  have walked := typed.operands fr.point n j c a node fn i f body t there found at_ named hasBody notExit
    notSink dispatches
  have hands := (rows T x tc b.code fr.point fr.act _ typed.sound typed.tables).2.2 (.value t) walked
  have node' := realizes.1 fr.point fr.act fn i f body at_ named hasBody
  have both : ∃ k₀, Code.rowAt b fr.point fr.act = r.operand fr.point fr.act k₀ ∧
      ∀ why, (∀ k, execRow st.reach (r.operand fr.point fr.act k) m.store [] = .stuck why) → ¬ L6Stuck why := by
    unfold NodeRealized at node'
    simp only [notExit, notSink, ↓reduceIte] at node'
    cases shape : body.node i with
    | matchOn t' arms hasElse =>
      rw [shape] at node'
      obtain ⟨sel, eq, evaluates, _⟩ := node'
      exact ⟨sel, eq, fun why stuck => evaluates.stuck stuck⟩
    | propagate g t' =>
      rw [shape] at node'
      obtain ⟨onOk, onErr, eq, evaluates, _⟩ := node'
      exact ⟨_, eq, fun why stuck => evaluates.stuck fun k => stuck fun x => k x.2⟩
    | call => rw [shape] at dispatches; cases dispatches
    | ret => rw [shape] at dispatches; cases dispatches
    | tail => rw [shape] at dispatches; cases dispatches
    | other => rw [shape] at dispatches; cases dispatches
  obtain ⟨k₀, eq, excluded⟩ := both
  rw [operand] at eq
  have aligned := ((keys m s st fr fs n j c a node reach running look live none' frames there found).1 run).2 k₀ eq
  have expansion := aligned.expansion
  change b.code.rowAt fr.point fr.act = _ at eq
  change RowAnswers tc st.reach (b.code.rowAt fr.point fr.act) _ m.store at answers
  rw [eq] at answers expansion
  rw [operand] at excluded ⊢
  rcases hands k₀ _ _ _ _ expansion answers [] with ⟨⟨q, h⟩, admits, middle, events, passes⟩ | ⟨why, stuck⟩
  · obtain ⟨v, rfl, fits⟩ := Kind.admits_value admits
    exact .inl ⟨q, v, ⟨middle, events, passes⟩, fits⟩
  · exact .inr ⟨why, excluded why stuck, stuck⟩

theorem valuesWellTyped_of {r : Realization T SourcePt} (rows : TypedRowsEnd)
    (typed : SourceTyped x b.code tc pr bodies nodeOf fns r.site)
    (reads : ReadsTyped b env tc pr bodies nodeOf x) (realizes : RealizesCalls b env fns r)
    (operand : r.operand = sourceOperand b.code) : ValuesWellTyped tc b fns r env :=
  valuesWithReturns rows typed reads.withReturns realizes operand

end

end Kernel
