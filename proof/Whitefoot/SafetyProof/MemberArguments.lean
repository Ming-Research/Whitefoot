module

import all Init.Data.String.Defs
public import Whitefoot.CallProof.Forwarding
public import Whitefoot.CallProof.FrameMoves
public import Whitefoot.ReadyArrivalsProof
public import Whitefoot.DescribeProof.RootTypes.Backed
public import Whitefoot.DescribeProof.RootTypes.Names
public import Whitefoot.DescribeProof.LoopHeader
public import Whitefoot.DescribeProof.MemberFrames
public import Whitefoot.SafetyProof.MemberOldValue
public import Whitefoot.SafetyProof.FirstReturn
public import Whitefoot.DescribeProof.Expressions.Borrows
public import Whitefoot.DescribeProof.Expressions.Operations
public import Whitefoot.RowPrefix
public import Whitefoot.SourceRowsProof.Operands

@[expose] public section


namespace Kernel.MemberEntry

/-- Replace the continuation by a control naming the actual operands.
Before reaching it the two rows take the same reads and consumptions. -/
inductive Arguments (k : List Held → Row SourcePt) : Row SourcePt → Row (List Held) → Prop where
  | done (hs) : Arguments k (k hs) (.finish (.goto hs))
  | outside (why) : Arguments k (.outside why) (.outside why)
  | read (p) {f : Held → Row SourcePt} {g : Held → Row (List Held)} (rest : ∀ h, Arguments k (f h) (g h)) :
      Arguments k (.read p f) (.read p g)
  | consume (p) {f : Held → Row SourcePt} {g : Held → Row (List Held)} (mark : Bool) (rest : ∀ h, Arguments k (f h) (g h)) :
      Arguments k (.consume p f mark) (.consume p g mark)

variable {r : StrandReach} {prm : RowParams} {src : Source} {act : ActId}
  {scope : List (String × String)} {fuel : Nat} {args : List Tree}
  {k : List Held → Row SourcePt} {s t : Store} {events : List RowEvent} {why : String}
  {start row : Row SourcePt} {marked : Row (List Held)}

theorem arguments :
    Arguments k (withAtoms prm src act scope fuel args k)
      (withAtoms prm src act scope fuel args (fun hs => Row.finish (.goto hs))) := by
  have rel : OperandRelation (Arguments k) :=
    ⟨Arguments.outside, Arguments.read, Arguments.consume⟩
  exact rel.atoms prm src act scope fuel args _ _ Arguments.done

/-- At any cut retain the matching operand instruction, or the complete
list together with the exact suffix already taken in the continuation. -/
theorem Arguments.cut (same : Arguments k start marked) (path : RowPrefix r start s row t events) :
    (∃ rest, RowPrefix r marked s rest t events ∧ Arguments k row rest) ∨
      ∃ hs u pre suffix, events = pre ++ suffix ∧
        RowPrefix r marked s (.finish (.goto hs)) u pre ∧ RowPrefix r (k hs) u row t suffix := by
  induction path with
  | entry => exact .inl ⟨_, .entry, same⟩
  | @step cur now acc access added next after_ _ move ih =>
    rcases ih with ⟨rest,before,matchRow⟩ | ⟨hs,u,pre,suffix,rfl,before,afterCut⟩
    · cases matchRow with
      | done hs =>
        exact .inr ⟨hs,now,acc,added,rfl,before,by
          simpa only [List.nil_append] using (RowPrefix.step .entry move)⟩
      | outside => cases move
      | @read p f g tail =>
        cases move with
        | read ha hd hg => exact .inl ⟨_, before.step (.read (k := g) ha hd hg), tail _⟩
      | @consume p f g mark tail =>
        cases move with
        | consume ha hd hg hp => exact .inl ⟨_, before.step (.consume (k := g) ha hd hg hp), tail _⟩
    · exact .inr ⟨hs,u,pre,suffix ++ added,List.append_assoc _ _ _,before,afterCut.step move⟩

theorem Arguments.outsideCut (same : Arguments k start marked)
    (path : RowPrefix r start s (.outside why) t events) :
    RowPrefix r marked s (.outside why) t events ∨
      ∃ hs u pre rest, events = pre ++ rest ∧
        RowPrefix r marked s (.finish (.goto hs)) u pre ∧
        RowPrefix r (k hs) u (.outside why) t rest := by
  rcases same.cut path with ⟨rest,atRest,rel⟩ | complete
  · generalize eq : Row.outside (P := SourcePt) why = stopped at rel
    cases rel with
    | done hs => exact .inr ⟨hs,t,events,[],(List.append_nil _).symm,atRest,by rw [← eq]; exact .entry⟩
    | outside => cases eq; exact .inl atRest
    | read | consume => contradiction
  · exact .inr complete

theorem argumentsOutside
    (path : RowPrefix r (withAtoms prm src act scope fuel args k) s (.outside why) t events) :
    let marked := withAtoms prm src act scope fuel args (fun hs => Row.finish (.goto hs))
    RowPrefix r marked s (.outside why) t events ∨
      ∃ hs u pre rest, events = pre ++ rest ∧
        RowPrefix r marked s (.finish (.goto hs)) u pre ∧
        RowPrefix r (k hs) u (.outside why) t rest :=
  arguments.outsideCut path

/-- Relocate only the operand accesses. The marker records the values
passed to the original continuation before the member relocates its row. -/
def argumentHomes (w : MemberAt) (own : ActId) : Row (List Held) → Row (List Held)
  | .read p k => .read (w.place own p) fun h => argumentHomes w own (k h)
  | .consume p k mark => .consume (w.place own p) (fun h => argumentHomes w own (k h)) mark
  | row => row

theorem Arguments.member (same : Arguments k start marked) (w : MemberAt) (own : ActId) :
    Arguments (fun hs => w.row own (k hs)) (w.row own start) (argumentHomes w own marked) := by
  induction same with
  | done hs => exact .done hs
  | outside why => exact .outside why
  | read p _ ih => exact .read (w.place own p) ih
  | consume p mark _ ih => exact .consume (w.place own p) mark ih

#print axioms Arguments.cut
#print axioms argumentsOutside
#print axioms Arguments.member

end Kernel.MemberEntry

namespace Kernel.MemberEntry
open DescribeProof

/-- Use the operation decomposition shared by infix, truth and call
expressions. Relocating accesses does not change the operation key or
the order in which its argument values reach the continuation. -/
theorem operationOutside {r : StrandReach} {prm : RowParams} {src : Source} {act own : ActId}
    {scope : List (String × String)} {fuel : Nat} {args : List Tree} {w : MemberAt}
    {name : String} {targs : List String} {k : Held → Row SourcePt}
    {s t : Store} {events : List RowEvent} {why : String}
    (path : RowPrefix r (w.row own (withAtoms prm src act scope fuel args
      (fun hs => operated prm name targs hs k))) s (.outside why) t events) :
    let marked := argumentHomes w own
      (withAtoms prm src act scope fuel args (fun hs => Row.finish (.goto hs)))
    (∀ hs u pre, RowPrefix r marked s (.finish (.goto hs)) u pre →
      ∃ vs v, ownedAll hs = some vs ∧ prm.operation name targs vs = .ok v) →
    RowPrefix r marked s (.outside why) t events ∨
      ∃ hs u pre rest vs v, events = pre ++ rest ∧
        RowPrefix r marked s (.finish (.goto hs)) u pre ∧
        ownedAll hs = some vs ∧ prm.operation name targs vs = .ok v ∧
        RowPrefix r (w.row own (k (.owned v))) u (.outside why) t rest := by
  intro marked domain
  rcases (arguments.member w own).outsideCut path with before | ⟨hs,u,pre,rest,eq,cut,after⟩
  · exact .inl before
  obtain ⟨vs,v,owned,computed⟩ := domain hs u pre cut
  have result : operated prm name targs hs k = k (.owned v) := by
    simp only [operated, owned, computed, fromResult]
  rw [result] at after
  exact .inr ⟨hs,u,pre,rest,vs,v,eq,cut,owned,computed,after⟩

/-- Domain evidence is requested only at the actual cut and in source
operand order. A later failure must belong to the continuation. -/
theorem infixOutside {r : StrandReach} {prm : RowParams} {src : Source} {act own : ActId}
    {scope : List (String × String)} {fuel : Nat} {e a op b : Tree} {w : MemberAt}
    {k : Held → Row SourcePt} {s t : Store} {events : List RowEvent} {why : String}
    (kids : e.kids = [a, .node "infix_tail" [op,b]])
    (path : RowPrefix r (w.row own (withExpr prm src act scope fuel e k)) s (.outside why) t events) :
    let marked := argumentHomes w own
      (withAtoms prm src act scope fuel [a,b] (fun hs => Row.finish (.goto hs)))
    let name := String.join (op.tokens.map (·.text))
    (∀ hs u pre, RowPrefix r marked s (.finish (.goto hs)) u pre →
      ∃ vs v, ownedAll hs = some vs ∧ prm.operation name [] vs = .ok v) →
    RowPrefix r marked s (.outside why) t events ∨
      ∃ hs u pre rest vs v, events = pre ++ rest ∧
        RowPrefix r marked s (.finish (.goto hs)) u pre ∧
        ownedAll hs = some vs ∧ prm.operation name [] vs = .ok v ∧
        RowPrefix r (w.row own (k (.owned v))) u (.outside why) t rest := by
  have shape : withExpr prm src act scope fuel e k = withAtoms prm src act scope fuel [a,b]
      (fun hs => operated prm (String.join (op.tokens.map (·.text))) [] hs k) := by
    unfold withExpr
    rw [kids] <;> rfl
  rw [shape] at path
  exact operationOutside path

/-- Literal operands may expose an operation failure at entry. -/
theorem literalOutside {r : StrandReach} {prm : RowParams} {src : Source} {act : ActId}
    {scope : List (String × String)} {fuel : Nat} {e a op b : Tree} {x y : Tok}
    {k : Held → Row SourcePt} {s : Store} {why : String} {l h : Owned}
    (kids : e.kids = [a, .node "infix_tail" [op,b]])
    (left : a.kids = [.leaf x]) (right : b.kids = [.leaf y])
    (lv : literalValue x = .ok l) (rv : literalValue y = .ok h)
    (outside : prm.operation (String.join (op.tokens.map (·.text))) [] [l,h] = .error why) :
    RowPrefix r (withExpr prm src act scope (fuel+1) e k) s (.outside why) s [] := by
  simp only [withExpr, kids, withAtoms, withAtom, left, right, lv, rv, ownedAll,
    Option.map_some, outside, fromResult]
  exact .entry

#print axioms operationOutside
#print axioms infixOutside
#print axioms literalOutside

end Kernel.MemberEntry

namespace Kernel.MemberEntry

private theorem finishPrefix {r : StrandReach} {c : Control SourcePt} {s t : Store}
    {events : List RowEvent} {row : Row SourcePt}
    (path : RowPrefix r (.finish c) s row t events) :
    row = .finish c ∧ t = s ∧ events = [] := by
  induction path with
  | entry => exact ⟨rfl,rfl,rfl⟩
  | step _ move ih =>
    rw [ih.1] at move
    cases move

theorem Arguments.control {r : StrandReach} {s t : Store} {events : List RowEvent}
    {k : List Held → Control SourcePt} {start : Row SourcePt} {marked : Row (List Held)}
    {ctl : Control SourcePt} (same : Arguments (fun hs => .finish (k hs)) start marked)
    (path : RowPrefix r start s (.finish ctl) t events) :
    ∃ hs, RowPrefix r marked s (.finish (.goto hs)) t events ∧ ctl = k hs := by
  rcases same.cut path with ⟨rest, before, rel⟩ | ⟨hs,u,pre,suffix,splitEvents,before,afterCut⟩
  · generalize eq : Row.finish ctl = stopped at rel
    cases rel with
    | done hs => exact ⟨hs, before, Row.finish.inj eq⟩
    | outside | read | consume => contradiction
  · obtain ⟨eq, stores, empty⟩ := finishPrefix afterCut
    rw [splitEvents, empty, List.append_nil, stores]
    exact ⟨hs, before, Row.finish.inj eq⟩

/-- Keep the argument values and their binding order at a member call,
including the entry aliases of references. -/
theorem memberCallCut {r : StrandReach} {prm : RowParams} {src : Source} {act own : ActId}
    {scope : List (String × String)} {fuel : Nat} {ck : List Tree} {g : SourceFn}
    {s t : Store} {events : List RowEvent} {w : MemberAt} {resume : SourcePt}
    {mk : SourcePt → List Passed → SourcePt} {dests : List Place} {ctl : Control SourcePt}
    (path : RowPrefix r (w.row own (callRow mk prm src act scope fuel g (namedArgs g ck)
      dests (some resume))) s (.finish ctl) t events) :
    let args := namedArgs g ck
    ∃ hs, RowPrefix r (argumentHomes w own (withAtoms prm src act scope fuel (args.map (·.2))
      (fun values => Row.finish (.goto values)))) s (.finish (.goto hs)) t events ∧
      ctl = .call (mk (entryWith g).1 (entryWith g).2)
        (w.args own (boundArgs g.refParams ((args.map (·.1)).zip hs)))
        (dests.map (w.place own)) (w.next resume) := by
  let args := namedArgs g ck
  let bind := fun hs : List Held => boundArgs g.refParams ((args.map (·.1)).zip hs)
  unfold callRow withArgs at path
  cases entry : entryWith g with
  | mk point passed =>
    rw [entry] at path
    let k := fun hs : List Held => Row.finish (P := SourcePt)
      (.call (mk point passed) (bind hs) dests resume)
    have same := (arguments (prm := prm) (src := src) (act := act) (scope := scope)
      (fuel := fuel) (args := args.map (·.2)) (k := k)).member w own
    exact Arguments.control (k := fun hs => .call (mk point passed) (w.args own (bind hs))
      (dests.map (w.place own)) (w.next resume)) same path

#print axioms memberCallCut

end Kernel.MemberEntry

namespace Kernel.MemberEntry

theorem finishesAtCut {P : Type} {Q : Control P → Prop} {r : StrandReach}
    {start row : Row P} {s t : Store} {events : List RowEvent}
    (all : RowFinishes Q start) (path : RowPrefix r start s row t events) :
    RowFinishes Q row := by
  induction path with
  | entry => exact all
  | step _ move ih =>
    cases move with
    | read => cases ih with | read _ _ h => exact h _
    | consume => cases ih with | consume _ _ h => exact h _
    | write => cases ih with | write _ _ _ h => exact h
    | claim => cases ih with | claim _ _ _ h => exact h _

private theorem homesFinish {Q : Control (List Held) → Prop} {row : Row (List Held)}
    (w : MemberAt) (own : ActId) (all : RowFinishes Q row) :
    RowFinishes Q (argumentHomes w own row) := by
  induction all with
  | read p _ _ ih => exact .read (w.place own p) _ ih
  | consume p _ _ ih => exact .consume (w.place own p) _ ih
  | write p v n h _ => exact .write p v n h
  | claim p u k h _ => exact .claim p u k h
  | outside why => exact .outside why
  | finish ctl h => exact .finish ctl h

/-- The continuation can use the selected argument regardless of how
many events the preceding and following operands generate. -/
private theorem atArgument {prm : RowParams} {src : Source} {own : ActId}
    {scope : List (String × String)} {fuel j : Nat} {args : List Tree}
    {a : Tree} {v : Held} {k : List Held → Row (List Held)}
    {Q : Control (List Held) → Prop} (arg : args[j]? = some a)
    (pureArg : ∀ f : Held → Row (List Held), withAtom prm src own scope fuel a f = f v)
    (done : ∀ hs : List Held, hs[j]? = some v → RowFinishes Q (k hs)) :
    RowFinishes Q (withAtoms prm src own scope fuel args k) := by
  induction args generalizing j k with
  | nil => simp at arg
  | cons b rest ih =>
    rw [withAtoms]
    cases j with
    | zero =>
      have eq : b = a := Option.some.inj arg
      subst b
      rw [pureArg]
      exact RowFinishes.of_withAtoms (fun hs => done (v :: hs) rfl)
    | succ j =>
      apply RowFinishes.of_withAtom
      intro h
      exact ih (j := j) (k := fun hs => k (h :: hs)) arg (fun hs got => done (h :: hs) got)

/-- An argument after earlier reads or consumptions retains its own
index when the member relocates the reference and adds entry aliases. -/
theorem borrowedArgument {c : MemberCtx} {p : SPos} {r : StrandReach} {own : ActId}
    {fuel j : Nat} {ck : List Tree} {g : SourceFn} {param root : String}
    {s t : Store} {events : List RowEvent} {w : MemberAt} {resume : SourcePt}
    {mk : SourcePt → List Passed → SourcePt} {dests : List Place} {ctl : Control SourcePt}
    {a op : Tree} {token : Tok}
    (arg : (namedArgs g ck)[j]? = some (param,a))
    (borrow : a.kids = [.node "borrow_expr" [op, .node "place" [.node "pbase" [.leaf token]]]])
    (scope : List.lookup token.text (scopeAt c.f p) = some root)
    (path : RowPrefix r (w.row own (callRow mk c.prm c.src own (scopeAt c.f p) (fuel+3)
      g (namedArgs g ck) dests (some resume))) s (.finish ctl) t events) :
    (∀ entry, c.referredPlaces p entry a =
      [some {place := ⟨.binding root, []⟩, ty := c.tys.lookup root}]) ∧
    ∃ bindings, ctl = .call (mk (entryWith g).1 (entryWith g).2) bindings
      (dests.map (w.place own)) (w.next resume) ∧
      bindings[j]? = some (param, .ref (Place.binding (w.home own root) root) []) := by
  constructor
  · intro entry
    rw [MemberCtx.referredPlaces, borrow]
    simp [MemberCtx.placesAt, through?, FnReads.readFrom, Tree.kids, scope]
  obtain ⟨hs, evaluated, control⟩ := memberCallCut path
  let v := Held.ref (Place.binding own root) []
  let Q : Control (List Held) → Prop := fun
    | .goto values => values[j]? = some v
    | _ => False
  have selected : ((namedArgs g ck).map (·.2))[j]? = some a := by
    simp [List.getElem?_map, arg]
  have pureArg : ∀ f : Held → Row (List Held),
      withAtom c.prm c.src own (scopeAt c.f p) (fuel+3) a f = f v := by
    intro f
    rw [DescribeProof.withAtom_borrow (prm := c.prm) (source := c.src) (fuel := fuel+2)
      borrow rfl rfl rfl (by intro b; exact fun h => nomatch h)]
    simp only [withPlace, Tree.kids, scope, withSteps, KeyedPlace.borrowed, v]
  have all := atArgument (Q := Q) (k := fun values => .finish (.goto values))
    selected pureArg (fun _ got => .finish _ got)
  have got : hs[j]? = some v := by
    cases finishesAtCut (homesFinish w own all) evaluated with
    | finish _ ok => exact ok
  have pair : (((namedArgs g ck).map (·.1)).zip hs)[j]? = some (param,v) :=
    List.getElem?_zip_eq_some.mpr ⟨by simp [List.getElem?_map, arg], got⟩
  refine ⟨_, control, ?_⟩
  rw [MemberAt.args, List.getElem?_map, boundArgs,
    List.getElem?_append_left (List.getElem?_eq_some_iff.mp pair).1, pair]
  simp [v, MemberAt.held, MemberAt.place, Place.binding]

#print axioms borrowedArgument

end Kernel.MemberEntry

namespace Kernel.MemberEntry

/-- Recover the actual reference for the argument selected by a whole
write in the declaration. The same scoped root determines both the
cell index in the caller's analysis and the relocated reference. -/
theorem borrowedCellWrite {c : MemberCtx} {p : SPos} {r : StrandReach} {own : ActId}
    {fuel i depth : Nat} {ck : List Tree} {g : SourceFn} {name root : String}
    {s t : Store} {events : List RowEvent} {w : MemberAt} {resume : SourcePt}
    {mk : SourcePt → List Passed → SourcePt} {dests : List Place} {ctl : Control SourcePt}
    {a op : Tree} {token : Tok}
    {n d : Tree} {e : EffectEntry} {entry : Bool}
    (stmt : c.stmt? p = some n)
    (inside : c.treeAccesses p (depth+1) entry (.node "call" ck) ⊆ c.plainAccesses p n)
    (call : resolveCall c.prm c.src (.node "call" ck) = .function name)
    (fn : c.src.fn? name = some g) (decl : c.src.fnDecl? name = some d)
    (effect : e ∈ rowEntries d) (write : e.writes = true) (whole : e.below = false)
    (arg : (namedArgs g ck).lookup e.param = some a)
    (cell : c.isCell (.binding root) = some i)
    (borrow : a.kids = [.node "borrow_expr" [op, .node "place" [.node "pbase" [.leaf token]]]])
    (scope : List.lookup token.text (scopeAt c.f p) = some root)
    (path : RowPrefix r (w.row own (callRow mk c.prm c.src own (scopeAt c.f p) (fuel+3)
      g (namedArgs g ck) dests (some resume))) s (.finish ctl) t events) :
    c.writesCell i p = true ∧
    ∃ (j : Nat) (bindings : List (String × Held)), (namedArgs g ck)[j]? = some (e.param,a) ∧
      ctl = .call (mk (entryWith g).1 (entryWith g).2) bindings
        (dests.map (w.place own)) (w.next resume) ∧
      bindings[j]? = some (e.param, Held.ref (Place.binding (w.home own root) root) []) := by
  obtain ⟨j, atArg⟩ := List.mem_iff_getElem?.mp (DescribeProof.Opening.mem_of_lookup arg)
  obtain ⟨targets, bindings, control, atBinding⟩ := borrowedArgument atArg borrow scope path
  refine ⟨?_, j, bindings, atArg, control, atBinding⟩
  have passed : c.passes p a = true := by
    rw [MemberCtx.passes, borrow]
    simp [MemberCtx.wholeAt, MemberCtx.placesAt, through?,
      FnReads.readFrom, Tree.kids, scope, cell]
  have referred : some ({place := ⟨.binding root, []⟩, ty := c.tys.lookup root} : ResolvedPlace)
      ∈ c.referredPlaces p entry a := by
    rw [targets entry]
    exact List.mem_cons_self
  exact (passedCellWrite stmt inside call fn decl effect write whole arg passed referred cell).2

#print axioms borrowedCellWrite

end Kernel.MemberEntry

namespace Kernel.MemberEntry
open CallProof

private theorem seenHome (inside : Option MemberAt) (act : ActId) (x : String)
    (names : List String) (mem : x ∈ names) :
    (seenNames inside act names).lookup x = some (homeIn inside act x) := by
  induction names with
  | nil => cases mem
  | cons n names ih =>
    by_cases same : x = n
    · subst n
      simp [seenNames]
    · change List.lookup x ((n, homeIn inside act n) :: seenNames inside act names) = _
      rw [RelSubst.lookup_cons_ne same]
      exact ih ((List.mem_cons.mp mem).resolve_left same)

/-- Statements of a run and independent iterations both take the
starter's home for a seen name that the member does not keep locally. -/
theorem launchedCellHome {code : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
    {p j : Nat} {st child : Strand SourcePt} {g f : Frame SourcePt} {es : Entries}
    {cs : List Cell} {q : SourcePt} {y : StrandId} {k : MemberKey}
    (L : MemberLaunch code env ms p j st g es cs q y k)
    (batch : SourceBatch code (ms j) (ms (j+1)) st g es cs q)
    (lookup : (ms (j+1)).strand? y = some child) (top : child.frames = [f])
    {site : SourceSite} (atSite : code.code.siteAt g.point = some site)
    {w : MemberAt} (inside : f.point.inside = some w)
    {i : Nat} {x : SiteCell} (listed : (site.cells code.code.base.params code.code.base.source)[i]? = some x)
    (seen : x.root ∈ w.seen.map Prod.fst) (shared : w.keeps x.root = false) :
    w.home f.act x.root = homeIn g.point.inside g.act x.root ∧
    child.reached (Place.binding (w.home f.act x.root) x.root) = copyPlace (y,0) i := by
  have table : ∃ names, w.seen = seenNames g.point.inside g.act names := by
    obtain ⟨actual, _, _, _, _, run | loop⟩ := indexedEntry L batch lookup top atSite
    · obtain ⟨pos, _, _, _, made⟩ := run
      obtain ⟨pi, _, ⟨_, _, entry⟩ | entry⟩ := RowReasons.siteMember_entry made
      · have impossible := inside.symm.trans (congrArg SourcePt.inside entry)
        cases impossible
      · have point := inside.symm.trans (congrArg SourcePt.inside entry)
        rw [DescribeProof.MemberStacks.next_inside] at point
        rw [Option.some.inj point]
        exact ⟨namesOutside actual pos pi.here, rfl⟩
    · obtain ⟨_, _, pi, _, _, _, _, _, _, _, _, _, _, _, entry, _⟩ := loop
      have point := inside.symm.trans (congrArg SourcePt.inside entry)
      rw [DescribeProof.MemberStacks.next_inside] at point
      rw [Option.some.inj point]
      exact ⟨namesOutside actual (site.first ++ [0])
        (pi.header.filter (· != loopBinder pi.stmt site.first)), rfl⟩
  obtain ⟨names, eq⟩ := table
  rw [eq] at seen
  have mem : x.root ∈ names := by simpa [seenNames, List.map_map, Function.comp_def] using seen
  have home : w.home f.act x.root = homeIn g.point.inside g.act x.root := by
    simp [MemberAt.home, shared, eq, seenHome _ _ _ _ mem]
  refine ⟨home, ?_⟩
  rw [home]
  exact (sourceCopy L batch lookup atSite listed).2.2

#print axioms launchedCellHome

end Kernel.MemberEntry

namespace Kernel.MemberEntry

private theorem expressionCall {c : MemberCtx} {p : SPos} {ck : List Tree} {fuel : Nat} :
    c.treeAccesses p fuel true (.node "call" ck) ⊆
      c.treeAccesses p (fuel+1) true (.node "expr" [.node "call" ck]) := by
  intro a mem
  rw [MemberCtx.treeAccesses.eq_def]
  simp [isProofNode, isNested, Tree.prod]
  split
  · exact mem
  · exact List.mem_append_right _ mem

private theorem setCall {c : MemberCtx} {p : SPos} {ck rest : List Tree} {s t : Tree}
    (selected : Tree.node "expr" [.node "call" ck] ∈ rest) :
    ∃ depth, c.treeAccesses p (depth+1) true (.node "call" ck) ⊆
      c.plainAccesses p (.node "set_stmt" (s :: t :: rest)) := by
  let n := Tree.node "set_stmt" (s :: t :: rest)
  obtain ⟨depth, fuel⟩ : ∃ d, (n.tokens.length + 1) * 128 = d + 3 :=
    ⟨(n.tokens.length + 1) * 128 - 3, by omega⟩
  refine ⟨depth, ?_⟩
  intro a mem
  change a ∈ c.treeAccesses p ((n.tokens.length + 1) * 128) true (.node "set_stmt" (s :: t :: rest))
  rw [fuel, MemberCtx.treeAccesses.eq_def]
  apply List.mem_append.mpr
  right
  refine List.mem_flatMap.mpr ⟨_, selected, ?_⟩
  exact expressionCall mem

/-- Use the expression found by the assignment reader. Its access list
uses entry offsets even if the call can change the target's offsets. -/
theorem assignedCallAccesses {c : MemberCtx} {p : SPos} {n : Tree} {target : SRoot} {ck : List Tree}
    (set : n.prod = "set_stmt")
    (rhs : c.assigned? p n = some (target, .node "expr" [.node "call" ck])) :
    ∃ depth, c.treeAccesses p (depth+1) true (.node "call" ck) ⊆ c.plainAccesses p n := by
  cases n with
  | leaf => cases rhs
  | node prod kids =>
    change prod = "set_stmt" at set
    subst prod
    cases kids with
    | nil => cases rhs
    | cons first tail =>
      cases first with
      | node => cases rhs
      | leaf tok =>
        cases tail with
        | nil => cases rhs
        | cons t rest =>
          rw [MemberCtx.assigned?] at rhs
          obtain ⟨e, found, place⟩ := Option.bind_eq_some_iff.mp rhs
          obtain ⟨_, _, eq⟩ := Option.map_eq_some_iff.mp place
          have same := (Prod.mk.inj eq).2
          subst e
          exact setCall (List.mem_of_find?_eq_some found)

#print axioms assignedCallAccesses

end Kernel.MemberEntry

namespace Kernel.MemberEntry
open CallProof

private theorem listedCell {prm : RowParams} {src : Source} {site : SourceSite}
    {i : Nat} {x : SiteCell} (listed : (site.cells prm src)[i]? = some x)
    (caller : SourceFn) (m : SoloMember) :
    (site.ctx prm src caller m).isCell (.binding x.root) = some i := by
  let names := (site.cells prm src).map (·.root)
  have atName : names[i]? = some x.root := by simp [names, listed]
  obtain ⟨lt, same⟩ := List.getElem?_eq_some_iff.mp atName
  change names.findIdx? (· == x.root) = some i
  refine List.findIdx?_eq_some_iff_getElem.mpr ⟨lt, beq_iff_eq.mpr same, fun j earlier => ?_⟩
  intro equal
  exact List.pairwise_iff_getElem.mp (site.cells_distinct prm src) j i _ lt earlier
    ((beq_iff_eq.mp equal).trans same.symm)

/-- Select the actual statement and launch before following the
parameter's binding to the indexed copy. -/
theorem launchedCallWrite {code : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
    {p j : Nat} {st child : Strand SourcePt} {g f : Frame SourcePt} {es : Entries}
    {cs : List Cell} {q : SourcePt} {y : StrandId} {k : MemberKey}
    (L : MemberLaunch code env ms p j st g es cs q y k)
    (batch : SourceBatch code (ms j) (ms (j+1)) st g es cs q)
    (lookup : (ms (j+1)).strand? y = some child) (top : child.frames = [f])
    {site : SourceSite} (atSite : code.code.siteAt g.point = some site)
    {w : MemberAt} (inside : f.point.inside = some w)
    {i : Nat} {x : SiteCell} (listed : (site.cells code.code.base.params code.code.base.source)[i]? = some x)
    (seen : x.root ∈ w.seen.map Prod.fst) (shared : w.keeps x.root = false)
    {caller : SourceFn} (found : code.code.base.source.fn? site.fn = some caller)
    {m : SoloMember} (member : site.solo[if site.form == .run then k.index else 0]? = some m)
    {c : MemberCtx} (ctx : c = site.ctx code.code.base.params code.code.base.source caller m)
    {n d a op : Tree} {target : SRoot} {ck : List Tree} {token : Tok}
    (stmt : c.stmt? f.point.pos = some n) (set : n.prod = "set_stmt")
    (rhs : c.assigned? f.point.pos n = some (target, .node "expr" [.node "call" ck]))
    {name : String} {callee : SourceFn} {e : EffectEntry}
    (call : resolveCall c.prm c.src (.node "call" ck) = .function name)
    (fn : c.src.fn? name = some callee) (decl : c.src.fnDecl? name = some d)
    (effect : e ∈ rowEntries d) (write : e.writes = true) (whole : e.below = false)
    (arg : (namedArgs callee ck).lookup e.param = some a)
    (borrow : a.kids = [.node "borrow_expr" [op, .node "place" [.node "pbase" [.leaf token]]]])
    (scope : List.lookup token.text (scopeAt c.f f.point.pos) = some x.root)
    {fuel : Nat} {resume : SourcePt} {mk : SourcePt → List Passed → SourcePt} {dests : List Place}
    (row : Code.rowAt code f.point f.act = w.row f.act (callRow mk c.prm c.src f.act
      (scopeAt c.f f.point.pos) (fuel+3) callee (namedArgs callee ck) dests (some resume)))
    {t : Store} {events : List RowEvent} {ctl : Control SourcePt}
    (path : RowPrefix child.reach (Code.rowAt code f.point f.act) (ms (j+1)).store (.finish ctl) t events) :
    c.writesCell i f.point.pos = true ∧
    ∃ (idx : Nat) (bindings : List (String × Held)) (dest : Place), (namedArgs callee ck)[idx]? = some (e.param,a) ∧
      ctl = .call (mk (entryWith callee).1 (entryWith callee).2) bindings
        (dests.map (w.place f.act)) (w.next resume) ∧
      bindings[idx]? = some (e.param, Held.ref dest []) ∧ child.reached dest = copyPlace (y,0) i := by
  obtain ⟨actual, selected, actualFn, actualMember, _⟩ := indexedEntry L batch lookup top atSite
  have cell : c.isCell (.binding x.root) = some i := by
    rw [ctx, Option.some.inj (found.symm.trans actualFn),
      Option.some.inj (member.symm.trans actualMember)]
    exact listedCell listed actual selected
  obtain ⟨depth, included⟩ := assignedCallAccesses set rhs
  rw [row] at path
  obtain ⟨writes, idx, bindings, atArg, control, atBinding⟩ :=
    borrowedCellWrite stmt included call fn decl effect write whole arg cell borrow scope path
  exact ⟨writes, idx, bindings, Place.binding (w.home f.act x.root) x.root, atArg,
    control, atBinding, (launchedCellHome L batch lookup top atSite inside listed seen shared).2⟩

#print axioms launchedCallWrite

end Kernel.MemberEntry

namespace Kernel.MemberEntry
open CallProof

private theorem prependScope {xs ys : List (String × String)} (zs : List (String × String))
    (sub : xs ⊆ ys) : zs ++ xs ⊆ zs ++ ys := by
  intro a mem
  exact List.mem_append.mpr ((List.mem_append.mp mem).imp_right (fun h => sub h))

private theorem letsScope (ss : List Tree) (b : SPos) (j i : Nat)
    {xs ys : List (String × String)} (sub : xs ⊆ ys) :
    letsBefore ss b j i xs ⊆ letsBefore ss b j i ys := by
  induction ss generalizing j xs ys with
  | nil => exact sub
  | cons s rest ih =>
    simp only [letsBefore]
    split
    · exact ih _ (prependScope _ sub)
    · exact sub

/-- Captures insert names but do not remove the source binding. Only
membership is preserved here, not a lookup by the spelling of a name. -/
theorem scopeWithCaptures (keep : Tree → SPos → List (String × String)) :
    ∀ (pos : SPos) (ss : List Tree) (b : SPos) (xs ys : List (String × String)),
    xs ⊆ ys → scopeIn (fun _ _ => []) ss b pos xs ⊆ scopeIn keep ss b pos ys
  | [], _, _, _, _, sub => sub
  | [i], ss, b, _, _, sub => letsScope ss b 0 i sub
  | i :: k :: rest, ss, b, xs, ys, sub => by
    have before := letsScope ss b 0 i sub
    simp only [scopeIn]
    split
    · rename_i s _
      have more : letsBefore ss b 0 i xs ⊆ keep s (b ++ [i]) ++ letsBefore ss b 0 i ys :=
        by intro a mem; exact List.mem_append_right _ (before mem)
      split
      · exact scopeWithCaptures keep rest _ _ _ _ (prependScope _ more)
      · exact prependScope _ more
    · exact before

private theorem scopedAtPhase {fn : SourceFn} {pos : SPos} {name root : String}
    (scope : (scopeAt fn pos).lookup name = some root) (phase : Nat) :
    root ∈ scopeOfPoint fn pos phase := by
  apply List.mem_append_right
  unfold rootsBefore
  refine List.mem_map.mpr ⟨(name,root), ?_, rfl⟩
  exact scopeWithCaptures _ pos fn.body [] (fn.params.reverse.map fun p => (p, p)) _ (by intro a h; exact h)
    (DescribeProof.Opening.mem_of_lookup scope)

private theorem scopedHere {fn : SourceFn} {pos : SPos} {pi : PosInfo} {name root : String}
    (info : posInfo fn pos = some pi) (scope : (scopeAt fn pos).lookup name = some root) :
    root ∈ pi.here ∧ root ∈ pi.header := by
  unfold posInfo at info
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp info
  exact ⟨scopedAtPhase scope 0, scopedAtPhase scope 2⟩

private theorem statementNames {fn : SourceFn} {pos : SPos} {pi : PosInfo} {name root : String}
    (info : posInfo fn pos = some pi) (scope : (scopeAt fn pos).lookup name = some root)
    (plain : isReference fn ((fnPositions fn).length + 1) root = false)
    (fnName : String) (outer : Option MemberAt) (act : ActId) (refs : List String) :
    let w := runMember fnName fn outer act pos pi refs
    root ∈ w.seen.map Prod.fst ∧ w.keeps root = false := by
  have visible : root ∈ namesOutside fn pos pi.here :=
    List.mem_append_left _ (List.mem_append_left _ (scopedHere info scope).1)
  have unused : (usedRefs fn [pos]).contains root = false := by
    apply Bool.eq_false_iff.mpr
    intro used
    have mem := List.contains_iff_mem.mp used
    unfold usedRefs at mem
    exact Bool.false_ne_true (plain.symm.trans (Bool.and_eq_true_iff.mp (List.mem_filter.mp mem).2).2)
  have given : (refs.filter (usedRefs fn [pos]).contains).contains root = false := by
    apply Bool.eq_false_iff.mpr
    intro kept
    exact Bool.false_ne_true (unused.symm.trans (List.mem_filter.mp (List.contains_iff_mem.mp kept)).2)
  have bound : (boundRefs fn pos pi.here).contains root = false := by
    apply Bool.eq_false_iff.mpr
    intro kept
    have test := (List.mem_filter.mp (List.contains_iff_mem.mp kept)).2
    exact Bool.false_ne_true (plain.symm.trans (Bool.and_eq_true_iff.mp test).2)
  constructor
  · exact List.mem_map.mpr ⟨(root,homeIn outer act root),
      List.mem_map.mpr ⟨root,visible,rfl⟩,rfl⟩
  · simp only [MemberAt.keeps, runMember, given, bound, Bool.or_self]

theorem statementCellName {code : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
    {p j : Nat} {st child : Strand SourcePt} {g f : Frame SourcePt} {es : Entries}
    {cs : List Cell} {q : SourcePt} {y : StrandId} {k : MemberKey}
    (L : MemberLaunch code env ms p j st g es cs q y k)
    (batch : SourceBatch code (ms j) (ms (j+1)) st g es cs q)
    (lookup : (ms (j+1)).strand? y = some child) (top : child.frames = [f])
    {site : SourceSite} (atSite : code.code.siteAt g.point = some site)
    (run : site.form = .run) {fn : SourceFn} (found : code.code.base.source.fn? site.fn = some fn)
    {w : MemberAt} (inside : f.point.inside = some w)
    {name root : String} (scope : (scopeAt fn f.point.pos).lookup name = some root)
    (plain : isReference fn ((fnPositions fn).length + 1) root = false) :
    root ∈ w.seen.map Prod.fst ∧ w.keeps root = false := by
  obtain ⟨actual, pos, source, _, made⟩ := runAt L atSite run
  have eq := Option.some.inj (source.symm.trans found)
  subst actual
  have point := (firstFrame (f := f) L batch lookup (by rw [top]; rfl)).1
  rw [point] at scope inside
  obtain ⟨pi, info, ⟨_, _, entry⟩ | entry⟩ := RowReasons.siteMember_entry made
  · rw [entry] at inside
    cases inside
  · rw [entry, DescribeProof.MemberStacks.next_inside] at inside
    rw [← Option.some.inj inside]
    rw [entry] at scope
    have posEq : ((runMember site.fn fn g.point.inside g.act pos pi (g.point.refs.map (·.1))).next
        { fn := site.fn, pos }).pos = pos := by
      unfold MemberAt.next
      split <;> rfl
    rw [posEq] at scope
    exact statementNames info scope plain _ _ _ _

#print axioms statementCellName

end Kernel.MemberEntry

namespace Kernel.MemberEntry
open CallProof

/-- A run indexes the static statement by the same number as the launch,
including when its entry saves the caller for operand evaluation. -/
theorem statementSolo {code : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
    {p j : Nat} {st child : Strand SourcePt} {g f : Frame SourcePt} {es : Entries}
    {cs : List Cell} {q : SourcePt} {y : StrandId} {k : MemberKey}
    (L : MemberLaunch code env ms p j st g es cs q y k)
    (batch : SourceBatch code (ms j) (ms (j+1)) st g es cs q)
    (lookup : (ms (j+1)).strand? y = some child) (top : child.frames = [f])
    {site : SourceSite} (atSite : code.code.siteAt g.point = some site)
    (run : site.form = .run) {fn : SourceFn} (found : code.code.base.source.fn? site.fn = some fn) :
    site.solo[if site.form == .run then k.index else 0]? =
      some (.statement site.first f.point.pos) ∧
    f.point.pos ∈ (SoloMember.statement site.first f.point.pos).positions fn := by
  obtain ⟨actual, m, source, selected, _, group | loop⟩ := indexedEntry L batch lookup top atSite
  · obtain ⟨pos, _, shape, _, made⟩ := group
    have eq := Option.some.inj (source.symm.trans found)
    subst actual
    obtain ⟨pi, info, entry⟩ := RowReasons.siteMember_entry made
    have same : f.point.pos = pos := by
      rcases entry with ⟨_, _, point⟩ | point
      · exact congrArg SourcePt.pos point
      · change f.point = _ at point
        rw [point]
        unfold MemberAt.next
        split <;> rfl
    rw [same]
    exact ⟨selected.trans (congrArg some shape), List.mem_filter.mpr
      ⟨mem_bodyPositions_of_info info, List.isPrefixOf_iff_prefix.mpr (List.prefix_refl _)⟩⟩
  · exact (loop.1 run).elim

private theorem markScope {c : MemberCtx} {pos : SPos} {root : String} {w : Owned}
    (assigned : (c.stmt? pos).bind (c.markAt pos) = some (root, w)) :
    ∃ name, (scopeAt c.f pos).lookup name = some root := by
  obtain ⟨n, _, mark⟩ := Option.bind_eq_some_iff.mp assigned
  unfold MemberCtx.markAt at mark
  obtain ⟨⟨name, e⟩, _, named⟩ := Option.bind_eq_some_iff.mp mark
  obtain ⟨r, scope, typed⟩ := Option.bind_eq_some_iff.mp named
  obtain ⟨_, _, value⟩ := Option.bind_eq_some_iff.mp typed
  obtain ⟨_, _, pair⟩ := Option.map_eq_some_iff.mp value
  exact ⟨name, scope.trans (congrArg some (Prod.mk.inj pair).1)⟩

theorem statementMark {code : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
    {p j : Nat} {st child : Strand SourcePt} {g f : Frame SourcePt} {es : Entries}
    {cs : List Cell} {q : SourcePt} {y : StrandId} {k : MemberKey}
    (L : MemberLaunch code env ms p j st g es cs q y k)
    (batch : SourceBatch code (ms j) (ms (j+1)) st g es cs q)
    (lookup : (ms (j+1)).strand? y = some child) (top : child.frames = [f])
    {site : SourceSite} (atSite : code.code.siteAt g.point = some site)
    (run : site.form = .run) {fn : SourceFn} (found : code.code.base.source.fn? site.fn = some fn)
    {member : MemberAt} (inside : f.point.inside = some member)
    {i : Nat} {x : SiteCell} (listed : (site.cells code.code.base.params code.code.base.source)[i]? = some x)
    (plain : isReference fn ((fnPositions fn).length + 1) x.root = false)
    {v w : Owned} (how : x.how = .mark v)
    (assigned : let c := MemberCtx.of code.code.base.params code.code.base.source fn site.outer
                  (.statement site.first f.point.pos)
                (c.stmt? f.point.pos).bind (c.markAt f.point.pos) = some (x.root, w))
    {next : Row SourcePt} {s : Store} {events : List RowEvent}
    (path : RowPrefix child.reach (Code.rowAt code f.point f.act) (ms (j+1)).store
      (.write (Place.binding (member.home f.act x.root) x.root) (.owned w) next) s events) :
    w = v ∧ code.code.marking.base.params.displaced code.code.base.source f.point f.act = some .vacant ∧
    (ms (j+1)).store.get? (copyPlace (y,0) i) = none ∧
    ({kind := .write, place := copyPlace (y,0) i} : Access).defined s child.writes = true ∧
    s.takesAt (copyPlace (y,0) i) w = true := by
  obtain ⟨selected, here⟩ := statementSolo L batch lookup top atSite run found
  obtain ⟨name, scope⟩ := markScope (c := MemberCtx.of code.code.base.params code.code.base.source
    fn site.outer (.statement site.first f.point.pos)) (pos := f.point.pos) assigned
  have localName : (scopeAt fn f.point.pos).lookup name = some x.root := scope
  obtain ⟨seen, shared⟩ := statementCellName L batch lookup top atSite run found inside localName plain
  obtain ⟨home, hit⟩ := launchedCellHome L batch lookup top atSite inside listed seen shared
  rw [home] at path hit
  obtain ⟨eq, displaced, vacant, defined, fits⟩ :=
    indexedMark L batch lookup top atSite found selected here listed how assigned path
  rw [hit] at vacant defined fits
  exact ⟨eq, displaced, vacant, defined, fits⟩

#print axioms statementSolo
#print axioms statementMark

end Kernel.MemberEntry

namespace Kernel.MemberEntry
open CallProof

private theorem headerNames {lower upper : Place} {home : String → ActId} {names : List String}
    {next : Int → Int → List (String × Held) → SourcePt} {leave dest : SourcePt}
    {r : StrandReach} {s : Store} {events : List RowEvent}
    (exitRefs : leave.refs = [])
    (saved : ∀ lo hi refs, (next lo hi refs).refs ⊆ refs)
    (ran : execRow r (headerReads lower upper home names next leave) s [] =
      .ok s events (.goto dest)) :
    dest.refs.map Prod.fst ⊆ names := by
  intro root mem
  rw [headerReads, execRow] at ran
  split at ran
  · rename_i _ _ lowerRead
    rw [execRow] at ran
    split at ran
    · rename_i _ _ upperRead
      split at ran
      · rename_i lo hi
        split at ran
        · obtain ⟨more, point, keys, _⟩ := prepared ran
          rw [List.nil_append] at point
          rw [point] at mem
          obtain ⟨pair, atDest, rfl⟩ := List.mem_map.mp mem
          rw [← keys]
          exact List.mem_map.mpr ⟨pair, saved lo hi more atDest, rfl⟩
        · simp only [execRow] at ran
          cases ran
          simp [exitRefs] at mem
      · cases ran
    · cases ran
  · cases ran

private theorem guardNames {fn : SourceFn} {pt dest : SourcePt} {pi : PosInfo}
    {act : ActId} {r : StrandReach} {s : Store} {events : List RowEvent}
    (info : posInfo fn pt.pos = some pi)
    (ran : execRow r (DescribeProof.Loop.withinFrame pt.inside act
      (loopHeaderRow fn {pt with caller := none} act)) s [] = .ok s events (.goto dest)) :
    dest.refs.map Prod.fst ⊆ usedRefs fn [pt.pos] := by
  rw [ordinaryHeader fn {pt with caller := none} act pi info] at ran
  unfold DescribeProof.Loop.withinFrame at ran
  split at ran
  · refine headerNames ?_ ?_ ran
    · rfl
    intro lo hi refs pair mem
    exact (List.mem_filter.mp mem).1
  · rw [nestedHeader] at ran
    refine headerNames ?_ ?_ ran
    · unfold MemberAt.next
      split <;> rfl
    · intro lo hi refs pair mem
      unfold MemberAt.next at mem
      split at mem
      · exact (List.mem_filter.mp mem).1
      · cases mem

/-- An iteration takes the starter's home for a cell's name, and the
name's place there reaches the iteration's own copy. -/
theorem iterationHome {code : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
    {p j : Nat} {st child : Strand SourcePt} {g f : Frame SourcePt} {es : Entries}
    {cs : List Cell} {q : SourcePt} {y : StrandId} {k : MemberKey}
    (L : MemberLaunch code env ms p j st g es cs q y k)
    (batch : SourceBatch code (ms j) (ms (j+1)) st g es cs q)
    (lookup : (ms (j+1)).strand? y = some child) (top : child.frames = [f])
    {site : SourceSite} (atSite : code.code.siteAt g.point = some site)
    (loop : site.form ≠ .run) {fn : SourceFn} (found : code.code.base.source.fn? site.fn = some fn)
    {w : MemberAt} (inside : f.point.inside = some w)
    {i : Nat} {x : SiteCell} (listed : (site.cells code.code.base.params code.code.base.source)[i]? = some x)
    {pi : PosInfo} (info : posInfo fn site.first = some pi)
    {name : String} (scope : (scopeAt fn site.first).lookup name = some x.root)
    (other : x.root ≠ loopBinder pi.stmt site.first)
    (plain : isReference fn ((fnPositions fn).length + 1) x.root = false)
    {n : Fin j} {parent : Strand SourcePt} {frame : Frame SourcePt}
    (_starter : (ms n.val).strand? st.id = some parent) (_head : parent.frames.head? = some frame)
    (pos : frame.point.pos = site.first)
    (row : Code.rowAt code frame.point frame.act = DescribeProof.Loop.withinFrame frame.point.inside
      frame.act (loopHeaderRow fn {frame.point with caller := none} frame.act))
    {events : List RowEvent}
    (ran : execRow parent.reach (Code.rowAt code frame.point frame.act) (ms n.val).store [] =
      .ok (ms n.val).store events (.goto g.point)) :
    w.home f.act x.root = homeIn g.point.inside g.act x.root ∧
      child.reached (Place.binding (w.home f.act x.root) x.root) = copyPlace (y,0) i := by
  have guardInfo : posInfo fn frame.point.pos = some pi := pos.symm ▸ info
  rw [row] at ran
  have names := guardNames (pt := frame.point) guardInfo ran
  rw [pos] at names
  have given : (g.point.refs.map Prod.fst).contains x.root = false := by
    apply Bool.eq_false_iff.mpr
    intro kept
    have mem := names (List.contains_iff_mem.mp kept)
    unfold usedRefs at mem
    exact Bool.false_ne_true (plain.symm.trans (Bool.and_eq_true_iff.mp (List.mem_filter.mp mem).2).2)
  have bound : (boundRefs fn (site.first ++ [0]) pi.header).contains x.root = false := by
    apply Bool.eq_false_iff.mpr
    intro kept
    have test := (List.mem_filter.mp (List.contains_iff_mem.mp kept)).2
    exact Bool.false_ne_true (plain.symm.trans (Bool.and_eq_true_iff.mp test).2)
  obtain ⟨actual, _, source, _, _, group | iteration⟩ := indexedEntry L batch lookup top atSite
  · obtain ⟨_, form, _⟩ := group
    exact (loop form).elim
  obtain ⟨_, _, actualPi, _, _, _, _, _, _, _, atPos, _, _, _, entry, _⟩ := iteration
  have same := Option.some.inj (source.symm.trans found)
  subst actual
  have samePi := Option.some.inj (atPos.symm.trans info)
  subst actualPi
  have point := inside.symm.trans (congrArg SourcePt.inside entry)
  rw [DescribeProof.MemberStacks.next_inside] at point
  have visible : x.root ∈ namesOutside fn (site.first ++ [0])
      (pi.header.filter (· != loopBinder pi.stmt site.first)) :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_filter.mpr
      ⟨(scopedHere info scope).2, by simp [other]⟩))
  have seen : x.root ∈ w.seen.map Prod.fst := by
    rw [Option.some.inj point]
    exact List.mem_map.mpr ⟨(x.root,homeIn g.point.inside g.act x.root),
      List.mem_map.mpr ⟨x.root,visible,rfl⟩,rfl⟩
  have shared : w.keeps x.root = false := by
    rw [Option.some.inj point]
    simp only [MemberAt.keeps, loopMember, given, bound, Bool.or_self]
  exact launchedCellHome L batch lookup top atSite inside listed seen shared

theorem iterationCellHome {code : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
    {p j : Nat} {st child : Strand SourcePt} {g f : Frame SourcePt} {es : Entries}
    {cs : List Cell} {q : SourcePt} {y : StrandId} {k : MemberKey}
    (L : MemberLaunch code env ms p j st g es cs q y k)
    (batch : SourceBatch code (ms j) (ms (j+1)) st g es cs q)
    (lookup : (ms (j+1)).strand? y = some child) (top : child.frames = [f])
    {site : SourceSite} (atSite : code.code.siteAt g.point = some site)
    (loop : site.form ≠ .run) {fn : SourceFn} (found : code.code.base.source.fn? site.fn = some fn)
    {w : MemberAt} (inside : f.point.inside = some w)
    {i : Nat} {x : SiteCell} (listed : (site.cells code.code.base.params code.code.base.source)[i]? = some x)
    {pi : PosInfo} (info : posInfo fn site.first = some pi)
    {name : String} (scope : (scopeAt fn site.first).lookup name = some x.root)
    (other : x.root ≠ loopBinder pi.stmt site.first)
    (plain : isReference fn ((fnPositions fn).length + 1) x.root = false)
    {n : Fin j} {parent : Strand SourcePt} {frame : Frame SourcePt}
    (_starter : (ms n.val).strand? st.id = some parent) (_head : parent.frames.head? = some frame)
    (pos : frame.point.pos = site.first)
    (row : Code.rowAt code frame.point frame.act = DescribeProof.Loop.withinFrame frame.point.inside
      frame.act (loopHeaderRow fn {frame.point with caller := none} frame.act))
    {events : List RowEvent}
    (ran : execRow parent.reach (Code.rowAt code frame.point frame.act) (ms n.val).store [] =
      .ok (ms n.val).store events (.goto g.point)) :
    child.reached (Place.binding (w.home f.act x.root) x.root) = copyPlace (y,0) i :=
  (iterationHome L batch lookup top atSite loop found inside listed info scope other plain _starter _head pos
    row ran).2

#print axioms iterationCellHome

end Kernel.MemberEntry

namespace Kernel.MemberEntry

private theorem candidateUse {c : MemberCtx} {r : String} (mem : r ∈ c.candidates) :
    (∃ u, c.tys.lookup r = some (.owned u)) ∧
    ((c.tys.lookup r).bind cellTy?).isNone = false ∧ r ∉ c.inner ∧
    ∃ p n name, (p,n) ∈ c.nodes ∧ name ∈ c.mayCell n ∧
      (scopeAt c.f p).lookup name = some r := by
  unfold MemberCtx.candidates at mem
  obtain ⟨⟨p,n⟩, node, mem⟩ := List.mem_flatMap.mp mem
  obtain ⟨name, used, mem⟩ := List.mem_filterMap.mp mem
  obtain ⟨root, scope, mem⟩ := Option.bind_eq_some_iff.mp mem
  split at mem
  · cases mem
  · rename_i excluded
    have eq : root = r := Option.some.inj mem
    subst r
    have typed : ((c.tys.lookup root).bind cellTy?).isNone = false :=
      Bool.eq_false_iff.mpr fun missing => excluded (Bool.or_eq_true_iff.mpr (.inr missing))
    refine ⟨?_, typed, ?_, p, n, name, node, used, scope⟩
    · cases h : c.tys.lookup root with
      | none => rw [h] at typed; cases typed
      | some t =>
        rw [h] at typed
        cases t with
        | owned u => exact ⟨u,rfl⟩
        | ref | unread => cases typed
    · intro localRoot
      exact excluded (Bool.or_eq_true_iff.mpr (.inl (List.contains_iff_mem.mpr localRoot)))

/-- Recover the occurrence that put a root into the site's candidate list.
Deduplication preserves existence but does not identify the running member. -/
theorem cellCandidate {prm : RowParams} {src : Source} {site : SourceSite}
    {fn : SourceFn} (found : src.fn? site.fn = some fn)
    {i : Nat} {x : SiteCell} (listed : (site.cells prm src)[i]? = some x) :
    ∃ u, (siteBindings src fn prm).lookup x.root = some (.owned u) ∧
      (((siteBindings src fn prm).lookup x.root).bind cellTy?).isNone = false ∧
      ∃ m ∈ site.solo, x.root ∉ declaredInside m fn ∧
        ∃ p n name, (p,n) ∈ m.statementNodes fn ∧
          name ∈ (MemberCtx.of prm src fn site.outer m).mayCell n ∧
          (scopeAt fn p).lookup name = some x.root := by
  have mem := List.mem_of_getElem? listed
  rw [SourceSite.cells, found] at mem
  change x ∈ cellsOf prm src fn site.outer site.serves site.solo at mem
  unfold cellsOf at mem
  dsimp only at mem
  obtain ⟨r, roots, result⟩ := List.mem_filterMap.mp mem
  obtain ⟨c, contexts, candidate⟩ := List.mem_flatMap.mp (List.mem_eraseDups.mp roots)
  obtain ⟨m, member, rfl⟩ := List.mem_map.mp contexts
  obtain ⟨_, _, result⟩ := Option.bind_eq_some_iff.mp result
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp result
  obtain ⟨⟨u, typed⟩, scalar, outer, use⟩ :=
    candidateUse (c := MemberCtx.of prm src fn site.outer m) candidate
  exact ⟨u, typed, scalar, m, member, outer, use⟩

#print axioms cellCandidate

/-- The singleton iteration table filters out every binding declared
by the iteration, including its counted binder. -/
theorem iterationCandidate {prm : RowParams} {src : Source} {site : SourceSite}
    (loop : site.form ≠ .run) {fn : SourceFn} (found : src.fn? site.fn = some fn)
    {i : Nat} {x : SiteCell} (listed : (site.cells prm src)[i]? = some x) :
    x.root ∉ declaredInside (.iteration site.first) fn ∧
      (((siteBindings src fn prm).lookup x.root).bind cellTy?).isNone = false := by
  obtain ⟨_, _, scalar, m, member, outside, _⟩ := cellCandidate found listed
  have solo : site.solo = [.iteration site.first] := by
    unfold SourceSite.solo
    cases h : site.form
    · exact (loop h).elim
    all_goals rfl
  rw [solo, List.mem_singleton] at member
  subst m
  exact ⟨outside, scalar⟩

private theorem skippedLets (body : List Tree) (b : SPos) (env : List (String × String))
    (n j : Nat) (first : firstRunnable body n = some j) : letsBefore body b n j env = env := by
  induction body generalizing n with
  | nil => cases first
  | cons s rest ih =>
    by_cases inv : s.stmt.prod = "invariant_stmt"
    · simp only [firstRunnable, inv, beq_self_eq_true, ite_true] at first
      have empty : bindsAfter s = [] := by simp [bindsAfter, inv]
      rw [letsBefore, empty]
      split
      · exact ih (n+1) first
      · rfl
    · simp [firstRunnable, inv] at first
      subst j
      simp [letsBefore]

private theorem bodyScope {body : List Tree} {idx : Nat} (first : firstRunnable body 0 = some idx) :
    ∀ (pos : SPos) (ss : List Tree) (base : SPos) (env : List (String × String)) {s : Tree},
    stmtAt ss pos = some s → (blocksOf s)[0]? = some body →
    scopeIn (fun _ _ => []) ss base (pos ++ [0,idx]) env =
      boundIn s 0 (base ++ pos ++ [0]) ++ scopeIn (fun _ _ => []) ss base pos env
  | [], _, _, _, _, h, _ => by cases h
  | [i], ss, base, env, s, h, block => by
    have atIndex : ss[i]? = some s := h
    have shape : base ++ [i] ++ [0] = base ++ [i,0] := List.append_assoc base [i] [0]
    show scopeIn _ ss base [i,0,idx] env = _
    rw [shape]
    simp only [scopeIn, atIndex, block, List.nil_append]
    exact skippedLets body _ _ 0 idx first
  | i :: k :: rest, ss, base, env, s, h, block => by
    simp only [stmtAt] at h
    split at h
    · next outer atOuter =>
      split at h
      · next nested atNested =>
        have shape : base ++ i :: k :: rest = base ++ [i,k] ++ rest :=
          (List.append_assoc base [i,k] rest).symm
        show scopeIn _ ss base (i :: k :: (rest ++ [0,idx])) env = _
        rw [shape]
        simp only [scopeIn, atOuter, atNested]
        exact bodyScope first rest nested (base ++ [i,k]) _ h block
      · cases h
    · cases h

theorem iterationScope {prm : RowParams} {src : Source} {site : SourceSite}
    (loop : site.form ≠ .run) {fn : SourceFn} (found : src.fn? site.fn = some fn)
    {i : Nat} {x : SiteCell} (listed : (site.cells prm src)[i]? = some x)
    {pi : PosInfo} (info : posInfo fn site.first = some pi)
    {h : HeaderInfo} {b : Counted} (counts : DescribeProof.RootTypes.Counts fn site.first h)
    (counter : h.counted = some b)
    {body : List Tree} {idx : Nat} (block : blockAt fn.body (site.first ++ [0]) = some body)
    (first : firstRunnable body 0 = some idx)
    {name : String} (scope : (scopeAt fn (site.first ++ [0,idx])).lookup name = some x.root) :
    (scopeAt fn site.first).lookup name = some x.root ∧ x.root ≠ loopBinder pi.stmt site.first := by
  obtain ⟨s, key, atLoop, form, binds, root, _⟩ := counts b counter
  have outside := (iterationCandidate loop found listed).1
  have different : x.root ≠ b.root := by
    intro same
    apply outside
    apply List.mem_append_left
    simp [atLoop, binds, same, root]
  refine ⟨?_, by rw [← countedRoot counts counter info]; exact different⟩
  have bodyAt : (blocksOf s)[0]? = some body := by
    rw [blockAt, List.getLast?_concat, List.dropLast_concat, atLoop] at block
    exact block
  have bare := DescribeProof.RootTypes.stmt_same (s := s.stmt) (by rw [form]; decide)
  have keys : bindsIn s 0 = [key] := by
    unfold bindsIn at binds ⊢
    rw [bare] at binds
    exact binds
  unfold scopeAt at scope
  rw [bodyScope first site.first fn.body [] _ atLoop bodyAt] at scope
  simp only [List.nil_append, boundIn, keys, List.reverse_singleton, List.map_cons,
    List.map_nil, List.cons_append, ← root] at scope
  by_cases same : name = key
  · subst name
    rw [RelSubst.lookup_cons_eq] at scope
    exact (different (Option.some.inj scope.symm)).elim
  · rw [RelSubst.lookup_cons_ne same] at scope
    exact scope

#print axioms iterationCandidate
#print axioms iterationScope

end Kernel.MemberEntry

namespace Kernel.MemberEntry
open CallProof

private theorem loopBodyStart {fn : SourceFn} {q pos : SPos} {passed : List Passed} {s : Tree}
    (atLoop : stmtAt fn.body q = some s) (form : s.stmt.prod = "for_stmt")
    (enter : enterWith fn.body q 0 = some ((pos,0),passed)) :
    ∃ body idx, blockAt fn.body (q ++ [0]) = some body ∧
      firstRunnable body 0 = some idx ∧ pos = q ++ [0,idx] := by
  unfold enterWith resumeAtWith at enter
  rw [resumeCore] at enter
  cases block : blockAt fn.body (q ++ [0]) with
  | none => simp [block] at enter
  | some body =>
    cases key : firstRunnable body 0 with
    | none =>
      cases joins : joinsAt fn.body (q ++ [0]) body none with
      | cons => simp [block, key, joins] at enter
      | nil => simp [block, key, joins, atLoop, form] at enter
    | some idx =>
      refine ⟨body, idx, rfl, key, ?_⟩
      cases joins : joinsAt fn.body (q ++ [0]) body (some idx) with
      | cons => simp [block, key, joins] at enter
      | nil =>
        simp [-List.append_assoc, block, key, joins] at enter
        have shape : q ++ [0,idx] = (q ++ [0]) ++ [idx] := (List.append_assoc q [0] [idx]).symm
        rw [shape]
        exact enter.1.symm

/-- A phase-zero iteration starts on a runnable statement. An initial
join has phase five and an empty counted body goes to phase three. -/
theorem iterationStart {code : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
    {p j : Nat} {st child : Strand SourcePt} {g f : Frame SourcePt} {es : Entries}
    {cs : List Cell} {q : SourcePt} {y : StrandId} {k : MemberKey}
    (L : MemberLaunch code env ms p j st g es cs q y k)
    (batch : SourceBatch code (ms j) (ms (j+1)) st g es cs q)
    (lookup : (ms (j+1)).strand? y = some child) (top : child.frames = [f])
    {site : SourceSite} (atSite : code.code.siteAt g.point = some site)
    (loop : site.form ≠ .run) {fn : SourceFn} (found : code.code.base.source.fn? site.fn = some fn)
    {h : HeaderInfo} {b : Counted} (counts : DescribeProof.RootTypes.Counts fn site.first h)
    (counter : h.counted = some b) (phase : f.point.phase = 0) :
    ∃ body idx, blockAt fn.body (site.first ++ [0]) = some body ∧
      firstRunnable body 0 = some idx ∧ f.point.pos = site.first ++ [0,idx] := by
  obtain ⟨actual, _, source, _, _, group | iteration⟩ := indexedEntry L batch lookup top atSite
  · obtain ⟨_, form, _⟩ := group
    exact (loop form).elim
  have same := Option.some.inj (source.symm.trans found)
  subst actual
  obtain ⟨_, _, pi, pos, ph, passed, _, _, _, _, _, enter, _, _, entry, _⟩ := iteration
  obtain ⟨s, _, atLoop, form, _⟩ := counts b counter
  rw [entry] at phase ⊢
  unfold MemberAt.next at phase ⊢
  split at phase
  · rename_i within
    rw [ite_eq_left within]
    change ph = 0 at phase
    subst ph
    exact loopBodyStart atLoop form enter
  · cases phase

#print axioms iterationStart

end Kernel.MemberEntry

namespace Kernel.MemberEntry

private theorem advanceEndpoint {r : StrandReach} {initial : Row SourcePt} {s : Store}
    {before after : List RowEvent} {p : Place} {next : Held → Row SourcePt} {dest : SourcePt}
    (path : RowPrefix r initial s (.read p next) s before)
    (ran : execRow r (.read p next) s before = .ok s after (.goto dest)) :
    ∃ h pre, RowPrefix r initial s (next h) s pre ∧
      execRow r (next h) s pre = .ok s after (.goto dest) := by
  rw [execRow] at ran
  split at ran
  · rename_i h defined got
    exact ⟨h, _, path.step (.read rfl defined got), ran⟩
  · cases ran

private theorem headerEvidence {code : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
    {j : Nat} {st parent : Strand SourcePt} {g frame : Frame SourcePt} {fs : List (Frame SourcePt)}
    {n : Fin j} (starter : (ms n.val).strand? st.id = some parent)
    (frames : parent.frames = frame :: fs)
    (step : stepBy code env (ms n.val) st.id = some (ms (n.val+1)))
    {lower upper home names next leave events}
    (row : Code.rowAt code frame.point frame.act = headerReads lower upper home names next leave)
    (homes : ∀ z, home z = homeIn frame.point.inside g.act z)
    (ran : execRow parent.reach (Code.rowAt code frame.point frame.act) (ms n.val).store [] =
      .ok (ms n.val).store events (.goto g.point))
    (distinct : leave ≠ g.point)
    (saves : ∀ lo hi refs, ∃ inside, (next lo hi refs).caller = some (.launch (some (lo,hi)) refs inside))
    (low : UnsignedAt (ms n.val).store (parent.reached lower))
    (high : UnsignedAt (ms n.val).store (parent.reached upper)) :
    HeaderInput code env ms j st g ∧
      (∀ p, RunTo code env ms p → j < p →
        (∀ l, n.val < l → l < j → (ms l).strand? st.id = some st) →
        Preparation code env ms j st g) := by
  refine ⟨⟨n.val,parent,frame,fs,_,_,_,_,_,events,_,n.isLt,starter,frames,step,row,ran,
    distinct,saves,low,high⟩, ?_⟩
  intro p run lt stable x v mem
  have path : RowPrefix parent.reach (Code.rowAt code frame.point frame.act) (ms n.val).store
      (headerReads lower upper home names next leave) (ms n.val).store [] := by
    rw [row]
    exact .entry
  rw [row] at ran
  unfold headerReads at path ran
  obtain ⟨_,_,first,rest⟩ := advanceEndpoint path ran
  obtain ⟨_,_,second,finish⟩ := advanceEndpoint first rest
  split at finish
  · rename_i lo hi
    split at finish
    · rename_i less
      simp only [ite_eq_left less] at second
      obtain ⟨a,z,whole⟩ := reachedWholeBinding
        (run.started (Nat.le_of_lt (Nat.lt_trans n.isLt lt))) starter (home x) x
      refine ⟨n.val,.binding a z,parent,frame,fs,home,names,_,events,next lo hi,
        n.isLt,starter,step,stable,frames,homes,second,finish,?_,whole,mem⟩
      exact fun refs => ⟨some (lo,hi), saves lo hi refs⟩
    · simp only [execRow] at finish
      cases finish
      exact absurd rfl distinct
  · cases finish

/-- Recover the header instruction at the strict predecessor. The
destination's site rules out the exit continuation. The same instruction
determines which names could have been copied into the launch. -/
theorem guardInput {code : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
    {j : Nat} {st parent : Strand SourcePt} {g frame : Frame SourcePt} {fs : List (Frame SourcePt)}
    {site : SourceSite} (atSite : code.code.siteAt g.point = some site)
    (loop : site.form ≠ .run) {fn : SourceFn} (found : code.code.base.source.fn? site.fn = some fn)
    {pi : PosInfo} (info : posInfo fn site.first = some pi)
    {n : Fin j} (starter : (ms n.val).strand? st.id = some parent)
    (frames : parent.frames = frame :: fs) (own : frame.act = g.act)
    (step : stepBy code env (ms n.val) st.id = some (ms (n.val+1)))
    (name : frame.point.fn = site.fn) (pos : frame.point.pos = site.first)
    (phase : frame.point.phase = 2)
    (role : frame.point.caller = none ∨ ∃ w, frame.point.caller = some (.member w) ∧
      code.code.hasMember w = true ∧ w.region.isPrefixOf frame.point.pos = true)
    {events : List RowEvent}
    (ran : execRow parent.reach (Code.rowAt code frame.point frame.act) (ms n.val).store [] =
      .ok (ms n.val).store events (.goto g.point))
    (low : UnsignedAt (ms n.val).store (parent.reached (Place.binding
      (homeIn frame.point.inside frame.act (loopBinder pi.stmt site.first)) (loopBinder pi.stmt site.first))))
    (high : UnsignedAt (ms n.val).store (parent.reached (Place.binding
      (homeIn frame.point.inside frame.act (hiddenName "upper" site.first)) (hiddenName "upper" site.first)))) :
    HeaderInput code env ms j st g ∧
      Code.rowAt code frame.point frame.act = DescribeProof.Loop.withinFrame frame.point.inside
        frame.act (loopHeaderRow fn {frame.point with caller := none} frame.act) ∧
      g.point.refs.map Prod.fst ⊆ usedRefs fn [site.first] ∧
      (∀ p, RunTo code env ms p → j < p →
        (∀ l, n.val < l → l < j → (ms l).strand? st.id = some st) →
        Preparation code env ms j st g) := by
  have isLoop : code.code.isLoop frame.point.fn frame.point.pos = true := by
    apply List.any_eq_true.mpr
    exact ⟨site, List.mem_of_find?_eq_some atSite, by simp [name, pos, loop]⟩
  have valid : frame.point.caller = none ∨
      ∃ w, frame.point.caller = some (.member w) ∧ code.code.hasMember w = true := by
    rcases role with plain | ⟨w, member, has, _⟩
    · exact .inl plain
    · exact .inr ⟨w, member, has⟩
  have body : code.code.base.source.fn? frame.point.fn = some fn := by rw [name]; exact found
  have row := (DescribeProof.Loop.atHeader (b := code) (g := frame) valid (.inl phase) body isLoop).2
  rw [ite_eq_left phase] at row
  have info' : posInfo fn frame.point.pos = some pi := pos.symm ▸ info
  have names : g.point.refs.map Prod.fst ⊆ usedRefs fn [site.first] := by
    rw [row] at ran
    rw [← pos]
    exact guardNames (pt := frame.point) info' ran
  suffices evidence : HeaderInput code env ms j st g ∧
      (∀ p, RunTo code env ms p → j < p →
        (∀ l, n.val < l → l < j → (ms l).strand? st.id = some st) →
        Preparation code env ms j st g) from ⟨evidence.1, row, names, evidence.2⟩
  · have caller := List.find?_some atSite
    have plainExit : g.point.caller ≠ none := by
      intro eq
      cases form : site.form <;> simp [form, eq] at caller <;> exact loop form
    have memberExit : ∀ w, g.point.caller ≠ some (.member w) := by
      intro w eq
      cases form : site.form <;> simp [form, eq] at caller <;> exact loop form
    unfold DescribeProof.Loop.localPoint at row
    rw [ordinaryHeader fn {frame.point with caller := none} frame.act pi info'] at row
    rw [← pos] at low high
    rcases role with plain | ⟨w, member, _, region⟩
    · have inside : frame.point.inside = none := by simp [SourcePt.inside, plain]
      rw [inside, DescribeProof.Loop.withinFrame] at row
      rw [inside] at low high
      exact headerEvidence (n := n) starter frames step row (fun _ => by rw [inside, ← own]; rfl) ran
        (fun eq => plainExit (congrArg SourcePt.caller eq.symm)) (fun _ _ _ => ⟨none,rfl⟩) low high
    · have inside : frame.point.inside = some w := by simp [SourcePt.inside, member]
      rw [inside, DescribeProof.Loop.withinFrame, nestedHeader] at row
      rw [inside] at low high
      refine headerEvidence (n := n) starter frames step row (fun _ => by rw [inside, ← own]; rfl) ran ?_ ?_ ?_ ?_
      · intro eq
        apply memberExit w
        rw [← eq]
        simp [MemberAt.next, region]
      · intro lo hi refs
        exact ⟨some w, by simp [MemberAt.next, region]⟩
      · simpa [MemberAt.place, Place.binding, homeIn] using low
      · simpa [MemberAt.place, Place.binding, homeIn] using high

#print axioms guardInput
end Kernel.MemberEntry

namespace Kernel.MemberEntry
open CallProof

private theorem lastArrival (present : Nat → Prop) (absent : ¬ present 0)
    {j : Nat} (here : present j) :
    ∃ n : Fin j, ¬ present n.val ∧ ∀ l, n.val < l → l ≤ j → present l := by
  induction j with
  | zero => exact (absent here).elim
  | succ j ih =>
    by_cases prev : present j
    · obtain ⟨n,changed,stable⟩ := ih prev
      refine ⟨⟨n.val, Nat.lt_succ_of_lt n.isLt⟩,changed,?_⟩
      intro l after upto
      rcases Nat.eq_or_lt_of_le upto with rfl | lt
      · exact here
      · exact stable l after (Nat.le_of_lt_succ lt)
    · refine ⟨⟨j, Nat.lt_succ_self j⟩,prev,?_⟩
      intro l after upto
      exact (Nat.le_antisymm upto (Nat.succ_le_of_lt after)).symm ▸ here

/-- Locate the arrival of the actual starter record on this numbered
history. If it replaced a running strand, only that strand could have
taken the turn. A creation or resumption needs separate inversion. -/
theorem launchPredecessor {code : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
    {p j : Nat} {st : Strand SourcePt} {g : Frame SourcePt} {es : Entries}
    {cs : List Cell} {q : SourcePt} {y : StrandId} {k : MemberKey}
    (run : RunTo code env ms p)
    (L : MemberLaunch code env ms p j st g es cs q y k)
    (need : g.point.refs ≠ [] ∨ ∃ site, code.code.siteAt g.point = some site ∧ site.form ≠ .run) :
    ∃ n : Fin j, ∃ source, stepAt code env (ms n.val) source = some (ms (n.val+1)) ∧
      (ms n.val).strand? st.id ≠ some st ∧
      (∀ l, n.val < l → l ≤ j → (ms l).strand? st.id = some st) ∧
      (∀ parent, (ms n.val).strand? st.id = some parent → parent.mode = .run →
        stepBy code env (ms n.val) st.id = some (ms (n.val+1))) := by
  have absent : (ms 0).strand? st.id ≠ some st := by
    rw [run.1]
    intro eq
    have mem := List.mem_of_find?_eq_some eq
    change st ∈ [{ id := [], frames := [{point := Code.entry code, act := code.start.act, origin := []}] }] at mem
    obtain ⟨fs, frames⟩ := L.site.2.2.2.1
    rw [List.mem_singleton.mp mem] at frames
    have point : (Code.entry code : SourcePt) = g.point :=
      congrArg Frame.point (List.cons.inj frames).1
    have plain : g.point.caller = none := by rw [← point]; exact code.code.entry_caller
    rcases need with refs | ⟨site,atSite,loop⟩
    · exact refs (by simp [SourcePt.refs, plain])
    · have found := List.find?_some atSite
      cases form : site.form <;> simp [form, plain] at found <;> exact loop form
  obtain ⟨n,changed,stable⟩ :=
    lastArrival (fun i => (ms i).strand? st.id = some st) absent L.site.1
  have earlier := Nat.lt_trans n.isLt L.begins.lt
  obtain ⟨source,step⟩ := run.2 n.val earlier
  refine ⟨n,source,step,changed,stable,?_⟩
  intro parent prior running
  by_cases own : source = .strand st.id
  · subst source
    exact step
  have kept := other_step (run.started (Nat.le_of_lt earlier)) step prior running own
  have now := stable (n.val+1) (Nat.lt_succ_self _) (Nat.succ_le_of_lt n.isLt)
  exact (changed (prior.trans (kept.symm.trans now))).elim

#print axioms launchPredecessor
end Kernel.MemberEntry

namespace Kernel.MemberEntry
open CallProof ReadyArrivalsProof

/-- A change that leaves this strand ready cannot be a host production.
An existing strand can resume from a non-running mode on its own turn. -/
private theorem existingTurn {code : Started SiteCode} {env : Env}
    {u v : Machine SourcePt} {source : StepSource} {st parent : Strand SourcePt}
    (reach : Reaches code env (Machine.start code) u)
    (step : stepAt code env u source = some v) (live : v.ended = none)
    (old : u.strand? st.id = some parent) (now : v.strand? st.id = some st)
    (changed : v.strand? st.id ≠ u.strand? st.id) (mode : st.mode = .run) :
    source = .strand st.id := by
  have mine : source.concerns = st.id := by
    apply Classical.byContradiction
    intro other
    have absent := ((frameRecords _ _ code env u v source reach step).1 st.id (Ne.symm other) changed).1
    rw [old] at absent
    cases absent
  cases source with
  | strand s => exact congrArg StepSource.strand mine
  | terminate =>
    have ended := terminate_ended step
    rw [live] at ended
    cases ended
  | host s =>
    have eq : s = st.id := mine
    subst s
    simp only [stepAt] at step
    split at step
    · exact (produce_mode step now mode).elim
    · cases step

/-- The last change is the recorded arrival of this exact frame. A new
strand has a start or overlap control in its parent. For an existing
strand the actual turn advances the counter and identifies the stack
transition, including a return from a waiting mode. -/
theorem launchArrival {code : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
    {p j : Nat} {st : Strand SourcePt} {g : Frame SourcePt} {es : Entries}
    {cs : List Cell} {q : SourcePt} {y : StrandId} {k : MemberKey}
    (run : RunTo code env ms p)
    (L : MemberLaunch code env ms p j st g es cs q y k)
    (need : g.point.refs ≠ [] ∨ ∃ site, code.code.siteAt g.point = some site ∧ site.form ≠ .run) :
    ∃ n : Fin j, (ms n.val).strand? st.id ≠ some st ∧
      (∀ l, n.val < l → l ≤ j → (ms l).strand? st.id = some st) ∧
      (∃ a ∈ stepArrivals (ms n.val) (ms (n.val+1)), a.strand = st.id ∧ a.frame = g) ∧
      ((st.steps = 0 ∧ ∃ source, stepAt code env (ms n.val) source = some (ms (n.val+1)) ∧
        ∃ x ∈ (ms n.val).strands, Born code (Opens (ms n.val) source x) x.frames st) ∨
       ∃ parent frame fs, (ms n.val).strand? st.id = some parent ∧ parent.frames = frame :: fs ∧
         stepBy code env (ms n.val) st.id = some (ms (n.val+1)) ∧ st.steps = parent.steps + 1 ∧
         Move code (Opens (ms n.val) (.strand st.id) parent) parent.frames parent.mode st.frames st.mode) := by
  obtain ⟨n,source,step,changed,stable,_⟩ := launchPredecessor run L need
  have reach := run.started (Nat.le_of_lt (Nat.lt_trans n.isLt L.begins.lt))
  have now := stable (n.val+1) (Nat.lt_succ_self _) (Nat.succ_le_of_lt n.isLt)
  have diff : (ms (n.val+1)).strand? st.id ≠ (ms n.val).strand? st.id :=
    fun eq => changed (eq.symm.trans now)
  obtain ⟨_,_,_,running⟩ := L.running
  obtain ⟨_,following⟩ := run.2 (n.val+1) (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt n.isLt) L.begins.lt)
  have live := running_of_stepAt following
  have ready : Ready (ms (n.val+1)) st.id g :=
    ⟨live,st,now,running.active,running.empty,running.mode,_,running.frames⟩
  refine ⟨n,changed,stable,stepArrives reach step ready diff,?_⟩
  have unique := strandIds_nodup reach
  rcases step_moves step st (List.mem_of_find?_eq_some now) with old | ⟨x,mem,moved⟩
  · exact (changed (strand?_of_nodup unique old)).elim
  rcases moved with ⟨move,_,same⟩ | born
  · have old := strand?_of_nodup unique mem
    rw [← same] at old
    have own := existingTurn reach step live old now diff running.mode
    subst source
    have advance := (ownStep (s := st.id) reach step old now).resolve_left fun eq =>
      changed (old.trans (congrArg some eq.symm))
    cases stack : x.frames with
    | nil =>
      have empty := advance.2 stack
      rw [running.frames] at empty
      cases empty
    | cons frame fs => exact .inr ⟨x,frame,fs,old,stack,step,advance.1,move⟩
  · refine .inl ⟨?_,source,step,x,mem,born⟩
    obtain ⟨_,_,_,_,_,_,⟨_,_,zero⟩,_⟩ := born
    exact zero

#print axioms launchArrival
end Kernel.MemberEntry
