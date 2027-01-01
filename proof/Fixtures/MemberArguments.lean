import Whitefoot.DescribeProof.LoopRows
import Whitefoot.SafetyProof.MemberOldValue
import Whitefoot.SafetyProof.MemberOperands
import Whitefoot.SafetyProof.MemberArguments
import Whitefoot.SafetyProof.MemberIteration
import Whitefoot.SourceRowsProof.Operands

namespace Probe.MemberArguments
open Kernel Kernel.MemberEntry

/-- Inspect a failure without requiring a successful instruction or
a later control. The marked row ends as soon as it has all the operands. -/
example {r : StrandReach} {prm : RowParams} {src : Source} {act : ActId}
    {scope : List (String × String)} {fuel : Nat} {args : List Tree}
    {k : List Held → Row SourcePt} {s t : Store} {events : List RowEvent} {why : String}
    (path : RowPrefix r (withAtoms prm src act scope fuel args k) s (.outside why) t events) :
    let marked := withAtoms prm src act scope fuel args (fun hs => Row.finish (.goto hs))
    RowPrefix r marked s (.outside why) t events ∨
      ∃ hs u pre rest, events = pre ++ rest ∧
        RowPrefix r marked s (.finish (.goto hs)) u pre ∧
        RowPrefix r (k hs) u (.outside why) t rest :=
  argumentsOutside path

/-- The marker follows the same outer bindings as the relocated row. -/
example {r : StrandReach} {prm : RowParams} {src : Source} {act own : ActId}
    {scope : List (String × String)} {fuel : Nat} {args : List Tree}
    {k : List Held → Row SourcePt} {s t : Store} {events : List RowEvent} {why : String}
    (w : MemberAt)
    (path : RowPrefix r (w.row own (withAtoms prm src act scope fuel args k))
      s (.outside why) t events) :
    let marked := argumentHomes w own
      (withAtoms prm src act scope fuel args (fun hs => Row.finish (.goto hs)))
    RowPrefix r marked s (.outside why) t events ∨
      ∃ hs u pre rest, events = pre ++ rest ∧
        RowPrefix r marked s (.finish (.goto hs)) u pre ∧
        RowPrefix r (w.row own (k hs)) u (.outside why) t rest :=
  (arguments.member w own).outsideCut path

end Probe.MemberArguments

namespace Probe.MemberArguments
open Kernel Kernel.MemberEntry

/-- Domain evidence is requested only at the actual cut and in source
operand order. A later failure must belong to the continuation. -/
example {r : StrandReach} {prm : RowParams} {src : Source} {act own : ActId}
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
        RowPrefix r (w.row own (k (.owned v))) u (.outside why) t rest :=
  infixOutside kids path

/-- Literal operands may expose an operation failure at entry. -/
example {r : StrandReach} {prm : RowParams} {src : Source} {act : ActId}
    {scope : List (String × String)} {fuel : Nat} {e a op b : Tree} {x y : Tok}
    {k : Held → Row SourcePt} {s : Store} {why : String} {l h : Owned}
    (kids : e.kids = [a, .node "infix_tail" [op,b]])
    (left : a.kids = [.leaf x]) (right : b.kids = [.leaf y])
    (lv : literalValue x = .ok l) (rv : literalValue y = .ok h)
    (outside : prm.operation (String.join (op.tokens.map (·.text))) [] [l,h] = .error why) :
    RowPrefix r (withExpr prm src act scope (fuel+1) e k) s (.outside why) s [] :=
  literalOutside kids left right lv rv outside

end Probe.MemberArguments

namespace Probe.MemberArguments
open Kernel Kernel.MemberEntry

/-- Keep the argument values and their binding order at a member call,
including the entry aliases of references. -/
example {r : StrandReach} {prm : RowParams} {src : Source} {act own : ActId}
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
        (dests.map (w.place own)) (w.next resume) :=
  memberCallCut path

end Probe.MemberArguments

namespace Probe.MemberArguments
open Kernel Kernel.MemberEntry

/-- An argument after earlier reads or consumptions retains its own
index when the member relocates the reference and adds entry aliases. -/
example {c : MemberCtx} {p : SPos} {r : StrandReach} {own : ActId}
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
      bindings[j]? = some (param, .ref (Place.binding (w.home own root) root) []) :=
  borrowedArgument arg borrow scope path

end Probe.MemberArguments

namespace Probe.MemberArguments
open Kernel Kernel.MemberEntry

example {c : MemberCtx} {p : SPos} {r : StrandReach} {own : ActId}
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
      bindings[j]? = some (e.param, Held.ref (Place.binding (w.home own root) root) []) :=
  borrowedCellWrite stmt inside call fn decl effect write whole arg cell borrow scope path

end Probe.MemberArguments

namespace Probe.MemberArguments
open Kernel Kernel.CallProof Kernel.MemberEntry

/-- The seen name does not supply an activation. Recover it from the
indexed launch before following the redirect of the actual child. -/
example {code : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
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
    child.reached (Place.binding (w.home f.act x.root) x.root) = copyPlace (y,0) i :=
  launchedCellHome L batch lookup top atSite inside listed seen shared

end Probe.MemberArguments

namespace Probe.MemberArguments
open Kernel Kernel.MemberEntry

/-- The call actually selected as the assignment's right side contributes
its row before the target is evaluated. -/
example {c : MemberCtx} {p : SPos} {n : Tree} {target : SRoot} {ck : List Tree}
    (set : n.prod = "set_stmt")
    (rhs : c.assigned? p n = some (target, .node "expr" [.node "call" ck])) :
    ∃ depth, c.treeAccesses p (depth+1) true (.node "call" ck) ⊆ c.plainAccesses p n :=
  assignedCallAccesses set rhs

end Probe.MemberArguments

namespace Probe.MemberArguments
open Kernel Kernel.CallProof Kernel.MemberEntry

/-- Select the actual statement and launch before following the
parameter's binding to the indexed copy. -/
example {code : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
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
      bindings[idx]? = some (e.param, Held.ref dest []) ∧ child.reached dest = copyPlace (y,0) i :=
  launchedCallWrite L batch lookup top atSite inside listed seen shared found member ctx stmt set rhs
    call fn decl effect write whole arg borrow scope row path

end Probe.MemberArguments

namespace Probe.MemberArguments
open Kernel Kernel.CallProof Kernel.MemberEntry

/-- For a run, the selected statement's own scope supplies the seen
name. The launch must leave a non-reference binding at its old home. -/
example {code : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
    {p j : Nat} {st child : Strand SourcePt} {g f : Frame SourcePt} {es : Entries}
    {cs : List Cell} {q : SourcePt} {y : StrandId} {k : MemberKey}
    (L : MemberLaunch code env ms p j st g es cs q y k)
    (batch : SourceBatch code (ms j) (ms (j+1)) st g es cs q)
    (lookup : (ms (j+1)).strand? y = some child) (top : child.frames = [f])
    {site : SourceSite} (atSite : code.code.siteAt g.point = some site)
    (run : site.form = .run) {fn : SourceFn} (found : code.code.base.source.fn? site.fn = some fn)
    {w : MemberAt} (inside : f.point.inside = some w)
    {i : Nat} {x : SiteCell} (listed : (site.cells code.code.base.params code.code.base.source)[i]? = some x)
    {name : String} (scope : (scopeAt fn f.point.pos).lookup name = some x.root)
    (plain : isReference fn ((fnPositions fn).length + 1) x.root = false) :
    child.reached (Place.binding (w.home f.act x.root) x.root) = copyPlace (y,0) i := by
  obtain ⟨seen, shared⟩ := statementCellName L batch lookup top atSite run found inside scope plain
  exact (launchedCellHome L batch lookup top atSite inside listed seen shared).2

end Probe.MemberArguments

namespace Probe.MemberArguments
open Kernel Kernel.CallProof Kernel.MemberEntry

/-- Start with the child's own target. Recover the statement index and
the starter's home without an extra membership or redirect witness. -/
example {code : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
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
    s.takesAt (copyPlace (y,0) i) w = true :=
  statementMark L batch lookup top atSite run found inside listed plain how assigned path

end Probe.MemberArguments

namespace Probe.MemberArguments
open Kernel Kernel.CallProof Kernel.MemberEntry

/-- The iteration uses its starter's copy of a scoped cell, even when
the guard read its references in an enclosing member. -/
example {code : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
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
    (starter : (ms n.val).strand? st.id = some parent) (head : parent.frames.head? = some frame)
    (pos : frame.point.pos = site.first)
    (row : Code.rowAt code frame.point frame.act = DescribeProof.Loop.withinFrame frame.point.inside
      frame.act (loopHeaderRow fn {frame.point with caller := none} frame.act))
    {events : List RowEvent}
    (ran : execRow parent.reach (Code.rowAt code frame.point frame.act) (ms n.val).store [] =
      .ok (ms n.val).store events (.goto g.point)) :
    child.reached (Place.binding (w.home f.act x.root) x.root) = copyPlace (y,0) i :=
  iterationCellHome L batch lookup top atSite loop found inside listed info scope other plain
    (n := n) starter head pos row ran

end Probe.MemberArguments

namespace Probe.MemberArguments
open Kernel Kernel.CallProof Kernel.MemberEntry

/-- Read the name at the first executable statement after any leading
invariants. The cell table must exclude the iteration binder. -/
example {code : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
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
    {h : HeaderInfo} {b : Counted} (counts : DescribeProof.RootTypes.Counts fn site.first h)
    (counter : h.counted = some b)
    {body : List Tree} {idx : Nat} (block : blockAt fn.body (site.first ++ [0]) = some body)
    (first : firstRunnable body 0 = some idx) (atBody : f.point.pos = site.first ++ [0,idx])
    {name : String} (scope : (scopeAt fn f.point.pos).lookup name = some x.root)
    (plain : isReference fn ((fnPositions fn).length + 1) x.root = false)
    {n : Fin j} {parent : Strand SourcePt} {frame : Frame SourcePt}
    (starter : (ms n.val).strand? st.id = some parent) (head : parent.frames.head? = some frame)
    (pos : frame.point.pos = site.first)
    (row : Code.rowAt code frame.point frame.act = DescribeProof.Loop.withinFrame frame.point.inside
      frame.act (loopHeaderRow fn {frame.point with caller := none} frame.act))
    {events : List RowEvent}
    (ran : execRow parent.reach (Code.rowAt code frame.point frame.act) (ms n.val).store [] =
      .ok (ms n.val).store events (.goto g.point)) :
    child.reached (Place.binding (w.home f.act x.root) x.root) = copyPlace (y,0) i := by
  rw [atBody] at scope
  obtain ⟨outer, other⟩ := iterationScope loop found listed info counts counter block first scope
  exact iterationCellHome L batch lookup top atSite loop found inside listed info outer other plain
    (n := n) starter head pos row ran

end Probe.MemberArguments

namespace Probe.MemberArguments
open Kernel Kernel.CallProof Kernel.MemberEntry

example {code : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
    {p j : Nat} {st child : Strand SourcePt} {g f : Frame SourcePt} {es : Entries}
    {cs : List Cell} {q : SourcePt} {y : StrandId} {k : MemberKey}
    (L : MemberLaunch code env ms p j st g es cs q y k)
    (batch : SourceBatch code (ms j) (ms (j+1)) st g es cs q)
    (lookup : (ms (j+1)).strand? y = some child) (top : child.frames = [f])
    {site : SourceSite} (atSite : code.code.siteAt g.point = some site)
    (loop : site.form ≠ .run) {fn : SourceFn} (found : code.code.base.source.fn? site.fn = some fn)
    {i : Nat} {x : SiteCell} (listed : (site.cells code.code.base.params code.code.base.source)[i]? = some x)
    {pi : PosInfo} (info : posInfo fn site.first = some pi)
    {h : HeaderInfo} {b : Counted} (counts : DescribeProof.RootTypes.Counts fn site.first h)
    (counter : h.counted = some b)
    (phase : f.point.phase = 0)
    {name : String} (scope : (scopeAt fn f.point.pos).lookup name = some x.root) :
    (scopeAt fn site.first).lookup name = some x.root ∧ x.root ≠ loopBinder pi.stmt site.first := by
  obtain ⟨body, idx, block, first, atBody⟩ :=
    iterationStart L batch lookup top atSite loop found counts counter phase
  rw [atBody] at scope
  exact iterationScope loop found listed info counts counter block first scope

end Probe.MemberArguments

namespace Probe.MemberArguments
open Kernel Kernel.CallProof Kernel.MemberEntry

/-- No join can be the first instruction. An iteration without a
runnable statement finishes at its birth store without an access. -/
example {code : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
    {p j : Nat} {st child : Strand SourcePt} {g f : Frame SourcePt} {es : Entries}
    {cs : List Cell} {q : SourcePt} {y : StrandId} {k : MemberKey}
    (L : MemberLaunch code env ms p j st g es cs q y k)
    (batch : SourceBatch code (ms j) (ms (j+1)) st g es cs q)
    (lookup : (ms (j+1)).strand? y = some child) (top : child.frames = [f])
    {site : SourceSite} (atSite : code.code.siteAt g.point = some site)
    (loop : site.form ≠ .run) {fn : SourceFn} (found : code.code.base.source.fn? site.fn = some fn)
    {h : HeaderInfo} {b : Counted} (counts : DescribeProof.RootTypes.Counts fn site.first h)
    (counter : h.counted = some b)
    {row : Row SourcePt} {t : Store} {events : List RowEvent}
    (cut : RowPrefix child.reach (Code.rowAt code f.point f.act) (ms (j+1)).store row t events) :
    f.point.phase ≠ 5 ∧
      ((∃ body idx, blockAt fn.body (site.first ++ [0]) = some body ∧
        firstRunnable body 0 = some idx ∧ f.point.pos = site.first ++ [0,idx] ∧ f.point.phase = 0) ∨
       (row = .finish (.ret []) ∧ t = (ms (j+1)).store ∧ events = [])) :=
  iterationCut L batch lookup top atSite loop found counts counter cut

end Probe.MemberArguments

namespace Probe.MemberArguments
open Kernel Kernel.CallProof Kernel.MemberEntry

/-- The return case needs no symbolic header or binder hypothesis. -/
example {code : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
    {p j : Nat} {st child : Strand SourcePt} {g f : Frame SourcePt} {es : Entries}
    {cs : List Cell} {q : SourcePt} {y : StrandId} {k : MemberKey}
    (L : MemberLaunch code env ms p j st g es cs q y k)
    (batch : SourceBatch code (ms j) (ms (j+1)) st g es cs q)
    (lookup : (ms (j+1)).strand? y = some child) (top : child.frames = [f])
    {site : SourceSite} (atSite : code.code.siteAt g.point = some site)
    (loop : site.form ≠ .run) (formed : SitesFormed code.code)
    {row : Row SourcePt} {t : Store} {events : List RowEvent}
    (cut : RowPrefix child.reach (Code.rowAt code f.point f.act) (ms (j+1)).store row t events) :
    ∃ fn, code.code.base.source.fn? site.fn = some fn ∧ f.point.phase ≠ 5 ∧
      ((∃ body idx, blockAt fn.body (site.first ++ [0]) = some body ∧
        firstRunnable body 0 = some idx ∧ f.point.pos = site.first ++ [0,idx] ∧ f.point.phase = 0) ∨
       (row = .finish (.ret []) ∧ t = (ms (j+1)).store ∧ events = [])) :=
  formedIterationCut L batch lookup top atSite loop formed cut

end Probe.MemberArguments

namespace Probe.MemberArguments
open Kernel Kernel.MemberEntry

/-- The type lookup that admitted this numbered cell cannot also
supply a reference, even when the candidate is in a different member. -/
example {prm : RowParams} {src : Source} {site : SourceSite}
    {fn : SourceFn} (found : src.fn? site.fn = some fn)
    {i : Nat} {x : SiteCell} (listed : (site.cells prm src)[i]? = some x)
    {t : MT} (lookup : (siteBindings src fn prm).lookup x.root = some t) :
    t.isRef = false := by
  obtain ⟨u, typed, _, _⟩ := cellCandidate found listed
  cases Option.some.inj (lookup.symm.trans typed)
  rfl

/-- For an iteration the source witness belongs to that very loop.
Its position can be later than the first statement. -/
example {prm : RowParams} {src : Source} {site : SourceSite}
    (loop : site.form ≠ .run) {fn : SourceFn} (found : src.fn? site.fn = some fn)
    {i : Nat} {x : SiteCell} (listed : (site.cells prm src)[i]? = some x) :
    ∃ p n name, (p,n) ∈ (SoloMember.iteration site.first).statementNodes fn ∧
      name ∈ (MemberCtx.of prm src fn site.outer (.iteration site.first)).mayCell n ∧
      (scopeAt fn p).lookup name = some x.root := by
  obtain ⟨_, _, _, m, member, _, use⟩ := cellCandidate found listed
  have solo : site.solo = [.iteration site.first] := by
    unfold SourceSite.solo
    cases h : site.form
    · exact (loop h).elim
    all_goals rfl
  rw [solo, List.mem_singleton] at member
  subst m
  exact use

end Probe.MemberArguments

namespace Probe.MemberArguments
open Kernel Kernel.MemberEntry

/-- Both endpoint locations and the executable header come from the
same earlier frame, even under a member's relocation. -/
example {code : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
    {j : Nat} {st parent : Strand SourcePt} {g frame : Frame SourcePt} {fs : List (Frame SourcePt)}
    {site : SourceSite} (atSite : code.code.siteAt g.point = some site)
    (loop : site.form ≠ .run) {fn : SourceFn} (found : code.code.base.source.fn? site.fn = some fn)
    {pi : PosInfo} (info : posInfo fn site.first = some pi)
    {n : Fin j} (starter : (ms n.val).strand? st.id = some parent)
    (frames : parent.frames = frame :: fs)
    (own : frame.act = g.act)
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
      g.point.refs.map Prod.fst ⊆ usedRefs fn [site.first] ∧
      (∀ p, RunTo code env ms p → j < p →
        (∀ l, n.val < l → l < j → (ms l).strand? st.id = some st) →
        Preparation code env ms j st g) := by
  obtain ⟨input, _, names, prep⟩ :=
    guardInput atSite loop found info (n := n) starter frames own step name pos phase role ran low high
  exact ⟨input, names, prep⟩

end Probe.MemberArguments

namespace Probe.MemberArguments
open Kernel Kernel.CallProof Kernel.MemberEntry

/-- The pre-read must precede this launch even if it launches on
the last turn. Other strands can take any number of intervening steps. -/
example {code : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
    {p j : Nat} {st : Strand SourcePt} {g : Frame SourcePt} {es : Entries}
    {cs : List Cell} {q : SourcePt} {y : StrandId} {k : MemberKey}
    (run : RunTo code env ms p)
    (L : MemberLaunch code env ms p j st g es cs q y k)
    (need : g.point.refs ≠ [] ∨ ∃ site, code.code.siteAt g.point = some site ∧ site.form ≠ .run) :
    ∃ n : Fin j, (ms n.val).strand? st.id ≠ some st ∧
      (∀ l, n.val < l → l ≤ j → (ms l).strand? st.id = some st) ∧
      (∀ parent, (ms n.val).strand? st.id = some parent → parent.mode = .run →
        stepBy code env (ms n.val) st.id = some (ms (n.val+1))) := by
  obtain ⟨n, _, _, changed, stable, turn⟩ := launchPredecessor run L need
  exact ⟨n, changed, stable, turn⟩

end Probe.MemberArguments

namespace Probe.MemberArguments
open Kernel Kernel.MemberEntry Kernel.CallProof

/-- Locate the arrival even when the prior mode did not run a row.
A nonzero step count excludes creation at this turn. -/
example {code : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
    {p j : Nat} {st : Strand SourcePt} {g : Frame SourcePt} {es : Entries}
    {cs : List Cell} {q : SourcePt} {y : StrandId} {k : MemberKey}
    (run : RunTo code env ms p)
    (L : MemberLaunch code env ms p j st g es cs q y k)
    (need : g.point.refs ≠ [] ∨ ∃ site, code.code.siteAt g.point = some site ∧ site.form ≠ .run)
    (advanced : st.steps ≠ 0) :
    ∃ n : Fin j, ∃ parent frame fs,
      (ms n.val).strand? st.id = some parent ∧ parent.frames = frame :: fs ∧
      stepBy code env (ms n.val) st.id = some (ms (n.val+1)) ∧
      st.steps = parent.steps + 1 ∧
      (∀ l, n.val < l → l < j → (ms l).strand? st.id = some st) ∧
      ∃ a ∈ stepArrivals (ms n.val) (ms (n.val+1)), a.strand = st.id ∧ a.frame = g := by
  obtain ⟨n, _, stable, arrival, born | ⟨parent,frame,fs,old,stack,step,count,_⟩⟩ :=
    launchArrival run L need
  · exact (advanced born.1).elim
  exact ⟨n,parent,frame,fs,old,stack,step,count,fun l lt h => stable l lt (Nat.le_of_lt h),arrival⟩

end Probe.MemberArguments
