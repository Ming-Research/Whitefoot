import Whitefoot.DescribeProof.Expressions.RowReads
import Whitefoot.SafetyProof.MemberOperands
import Whitefoot.SafetyProof.MemberSelection

namespace Probe.MemberOperands
open Kernel Kernel.MemberEntry Kernel.CallProof

/-- Both cuts use the same indexed launch. The counter is read from the
qualified root at the current cut, even if another root changed. -/
example {R : Reader} {src : SourceProgram} {start : EntryStart} {received : start.Formed}
    {env : Env} {m b : Machine SourcePt} {y : StrandId} {k : MemberKey}
    {permits : HostPermits} (w : Witness R) (accepts : R.Accepts src)
    (base : R.TrustedBase permits src env start)
    (names : ReaderNames (R.code src).base.params (R.code src).base.source)
    (past : PrefixInduction.Before (R.started src start received) env (fun u =>
      ¬ Race u.trace ∧ StorePlain u.store ∧ StoredHandlesLive u ∧ HandlesCountedIn u) m)
    (birth : MemberStart (R.started src start received) env m y k b)
    (inputs : ∀ ms p j, ∀ run : RunTo (R.started src start received) env ms p,
      ms p = m → ms (j+1) = b → ∀ st g es cs q,
      ∀ L : MemberLaunch (R.started src start received) env ms p j st g es cs q y k,
      LaunchInputs w src start received run L) :
    ∃ ms p j, ∃ run : RunTo (R.started src start received) env ms p,
      ms p = m ∧ ms (j+1) = b ∧
      Layers (R.started src start received) env (R.judges src) (R.views src) ms p j y ∧
      ∃ st g es cs q, ∃ L : MemberLaunch (R.started src start received) env ms p j st g es cs q y k,
        BirthValues w src start received run L ∧
        ∃ child : Strand SourcePt, ∃ f : Frame SourcePt,
          b.strand? y = some child ∧ child.frames.head? = some f ∧
          f.point = (es[k.index]'L.index).1 ∧ f.act = (y,0) ∧
          child.reach.holding = st.reach.holding ∧ child.writes = st.reach.writeHolding ∧
          ∀ site, (R.code src).siteAt g.point = some site → site.form ≠ .run →
            ∃ fn pi lo hi refs inside,
              (R.code src).base.source.fn? site.fn = some fn ∧ posInfo fn site.first = some pi ∧
              g.point.caller = some (.launch (some (lo,hi)) refs inside) ∧
              lo ≤ lo + k.index ∧ lo + k.index < hi ∧ 0 ≤ lo + k.index ∧ lo + k.index < 2^64 ∧
              ∀ h counter, DescribeProof.RootTypes.Counts fn site.first h → h.counted = some counter →
                let root := Root.binding f.act counter.root
                b.store.root? root = some (.owned (.int 64 false (lo + k.index))) ∧
                ∀ row s events, RowPrefix child.reach (Code.rowAt (R.started src start received) f.point f.act)
                  b.store row s events →
                  (∀ a ∈ RowEvent.accesses events, a.writes = true → a.place.root ≠ root) →
                  ∀ z, s.root? root = some (.owned (.int 64 false z)) ↔ z = lo + k.index := by
  obtain ⟨ms,p,j,run,last,post,layers,st,g,es,cs,q,L,batch,values,copies⟩ :=
    sourceValues w accepts base names (received := received) past birth inputs
  subst b
  obtain ⟨child,f,look,top,point,act,holding,writes,iterations⟩ := firstIteration values batch
  refine ⟨ms,p,j,run,last,rfl,layers,st,g,es,cs,q,L,values,child,f,look,top,point,act,holding,writes,?_⟩
  intro site atSite loop
  obtain ⟨fn,pi,lo,hi,refs,inside,found,pos,caller,low,high,zero,bound,get⟩ :=
    iterations site atSite loop
  refine ⟨fn,pi,lo,hi,refs,inside,found,pos,caller,low,high,zero,bound,?_⟩
  intro h counter counts counted
  have read := get h counter counts counted
  exact ⟨(read _ _ _ .entry (by simp [RowEvent.accesses]) _).mpr rfl, read⟩

end Probe.MemberOperands

namespace Probe.MemberOperands
open Kernel Kernel.MemberEntry Kernel.CallProof

variable {code : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
  {p j : Nat} {st child : Strand SourcePt} {g f : Frame SourcePt} {es : Entries}
  {cs : List Cell} {q : SourcePt} {y : StrandId} {k : MemberKey}
  (L : MemberLaunch code env ms p j st g es cs q y k)
  (batch : SourceBatch code (ms j) (ms (j+1)) st g es cs q)
  (lookup : (ms (j+1)).strand? y = some child)
  {row : Row SourcePt} {s : Store} {events : List RowEvent}
  (path : RowPrefix child.reach (Code.rowAt code f.point f.act) (ms (j+1)).store row s events)
  (dest : Place)
  (kept : ∀ a ∈ RowEvent.accesses events, a.writes = true → a.place.overlaps (child.reached dest) = false)

include L batch lookup path kept in
example {c : CellPlaces} {dst : Place}
    (hit : (newCopies cs (y,0)).find? (fun (cell, _) => cell.covers dest) = some (c,dst)) :
    ∃ i cl, cs[i]? = some cl ∧ c = cl.places ∧ dst = copyPlace (y,0) i ∧
      (child.reached dest).root = dst.root ∧
      (∀ n, (child.reached dest).root = (copyPlace (y,0) n).root → n = i) ∧
      s.get? (child.reached dest) = StorePut.descend cl.family.initialCopy ((c.below dest).getD []) :=
  firstHit L batch lookup path dest kept hit

include L lookup path kept in
example (miss : (newCopies cs (y,0)).find? (fun (cell, _) => cell.covers dest) = none)
    (live : (ms j).store.rootExists (st.reached dest).root = true) :
    child.reached dest = st.reached dest ∧
    s.get? (child.reached dest) = (ms j).store.get? (st.reached dest) :=
  firstMiss L lookup path dest kept miss live

end Probe.MemberOperands

namespace Probe.MemberOperands
open Kernel Kernel.MemberEntry Kernel.CallProof

/-- At entry the new holder has its own binding event. No event of the
child has run, so no action correspondence is needed at this cut. -/
example {R : Reader} {src : SourceProgram} {start : EntryStart} {received : start.Formed}
    {env : Env} {ms : Nat → Machine SourcePt} {p j : Nat}
    {st child : Strand SourcePt} {g f : Frame SourcePt} {es : Entries}
    {cs : List Cell} {q : SourcePt} {y : StrandId} {k : MemberKey}
    {w : Witness R} {run : RunTo (R.started src start received) env ms p}
    {L : MemberLaunch (R.started src start received) env ms p j st g es cs q y k}
    (values : BirthValues w src start received run L)
    (look : (ms (j+1)).strand? y = some child) (top : child.frames.head? = some f)
    {prior rest : List (String × Held)} {x : String} {v : Held}
    {c : Ctx R.BodyTy} {a : AState R.BodyTy} {place : RPlace R.BodyTy}
    (saved : g.point.refs = prior ++ (x,v)::rest) (last : x ∉ rest.map Prod.fst)
    (use : Uses w src (es[k.index]'L.index).1 c a place x) :
    (ms (j+1)).store.root? (.binding (y,0) x) = some v ∧
    ∃ ts d, v.targets = some ts ∧ Selected (.binding (y,0) x) ts v.support d
      ((ms (j+1)).afterRow y (ms (j+1)).store []).trace := by
  apply firstReference values look top saved last use RowPrefix.entry
  · simp [RowEvent.accesses]
  · intro ts _ left ev right split
    simp at split

/-- A prefix of reads, including reads of other roots, preserves the
installed holder without any edit or completed-row premise. -/
example {R : Reader} {src : SourceProgram} {start : EntryStart} {received : start.Formed}
    {env : Env} {ms : Nat → Machine SourcePt} {p j : Nat}
    {st child : Strand SourcePt} {g f : Frame SourcePt} {es : Entries}
    {cs : List Cell} {q : SourcePt} {y : StrandId} {k : MemberKey}
    {w : Witness R} {run : RunTo (R.started src start received) env ms p}
    {L : MemberLaunch (R.started src start received) env ms p j st g es cs q y k}
    (values : BirthValues w src start received run L)
    (look : (ms (j+1)).strand? y = some child) (top : child.frames.head? = some f)
    {prior rest : List (String × Held)} {x : String} {v : Held}
    {c : Ctx R.BodyTy} {a : AState R.BodyTy} {place : RPlace R.BodyTy}
    (saved : g.point.refs = prior ++ (x,v)::rest) (last : x ∉ rest.map Prod.fst)
    (use : Uses w src (es[k.index]'L.index).1 c a place x)
    {row : Row SourcePt} {t : Store} {events : List RowEvent}
    (path : RowPrefix child.reach (Code.rowAt (R.started src start received) f.point f.act)
      (ms (j+1)).store row t events)
    (reads : ∀ ev ∈ events, ev.IsRead) :
    t.root? (.binding (y,0) x) = some v ∧
    ∃ ts d, v.targets = some ts ∧ Selected (.binding (y,0) x) ts v.support d
      ((ms (j+1)).afterRow y t events).trace :=
  firstReadReference values look top saved last use path reads

end Probe.MemberOperands

namespace Probe.MemberOperands
open Kernel Kernel.MemberEntry Kernel.CallProof

variable {code : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
  {p j : Nat} {st child : Strand SourcePt} {g f : Frame SourcePt} {es : Entries}
  {cs : List Cell} {q : SourcePt} {y : StrandId} {k : MemberKey}
  (L : MemberLaunch code env ms p j st g es cs q y k)
  (lookup : (ms (j+1)).strand? y = some child)
  {dest : Place} {s : Store} {events : List RowEvent} {next : Held → Row SourcePt}

include L lookup in
example (path : RowPrefix child.reach (Code.rowAt code f.point f.act) (ms (j+1)).store
      (.read dest next) s events)
    (miss : (newCopies cs (y,0)).find? (fun (cell, _) => cell.covers dest) = none)
    (live : (ms j).store.rootExists (st.reached dest).root = true)
    (kept : ∀ a ∈ RowEvent.accesses events, a.writes = true → a.place.overlaps (child.reached dest) = false)
    {v : Held} (get : (ms j).store.get? (st.reached dest) = some v)
    (allowed : ({kind := .read, place := st.reached dest} : Access).admitted st.reach.holding = true) :
    (∃ h, s.get? (child.reached dest) = some h) ∧
    ({kind := .read, place := child.reached dest} : Access).admitted child.reach.holding = true :=
  ⟨⟨v, (firstMiss L lookup path dest kept miss live).2.trans get⟩,
    firstAdmission L lookup ⟨.read,dest,false,false,[]⟩ (fun _ => allowed)⟩

include L lookup in
example (mark : Bool)
    (allowed : (newCopies cs (y,0)).find? (fun (cell, _) => cell.covers dest) = none →
      ({kind := .consume, place := st.reached dest, updateTarget := mark} : Access).admitted st.writes = true) :
    ({kind := .consume, place := child.reached dest, updateTarget := mark} : Access).admitted child.writes = true :=
  firstAdmission L lookup ⟨.consume,dest,false,mark,[]⟩ allowed

include L lookup in
example (allowed : (newCopies cs (y,0)).find? (fun (cell, _) => cell.covers dest) = none →
      ({kind := .write, place := st.reached dest, claim := true} : Access).admitted st.writes = true) :
    ({kind := .write, place := child.reached dest, claim := true} : Access).admitted child.writes = true :=
  firstAdmission L lookup ⟨.write,dest,true,false,[]⟩ allowed

/-- An empty range still carries a base. A direct removal precludes a
surviving selection even before any subsequent control transfer. -/
example {R : Reader} {w : Witness R} {src : SourceProgram} {c : Ctx R.BodyTy}
    {input mid : AState R.BodyTy} {x : String} {support : RefSupport} {e : Event}
    (action : PrefixAction w src code env ms j f c input x [] support (ms j).trace.size e)
    (direct : c.body.rowCalls.contains c.node = true)
    {node} (atNode : c.body.nodes[c.node]? = some node)
    {loc ty xl} (window : WindowIn c input node.evs [] support mid loc ty .removes xl
      (w.ownVal (ms j) f) (ms j).store f.act) : False := by
  exact Bool.noConfusion (direct.symm.trans (action.window atNode window).1)

end Probe.MemberOperands

namespace Probe.MemberOperands
open Kernel Kernel.CallProof Kernel.MemberEntry

/-- A write after replacing an aggregate takes its slot bound from the
new parts. The slot itself may be vacant. -/
example {code : Started SiteCode} {ms : Nat → Machine SourcePt} {j : Nat}
    {child : Strand SourcePt} {f : Frame SourcePt}
    {x dest : Place} {hp : Bool} {tag i : Nat} {parts : Parts} {v : Owned}
    {next rest : Row SourcePt} {s t u : Store} {pre added events : List RowEvent} {a : Access}
    (before : RowPrefix child.reach (Code.rowAt code f.point f.act) (ms (j+1)).store
      (.write x (.owned (.agg hp tag parts)) next) s pre)
    (edit : RowAdvance child.reach (.write x (.owned (.agg hp tag parts)) next) s a added next t)
    (later : RowPrefix child.reach (Code.rowAt code f.point f.act) (ms (j+1)).store
      (.write dest (.owned v) rest) u events)
    (lt : (RowEvent.accesses pre).length < (RowEvent.accesses events).length)
    (apart : ∀ b ∈ (RowEvent.accesses events).drop ((RowEvent.accesses pre).length + 1),
      b.writes = true → b.place.overlaps a.place = false)
    (slot : child.reached dest = a.place.below [i]) (bound : i < parts.length) :
    ({kind := .write, place := child.reached dest} : Access).defined u child.writes = true ∧
    u.takesAt (child.reached dest) v = true :=
  slotAfterWrite before edit later lt apart slot bound

end Probe.MemberOperands

namespace Probe.MemberOperands
open Kernel Kernel.MemberEntry

/-- Earlier claims may have replaced the word. Its current value is
available without assuming that the next claim succeeds. -/
example {code : Started SiteCode} {child : Strand SourcePt} {f : Frame SourcePt}
    {birth t : Store} {dest : Place} {o : ObjId} {events : List RowEvent}
    {update : Held → Option Held} {next : Held → Row SourcePt}
    (path : RowPrefix child.reach (Code.rowAt code f.point f.act) birth
      (.claim dest update next) t events)
    (word : child.reached dest = ⟨.word o, []⟩)
    (present : (birth.root? (.word o)).isSome = true) :
    ({kind := .write, place := child.reached dest, claim := true} : Access).admitted child.writes = true ∧
    ∃ old, t.get? (child.reached dest) = some old ∧
      ∀ v, update old = some v → match v with
        | .owned w => t.takesAt (child.reached dest) w = true
        | .ref .. | .range .. => (child.reached dest).path = [] :=
  claimWord path word present

end Probe.MemberOperands

namespace Probe.MemberOperands
open Kernel Kernel.CallProof Kernel.MemberEntry

/-- Use the starter's typed handle before launch. The child's row may
already have claimed the word, even when the next access is a read. -/
example {R : Reader} {src : SourceProgram} {start : EntryStart} {received : start.Formed}
    {env : Env} {ms : Nat → Machine SourcePt} {p j : Nat} {st child : Strand SourcePt}
    {g f : Frame SourcePt} {es : Entries} {cs : List Cell} {q : SourcePt}
    {y : StrandId} {k : MemberKey} (w : Witness R)
    (L : MemberLaunch (R.started src start received) env ms p j st g es cs q y k)
    (batch : SourceBatch (R.started src start received) (ms j) (ms (j+1)) st g es cs q)
    (words : WordsThere (R.cells src) (R.bodies src) w.nodeOf (ms j))
    {place : Place} {o : ObjId} {ty : R.BodyTy}
    (handle : (ms j).store.get? place = some (.owned (.handle o)))
    (address : RowEdit.addressTy (R.cells src) (ms j).store
      (stackRootTy (R.bodies src) w.nodeOf (readFrames w.nodeOf st.frames) (ms j).store) place = some ty)
    (names : (R.cells src).namesWord ty = true)
    (lookup : (ms (j+1)).strand? y = some child) (top : child.frames = [f])
    {row : Row SourcePt} {t : Store} {events : List RowEvent}
    (path : RowPrefix child.reach (Code.rowAt (R.started src start received) f.point f.act)
      (ms (j+1)).store row t events) :
    f.point = (es[k.index]'L.index).1 ∧ f.act = (y,0) ∧ ∃ h, t.get? ⟨.word o, []⟩ = some h :=
  launchedWord w L batch words handle address names lookup top path

/-- Even inherited copy layers only redirect binding roots. -/
example {code : Started SiteCode} {env : Env} {m : Machine SourcePt}
    {child : Strand SourcePt} {y : StrandId} (reach : Reaches code env (Machine.start code) m)
    (lookup : m.strand? y = some child) (o : ObjId) :
    child.reached ⟨.word o, []⟩ = ⟨.word o, []⟩ :=
  wordReached reach lookup o

/-- The supplied claim names the word directly. Recover the operands at
the actual cut without an extra hypothesis about the child's redirects. -/
example {R : Reader} {src : SourceProgram} {start : EntryStart} {received : start.Formed}
    {env : Env} {ms : Nat → Machine SourcePt} {p j : Nat} {st child : Strand SourcePt}
    {g f : Frame SourcePt} {es : Entries} {cs : List Cell} {q : SourcePt}
    {y : StrandId} {k : MemberKey} (w : Witness R)
    (L : MemberLaunch (R.started src start received) env ms p j st g es cs q y k)
    (batch : SourceBatch (R.started src start received) (ms j) (ms (j+1)) st g es cs q)
    (words : WordsThere (R.cells src) (R.bodies src) w.nodeOf (ms j))
    {place : Place} {o : ObjId} {ty : R.BodyTy}
    (handle : (ms j).store.get? place = some (.owned (.handle o)))
    (address : RowEdit.addressTy (R.cells src) (ms j).store
      (stackRootTy (R.bodies src) w.nodeOf (readFrames w.nodeOf st.frames) (ms j).store) place = some ty)
    (names : (R.cells src).namesWord ty = true)
    (lookup : (ms (j+1)).strand? y = some child) (top : child.frames = [f])
    {update : Held → Option Held} {next : Held → Row SourcePt}
    {t : Store} {events : List RowEvent}
    (path : RowPrefix child.reach (Code.rowAt (R.started src start received) f.point f.act)
      (ms (j+1)).store (.claim ⟨.word o, []⟩ update next) t events) :
    let dest := child.reached ⟨.word o, []⟩
    ({kind := .write, place := dest, claim := true} : Access).admitted child.writes = true ∧
    ∃ old, t.get? dest = some old ∧
      ∀ v, update old = some v → match v with
        | .owned value => t.takesAt dest value = true
        | .ref .. | .range .. => dest.path = [] :=
  launchedClaim w L batch words handle address names lookup top path

end Probe.MemberOperands

namespace Probe.MemberOperands
open Kernel Kernel.CallProof Kernel.MemberEntry

/-- The same index selects a statement's source position and its frame.
Loop iterations share a static member but receive different bindings. -/
example {code : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
    {p j : Nat} {st child : Strand SourcePt} {g f : Frame SourcePt} {es : Entries}
    {cs : List Cell} {q : SourcePt} {y : StrandId} {k : MemberKey}
    (L : MemberLaunch code env ms p j st g es cs q y k)
    (batch : SourceBatch code (ms j) (ms (j+1)) st g es cs q)
    (lookup : (ms (j+1)).strand? y = some child) (top : child.frames = [f])
    {site : SourceSite} (atSite : code.code.siteAt g.point = some site) :
    ∃ fn m, code.code.base.source.fn? site.fn = some fn ∧
      site.solo[if site.form == .run then k.index else 0]? = some m ∧
      f.act = (y,0) ∧
      ((∃ pos, site.form = .run ∧ m = .statement site.first pos ∧
        site.positions[k.index]? = some pos ∧
        siteMember code.code.base.params code.code.base.source site fn g.point.inside g.act
          g.point.refs pos = .ok (f.point, (es[k.index]'L.index).2)) ∨
       (site.form ≠ .run ∧ m = .iteration site.first ∧
        ∃ pi pos phase passed lo hi refs inside,
          posInfo fn site.first = some pi ∧
          enterWith fn.body site.first 0 = some ((pos,phase),passed) ∧
          g.point.caller = some (.launch (some (lo,hi)) refs inside) ∧
          k.index < (hi - lo).toNat ∧
          let w := loopMember site.fn fn g.point.inside g.act site.first pi (g.point.refs.map (·.1))
          f.point = w.next {fn := site.fn, pos, phase} ∧
          (es[k.index]'L.index).2 = (loopBinder pi.stmt site.first, Held.owned (.int 64 false (lo + k.index))) ::
            (w.inputs ++ g.point.refs))) :=
  indexedEntry L batch lookup top atSite

end Probe.MemberOperands
