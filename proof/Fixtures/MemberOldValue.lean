import Whitefoot.SafetyProof.FirstMarks
import Whitefoot.SafetyProof.MemberOldValue
import Whitefoot.SafetyProof.MemberOperands
import Fixtures.AccumulatedForms

namespace Probe.MemberOldValue
open Kernel

/-- The read and every later use of a temporary are checked in the same
member, without executing any of the later statements. -/
example {prm : RowParams} {src : Source} {s : SourceSite} (site : s ∈ sitesOf prm src)
    {f : SourceFn} (fn : src.fn? s.fn = some f) {m : SoloMember} (member : m ∈ s.solo)
    {i : Nat} (listed : i < (s.cells prm src).length)
    {p : SPos} (here : p ∈ m.positions f) {a : FootAccess SitePlace} {old : Bool}
    (read : a ∈ (s.ctx prm src f m).statementAccesses p) (use : a.use = .cellRead i old) :
    old = true ∧ ∀ q ∈ m.positions f, ∀ t, (s.ctx prm src f m).stmt? q = some t →
      (s.ctx prm src f m).misuses q t i = false :=
  MemberEntry.oldRead site fn member listed here read use

end Probe.MemberOldValue

namespace Probe.MemberOldValue
open Kernel AccumulatedForms

/-- In each loop the first statement copies s to t. Check that read
and the next use separately, including where no site is granted. -/
private def throughTemporary (body : List String) : Option Bool := do
  let src := withArray 64 ("    let t = s;" :: body)
  let f ← src.fn? "main"
  let c := MemberCtx.of DerivedSites.params src f [] (.iteration [2]) [binderName "s" [0]]
  guard ((c.statementAccesses [2,0,0]).any fun a => match a.use with
    | .cellRead 0 true => true
    | _ => false)
  let t ← c.stmt? [2,0,1]
  return c.misuses [2,0,1] t 0

#eval show IO Unit from do
  let update := "    set s = t +wrap 1_u64;"
  unless throughTemporary [update] == some false do throw <| IO.userError "lost old value"
  unless throughTemporary ["    let x = a[t];", update] == some true do throw <| IO.userError "index"
  unless throughTemporary ["    let d = t - 1_u64;", update] == some true do throw <| IO.userError "subtraction"

end Probe.MemberOldValue

namespace Probe.MemberOldValue
open Kernel Kernel.CallProof Kernel.MemberEntry

/-- The first matching copy is the cell of the statement's read. A
loop uses its single static view for every dynamic member number. -/
example {code : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
    {p j : Nat} {st child : Strand SourcePt} {g f : Frame SourcePt} {es : Entries}
    {cs : List Cell} {q : SourcePt} {y : StrandId} {k : MemberKey}
    (L : MemberLaunch code env ms p j st g es cs q y k)
    (batch : SourceBatch code (ms j) (ms (j+1)) st g es cs q)
    (lookup : (ms (j+1)).strand? y = some child) (top : child.frames = [f])
    {dest : Place} {next : Held → Row SourcePt} {s : Store} {events : List RowEvent}
    (path : RowPrefix child.reach (Code.rowAt code f.point f.act) (ms (j+1)).store (.read dest next) s events)
    (kept : ∀ a ∈ RowEvent.accesses events, a.writes = true → a.place.overlaps (child.reached dest) = false)
    {i : Nat} {identity : Owned} {combine : Owned → Owned → Owned}
    (cell : cs[i]? = some ⟨dest,.op identity combine,none⟩)
    (hit : (newCopies cs (y,0)).find? (fun (c, _) => c.covers dest) =
      some ((dest : CellPlaces),copyPlace (y,0) i))
    {site : SourceSite} (atSite : code.code.siteAt g.point = some site)
    (derived : site ∈ sitesOf code.code.base.params code.code.base.source)
    {fn : SourceFn} (found : code.code.base.source.fn? site.fn = some fn)
    {m : SoloMember} (member : site.solo[if site.form == .run then k.index else 0]? = some m)
    {read : FootAccess SitePlace} {old : Bool}
    (told : read ∈ code.code.tells (site.ctx code.code.base.params code.code.base.source fn m) f.point)
    (kind : read.use = .cellRead i old) :
    s.get? (child.reached dest) = some (.owned identity) ∧
    ({kind := .read, place := child.reached dest} : Access).admitted child.reach.holding = true ∧
    old = true ∧ ∀ pos ∈ m.positions fn, ∀ t,
      (site.ctx code.code.base.params code.code.base.source fn m).stmt? pos = some t →
      (site.ctx code.code.base.params code.code.base.source fn m).misuses pos t i = false :=
  firstOld L batch lookup top path kept cell hit atSite derived found member told kind

end Probe.MemberOldValue

namespace Probe.MemberOldValue
open Kernel Kernel.MemberEntry

/-- No partial arithmetic or index expression using a saved value
can pass merely because it is assigned to another temporary. -/
example {c : MemberCtx} {i : Nat} {p : SPos} {t e : Tree} {r : SRoot} {σ : HeldState}
    (checked : c.misuses p t i = false) (state : c.stateAt i p = some σ)
    (assign : c.assigned? p t = some (r,e)) (depends : c.independent i σ p e = false)
    (compound : ∀ ks, e.kids ≠ [.node "atom" ks]) (other : c.rowOver? i σ p e = none) : False := by
  obtain ⟨row,found,_⟩ := oldExpression checked state assign depends compound
  rw [other] at found
  contradiction

/-- A write spoils the old value on every checked outgoing edge. -/
example {c : MemberCtx} {i : Nat} {p q : SPos} {states : HeldStates} {σ : HeldState}
    {x : String} {edge : Option (SPos × Nat)}
    (checked : c.holdsAlong i states = true) (atP : states.lookup p = some σ)
    (written : c.writesCell i p = true) (temp : x ∈ c.kept)
    (other : ∀ e, (c.stmt? p).bind (c.assigned? p) ≠ some (.binding x,e))
    (go : edge ∈ c.goesTo p) (arrive : c.reaches edge = some (some q)) :
    ∃ τ, states.lookup q = some τ ∧ τ.held x ≠ .old ∧ ∀ how, τ.held x ≠ .result how :=
  spoiledAtNext checked atP written temp other go arrive

end Probe.MemberOldValue

namespace Probe.MemberOldValue
open Kernel Kernel.MemberEntry

/-- A temporary reading a cell must be justified at that very position,
including the loop of each possible origin when comparing two statements. -/
example {prm : RowParams} {src : Source} {s : SourceSite} (site : s ∈ sitesOf prm src)
    {f : SourceFn} (fn : src.fn? s.fn = some f) {m : SoloMember} (member : m ∈ s.solo)
    {i : Nat} (listed : i < (s.cells prm src).length)
    {p : SPos} (here : p ∈ m.positions f) {t e : Tree} {x : String}
    (stmt : (s.ctx prm src f m).stmt? p = some t)
    (save : (s.ctx prm src f m).assigned? p t = some (.binding x,e))
    (other : (s.ctx prm src f m).isCell (.binding x) ≠ some i)
    {a : FootAccess SitePlace} (read : a ∈ (s.ctx prm src f m).plainAccesses p t)
    (kind : a.use = .cellRead i false) :
    ∃ analysis origins, (s.ctx prm src f m).writes[i]? = some analysis ∧
      analysis.get.origins.lookup (p,0) = some origins ∧
      ((p,0) ∈ analysis.get.takenLater ∨
        ∃ q ∈ analysis.get.takes, ∃ there, analysis.get.origins.lookup q = some there ∧
          ∀ origin ∈ origins, origin ∈ there) :=
  temporaryOrigins here stmt save other read kind (sitesOf_accumulates site fn member listed)

end Probe.MemberOldValue

namespace Probe.MemberOldValue
open Kernel Kernel.MemberEntry

/-- The unclassified read of the actual cell must pass through a saved
atom or a recognized operation, even if execution stops before the save. -/
example {prm : RowParams} {src : Source} {s : SourceSite} (site : s ∈ sitesOf prm src)
    {f : SourceFn} (fn : src.fn? s.fn = some f) {m : SoloMember} (member : m ∈ s.solo)
    {i : Nat} (listed : i < (s.cells prm src).length)
    {p : SPos} (here : p ∈ m.positions f) {t e : Tree} {x : String}
    (stmt : (s.ctx prm src f m).stmt? p = some t)
    (save : (s.ctx prm src f m).assigned? p t = some (.binding x,e))
    (other : (s.ctx prm src f m).isCell (.binding x) ≠ some i)
    {a : FootAccess SitePlace} (read : a ∈ (s.ctx prm src f m).plainAccesses p t)
    (kind : a.use = .cellRead i false) :
    let c := s.ctx prm src f m
    x ∈ c.kept ∧ c.valueTaken i p = true ∧
      ∃ σ, c.stateAt i p = some σ ∧ c.independent i σ p e = false ∧
        (c.valueAt i σ p e = some .old ∨ ∃ how, c.valueAt i σ p e = some (.result how)) ∧
        ((∃ ks, e.kids = [.node "atom" ks]) ∨
          ∃ row, c.rowOver? i σ p e = some row ∧ c.atomHolds i σ p row.value = some .old ∧
            c.independent i σ p row.operand = true) :=
  temporaryUse here stmt save other read kind (sitesOf_accumulates site fn member listed)

end Probe.MemberOldValue

namespace Probe.MemberOldValue
open Kernel Kernel.CallProof Kernel.MemberEntry

/-- Follow the raw read through classification at the actual first
statement. No future access or completed save is required. -/
example {code : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
    {p j : Nat} {st child : Strand SourcePt} {g f : Frame SourcePt} {es : Entries}
    {cs : List Cell} {q : SourcePt} {y : StrandId} {k : MemberKey}
    (L : MemberLaunch code env ms p j st g es cs q y k)
    (batch : SourceBatch code (ms j) (ms (j+1)) st g es cs q)
    (lookup : (ms (j+1)).strand? y = some child) (top : child.frames = [f])
    {dest : Place} {next : Held → Row SourcePt} {s : Store} {events : List RowEvent}
    (path : RowPrefix child.reach (Code.rowAt code f.point f.act) (ms (j+1)).store (.read dest next) s events)
    (kept : ∀ a ∈ RowEvent.accesses events, a.writes = true → a.place.overlaps (child.reached dest) = false)
    {i : Nat} {identity : Owned} {combine : Owned → Owned → Owned}
    (cell : cs[i]? = some ⟨dest,.op identity combine,none⟩)
    (hit : (newCopies cs (y,0)).find? (fun (c, _) => c.covers dest) =
      some ((dest : CellPlaces),copyPlace (y,0) i))
    {site : SourceSite} (atSite : code.code.siteAt g.point = some site)
    (derived : site ∈ sitesOf code.code.base.params code.code.base.source)
    {fn : SourceFn} (found : code.code.base.source.fn? site.fn = some fn)
    {m : SoloMember} (member : site.solo[if site.form == .run then k.index else 0]? = some m)
    (ordinary : code.code.launching? f.point = none) (here : f.point.pos ∈ m.positions fn)
    {t e : Tree} {x : String} {a : FootAccess SitePlace}
    (stmt : (site.ctx code.code.base.params code.code.base.source fn m).stmt? f.point.pos = some t)
    (save : (site.ctx code.code.base.params code.code.base.source fn m).assigned? f.point.pos t =
      some (.binding x,e))
    (other : (site.ctx code.code.base.params code.code.base.source fn m).isCell (.binding x) ≠ some i)
    (read : a ∈ (site.ctx code.code.base.params code.code.base.source fn m).plainAccesses f.point.pos t)
    (kind : a.use = .cellRead i false) :
    let c := site.ctx code.code.base.params code.code.base.source fn m
    s.get? (child.reached dest) = some (.owned identity) ∧
    ({kind := .read, place := child.reached dest} : Access).admitted child.reach.holding = true ∧
    {a with use := .cellRead i true} ∈ code.code.tells c f.point ∧
    x ∈ c.kept ∧ c.valueTaken i f.point.pos = true ∧
    ∀ pos ∈ m.positions fn, ∀ n, c.stmt? pos = some n → c.misuses pos n i = false :=
  firstSavedRead L batch lookup top path kept cell hit atSite derived found member ordinary here
    stmt save other read kind

end Probe.MemberOldValue

namespace Probe.MemberOldValue
open Kernel Kernel.CallProof Kernel.MemberEntry

/-- A covered field must hit this particular source cell. Even if the
starter already had redirects, the new copy comes first. -/
example {code : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
    {p j : Nat} {st child : Strand SourcePt} {g : Frame SourcePt} {es : Entries}
    {cs : List Cell} {q : SourcePt} {y : StrandId} {k : MemberKey}
    (L : MemberLaunch code env ms p j st g es cs q y k)
    (batch : SourceBatch code (ms j) (ms (j+1)) st g es cs q)
    (lookup : (ms (j+1)).strand? y = some child)
    {i : Nat} {cl : Cell} (cell : cs[i]? = some cl)
    {dest : Place} (covered : cl.places.covers dest = true) :
    (newCopies cs (y,0)).find? (fun (c, _) => c.covers dest) =
      some (cl.places,copyPlace (y,0) i) ∧
    (child.reached dest).root = (copyPlace (y,0) i).root ∧
    ∀ n, n ≠ i → (child.reached dest).root ≠ (copyPlace (y,0) n).root :=
  indexedHit L batch lookup cell covered

end Probe.MemberOldValue

namespace Probe.MemberOldValue
open Kernel Kernel.CallProof Kernel.MemberEntry

variable {code : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
    {p j : Nat} {st child : Strand SourcePt} {g f : Frame SourcePt} {es : Entries}
    {cs : List Cell} {q : SourcePt} {y : StrandId} {k : MemberKey}
    (L : MemberLaunch code env ms p j st g es cs q y k)
    (batch : SourceBatch code (ms j) (ms (j+1)) st g es cs q)
    (lookup : (ms (j+1)).strand? y = some child)
    {site : SourceSite} (atSite : code.code.siteAt g.point = some site)
    {i : Nat} {x : SiteCell}
    (listed : (site.cells code.code.base.params code.code.base.source)[i]? = some x)

include L batch lookup atSite listed

/-- Supply the cell and hit required by firstSavedRead from the same source index. -/
example {identity : Owned} {combine : Owned → Owned → Owned}
    (family : x.family = .op identity combine) :
    let dest := Place.binding (homeIn g.point.inside g.act x.root) x.root
    cs[i]? = some ⟨dest,.op identity combine,none⟩ ∧
    (newCopies cs (y,0)).find? (fun (c, _) => c.covers dest) =
      some ((dest : CellPlaces),copyPlace (y,0) i) ∧
    child.reached dest = copyPlace (y,0) i := by
  rw [← family]
  exact sourceCopy L batch lookup atSite listed

/-- A marking source cell needs neither a supplied hit nor a displaced value. -/
example (top : child.frames = [f]) {v : Owned} (how : x.how = .mark v)
    {next : Row SourcePt} {s : Store} {events : List RowEvent}
    (path : RowPrefix child.reach (Code.rowAt code f.point f.act) (ms (j+1)).store
      (.write (Place.binding (homeIn g.point.inside g.act x.root) x.root) (.owned v) next) s events) :
    (ms (j+1)).store.get? (copyPlace (y,0) i) = none ∧
    ({kind := .write, place := copyPlace (y,0) i} : Access).defined s child.reach.writeHolding = true ∧
    s.takesAt (copyPlace (y,0) i) v = true :=
  sourceMark L batch lookup atSite listed top how path

end Probe.MemberOldValue

namespace Probe.MemberOldValue
open Kernel Kernel.MemberEntry

/-- Even a discarded read of the singleton mark is impossible. -/
example {prm : RowParams} {src : Source} {site : SourceSite} {fn : SourceFn}
    (found : src.fn? site.fn = some fn) {m : SoloMember} (member : m ∈ site.solo)
    {i : Nat} {x : SiteCell} (listed : (site.cells prm src)[i]? = some x)
    {v : Owned} (how : x.how = .mark v) :
    let c := (MemberCtx.of prm src fn site.outer m).withCells [x.root]
    (∀ a ∈ c.view.accesses, ∀ old, a.use ≠ .cellRead 0 old) ∧
    ∀ w ∈ c.marksOf x.root, w = v := by
  obtain ⟨only, values⟩ := singletonMark found member listed how
  refine ⟨?_, values⟩
  intro a mem old read
  obtain ⟨_, _, mark⟩ := only a mem (by rw [read]; rfl)
  cases read.symm.trans mark

end Probe.MemberOldValue

namespace Probe.MemberOldValue
open Kernel Kernel.MemberEntry

example {code : SiteCode} {g pt : SourcePt} {act : ActId} {site : SourceSite}
    (atSite : code.siteAt g = some site) (same : pt.fn = site.fn)
    {fn : SourceFn} (found : code.base.source.fn? site.fn = some fn)
    {m : SoloMember} (member : m ∈ site.solo) (here : pt.pos ∈ m.positions fn)
    {i : Nat} {x : SiteCell} (listed : (site.cells code.base.params code.base.source)[i]? = some x)
    {v w : Owned} (how : x.how = .mark v)
    (assigned : let c := MemberCtx.of code.base.params code.base.source fn site.outer m
                (c.stmt? pt.pos).bind (c.markAt pt.pos) = some (x.root, w)) :
    w = v ∧ code.marking.base.params.displaced code.base.source pt act = some .vacant :=
  markingAt atSite same found member here listed how assigned

end Probe.MemberOldValue

namespace Probe.MemberOldValue
open Kernel Kernel.CallProof Kernel.MemberEntry

/-- The value comes from the statement at the selected frame. Neither
the copy number in the redirect nor a displaced read is an input. -/
example {code : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
    {p j : Nat} {st child : Strand SourcePt} {g f : Frame SourcePt} {es : Entries}
    {cs : List Cell} {q : SourcePt} {y : StrandId} {k : MemberKey}
    (L : MemberLaunch code env ms p j st g es cs q y k)
    (batch : SourceBatch code (ms j) (ms (j+1)) st g es cs q)
    (lookup : (ms (j+1)).strand? y = some child) (top : child.frames = [f])
    {site : SourceSite} (atSite : code.code.siteAt g.point = some site)
    {fn : SourceFn} (found : code.code.base.source.fn? site.fn = some fn)
    {m : SoloMember} (member : site.solo[if site.form == .run then k.index else 0]? = some m)
    (here : f.point.pos ∈ m.positions fn)
    {i : Nat} {x : SiteCell} (listed : (site.cells code.code.base.params code.code.base.source)[i]? = some x)
    {v w : Owned} (how : x.how = .mark v)
    (assigned : let c := MemberCtx.of code.code.base.params code.code.base.source fn site.outer m
                (c.stmt? f.point.pos).bind (c.markAt f.point.pos) = some (x.root, w))
    {next : Row SourcePt} {s : Store} {events : List RowEvent}
    (path : RowPrefix child.reach (Code.rowAt code f.point f.act) (ms (j+1)).store
      (.write (Place.binding (homeIn g.point.inside g.act x.root) x.root) (.owned w) next) s events) :
    let dest := Place.binding (homeIn g.point.inside g.act x.root) x.root
    w = v ∧ code.code.marking.base.params.displaced code.code.base.source f.point f.act = some .vacant ∧
    (ms (j+1)).store.get? (child.reached dest) = none ∧
    ({kind := .write, place := child.reached dest} : Access).defined s child.writes = true ∧
    s.takesAt (child.reached dest) w = true :=
  indexedMark L batch lookup top atSite found member here listed how assigned path

end Probe.MemberOldValue

namespace Probe.MemberOldValue
open Kernel Kernel.MemberEntry

/-- Choosing another branch or traversing a loop after a write cannot
make the same saved temporary an old operand again. -/
example {c : MemberCtx} {i : Nat} {p q r : SPos} {states : HeldStates} {σ τ : HeldState}
    {x : String} {edge : Option (SPos × Nat)}
    (checked : c.holdsAlong i states = true) (atP : states.lookup p = some σ)
    (written : c.writesCell i p = true) (temp : x ∈ c.kept)
    (other : ∀ e, (c.stmt? p).bind (c.assigned? p) ≠ some (.binding x,e))
    (go : edge ∈ c.goesTo p) (arrive : c.reaches edge = some (some q))
    (later : Relation.TransGen (fun a b =>
      (∀ e, (c.stmt? a).bind (c.assigned? a) ≠ some (.binding x,e)) ∧
      ∃ t ∈ c.goesTo a, c.reaches t = some (some b)) q r)
    (atR : states.lookup r = some τ) (used : τ.held x = .old ∨ ∃ how, τ.held x = .result how) :
    False := by
  obtain ⟨_, found, old, result⟩ := spoiledAlong checked atP written temp other go arrive later
  cases Option.some.inj (found.symm.trans atR)
  rcases used with h | ⟨how,h⟩
  · exact old h
  · exact result how h

end Probe.MemberOldValue

namespace Probe.MemberOldValue
open Kernel Kernel.MemberEntry

/-- A transfer to another name cannot turn a spoiled value into the
old operand of the same cell, even across further transfers. -/
example {c : MemberCtx} {i : Nat} {states : HeldStates} {σ τ : HeldState}
    {p q r : SPos} {x y : String} {edge : Option (SPos × Nat)}
    (checked : c.holdsAlong i states = true) (atP : states.lookup p = some σ)
    (written : c.writesCell i p = true) (temp : x ∈ c.kept)
    (other : ∀ e, (c.stmt? p).bind (c.assigned? p) ≠ some (.binding x,e))
    (go : edge ∈ c.goesTo p) (arrive : c.reaches edge = some (some q))
    (later : Relation.TransGen (SavedEdge c i) (q,x) (r,y))
    (atR : states.lookup r = some τ) (used : τ.held y = .old ∨ ∃ how, τ.held y = .result how) :
    False := by
  have first := spoiledAtNext checked atP written temp other go arrive
  obtain ⟨_, found, old, result⟩ := staleTransfers checked later first
  cases Option.some.inj (found.symm.trans atR)
  rcases used with h | ⟨how,h⟩
  · exact old h
  · exact result how h

end Probe.MemberOldValue

namespace Probe.MemberOldValue
open Kernel Kernel.MemberEntry

/-- A saved value cannot be supplied by value to a resolved function
on the right of a checked assignment. -/
example {c : MemberCtx} {i : Nat} {p : SPos} {σ : HeldState}
    {n : Tree} {r : SRoot} {ck : List Tree} {fn x : String} {arg : Tree}
    (checked : c.misuses p n i = false) (state : c.stateAt i p = some σ)
    (assign : c.assigned? p n = some (r, .node "expr" [.node "call" ck]))
    (call : resolveCall c.prm c.src (.node "call" ck) = .function fn)
    (evaluated : arg ∈ c.evaluatedKids p ck) (named : x ∈ c.namedIn p arg)
    (saved : σ.held x ≠ .clean) : False :=
  saved (functionInputsClean checked state assign call evaluated named)

end Probe.MemberOldValue

namespace Probe.MemberOldValue
open Kernel Kernel.MemberEntry

/-- Substitution of a passed whole cell into a write invalidates a
previously saved value without requiring the callee to return. -/
example {c : MemberCtx} {i : Nat} {p q : SPos} {states : HeldStates} {σ : HeldState}
    {x name : String} {edge : Option (SPos × Nat)} {entry : Bool} {g : SourceFn}
    {ck : List Tree} {n d a : Tree} {e : EffectEntry} {target : ResolvedPlace} {fuel : Nat}
    (stmt : c.stmt? p = some n)
    (inside : c.treeAccesses p (fuel + 1) entry (.node "call" ck) ⊆ c.plainAccesses p n)
    (call : resolveCall c.prm c.src (.node "call" ck) = .function name)
    (fn : c.src.fn? name = some g) (decl : c.src.fnDecl? name = some d)
    (effect : e ∈ rowEntries d) (write : e.writes = true) (whole : e.below = false)
    (arg : (namedArgs g ck).lookup e.param = some a) (passed : c.passes p a = true)
    (referred : some target ∈ c.referredPlaces p entry a) (cell : c.cellOf target = some i)
    (checked : c.holdsAlong i states = true) (atP : states.lookup p = some σ)
    (temp : x ∈ c.kept) (other : ∀ rhs, (c.stmt? p).bind (c.assigned? p) ≠ some (.binding x,rhs))
    (go : edge ∈ c.goesTo p) (arrive : c.reaches edge = some (some q)) :
    ∃ τ, states.lookup q = some τ ∧ τ.held x ≠ .old ∧ ∀ how, τ.held x ≠ .result how := by
  have written := passedCellWrite stmt inside call fn decl effect write whole arg passed referred cell
  exact spoiledAtNext checked atP written.2 temp other go arrive

end Probe.MemberOldValue

namespace Probe.MemberOldValue
open Kernel Kernel.CallProof Kernel.MemberEntry

/-- A statement that marks its cell never reads a value, so the empty copy it
starts with is not observed. Only the launch and the source statement are
given; nothing is assumed about the accesses of the row. -/
example {code : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
    {p j : Nat} {st child : Strand SourcePt} {g f : Frame SourcePt} {es : Entries}
    {cs : List Cell} {q : SourcePt} {y : StrandId} {k : MemberKey}
    (L : MemberLaunch code env ms p j st g es cs q y k)
    (batch : SourceBatch code (ms j) (ms (j+1)) st g es cs q)
    (lookup : (ms (j+1)).strand? y = some child) (top : child.frames = [f])
    {site : SourceSite} (atSite : code.code.siteAt g.point = some site)
    (run : site.form = .run) {fn : SourceFn} (found : code.code.base.source.fn? site.fn = some fn)
    {member : MemberAt} (inside : f.point.inside = some member)
    (nested : code.code.siteAt f.point = none)
    {i : Nat} {x : SiteCell} (listed : (site.cells code.code.base.params code.code.base.source)[i]? = some x)
    (plain : isReference fn ((fnPositions fn).length + 1) x.root = false)
    {v w : Owned} (how : x.how = .mark v)
    (assigned : let c := MemberCtx.of code.code.base.params code.code.base.source fn site.outer
                  (.statement site.first f.point.pos)
                (c.stmt? f.point.pos).bind (c.markAt f.point.pos) = some (x.root, w))
    {dest : Place} {next : Held → Row SourcePt} {t : Store} {events : List RowEvent}
    (path : RowPrefix child.reach (Code.rowAt code f.point f.act) (ms (j+1)).store (.read dest next) t events) :
    False := by
  rcases statementMarkRow L batch lookup top atSite run found inside nested listed plain how assigned path with
    ⟨_, stops⟩ | ⟨_, ends, ⟨before, _⟩ | ⟨after, _⟩⟩
  · cases stops
  · cases before
  · rcases ends with ⟨_, eq⟩ | ⟨_, eq, _⟩ <;> cases after.trans eq

/-- The same of an iteration whose first statement marks a cell. The header
step is the recorded one and says which references the launch saved. -/
example {code : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
    {p j : Nat} {st child : Strand SourcePt} {g f : Frame SourcePt} {es : Entries}
    {cs : List Cell} {q : SourcePt} {y : StrandId} {k : MemberKey}
    (L : MemberLaunch code env ms p j st g es cs q y k)
    (batch : SourceBatch code (ms j) (ms (j+1)) st g es cs q)
    (lookup : (ms (j+1)).strand? y = some child) (top : child.frames = [f])
    {site : SourceSite} (atSite : code.code.siteAt g.point = some site)
    (loop : site.form ≠ .run) {fn : SourceFn} (found : code.code.base.source.fn? site.fn = some fn)
    {member : MemberAt} (inside : f.point.inside = some member) (zero : f.point.phase = 0)
    (nested : code.code.siteAt f.point = none)
    {i : Nat} {x : SiteCell} (listed : (site.cells code.code.base.params code.code.base.source)[i]? = some x)
    {pi : PosInfo} (info : posInfo fn site.first = some pi)
    {h : HeaderInfo} {b : Counted} (counts : DescribeProof.RootTypes.Counts fn site.first h)
    (counter : h.counted = some b)
    (plain : isReference fn ((fnPositions fn).length + 1) x.root = false)
    {n : Fin j} {parent : Strand SourcePt} {frame : Frame SourcePt}
    (starter : (ms n.val).strand? st.id = some parent) (head : parent.frames.head? = some frame)
    (pos : frame.point.pos = site.first)
    (header : Code.rowAt code frame.point frame.act = DescribeProof.Loop.withinFrame frame.point.inside
      frame.act (loopHeaderRow fn {frame.point with caller := none} frame.act))
    {before : List RowEvent}
    (ran : execRow parent.reach (Code.rowAt code frame.point frame.act) (ms n.val).store [] =
      .ok (ms n.val).store before (.goto g.point))
    {v w : Owned} (how : x.how = .mark v)
    (assigned : let c := MemberCtx.of code.code.base.params code.code.base.source fn site.outer
                  (.iteration site.first)
                (c.stmt? f.point.pos).bind (c.markAt f.point.pos) = some (x.root, w))
    {dest : Place} {next : Held → Row SourcePt} {t : Store} {events : List RowEvent}
    (path : RowPrefix child.reach (Code.rowAt code f.point f.act) (ms (j+1)).store (.read dest next) t events) :
    False := by
  rcases iterationMarkRow L batch lookup top atSite loop found inside zero nested listed info counts counter plain
      (n := n) starter head pos header ran how assigned path with
    ⟨_, stops⟩ | ⟨_, ends, ⟨before, _⟩ | ⟨after, _⟩⟩
  · cases stops
  · cases before
  · rcases ends with ⟨_, eq⟩ | ⟨_, eq, _⟩ <;> cases after.trans eq

end Probe.MemberOldValue
