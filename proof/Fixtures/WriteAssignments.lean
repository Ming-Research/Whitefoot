import Whitefoot.CallProof.WriteApplication
import Whitefoot.CallProof.WriteAssignments

/-! # An unresolved assignment must retain its own ordinal [PAR-1] -/

namespace WriteAssignments
open Kernel Kernel.CallProof

example {c : MemberCtx} {p : SPos} {s target : Tree} {rest : List Tree}
    (kind : ownKinds .function (.node "set_stmt" (s :: target :: rest)) = some [.write])
    (unresolved : (c.placesAt p target
      (!callsOut c.prm c.src (.node "set_stmt" (s :: target :: rest))))[0]? = some none) :
    (c.plainAccesses p (.node "set_stmt" (s :: target :: rest)))[0]? =
      some { use := .write, place := none } :=
  set_target_at kind unresolved

example {c : MemberCtx} {p : SPos} {q : ResolvedPlace}
    (cell : c.cellOf q = none) :
    (regionAccess c p .write (some q)).place = some (c.name p q) ∧
    (regionAccess c p .write (some q)).defines = false := by
  exact ⟨by simp [regionAccess, MemberCtx.access, cell], (target_flags c p (some q)).1⟩

end WriteAssignments

open Kernel Kernel.CallProof in
example {T : Type} {tc : TypeCells T} {S : Store} {q : Place} {ty : T}
    {want : Option T} {v : Owned}
    (position : PositionTyped tc S q (some ty) want)
    (occupied : S.root? q.root = some (.owned v)) :
    ConcretePath tc ty v q.path want := position.owned_path occupied

namespace WriteAssignments
open Kernel Kernel.CallProof

variable {T : Type} {tc : TypeCells T} {ty : T}
variable {c : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
  {p j d t n : Nat} {st : Strand SourcePt} {g : Frame SourcePt}
  {members : List (SourcePt × List (String × Held))} {cells : List Cell} {next : SourcePt}
  {y : StrandId} {k : MemberKey} {a b : Access} {typeOf : SitePlace → Option T}
  {view : LaunchReading SourcePt SitePlace T}

example [DecidableEq T]
    (L : MemberLaunch c env ms p j st g members cells next y k)
    (run : RunTo c env ms p) (lt : t < p)
    {h : Nat} {who : StrandId} {actor : ActId}
    (hit : CoveringWrite ms j t n y a t h who actor b)
    (writers : CoverWriters ms j t n y a) (fresh : FreshIn ms j t h y b)
    (live : ∀ u, j ≤ u → u ≤ t → b.place.root.inLifetime (ms u))
    (empty : (ms j).store.root? b.place.root = none)
    {ctx : MemberCtx} {pos : SPos} {name : String} {i : Nat}
    {before after : List SPos} {x y z : Tok} {kids : List Tree}
    (positions : ctx.member.positions ctx.f = before ++ pos :: after)
    (stmt : ctx.stmt? pos = some (.node "let_stmt"
      [.leaf x, .leaf y, .leaf z, .node "ordinary_let_rhs" kids]))
    (simple : formOf (.node "let_stmt"
      [.leaf x, .leaf y, .leaf z, .node "ordinary_let_rhs" kids]) = none)
    (kind : ownKinds .function (.node "ordinary_let_rhs" kids) = some [.write])
    (bound : (declaredBy ctx.f pos)[i]? = some name) (outer : ctx.inner.contains name = false)
    (member : (view.views g.point).member k.index = ctx.view)
    (owner : b.place = Place.binding g.act name)
    (plain : ¬ CopyRoot b.place.root)
    (typed : typeOf (declaredKey ctx pos name) = some ty)
    (selects : ∃ loc v sel base,
      view.loc g.point (declaredKey ctx pos name) = some loc ∧
      view.value (ms j) g k.index (declaredKey ctx pos name) v ∧
      view.Stands (ms j) g v loc.duringCall ∧
      loc.duringCall.select (view.cells g.point) v (view.store (ms j) g) g.act
        (view.targets (ms j) g) = some sel ∧ base ∈ sel.reach ∧
      view.place g.point g.act base = Place.binding g.act name) :
    WriteAtLaunch view.views (physical c view.views (launchDenotes view)) tc typeOf
      (ms j) (ms t) g k a ty :=
  L.let_installation run lt hit writers fresh live empty positions stmt simple kind bound outer
    member owner plain typed selects

end WriteAssignments

namespace WriteAssignments
open Kernel Kernel.CallProof

example {c : MemberCtx} {p : SPos} {entry : Bool} {m : Tok} {t : Tree} {fuel : Nat}
    (kind : ownKinds .function (.node "atom" [.leaf m, t]) = some [.write])
    (projected : t.kids.length ≠ 1) :
    (c.treeAccesses p (fuel+1) entry (.node "atom" [.leaf m, t]))[0]? =
      some { use := .write, place := none } :=
  move_part_at kind projected

example {c : MemberCtx} {p : SPos} {entry : Bool} {m : Tok} {t : Tree} {fuel : Nat}
    {q : ResolvedPlace}
    (kind : ownKinds .function (.node "atom" [.leaf m, t]) = some [.write])
    (whole : t.kids.length = 1) (operand : (c.placesAt p t entry)[0]? = some (some q)) :
    (c.treeAccesses p (fuel+1) entry (.node "atom" [.leaf m, t]))[0]? =
      some (c.access p .write q) :=
  move_whole_at kind whole operand

end WriteAssignments
