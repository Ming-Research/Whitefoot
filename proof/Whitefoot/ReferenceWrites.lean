import Whitefoot.ReferenceHomes

/-! # Ordinary rows and reference output lifetimes

Check each written binding after relocating the row into its member.
Evaluation of an operand can take a value out of the store. Only a
write can introduce a new reference at an output binding. -/

namespace Kernel.ReferenceRoots

def relocated (inside : Option MemberAt) (a : ActId) (row : Row SourcePt) : Row SourcePt :=
  match inside with
  | none => row
  | some v => v.row a row

def Keeps (code : SiteCode) (inside : Option MemberAt) (a : ActId) (row : Row SourcePt) : Prop :=
  ∀ {reach : StrandReach} {s t : Store} {acc evs : List RowEvent} {ctl : Control SourcePt},
    reach.redirect = [] → Stored code s →
    execRow reach (relocated inside a row) s acc = .ok t evs ctl → Stored code t

namespace Keeps

variable {code : SiteCode} {inside : Option MemberAt} {a : ActId}
  {k : Held → Row SourcePt} {p : Place} {mark : Bool}

theorem outside (why : String) : Keeps code inside a (.outside why) := by
  intro _ _ _ _ _ _ _ _ row
  cases inside <;> cases row

theorem finish (c : Control SourcePt) : Keeps code inside a (.finish c) := by
  intro _ _ _ _ _ _ _ before row
  cases inside with
  | none => cases row; exact before
  | some v => cases c <;> cases row <;> exact before

theorem read (rest : ∀ h, Keeps code inside a (k h)) :
    Keeps code inside a (.read p k) := by
  intro reach s t acc evs ctl direct before row
  cases inside <;> simp only [relocated, MemberAt.row, execRow] at row
  all_goals
    split at row
    · rename_i h _ _
      exact rest h direct before row
    · cases row

theorem consume (rest : ∀ h, Keeps code inside a (k h)) :
    Keeps code inside a (.consume p k mark) := by
  intro reach s t acc evs ctl direct before row
  cases inside <;> simp only [relocated, MemberAt.row, execRow] at row
  all_goals
    split at row
    · rename_i h u _ _ put
      have kept : Stored code u := before.put put (by intro _ _ _ _ _ _ eq; cases eq)
      exact rest h direct kept row
    · cases row

theorem write {r : String} {h : Held} {next : Row SourcePt}
    (safe : Output code r → External (match inside with
      | none => h
      | some v => v.held a h))
    (rest : Keeps code inside a next) :
    Keeps code inside a (.write (.binding a r) h next) := by
  intro reach s t acc evs ctl direct before row
  have moved : relocated inside a (.write (.binding a r) h next) =
      .write (.binding (homeIn inside a r) r)
        (match inside with | none => h | some v => v.held a h) (relocated inside a next) := by
    cases inside <;> simp [relocated, MemberAt.row, MemberAt.place, Place.binding, homeIn]
  rw [moved] at row
  simp only [execRow, direct] at row
  split at row
  · rename_i u _ put
    refine rest direct (before.put put ?_) row
    intro _ b name eq out value same
    change Root.binding (homeIn inside a r) r = .binding b name at eq
    cases eq
    cases same
    exact safe out
  · cases row

private theorem operands : OperandRelation (fun (row _ : Row SourcePt) => Keeps code inside a row) where
  outside := fun why => outside why
  read := fun _ _ _ h => read h
  consume := fun _ _ _ _ h => consume h

variable {prm : RowParams} {src : Source} {scope : List (String × String)} {fuel : Nat}

theorem atom {n : Tree} (rest : ∀ h, Keeps code inside a (k h)) :
    Keeps code inside a (withAtom prm src a scope fuel n k) :=
  ((operands (code := code) (inside := inside) (a := a)).operands prm src a scope fuel).1 n k k rest

theorem atoms {ns : List Tree} {cont : List Held → Row SourcePt}
    (rest : ∀ hs, Keeps code inside a (cont hs)) :
    Keeps code inside a (withAtoms prm src a scope fuel ns cont) :=
  (operands (code := code) (inside := inside) (a := a)).atoms prm src a scope fuel ns cont cont rest

#print axioms write
#print axioms atom
#print axioms atoms

end Keeps
end Kernel.ReferenceRoots

namespace Kernel.ReferenceRoots

/-- Resolve a direct borrow at its formation point. A single subscript
changes the path. It cannot change the root. -/
def directRoot (scope : List (String × String)) (p : Tree) : Option String :=
  match p.kids with
  | [.node "pbase" [.leaf x]] => scope.lookup x.text
  | [.node "pbase" [.leaf x], .node "psuffix" [.leaf _, .node "atom" _, .leaf _]] =>
    scope.lookup x.text
  | _ => none

def borrowedRoot (prm : RowParams) (src : Source) (scope : List (String × String))
    (e : Tree) : Option String :=
  match e.kids with
  | [.node "atom" [.node "borrow_expr" [_, p]]] =>
    if (runBorrow? p).isNone && (measured? prm src p).isNone then directRoot scope p else none
  | _ => none

namespace Keeps

variable {code : SiteCode} {inside : Option MemberAt} {a : ActId} {r : String}
  {prm : RowParams} {src : Source} {scope : List (String × String)} {fuel : Nat}

private theorem slot {sub : Subscript} {i : Nat} {k : Place → Row SourcePt}
    (rest : ∀ path, Keeps code inside a (k ⟨.binding a r, path⟩)) :
    Keeps code inside a (withSlot sub (.binding a r) i k) := by
  simp only [withSlot]
  repeat' first
    | exact rest _
    | (apply read; intro)
    | exact outside _
    | split

theorem direct {p : Tree} {k : KeyedPlace → Row SourcePt}
    (resolved : directRoot scope p = some r)
    (rest : ∀ path, Keeps code inside a (k ⟨⟨.binding a r, path⟩, []⟩)) :
    Keeps code inside a (withPlace prm src a scope fuel p k) := by
  cases fuel with
  | zero => exact outside _
  | succ fuel =>
    unfold directRoot at resolved
    split at resolved
    · rename_i x shape
      rw [withPlace, shape]
      simp only [resolved]
      cases fuel with
      | zero => exact outside _
      | succ => exact rest []
    · rename_i x l ak u shape
      rw [withPlace, shape]
      simp only [resolved]
      cases fuel with
      | zero => exact outside _
      | succ fuel =>
        rw [withSteps]
        apply atom
        intro h
        split
        · split
          · apply slot
            intro path
            cases fuel with
            | zero => exact outside _
            | succ => exact rest path
          · exact outside _
        · exact outside _
    · cases resolved

theorem borrow {e : Tree} {k : Held → Row SourcePt}
    (resolved : borrowedRoot prm src scope e = some r)
    (rest : ∀ path, Keeps code inside a (k (.ref ⟨.binding a r, path⟩))) :
    Keeps code inside a (withExpr prm src a scope fuel e k) := by
  unfold borrowedRoot at resolved
  split at resolved
  · rename_i op p shape
    split at resolved
    · rename_i plain
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at plain
      cases fuel with
      | zero => simp only [withExpr, shape, withAtom]; exact outside _
      | succ fuel =>
        simp only [withExpr, shape, withAtom, Tree.kids, plain.1, plain.2]
        apply direct resolved
        exact rest
    · cases resolved
  · cases resolved

theorem bindBorrow {roots : List String} {pt : SourcePt} {e : Tree} {dest : String}
    {next : Row SourcePt} (homes : Homes roots a pt)
    (resolved : borrowedRoot prm src scope e = some r) (mem : r ∈ roots)
    (rest : Keeps code pt.inside a next) :
    Keeps code pt.inside a (withExpr prm src a scope fuel e fun h =>
      .write (.binding a dest) h next) :=
  borrow resolved fun path => write (fun _ => homes.borrow mem path) rest

#print axioms direct
#print axioms borrow
#print axioms bindBorrow

end Keeps
end Kernel.ReferenceRoots

namespace Kernel.ReferenceRoots

/-- Check the resolved binding, including the temporary used when
an assignment displaces a previous value. -/
def outsideOutputs (code : SiteCode) (name : String) : Bool :=
  code.sites.all fun s => (code.base.source.fn? s.fn).all fun fn =>
    s.solo.all fun member =>
      !((FnReads.of code.base.params code.base.source fn).outputs member).contains name

theorem outsideOutputs.absent {code : SiteCode} {name : String}
    (test : outsideOutputs code name = true) : ¬ Output code name := by
  rintro ⟨s, hs, fn, found, m, hm, mem⟩
  have all := List.all_eq_true.mp test s hs
  rw [found, Option.all_some] at all
  have absent := List.all_eq_true.mp all m hm
  simp [mem] at absent

def wholeName (scope : List (String × String)) (p : Tree) : Option String :=
  match p.kids with
  | [.node "pbase" [.leaf x]] => scope.lookup x.text
  | _ => none

namespace Keeps

variable {code : SiteCode} {inside : Option MemberAt} {a : ActId} {dest : String}
  {prm : RowParams} {src : Source} {scope : List (String × String)} {fuel : Nat}

theorem whole {p : Tree} {k : KeyedPlace → Row SourcePt}
    (name : wholeName scope p = some dest)
    (rest : Keeps code inside a (k { place := Place.binding a dest })) :
    Keeps code inside a (withPlace prm src a scope fuel p k) := by
  unfold wholeName at name
  split at name
  · rename_i x shape
    cases fuel with
    | zero => exact outside _
    | succ fuel =>
      simp only [withPlace, shape, name]
      cases fuel with
      | zero => exact outside _
      | succ => exact rest
  · cases name

theorem edgeKeeps {fn : SourceFn} {pos : SPos} {phase : Nat} {names : List String}
    {target : Option Arrival} {first : List (Place × (Owned → List ObjId))} {own : List String} :
    Keeps code inside a (edge (fun q _ => q) prm posInfo fn a pos phase names target first own) := by
  unfold edge
  repeat' first
    | exact outside _
    | exact finish _
    | dsimp only
    | split

/-- Both branches of the displacement policy write the new binding.
The old value can be arbitrary because its temporary cannot be an output. -/
theorem assign {h : Held} {old : Option TargetValue}
    {go : List (Place × (Owned → List ObjId)) → Row SourcePt}
    (temp : outsideOutputs code displacedName = true)
    (safe : Output code dest → External (match inside with
      | none => h
      | some v => v.held a h))
    (rest : ∀ rel, Keeps code inside a (go rel)) :
    Keeps code inside a (match old with
      | none => .outside "whether an assignment's target holds a value waits for part L4"
      | some .vacant => .write (.binding a dest) h (go [])
      | some (.held walk) =>
        let saved := Place.binding a displacedName
        .read (.binding a dest) fun value =>
          .write saved value (.write (.binding a dest) h (go [(saved, walk)]))) := by
  cases old with
  | none => exact outside _
  | some policy =>
    cases policy with
    | vacant => exact write safe (rest [])
    | held walk =>
      apply read
      intro value
      exact write (fun out => (outsideOutputs.absent temp out).elim) (write safe (rest _))

#print axioms whole
#print axioms edgeKeeps
#print axioms assign

end Keeps
end Kernel.ReferenceRoots

namespace Kernel.ReferenceRoots

/-- Exchange can install a reference in either operand before the
continuation runs. All other expression forms only evaluate operands. -/
def noExchange (prm : RowParams) (src : Source) (e : Tree) : Bool :=
  match e.kids with
  | [.node "call" ck] =>
    match resolveCall prm src (.node "call" ck) with
    | .exchange => false
    | _ => true
  | _ => true

def checkedValue (code : SiteCode) (roots : List String) (prm : RowParams)
    (src : Source) (scope : List (String × String)) (dest : String) (e : Tree) : Bool :=
  if outsideOutputs code dest then noExchange prm src e
  else (borrowedRoot prm src scope e).any roots.contains

namespace Keeps

variable {code : SiteCode} {inside : Option MemberAt} {a : ActId} {roots : List String}
  {prm : RowParams} {src : Source} {scope : List (String × String)} {fuel : Nat}
  {k : Held → Row SourcePt} {e : Tree} {dest : String} {pt : SourcePt}

theorem expression (ok : noExchange prm src e = true)
    (rest : ∀ h, Keeps code inside a (k h)) :
    Keeps code inside a (withExpr prm src a scope fuel e k) := by
  have forbidden : ∀ ck, e.kids = [.node "call" ck] →
      resolveCall prm src (.node "call" ck) = .exchange → False := by
    intro ck shape op
    simp [noExchange, shape, op] at ok
  simp only [withExpr, fromResult]
  repeat' first
    | exact outside _
    | exact rest _
    | exact atom rest
    | (apply atoms; intro)
    | (exfalso; apply forbidden <;> assumption)
    | split

theorem value (homes : Homes roots a pt)
    (ok : checkedValue code roots prm src scope dest e = true)
    (rest : ∀ h, (Output code dest → External (match pt.inside with
      | none => h
      | some v => v.held a h)) → Keeps code pt.inside a (k h)) :
    Keeps code pt.inside a (withExpr prm src a scope fuel e k) := by
  unfold checkedValue at ok
  split at ok
  · rename_i absent
    exact expression ok fun h => rest h fun out => (outsideOutputs.absent absent out).elim
  · obtain ⟨r, resolved, mem⟩ := (Option.any_eq_true _ _).mp ok
    exact borrow resolved fun path => rest _ fun _ => homes.borrow (by simpa using mem) path

#print axioms expression
#print axioms value

end Keeps
end Kernel.ReferenceRoots

namespace Kernel.ReferenceRoots

def writesChecked (code : SiteCode) (roots : List String) (prm : RowParams) (src : Source)
    (pos : SPos) (pi : PosInfo) : Bool :=
  let s := pi.stmt
  let expr := fun t : Tree => t.kids.find? (·.prod == "expr")
  let check := checkedValue code roots prm src pi.scope
  if s.prod = "let_stmt" then
    let x := match s.kids with
      | _ :: .leaf t :: _ => t.text
      | _ => ""
    (s.kids.find? (·.prod == "ordinary_let_rhs")).any fun rhs =>
      (expr rhs).any (check (binderName x pos))
  else if s.prod = "set_stmt" then
    outsideOutputs code displacedName &&
      (s.kids.find? (·.prod == "place")).any fun p =>
        (wholeName pi.scope p).any fun dest => (expr s).any (check dest)
  else (expr s).any (noExchange prm src)

namespace Keeps

variable {code : SiteCode} {roots : List String} {prm : RowParams} {src : Source}
  {pt : SourcePt} {a : ActId} {fn : SourceFn} {pi : PosInfo}

theorem zero (homes : Homes roots a pt)
    (ok : ReferenceControls.statement prm src pt.fn fn pt.pos pi = true)
    (checked : writesChecked code roots prm src pt.pos pi = true) (start : pt.phase = 0) :
    Keeps code pt.inside a (stmtRow (fun q _ => q) prm src posInfo pt a fn pi) := by
  unfold ReferenceControls.statement at ok
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at ok
  have low : ¬ leavePhase 0 ≤ 0 := by decide
  have other : ((0 : Nat) == 1) = false := rfl
  rcases ok.2 with (⟨⟨⟨kind, form⟩, init⟩, rhs⟩ | ⟨⟨⟨kind, update⟩, target⟩, expr⟩) |
      ⟨⟨⟨kind, expr⟩, _⟩, _⟩
  · obtain ⟨r, found, expr⟩ := (Option.any_eq_true _ _).mp rhs
    obtain ⟨e, atExpr, plain⟩ := (Option.any_eq_true _ _).mp expr
    simp only [ReferenceControls.expression, Bool.and_eq_true, Option.isNone_iff_eq_none] at plain
    obtain ⟨⟨⟨⟨call, object⟩, instance_⟩, spawn⟩, fork⟩ := plain
    simp only [writesChecked, kind, ↓reduceIte, found, Option.any_some, atExpr] at checked
    simp only [stmtRow, start, low, ↓reduceIte, kind, form, init, found, other,
      Bool.false_eq_true, atExpr, call, spawn, object, instance_, fork]
    exact value homes checked fun _ safe => write safe edgeKeeps
  · obtain ⟨e, atExpr, plain⟩ := (Option.any_eq_true _ _).mp expr
    simp only [ReferenceControls.expression, Bool.and_eq_true, Option.isNone_iff_eq_none] at plain
    obtain ⟨⟨⟨⟨call, object⟩, instance_⟩, _⟩, _⟩ := plain
    simp only [writesChecked, kind, show "set_stmt" ≠ "let_stmt" from by decide,
      ↓reduceIte, Bool.and_eq_true, atExpr, Option.any_some] at checked
    obtain ⟨temp, place⟩ := checked
    obtain ⟨p, found, wholeCheck⟩ := (Option.any_eq_true _ _).mp place
    obtain ⟨dest, name, test⟩ := (Option.any_eq_true _ _).mp wholeCheck
    simp only [stmtRow, start, kind, update, target, atExpr, call, object, instance_,
      beq_self_eq_true, ↓reduceIte, low, other, Bool.false_eq_true, found]
    apply value homes test
    intro h safe
    apply whole name
    exact assign temp safe fun _ => edgeKeeps
  · obtain ⟨e, atExpr, plain⟩ := (Option.any_eq_true _ _).mp expr
    simp only [ReferenceControls.expression, Bool.and_eq_true, Option.isNone_iff_eq_none] at plain
    obtain ⟨⟨⟨⟨call, object⟩, instance_⟩, _⟩, _⟩ := plain
    simp only [writesChecked, kind, show "if_stmt" ≠ "let_stmt" from by decide,
      show "if_stmt" ≠ "set_stmt" from by decide, ↓reduceIte, atExpr, Option.any_some] at checked
    simp only [stmtRow, start, kind, atExpr, call, object, instance_, beq_self_eq_true,
      ↓reduceIte, low, other, Bool.false_eq_true, List.append_nil]
    apply expression checked
    intro h
    repeat' first | exact outside _ | exact finish _ | split

theorem ordinary (homes : Homes roots a pt)
    (ok : ReferenceControls.statement prm src pt.fn fn pt.pos pi = true)
    (checked : writesChecked code roots prm src pt.pos pi = true)
    (stage : ReferenceControls.phase pt.phase = true) :
    Keeps code pt.inside a (stmtRow (fun q _ => q) prm src posInfo pt a fn pi) := by
  simp only [ReferenceControls.phase, Bool.or_eq_true, beq_iff_eq] at stage
  rcases stage with (start | first) | second
  · exact zero homes ok checked start
  · simp only [stmtRow, first, Nat.le_refl, ↓reduceIte, Nat.sub_self]
    exact edgeKeeps
  · simp only [stmtRow, second, show leavePhase 0 ≤ leavePhase 1 from by decide, ↓reduceIte,
      show leavePhase 1 - leavePhase 0 = 1 from rfl]
    exact edgeKeeps

#print axioms zero
#print axioms ordinary

end Keeps
end Kernel.ReferenceRoots
