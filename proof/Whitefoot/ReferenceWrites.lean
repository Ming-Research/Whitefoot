module

public import Whitefoot.ReferenceHomes

/-! # Ordinary rows and reference output lifetimes

Check each written binding after relocating the row into its member.
Evaluation of an operand can take a value out of the store. Only a
write can introduce a new reference at an output binding. -/

@[expose] public section


namespace Kernel.ReferenceRoots

def relocated (inside : Option MemberAt) (a : ActId) (row : Row SourcePt) : Row SourcePt :=
  match inside with
  | none => row
  | some v => v.row a row

def Keeps (code : SiteCode) (inside : Option MemberAt) (a : ActId) (row : Row SourcePt) : Prop :=
  ∀ ⦃reach : StrandReach⦄ ⦃s t : Store⦄ ⦃acc evs : List RowEvent⦄ ⦃ctl : Control SourcePt⦄,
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
    cases inside <;> exact safe out
  · cases row

/-- An owned value names no place, so it may be written anywhere. -/
theorem writeOwned {v : Owned} {next : Row SourcePt} (rest : Keeps code inside a next) :
    Keeps code inside a (.write p (.owned v) next) := by
  intro reach s t acc evs ctl direct before row
  cases inside <;> simp only [relocated, MemberAt.row, MemberAt.held, execRow] at row
  all_goals
    split at row
    · rename_i u _ put
      have kept : Stored code u := before.put put (by
        intro _ _ _ _ _ _ same
        cases same
        exact External.owned _)
      exact rest direct kept row
    · cases row

/-- A read of a binding that may be handed back yields the value stored for it. -/
theorem readCarried {r : String} (out : Output code r)
    (rest : ∀ h, External (match inside with
      | none => h
      | some v => v.held a h) → Keeps code inside a (k h))
    (away : inside.isSome = true → a.1 ≠ []) :
    Keeps code inside a (.read (.binding a r) k) := by
  intro reach s t acc evs ctl direct before row
  have moved : relocated inside a (.read (.binding a r) k) =
      .read (.binding (homeIn inside a r) r) fun h => relocated inside a (k h) := by
    cases inside <;> simp [relocated, MemberAt.row, MemberAt.place, Place.binding, homeIn]
  rw [moved] at row
  have here : (Place.binding (homeIn inside a r) r).redirectBy reach.redirect =
      .binding (homeIn inside a r) r := by rw [direct]; rfl
  obtain ⟨_, h, got, ran⟩ := Varied.of_read here row
  exact rest h (External.relocated (before _ r out h got) away) direct before ran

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

theorem place {n : Tree} {k : KeyedPlace → Row SourcePt} (rest : ∀ q, Keeps code inside a (k q)) :
    Keeps code inside a (withPlace prm src a scope fuel n k) :=
  ((operands (code := code) (inside := inside) (a := a)).operands prm src a scope fuel).2.1 n k k rest

#print axioms write
#print axioms writeOwned
#print axioms readCarried
#print axioms atom
#print axioms atoms

end Keeps
end Kernel.ReferenceRoots

namespace Kernel.ReferenceRoots

/-- Resolve a direct borrow at its formation point. A single offset
subscript changes the path. It cannot change the root. A subscript by a key
is left out. -/
def directRoot (prm : RowParams) (src : Source) (scope : List (String × String)) (p : Tree) :
    Option String :=
  match p.kids with
  | [.node "pbase" [.leaf x]] => scope.lookup x.text
  | [.node "pbase" [.leaf x], .node "psuffix" [.leaf l, .node "atom" ak, .leaf u]] =>
    if (prm.key src (.node "psuffix" [.leaf l, .node "atom" ak, .leaf u])).isNone then
      scope.lookup x.text
    else none
  | _ => none

/-- The direct borrows of one place. A borrow of a run, of selected entries,
of a segment or page, or of a measure takes other steps and is left out. -/
def borrowedRoot (prm : RowParams) (src : Source) (scope : List (String × String))
    (e : Tree) : Option String :=
  match e.kids with
  | [.node "atom" [.node "borrow_expr" [_, p]]] =>
    if (runBorrow? p).isNone && (entriesBorrow? (prm.key src) p).isNone &&
        (measured? prm src p).isNone && (descriptorBorrow? (prm.storage src) p).isNone then
      directRoot prm src scope p
    else none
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
    (resolved : directRoot prm src scope p = some r)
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
      split at resolved
      · rename_i plain
        have key := Option.isNone_iff_eq_none.mp plain
        have bare : hasNode [Tree.leaf u] "range_tail" = false := by simp [hasNode, Tree.prod]
        rw [withPlace, shape]
        simp only [resolved]
        cases fuel with
        | zero => exact outside _
        | succ fuel =>
          rw [withSteps]
          simp only [Tree.kids, bare, Bool.false_eq_true, ↓reduceIte, key]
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
        simp only [withExpr, shape]
        simp only [withAtom, Tree.kids, plain.1.1.1, plain.1.1.2, plain.1.2, plain.2]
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
def outsideOutputs (code : SiteCode) (name : String) : Bool := !(carried code).contains name

theorem outsideOutputs.absent {code : SiteCode} {name : String}
    (test : outsideOutputs code name = true) : ¬ Output code name := by
  intro out
  have here : (carried code).contains name = true := List.contains_iff_mem.mpr out
  rw [outsideOutputs, here] at test
  cases test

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

/-- An assignment through a path writes an owned value, whichever binding the
path leads to. -/
theorem assignOwned {q : Place} {v : Owned} {old : Option TargetValue}
    {go : List (Place × (Owned → List ObjId)) → Row SourcePt}
    (temp : outsideOutputs code displacedName = true) (rest : ∀ rel, Keeps code inside a (go rel)) :
    Keeps code inside a (match old with
      | none => .outside "whether an assignment's target holds a value waits for part L4"
      | some .vacant => .write q (.owned v) (go [])
      | some (.held walk) =>
        let saved := Place.binding a displacedName
        .read q fun value => .write saved value (.write q (.owned v) (go [(saved, walk)]))) := by
  cases old with
  | none => exact outside _
  | some policy =>
    cases policy with
    | vacant => exact writeOwned (rest [])
    | held walk =>
      apply read
      intro value
      exact write (fun out => (outsideOutputs.absent temp out).elim) (writeOwned (rest _))

#print axioms whole
#print axioms edgeKeeps
#print axioms assignOwned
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

/-- The forms whose value is owned whatever their operands hold. -/
def ownedExpr (prm : RowParams) (src : Source) (e : Tree) : Bool :=
  match e.kids with
  | [_, .node "infix_tail" [_, _]] => true
  | [.node "atom" [.leaf _]] => true
  | [.node "truth_apply" (_ :: _)] => true
  | [.node "call" ck] =>
    match resolveCall prm src (.node "call" ck) with
    | .operation _ => true
    | .construction _ _ => true
    | _ => false
  | _ => false

/-- A binding whose value may be handed back takes a direct borrow of a listed
root or a copy of another such binding. -/
def checkedValue (code : SiteCode) (roots : List String) (prm : RowParams)
    (src : Source) (scope : List (String × String)) (dest : String) (e : Tree) : Bool :=
  if outsideOutputs code dest then noExchange prm src e
  else (borrowedRoot prm src scope e).any roots.contains || (aliased prm src scope e).any (carried code).contains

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

theorem owned (ok : ownedExpr prm src e = true) (rest : ∀ v, Keeps code inside a (k (.owned v))) :
    Keeps code inside a (withExpr prm src a scope fuel e k) := by
  unfold ownedExpr at ok
  split at ok
  · rename_i x op b shape
    simp only [withExpr, shape, fromResult]
    apply atoms
    intro hs
    repeat' first | exact outside _ | exact rest _ | split
  · rename_i t shape
    simp only [withExpr, shape]
    cases fuel with
    | zero => rw [withAtom]; exact outside _
    | succ fuel =>
      simp only [withAtom, Tree.kids]
      split
      · exact rest _
      · exact outside _
  · rename_i row args shape
    simp only [withExpr, shape, fromResult]
    apply atoms
    intro hs
    repeat' first | exact outside _ | exact rest _ | split
  · rename_i ck shape
    split at ok
    · rename_i row op
      simp only [withExpr, shape, op, fromResult]
      apply atoms
      intro hs
      repeat' first | exact outside _ | exact rest _ | split
    · rename_i tag fields op
      simp only [withExpr, shape, op]
      apply atoms
      intro hs
      repeat' first | exact outside _ | exact rest _ | split
    · cases ok
  · cases ok

/-- A bare name is read whole from the activation it stands for. -/
theorem copy {r : String}
    (resolved : aliased prm src scope e = some r) (out : Output code r)
    (rest : ∀ h, External (match inside with
      | none => h
      | some v => v.held a h) → Keeps code inside a (k h))
    (away : inside.isSome = true → a.1 ≠ []) :
    Keeps code inside a (withExpr prm src a scope fuel e k) := by
  unfold aliased at resolved
  split at resolved
  · rename_i x shape
    split at resolved
    · rename_i plain
      have bare := Option.isNone_iff_eq_none.mp plain
      simp only [withExpr, shape]
      cases fuel with
      | zero => rw [withAtom]; exact outside _
      | succ fuel =>
        have kids : (Tree.node "atom" [.node "place" [.node "pbase" [.leaf x]]]).kids =
            [.node "place" [.node "pbase" [.leaf x]]] := rfl
        rw [withAtom, kids]
        split
        · grind
        · grind
        · grind
        · rename_i p same
          simp only [List.cons.injEq, and_true] at same
          subst same
          rw [bare]
          have name : wholeName scope (.node "place" [.node "pbase" [.leaf x]]) = some r := by
            simpa only [wholeName, Tree.kids] using resolved
          exact whole name (readCarried out rest away)
        · grind
    · cases resolved
  · cases resolved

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
  · rcases Bool.or_eq_true_iff.mp ok with ok | ok
    · obtain ⟨r, resolved, mem⟩ := (Option.any_eq_true _ _).mp ok
      exact borrow resolved fun path => rest _ fun _ => homes.borrow (by simpa using mem) path
    · obtain ⟨r, resolved, mem⟩ := (Option.any_eq_true _ _).mp ok
      exact copy resolved (List.contains_iff_mem.mp mem) (fun h outer => rest h fun _ => outer) homes.2

#print axioms expression
#print axioms owned
#print axioms copy
#print axioms value

end Keeps
end Kernel.ReferenceRoots

namespace Kernel.ReferenceRoots

def writesChecked (code : SiteCode) (roots : List String) (prm : RowParams) (src : Source)
    (fn : SourceFn) (pos : SPos) (pi : PosInfo) : Bool :=
  let s := pi.stmt
  let expr := fun t : Tree => t.kids.find? (·.prod == "expr")
  let check := checkedValue code roots prm src pi.scope
  if s.prod = "let_stmt" then
    let x := match s.kids with
      | _ :: .leaf t :: _ => t.text
      | _ => ""
    match valueForm? s with
    | some v => (expr v).any (noExchange prm src)
    | none => (s.kids.find? (·.prod == "ordinary_let_rhs")).any fun rhs =>
      (expr rhs).any (check (binderName x pos))
  else if s.prod = "set_stmt" then
    outsideOutputs code displacedName &&
      (s.kids.find? (·.prod == "place")).any fun p =>
        match wholeName pi.scope p with
        | some dest => (expr s).any (check dest)
        | none => (expr s).any (ownedExpr prm src)
  else if s.prod = "give_stmt" then
    (enclosingInit fn.body pos).any fun (q, x) => (expr s).any (check (binderName x q))
  else (expr s).any (noExchange prm src)

namespace Keeps

variable {code : SiteCode} {roots : List String} {prm : RowParams} {src : Source}
  {pt : SourcePt} {a : ActId} {fn : SourceFn} {pi : PosInfo}

variable {owner : SourcePt}

theorem zero (homes : Homes roots a owner)
    (ok : ReferenceControls.statement prm src pt.fn fn pt.pos pi = true)
    (checked : writesChecked code roots prm src fn pt.pos pi = true) (start : pt.phase = 0) :
    Keeps code owner.inside a (stmtRow (fun q _ => q) prm src posInfo pt a fn pi) := by
  unfold ReferenceControls.statement at ok
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at ok
  have low : ¬ leavePhase 0 ≤ 0 := by decide
  have other : ((0 : Nat) == 1) = false := rfl
  have later : ((0 : Nat) == 13) = false := rfl
  rcases ok.2 with ((((⟨⟨⟨kind, form⟩, init⟩, rhs⟩ | ⟨⟨⟨kind, update⟩, target⟩, expr⟩) |
      ⟨⟨⟨kind, expr⟩, _⟩, _⟩) | ⟨⟨⟨⟨kind, form⟩, init⟩, _⟩, _⟩) | ⟨⟨⟨kind, expr⟩, _⟩, _⟩) |
      ⟨⟨kind, _⟩, expr⟩
  · obtain ⟨r, found, expr⟩ := (Option.any_eq_true _ _).mp rhs
    obtain ⟨e, atExpr, plain⟩ := (Option.any_eq_true _ _).mp expr
    simp only [ReferenceControls.expression, Bool.and_eq_true, Option.isNone_iff_eq_none] at plain
    obtain ⟨⟨⟨⟨call, object⟩, instance_⟩, spawn⟩, fork⟩ := plain
    simp only [writesChecked, kind, ↓reduceIte, init, found, Option.any_some, atExpr] at checked
    simp only [stmtRow, start, low, ↓reduceIte, kind, form, init, found, other,
      Bool.false_eq_true, atExpr, call, spawn, object, instance_, fork]
    apply value homes checked
    intro h safe
    exact write safe edgeKeeps
  · obtain ⟨e, atExpr, plain⟩ := (Option.any_eq_true _ _).mp expr
    simp only [ReferenceControls.expression, Bool.and_eq_true, Option.isNone_iff_eq_none] at plain
    obtain ⟨⟨⟨⟨call, object⟩, instance_⟩, _⟩, _⟩ := plain
    simp only [writesChecked, kind, show "set_stmt" ≠ "let_stmt" from by decide,
      ↓reduceIte, Bool.and_eq_true, atExpr, Option.any_some] at checked
    obtain ⟨temp, place⟩ := checked
    obtain ⟨p, found, wholeCheck⟩ := (Option.any_eq_true _ _).mp place
    simp only [stmtRow, start, kind, update, target, atExpr, call, object, instance_,
      beq_self_eq_true, ↓reduceIte, low, other, Bool.false_eq_true, found]
    split at wholeCheck
    · rename_i dest name
      apply value homes wholeCheck
      intro h safe
      apply whole name
      exact assign (old := prm.displaced src pt a)
        (go := fun rel => edge (fun q _ => q) prm posInfo fn a pt.pos 0 [] pi.next rel)
        temp safe fun _ => edgeKeeps
    · apply owned wholeCheck
      intro v
      apply Keeps.place
      intro q
      exact assignOwned (old := prm.displaced src pt a)
        (go := fun rel => edge (fun q _ => q) prm posInfo fn a pt.pos 0 [] pi.next rel)
        temp fun _ => edgeKeeps
  · obtain ⟨e, atExpr, plain⟩ := (Option.any_eq_true _ _).mp expr
    simp only [ReferenceControls.expression, Bool.and_eq_true, Option.isNone_iff_eq_none] at plain
    obtain ⟨⟨⟨⟨call, object⟩, instance_⟩, _⟩, _⟩ := plain
    simp only [writesChecked, kind, show "if_stmt" ≠ "let_stmt" from by decide,
      show "if_stmt" ≠ "set_stmt" from by decide, show "if_stmt" ≠ "give_stmt" from by decide,
      ↓reduceIte, atExpr, Option.any_some] at checked
    simp only [stmtRow, start, kind, atExpr, call, object, instance_, beq_self_eq_true,
      ↓reduceIte, low, other, Bool.false_eq_true, List.append_nil]
    apply expression checked
    intro h
    repeat' first | exact outside _ | exact finish _ | split
  · obtain ⟨v, found, both⟩ := (Option.any_eq_true _ _).mp init
    obtain ⟨two, expr⟩ := Bool.and_eq_true_iff.mp both
    obtain ⟨e, atExpr, plain⟩ := (Option.any_eq_true _ _).mp expr
    simp only [ReferenceControls.expression, Bool.and_eq_true, Option.isNone_iff_eq_none] at plain
    obtain ⟨⟨⟨⟨call, object⟩, instance_⟩, _⟩, _⟩ := plain
    simp only [writesChecked, kind, ↓reduceIte, found, atExpr, Option.any_some] at checked
    simp only [stmtRow, start, kind, form, found, two, atExpr, call, object, instance_, beq_self_eq_true,
      ↓reduceIte, low, other, Bool.false_eq_true, List.append_nil]
    apply expression checked
    intro h
    repeat' first | exact outside _ | exact finish _ | split
  · obtain ⟨e, atExpr, plain⟩ := (Option.any_eq_true _ _).mp expr
    simp only [ReferenceControls.expression, Bool.and_eq_true, Option.isNone_iff_eq_none] at plain
    obtain ⟨⟨⟨⟨call, object⟩, instance_⟩, _⟩, _⟩ := plain
    simp only [writesChecked, kind, show "value_if" ≠ "let_stmt" from by decide,
      show "value_if" ≠ "set_stmt" from by decide, show "value_if" ≠ "give_stmt" from by decide,
      ↓reduceIte, atExpr, Option.any_some] at checked
    simp only [stmtRow, start, kind, atExpr, call, object, instance_, beq_self_eq_true,
      ↓reduceIte, low, other, Bool.false_eq_true, List.append_nil]
    apply expression checked
    intro h
    repeat' first | exact outside _ | exact finish _ | split
  · obtain ⟨e, atExpr, plain⟩ := (Option.any_eq_true _ _).mp expr
    simp only [ReferenceControls.expression, Bool.and_eq_true, Option.isNone_iff_eq_none] at plain
    obtain ⟨⟨⟨⟨call, object⟩, instance_⟩, _⟩, _⟩ := plain
    simp only [writesChecked, kind, show "give_stmt" ≠ "let_stmt" from by decide,
      show "give_stmt" ≠ "set_stmt" from by decide, ↓reduceIte] at checked
    obtain ⟨⟨q, x⟩, owner, test⟩ := (Option.any_eq_true _ _).mp checked
    simp only [atExpr, Option.any_some] at test
    simp only [stmtRow, start, kind, owner, atExpr, call, object, instance_, ↓reduceIte, low, other, later,
      Bool.or_self, Bool.false_eq_true]
    apply value homes test
    intro h safe
    exact write safe edgeKeeps

theorem ordinary (homes : Homes roots a owner)
    (ok : ReferenceControls.statement prm src pt.fn fn pt.pos pi = true)
    (checked : writesChecked code roots prm src fn pt.pos pi = true)
    (stage : ReferenceControls.phase pt.phase = true) :
    Keeps code owner.inside a (stmtRow (fun q _ => q) prm src posInfo pt a fn pi) := by
  simp only [ReferenceControls.phase, Bool.or_eq_true, beq_iff_eq] at stage
  rcases stage with (start | first) | second
  · exact zero homes ok checked start
  · simp only [stmtRow, first, Nat.le_refl, ↓reduceIte, Nat.sub_self]
    exact edgeKeeps
  · simp only [stmtRow, second, show leavePhase 0 ≤ leavePhase 1 from by decide, ↓reduceIte,
      show leavePhase 1 - leavePhase 0 = 1 from rfl]
    exact edgeKeeps

theorem source (homes : Homes roots a owner)
    (ok : ReferenceControls.statement prm src pt.fn fn pt.pos pi = true)
    (checked : writesChecked code roots prm src fn pt.pos pi = true)
    (known : src.fn? pt.fn = some fn) (info : posInfo fn pt.pos = some pi)
    (plain : pt.caller = none) (stage : ReferenceControls.phase pt.phase = true) :
    Keeps code owner.inside a (sourceRowOf prm src posInfo pt a) := by
  have conditions := ok
  simp only [ReferenceControls.statement, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    Option.isNone_iff_eq_none] at conditions
  have moves := conditions.1.1.1.1.1
  have kind : pi.stmt.prod ≠ "return_stmt" := by
    rcases conditions.2 with ((((bind | set) | test) | value) | inner) | give
    · rw [bind.1.1.1]; decide
    · rw [set.1.1.1]; decide
    · rw [test.1.1.1]; decide
    · rw [value.1.1.1.1]; decide
    · rw [inner.1.1.1]; decide
    · rw [give.1.1]; decide
  have list : listStage? prm src pt.fn pi.stmt pt.phase = none := by
    simp [listStage?, kind]
  simp only [sourceRowOf, sourceRowWith, plain, known, info, list, moves]
  exact ordinary homes ok checked stage

#print axioms source
#print axioms zero
#print axioms ordinary

end Keeps
end Kernel.ReferenceRoots

namespace Kernel.ReferenceRoots

def memberWrites (code : SiteCode) (roots : List String) : Bool :=
  code.sites.all fun s => (code.base.source.fn? s.fn).any fun fn =>
    s.solo.all fun member => (member.positions fn).all fun p =>
      (posInfo fn p).all (writesChecked code roots code.marking.base.params code.base.source fn p)

namespace Keeps

variable {code : SiteCode} {roots : List String} {pt : SourcePt} {v : MemberAt}
  {a : ActId} {fn : SourceFn}

theorem memberRow (rows : code.hasRunRows = true)
    (tested : ReferenceControls.checked code = true) (checked : memberWrites code roots = true)
    (homes : Homes roots a pt) (point : pt.RunPoint code) (inside : pt.inside = some v)
    (known : code.base.source.fn? pt.fn = some fn) (stage : ReferenceControls.Allowed code pt) :
    Keeps code pt.inside a (code.marking.plainRow {pt with caller := none} a) := by
  have noLoop : code.marking.isLoop pt.fn pt.pos = false := by
    cases h : code.marking.isLoop pt.fn pt.pos with
    | false => rfl
    | true =>
      obtain ⟨s, mem, test⟩ := List.any_eq_true.mp h
      have form := eq_of_beq (Bool.and_eq_true_iff.mp (List.all_eq_true.mp rows s mem)).1
      simp [form] at test
  have found : code.marking.base.source.fn? pt.fn = some fn := known
  unfold SiteCode.plainRow
  simp only [found, noLoop, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  split
  · exact edgeKeeps
  · rename_i notLeave
    cases info : posInfo fn pt.pos with
    | none =>
      simp only [sourceRowOf, sourceRowWith, found, info]
      exact outside _
    | some pi =>
      have ok := ReferenceControls.atMember tested point inside known info
      obtain ⟨⟨s, mem, name, member, here, region, _⟩, same, within, _⟩ := point v inside
      have check := List.all_eq_true.mp checked s mem
      rw [name, same, known, Option.any_some] at check
      have pos : pt.pos ∈ member.positions fn := by
        apply List.mem_filter.mpr
        exact ⟨mem_bodyPositions_of_info info, List.isPrefixOf_iff_prefix.mpr (by rw [region]; exact within)⟩
      have actual := List.all_eq_true.mp (List.all_eq_true.mp check member here) pt.pos pos
      rw [info, Option.all_some] at actual
      apply source (pt := {pt with caller := none}) homes ok actual known info rfl
      rcases stage with ordinary | ⟨leave, group⟩
      · exact ordinary
      · exact (notLeave (Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr leave, group⟩)).elim

end Keeps

theorem Stored.member {c : Started SiteCode} {env : Env} {m : Machine SourcePt} {L : Ledger}
    {t : Strand SourcePt} {f : Frame SourcePt} {fs : List (Frame SourcePt)} {store : Store}
    {evs : List RowEvent} {ctl : Control SourcePt} {roots : List String} {v : MemberAt}
    (ok : ReferenceRun c.code) (tested : ReferenceControls.checked c.code = true)
    (checked : memberWrites c.code roots = true) (homes : Homes roots f.act f.point)
    (past : Followed c env m L) (before : Stored c.code m.store)
    (run : Launch.Running c env m t f fs store evs ctl)
    (away : c.code.siteAt f.point = none) (role : f.point.caller = some (.member v))
    (ordinary : f.point.phase ≠ memberReturnPhase) : Stored c.code store := by
  have facing : f ∈ t.facing := by
    unfold Strand.facing
    rw [run.mode, run.frames]
    exact List.mem_cons_self
  have mem := List.mem_of_find?_eq_some run.lookup
  have stage := ReferenceControls.reached ok tested past run.live t mem f facing
  have inside : f.point.inside = some v := by simp [SourcePt.inside, role]
  have point := (ok.running past run).1
  obtain ⟨origin, same, _⟩ := point v inside
  have member := origin.hasMember ok.rows
  obtain ⟨_, _, _, _, _, _, fn, found, _⟩ := origin
  rw [same] at found
  have keep := Keeps.memberRow ok.rows tested checked homes point inside found (stage v role ordinary)
  have direct : t.reach.redirect = [] := by
    rw [ReplayPlaces.redirectOf]
    exact SiteCode.noAccumulations.redirects ok.direct past.reached t mem
  have row := run.row
  change execRow t.reach (c.code.rowAt f.point f.act) m.store [] = .ok store evs ctl at row
  simp [SiteCode.rowAt, away, role, member, ordinary] at row
  apply keep (acc := []) (evs := evs) (ctl := ctl) direct before
  rw [inside, relocated]
  exact row

#print axioms Keeps.memberRow
#print axioms Stored.member

end Kernel.ReferenceRoots
