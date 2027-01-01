module

public import Whitefoot.TypeProof.ArgumentResolution
public import Whitefoot.TypeProof.BindingApplications

/-! # Every FN-3 expansion gives the checker's projections

Only a binding entry changes the site and starts a new list of raw
function arguments in the declaring scope. A reading that avoids the
bindings on the path (`Avoids`) bounds these visits by the path length,
while each raw function consumes a token from its enclosing list.
-/

@[expose] public section


namespace Kernel.L3.ExpansionMemo

open Modules (DeclRef DeclView Site TyW)
open BindingProjection (NoFunctions)

variable {O : EntryId → Argument → Prop} {H : NameScope → List TyW → Prop}
  {sc src dst : NameScope} {pt : Point} {s : Site} {d : Nat}
  {stack : List BindingKey} {m m' : BindingMemo} {k : BindingKey}
  {q target : Modules.Path} {r : DeclRef} {b : DeclView} {items : List TyW}
  {w : TyW} {xs es : List Argument} {as : List XArg}

/-- A binding name's argument list as the checker reads it. -/
def Binds (O : EntryId → Argument → Prop) (d : Nat) (sc : NameScope) (pt : Point) (s : Site)
    (stack : List BindingKey)
    (ws : List TyW) (xs : List Argument) : Prop :=
  ∀ q r b, ws = [[.name q 0]] → groupTarget sc pt s q = some (.binding r b) →
    ∀ m, Good O sc stack m → ∃ as m', (bindingArgsAt d sc r b).run m = (some as, m') ∧
      Good O sc stack m' ∧ Done O as xs

def Complete (O : EntryId → Argument → Prop) (stack : List BindingKey) (sc : NameScope) (pt : Point) (s : Site)
    (ws : List TyW) (xs : List Argument) : Prop :=
  ∀ d, Path sc stack d → Reads O d sc pt s stack ws xs ∧ Binds O d sc pt s stack ws xs

private theorem projected (h : NoFunctions xs) :
    Done O (xs.filterMap Argument.toXArg) xs := by
  induction xs with
  | nil => exact Done.nil
  | cons a xs ih =>
    have head := h a List.mem_cons_self
    have tail := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have one : Done O ([a].filterMap Argument.toXArg) [a] := by
      cases a <;> first | exact (head rfl).elim | exact Done.ty rfl | exact Done.const _
    change Done O (([a] ++ xs).filterMap Argument.toXArg) ([a] ++ xs)
    rw [List.filterMap_append]
    exact one.append tail

/-! ## Binding entries -/

private theorem reuse {read : Unit → StateM BindingMemo (Option (List XArg))}
    (hit : m.lookup k = some (some as)) :
    (readBinding k read).run m = (some as, m) := by
  have start : (get : StateM BindingMemo BindingMemo).run m = (m, m) := rfl
  rw [readBinding, run_bind start]
  simp only [hit]
  rfl

private theorem publish {read : Unit → StateM BindingMemo (Option (List XArg))}
    (miss : m.lookup k = none)
    (run : (read ()).run ((k, none) :: m) = (some as, m')) :
    (readBinding k read).run m = (some as, (k, some as) :: m') := by
  have start : (get : StateM BindingMemo BindingMemo).run m = (m, m) := rfl
  rw [readBinding, run_bind start]
  simp only [miss]
  change (do
    let result ← read ()
    modify fun memo => (k, result) :: memo
    pure result : StateM BindingMemo _).run ((k, none) :: m) = _
  rw [run_bind run]
  rfl

private theorem binding (loc : scopeOf sc r b = some src)
    (written : b.bindsTo = some (target, items)) (dest : BindingTarget src target dst)
    (args : Expands src none (b.sitesAt 0 0 b.site).argument items xs)
    (kinds : xs.map (some ·.kind) = interfacePositions dst.d)
    (members : b.entries.map (·.member) = dst.d.members.map (·.name))
    (entries : Expands src none b.site (b.entries.map entryItem) es)
    (child : Complete O (⟨r, b⟩ :: stack) src none b.site (b.entries.map entryItem) es)
    (known : ∀ (j : Nat) a, es[j]? = some a → O (r, j) a)
    (fresh : BindingKey.mk r b ∉ stack) (path : Path sc stack d) (valid : Good O sc stack m) :
    ∃ as m', (bindingArgsAt d sc r b).run m = (some as, m') ∧
      Good O sc stack m' ∧ Done O as (xs ++ es) := by
  have body : Body sc ⟨r, b⟩ (xs ++ es) := ⟨src, target, items, xs, es, loc, written, args, entries, rfl⟩
  cases d with
  | zero => exact (Nat.lt_irrefl _ path.positive).elim
  | succ d =>
    rw [bindingArgsAt_succ]
    cases prev : m.lookup (BindingKey.mk r b) with
    | some result =>
      cases result with
      | none => exact (fresh ((valid.busy _).mp prev)).elim
      | some as => exact ⟨as, m, reuse prev, valid, valid.known _ _ prev _ body⟩
    | none =>
      obtain ⟨memo, app⟩ := BindingProjection.binding_application loc written dest args kinds members
      have reads := (child d (path.enter loc fresh)).1
      obtain ⟨raw, mid, expand, inv, _, resume⟩ := reads.expand (valid.enter loc)
      obtain ⟨out, last, resolve, good, done⟩ := resume.finish (Nat.lt_succ_self _) mid inv
      have result := (projected (BindingProjection.no_functions kinds)).append (done.mark r known)
      refine ⟨_, _, ?_, good.leave loc fresh body result, result⟩
      have full : bindingApplication src b = some (xs.filterMap Argument.toXArg) := by
        simp only [bindingApplication, written, (FullArguments.reads.exactly _ _ _ _ _).mpr args,
          Option.bind_eq_bind, Option.bind_some]
        <;> rfl
      apply publish prev
      simp only [loc, app, Except.toOption, full]
      rw [run_bind expand]
      simp only [run_bind resolve]
      rfl

/-! ## Raw arguments -/

private theorem raw {n : Nat} {rest : TyW} {target : FnArgTarget}
    (found : fnArgTarget sc q pt s = .ok target) (ref : target.ordinaryRef = some r)
    (takes : (target.takesArguments sc || n == 0) = true)
    (take : takeItems (rest.length + 1) n rest = some (items, []))
    (reads : Reads O d sc pt s stack items xs) :
    Reads O d sc pt s stack [.fnArg q n :: rest] [.function r xs] := by
  have parts : fnArgumentItems n 0 rest = some ([], items, []) := by
    simp [fnArgumentItems, take]
  have empty : (!target.takesArguments sc && !items.isEmpty) = false := by
    cases h : target.takesArguments sc
    · have zero : n = 0 := by simpa [h] using takes
      have nil : items = [] := List.length_eq_zero_iff.mp ((taken_count take).trans zero)
      simp [nil]
    · rfl
  apply Reads.one
  intro m valid
  refine ⟨[.raw q items], m, ?_, valid, ⟨rfl, rfl, rfl⟩, ?_⟩
  · cases target with
    | formal => cases ref
    | member => cases ref
    | _ => simp [expandItemAt, expandItemWith, parts, found] <;> rfl
  · intro f fuel tail ys next memo good
    rw [raw_bound take] at fuel
    cases f with
    | zero => omega
    | succ f =>
      obtain ⟨as, mid, expand, inv, _, resume⟩ := reads.expand good
      obtain ⟨bs, last, resolve, current, inner⟩ := resume.finish (Nat.lt_of_succ_lt_succ fuel) mid inv
      obtain ⟨cs, final, more, ready, done⟩ := next last current
      refine ⟨.entry r bs none :: cs, final, ?_, ready, (Done.entry r inner).append done⟩
      rw [List.singleton_append, resolveFnsAt_cons]
      cases target with
      | formal => cases ref
      | member => cases ref
      | _ =>
        simp only [FnArgTarget.ordinaryRef, Option.some.injEq] at ref
        subst ref
        simp only [found, empty, FnArgTarget.ordinaryRef, Bool.false_eq_true, ↓reduceIte,
          pure_bind, run_bind expand, run_bind resolve, run_bind more]
        rfl

/-- A function argument's kind leaves no type or const position. -/
private theorem fn_projects {x : XArg} {a : Argument} (hx : x.kindOf = .fn) (ha : a.kind = .fn) :
    Projects [x] [a] := by
  cases x <;> cases a <;> first | exact ⟨rfl, rfl, rfl⟩ | (cases hx; done) | (cases ha; done)

/-- The member a binding supplies is at the same place in its resolved list. -/
theorem Done.pick {j : Nat} {as : List XArg} {xs : List Argument} {a : Argument}
    (h : Done O as xs) (pick : bindingMemberArg b j xs = some a) :
    ∃ x, bindingMemberArg b j as = some x ∧ Done O [x] [a] := by
  have len : as.length = xs.length := by simpa using congrArg List.length h.toProjects.kinds
  unfold bindingMemberArg at pick ⊢
  rw [len]
  exact h.get pick

private theorem member {j : Nat} {selected : Argument}
    (found : fnArgTarget sc q pt s = .ok (.member r b j))
    (pick : bindingMemberArg b j xs = some selected) (fn : selected.kind = .fn)
    (binds : ∀ m, Good O sc stack m → ∃ as m', (bindingArgsAt d sc r b).run m = (some as, m') ∧
      Good O sc stack m' ∧ Done O as xs) :
    Reads O d sc pt s stack [[.fnArg q 0]] [selected] := by
  apply Reads.one
  intro m valid
  refine ⟨[.raw q []], m, ?_, valid, fn_projects rfl fn, ?_⟩
  · simp [expandItemAt, expandItemWith, fnArgumentItems, takeItems, found] <;> rfl
  · intro f fuel tail ys next memo good
    have one : tokensOf [[.fnArg q 0]] = 1 := rfl
    rw [one] at fuel
    cases f with
    | zero => omega
    | succ f =>
      obtain ⟨as, mid, run, inv, done⟩ := binds memo good
      obtain ⟨x, pickX, doneX⟩ := done.pick pick
      obtain ⟨cs, final, more, ready, rest⟩ := next mid inv
      refine ⟨x :: cs, final, ?_, ready, doneX.append rest⟩
      rw [List.singleton_append, resolveFnsAt_cons]
      simp only [found, FnArgTarget.takesArguments, List.isEmpty_nil, Bool.not_false, Bool.not_true,
        Bool.and_false, Bool.false_eq_true, ↓reduceIte, pure_bind, run_bind run, pickX,
        run_bind more]
      rfl

private theorem atom {t : Ty} (plain : ∀ q n rest, w = .name q n :: rest →
    groupTarget sc pt s q = none) (ok : elabTy sc pt s w = .ok t) :
    expandItemAt d sc pt s w = pure (.ok [.ty t]) := by
  cases w with
  | nil => cases ok
  | cons tok rest =>
    cases tok with
    | fnArg => exact (elabTy_fnArg_ne_ok _ _ _ _ _ _ _ _ ok).elim
    | const c =>
      cases rest with
      | nil => exact (elabTy_const_ne_ok _ _ _ _ _ ok).elim
      | cons => simp [expandItemAt, expandItemWith, ok] <;> rfl
    | name q n => simp [expandItemAt, expandItemWith, plain q n rest rfl, ok] <;> rfl
    | _ => simp [expandItemAt, expandItemWith, ok] <;> rfl

private theorem complete (marks : Marks O H) (h : Avoids stack sc pt s items xs) :
    H sc items → Complete O stack sc pt s items xs := by
  induction h with
  | nil => exact fun _ _ _ => ⟨Reads.nil, fun _ _ _ eq => nomatch eq⟩
  | append S sc pt s w ws ys zs left right ihl ihr =>
    intro held d path
    obtain ⟨first, rest⟩ := marks.split held
    refine ⟨(ihl first d path).1.append (ihr rest d path).1, ?_⟩
    intro q r b eq group m valid
    obtain ⟨rfl, rfl⟩ := List.cons.inj eq
    obtain rfl := right.nil_out
    simpa only [List.append_nil] using (ihl first d path).2 q r b rfl group m valid
  | const S sc pt s c a read =>
    intro _ d _
    refine ⟨Reads.pure (by simp [expandItemAt, expandItemWith, read] <;> rfl) (Done.const a), ?_⟩
    intro q r b eq
    cases eq
  | atom S sc pt s w t a plain read named part =>
    intro _ d _
    refine ⟨Reads.pure (atom plain (elab_of_atom named part read)) (Done.ty part), ?_⟩
    intro q r b eq group
    obtain rfl := (List.cons.inj eq).1
    rw [plain q 0 [] rfl] at group
    cases group
  | nominal S sc pt s q n rest items d ts cs fs xs plain take read sub =>
    intro _ depth _
    have isType : typePart (.nominal d xs) = some (.named d (typeParts xs) (constants xs) (fnParts xs)) := rfl
    have full := elab_nominal plain take read sub
    refine ⟨Reads.pure (by simp [expandItemAt, expandItemWith, plain, full] <;> rfl) (Done.ty isType), ?_⟩
    intro q' r b eq group
    cases eq
    rw [plain] at group
    cases group
  | formal S sc pt s q a rest qualifier j take target =>
    intro _ d _
    have parts : fnArgumentItems 0 a rest = some (qualifier, [], []) := by
      obtain rfl := taken_count take
      simp [fnArgumentItems, take]
    refine ⟨Reads.pure (by simp [expandItemAt, expandItemWith, parts, target]) (Done.formal j), ?_⟩
    intro q' r b eq
    cases eq
  | function S sc pt s q n rest items target r args found ref takes take _ ih =>
    intro held d path
    refine ⟨raw found ref takes take (ih (marks.nested take held) d path).1, ?_⟩
    intro q' r' b eq
    cases eq
  | boundMember S sc pt s q r b j src args selected target _ _ pick fn ih =>
    intro held d path
    obtain ⟨long, group⟩ := fnArgTarget_member_prefix target
    refine ⟨member target pick fn ((ih (marks.member (Nat.le_of_not_lt long) held) d path).2 _ r b rfl group), ?_⟩
    intro q' r' b' eq
    cases eq
  | binding S sc pt s q r b bsc target items dst args es group fresh loc written dest app kinds members
      ent ih =>
    intro held d path
    obtain ⟨inside, known⟩ := marks.enter group loc held ent.expands
    have binds : Binds O d sc pt s S [[.name q 0]] (args ++ es) := by
      intro q' r' b' eq group' m valid
      cases eq
      rw [group] at group'
      cases group'
      exact binding loc written dest app kinds members ent.expands (ih inside) known fresh path valid
    refine ⟨Reads.one fun m valid => ?_, binds⟩
    obtain ⟨as, m', run, next, done⟩ := binds q r b rfl group m valid
    refine ⟨as, m', ?_, next, done.toProjects, done.resumes⟩
    simp only [expandItemAt, expandItemWith, group, show (0 != 0) = false from rfl, Bool.false_eq_true,
      ↓reduceIte, run_bind run]
    rfl
  | group S sc pt s q n rest items r decl gi g group take use =>
    intro _ d _
    refine ⟨Reads.pure (by simp [expandItemAt, expandItemWith, group, take, use]) (Done.forwarded sc gi g), ?_⟩
    intro q' r' b eq group'
    cases eq
    rw [group] at group'
    cases group'

/-- All written argument lists have the same projection, even in a
scope for which no module verdict is available. -/
theorem projects (h : Expands sc pt s items xs) :
    ∃ as, expandArgs sc pt s items = (some as, []) ∧ Projects as xs := by
  have reads := (complete Marks.none (Expands.avoids h) trivial _ (Path.start sc)).1
  obtain ⟨as, m, run, _, cols, _⟩ := reads.expand (Good.empty sc)
  exact ⟨as, congrArg Prod.fst run, cols⟩

/-- A call's resolved list has the arguments of its expansion at every
depth. A marked entry stands for the argument its binding supplies there. -/
theorem resolves (marks : Marks O H) (held : H sc items) (h : Expands sc pt s items xs) :
    ∃ as, (resolveFns sc pt s items).run' [] = some as ∧ Done O as xs := by
  have reads := (complete marks (Expands.avoids h) held _ (Path.start sc)).1
  obtain ⟨raw, mid, expand, inv, _, resume⟩ := reads.expand (Good.empty sc)
  obtain ⟨as, last, resolve, _, done⟩ := resume.finish (Nat.lt_succ_self _) mid inv
  refine ⟨as, ?_, done⟩
  have whole : (resolveFns sc pt s items).run [] = (some as, last) := by
    rw [resolveFns]
    simp only [run_bind expand]
    exact resolve
  exact congrArg Prod.fst whole

/-- A resolved list comes from a list that expanded. -/
theorem expanded {as : List XArg} (h : (resolveFns sc pt s items).run' [] = some as) :
    ∃ xs, (expandArgs sc pt s items).1 = some xs := by
  cases run : (expandArgsAt (FullArguments.bound sc.p + 1) sc pt s items).run [] with
  | mk result memo =>
    obtain ⟨list, reports⟩ := result
    cases list with
    | some xs => exact ⟨xs, congrArg (fun r => r.1.1) run⟩
    | none =>
      have whole : (resolveFns sc pt s items).run [] = (none, memo) := by
        rw [resolveFns]
        simp only [run_bind run]
        rfl
      have none_ := congrArg Prod.fst whole
      change (resolveFns sc pt s items).run' [] = none at none_
      rw [h] at none_
      cases none_

end Kernel.L3.ExpansionMemo
