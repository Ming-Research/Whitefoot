import Whitefoot.TypeProof.ArgumentResolution
import Whitefoot.TypeProof.BindingApplications

/-! # Every FN-3 expansion gives the checker's projections

Only a binding entry changes the site and starts a new list of raw
function arguments in the declaring scope. The path length bounds these
visits, while each raw function consumes a token from its enclosing list.
-/

namespace Kernel.L3.ExpansionMemo

open Modules (DeclRef DeclView Site TyW)
open BindingProjection (project NoFunctions)

variable {sc src dst : NameScope} {pt : Point} {s : Site} {d : Nat}
  {stack : List BindingKey} {m m' : BindingMemo} {k : BindingKey}
  {q target : Modules.Path} {r : DeclRef} {b : DeclView} {items : List TyW}
  {w : TyW} {xs es : List Argument} {as : List XArg}

private def Complete (sc : NameScope) (pt : Point) (s : Site) (ws : List TyW)
    (xs : List Argument) : Prop :=
  ∀ d stack, Path sc stack d → Room sc stack ws xs → Reads d sc pt s stack ws xs

private theorem projected (h : NoFunctions xs) :
    Done ((project xs).map TArg.toXArg) xs := by
  induction xs with
  | nil => exact Done.nil
  | cons a xs ih =>
    have head := h a List.mem_cons_self
    have tail := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have one : Done ((project [a]).map TArg.toXArg) [a] := by
      cases a <;> first | exact (head rfl).elim | exact ⟨⟨rfl, rfl, rfl⟩, by
        simp [project, BindingProjection.column, typePart, TArg.toXArg, Resolved]⟩
    change Done ((project ([a] ++ xs)).map TArg.toXArg) ([a] ++ xs)
    rw [BindingProjection.project_append, List.map_append]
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
    (child : Complete src none b.site (b.entries.map entryItem) es)
    (path : Path sc stack d) (room : Room sc stack [[.name q 0]] (xs ++ es))
    (valid : Good sc stack m) :
    ∃ as m', (bindingArgsAt d sc r b).run m = (some as, m') ∧
      Good sc stack m' ∧ Done as (xs ++ es) := by
  have body : Body sc ⟨r, b⟩ (xs ++ es) := ⟨src, target, items, xs, es, loc, written, args, entries, rfl⟩
  have fresh := room.fresh body
  cases d with
  | zero => exact (Nat.lt_irrefl _ path.positive).elim
  | succ d =>
    rw [bindingArgsAt]
    cases prev : m.lookup (BindingKey.mk r b) with
    | some result =>
      cases result with
      | none => exact (fresh ((valid.busy _).mp prev)).elim
      | some as => exact ⟨as, m, reuse prev, valid, valid.known _ _ prev _ body⟩
    | none =>
      obtain ⟨memo, app⟩ := BindingProjection.binding_application loc written dest args kinds members
      have reads := child d _ (path.enter loc fresh) (room.enter body loc)
      obtain ⟨raw, mid, expand, inv, _, resume⟩ := reads.expand (valid.enter loc)
      obtain ⟨out, last, resolve, good, done⟩ := resume.finish (Nat.lt_succ_self _) mid inv
      have result := (projected (BindingProjection.no_functions kinds)).append (done.mark r)
      refine ⟨_, _, ?_, good.leave loc fresh body result, result⟩
      apply publish prev
      simp only [loc, app, Except.toOption]
      rw [run_bind expand]
      simp only [run_bind resolve]
      rfl

/-! ## Raw arguments -/

private theorem raw {n : Nat} {rest : TyW}
    (unbound : (q.single?.bind fun nm => (fnBinders sc).findIdx? (· == nm)) = none)
    (found : fnTarget sc q pt s = some r)
    (take : takeItems (rest.length + 1) n rest = some (items, []))
    (child : Complete sc pt s items xs) :
    Complete sc pt s [.fnArg q n :: rest] [.function r xs] := by
  intro d stack path room
  have reads := child d stack path room.function
  apply Reads.one
  intro m valid
  refine ⟨[.raw q items], m, ?_, valid, ⟨rfl, rfl, rfl⟩, ?_⟩
  · simp only [expandItemAt, unbound, take]
    rfl
  · intro f fuel tail ys next memo good
    rw [raw_bound take] at fuel
    cases f with
    | zero => omega
    | succ f =>
      obtain ⟨as, mid, expand, inv, _, resume⟩ := reads.expand good
      obtain ⟨bs, last, resolve, current, _⟩ := resume.finish (Nat.lt_of_succ_lt_succ fuel) mid inv
      obtain ⟨cs, final, more, ready, done⟩ := next last current
      refine ⟨.entry r bs none :: cs, final, ?_, ready, (Done.entry r bs xs).append done⟩
      rw [List.singleton_append, resolveFnsAt]
      simp only [found, run_bind expand, run_bind resolve, run_bind more]
      rfl

private theorem atom {t : Ty} (plain : ∀ q n rest, w = .name q n :: rest →
    groupTarget sc pt s q = none) (ok : elabTy sc pt s w = .ok t) :
    expandItemAt d sc pt s w = pure (.ok [.ty t]) := by
  cases w with
  | nil => cases ok
  | cons tok rest =>
    cases tok with
    | fnArg => exact (elabTy_fnArg_ne_ok _ _ _ _ _ _ _ ok).elim
    | const c =>
      cases rest with
      | nil => exact (elabTy_const_ne_ok _ _ _ _ _ ok).elim
      | cons => simp [expandItemAt, ok] <;> rfl
    | name q n => simp [expandItemAt, plain q n rest rfl, ok] <;> rfl
    | _ => simp [expandItemAt, ok] <;> rfl

private theorem complete (h : Expands sc pt s items xs) : Complete sc pt s items xs := by
  induction h with
  | nil => exact fun _ _ _ _ => Reads.nil
  | append _ _ _ _ _ _ _ _ _ left right =>
    intro d stack path room
    exact (left d stack path room.split.1).append (right d stack path room.split.2)
  | const sc pt s c a read =>
    intro d stack _ _
    exact Reads.pure (by simp [expandItemAt, read] <;> rfl) (Done.const a)
  | atom sc pt s w t a plain read _ part =>
    intro d stack _ _
    exact Reads.pure (atom plain read) (Done.ty part)
  | nominal sc pt s q n rest items d ts cs xs plain take read sub _ =>
    intro depth stack _ _
    obtain ⟨rfl, rfl⟩ := BindingProjection.nominal_type plain take read (BindingProjection.parsed sub s)
    have isType : typePart (.nominal d xs) = some (.named d (typeParts xs) (constants xs)) := rfl
    apply Reads.pure _ (Done.ty isType)
    simp [expandItemAt, plain, read] <;> rfl
  | formal sc pt s q j bound =>
    intro d stack _ _
    exact Reads.pure (by simp [expandItemAt, bound]) (Done.formal j)
  | function _ _ _ _ _ _ _ _ _ unbound found take _ child => exact raw unbound found take child
  | group sc pt s q n rest items r decl gi g group take use =>
    intro d stack _ _
    exact Reads.pure (by simp [expandItemAt, group, take, use]) (Done.forwarded sc gi g)
  | binding sc pt s q r b src target items dst xs es group loc written dest args kinds members ent _ child =>
    intro d stack path room
    apply Reads.one
    intro m valid
    obtain ⟨as, m', run, next, done⟩ :=
      binding loc written dest args kinds members ent child path room valid
    refine ⟨as, m', ?_, next, done.toProjects, done.resumes⟩
    simp only [expandItemAt, group, show (0 != 0) = false from rfl, Bool.false_eq_true,
      ↓reduceIte, run_bind run]
    rfl

/-- All written argument lists have the same projection, even in a
scope for which no module verdict is available. -/
theorem projects (h : Expands sc pt s items xs) :
    ∃ as, expandArgs sc pt s items = (some as, []) ∧ Projects as xs := by
  have reads := complete h _ _ (Path.start sc) (Room.start _ _ _)
  obtain ⟨as, m, run, _, cols, _⟩ := reads.expand (Good.empty sc)
  exact ⟨as, congrArg Prod.fst run, cols⟩

end Kernel.L3.ExpansionMemo
