import Whitefoot.TypeProof.ArgumentExpansion
import Whitefoot.TypeProof.ConstSources

/-! # Reading the chapter 6 checks at a written argument head -/

namespace Kernel.L3.ArgumentExpansion

open Modules (Site TyW WTok)

variable {sc : NameScope} {pt : Point} {s : Site} {q : Modules.Path} {k : Nat}
  {w rest tail : TyW} {ws : List TyW}

/-- Precise CONST-1 reports replace coarser reports only when they are
present. If the final list is empty, all component checks are clean. -/
structure Clean (sc : NameScope) : Prop where
  names : constResolution sc = []
  types : (typeDecl sc (Inventory.ofProgram sc.pr sc.l3 sc.p)).1 = []
  groups : groupFaults sc sc.d = []
  apps : applicationFaults sc sc.d = []
  entries : ∀ e ∈ sc.d.entries, entryArgumentFaults sc e = []
  binding : bindingFaults sc sc.d = []
  raw : rawArgsOf sc sc.d = []
  forms : writtenType8Faults sc (Inventory.ofProgram sc.pr sc.l3 sc.p) = []

theorem clean (h : argumentFaults sc = []) : Clean sc := by
  unfold argumentFaults argumentReports at h
  obtain ⟨coarse, names⟩ := List.append_eq_nil_iff.mp h
  rw [names] at coarse
  simp only [List.any_nil, Bool.and_false, Bool.not_false] at coarse
  rw [List.filter_eq_self.mpr (fun _ _ => rfl)] at coarse
  simp only [List.append_eq_nil_iff] at coarse
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨typed, groups⟩, ⟨apps, _⟩⟩, entries⟩, binding⟩, _⟩, raw⟩, _⟩, forms⟩ := coarse
  exact ⟨names, typed, groups, apps, List.flatMap_eq_nil_iff.mp entries, binding, raw, forms⟩

private theorem term {t : Modules.CTerm}
    (resolved : ∀ n, t = .name n → ∃ x, lookup sc (constNameUse n pt s) = .ok x) :
    ∃ a, elabCTerm sc pt s t = .ok a := by
  cases t with
  | num => exact ⟨_, rfl⟩
  | name n =>
    obtain ⟨x, hit⟩ := resolved n rfl
    rw [elabCTerm, hit]
    cases x with
    | «local» => exact ⟨_, rfl⟩
    | target t _ => cases t <;> exact ⟨_, rfl⟩

/-- Each operand is resolved at its own span. A successful lookup
has the same result at the enclosing argument's site. -/
theorem Clean.constant (h : Clean sc) {c : Modules.ConstW} (written : (pt, w, s) ∈ rawItems sc.d)
    (mem : WTok.const c ∈ w) (site : Site) :
    ∃ a, Expands sc pt site [[.const c]] [.constant a] := by
  obtain ⟨ts, parent, root, tok⟩ := raw_const_root written c mem
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp root
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp tok
  have checks := const_lookups sc i j pt ts parent c hi hj
  rw [h.names] at checks
  let spans := sc.d.sitesAt i j parent
  have resolved (n : String) (origin : Site)
      (position : (c.left = .name n ∧ origin = spans.left.getD spans.argument) ∨
        ∃ op mode, c.op = some (op, mode, .name n) ∧ origin = spans.right.getD spans.argument) :
      ∃ x, lookup sc (constNameUse n pt site) = .ok x := by
    cases hit : lookup sc (constNameUse n pt origin) with
    | ok x => exact ⟨x, hit⟩
    | error miss =>
      obtain ⟨_, _, bad⟩ := checks n origin position miss hit
      contradiction
  obtain ⟨a, left⟩ := term (sc := sc) (pt := pt) (s := site) (t := c.left)
    (fun n hn => resolved n _ (.inl ⟨hn, rfl⟩))
  cases op : c.op with
  | none =>
    refine ⟨a, .const _ _ _ _ _ ?_⟩
    simp only [elabConst, op, left]
    rfl
  | some v =>
    obtain ⟨o, mode, t⟩ := v
    obtain ⟨b, right⟩ := term (sc := sc) (pt := pt) (s := site) (t := t) (fun n hn =>
      resolved n _ (.inr ⟨o, mode, hn ▸ op, rfl⟩))
    refine ⟨.op (o ++ mode) a b, .const _ _ _ _ _ ?_⟩
    simp only [elabConst, op, left, right]
    rfl

/-- The root and token are the indices used by applicationFaults.
Binding and constructor heads have their own judgments. -/
structure Head (sc : NameScope) (pt : Point) (s : Site) (root : Nat) (pre : TyW)
    (q : Modules.Path) (k : Nat) (rest : TyW) : Prop where
  written : sc.d.constRoots[root]? = some (pt, pre ++ (.name q k :: rest), s)
  position : pre.length ≠ 0 ∨
    (sc.d.isTypeRoot root = true ∧ (root ≠ 0 ∨ sc.d.bindsTo = none))

variable {root : Nat} {pre : TyW}

private theorem Head.checked (o : Head sc pt s root pre q k rest) (h : Clean sc) :
    (match groupTarget sc pt s q with
     | some (.iface r _) =>
       match (takeItems (rest.length + 1) k rest).bind fun (its, _) => introductionOf sc r its with
       | some _ => none
       | none => some (Modules.Stage.semantic, condRej "FN-3" 3 s
           [q.text, "the application names no introduction in scope"])
     | some (.binding ..) =>
       if k == 0 then none else
         some (Modules.Stage.semantic, condRej "FN-3" 3 (sc.d.sitesAt root pre.length s).argument
           [q.text, "a binding name takes no arguments"])
     | none =>
       (takeItems (rest.length + 1) k rest).bind fun (items, _) =>
         typeApplicationFault sc pt (sc.d.sitesAt root pre.length s).argument q items) = none := by
  have apps := h.apps
  simp only [applicationFaults] at apps
  have here := List.flatMap_eq_nil_iff.mp apps _ (indexed_iff.mpr o.written)
  have inside : pre.length ∈ List.range (pre ++ (.name q k :: rest)).length :=
    List.mem_range.mpr (by simp)
  have head := List.filterMap_eq_nil_iff.mp here pre.length inside
  have binding : (root == 0 && pre.length == 0 && sc.d.bindsTo.isSome) = false := by
    rcases o.position with pos | ⟨_, ne | absent⟩
    · simp [pos]
    · simp [ne]
    · simp [absent]
  have outer : (pre.length == 0 && !sc.d.isTypeRoot root) = false := by
    rcases o.position with pos | ⟨isType, _⟩
    · simp [pos]
    · simp [isType]
  simp only [List.drop_left, binding, outer, Bool.false_eq_true, ↓reduceIte] at head
  cases g : groupTarget sc pt s q with
  | none => simp only [g] at head; exact head
  | some t =>
    cases t with
    | binding => simp only [g] at head; exact head
    | iface r d =>
      simp only [g] at head
      dsimp only
      cases i : (takeItems (rest.length + 1) k rest).bind
          (fun x => introductionOf sc r x.1) with
      | none => rw [i] at head; cases head
      | some => rfl

theorem Head.binding (o : Head sc pt s root pre q k rest) (h : Clean sc) {r b}
    (group : groupTarget sc pt s q = some (.binding r b)) : k = 0 := by
  have ok := o.checked h
  rw [group] at ok
  cases k with
  | zero => rfl
  | succ => contradiction

theorem Head.introduction (o : Head sc pt s root pre q k rest) (h : Clean sc) {r d}
    (group : groupTarget sc pt s q = some (.iface r d))
    (take : takeItems (rest.length + 1) k rest = some (ws, tail)) :
    ∃ gi g, introductionOf sc r ws = some (gi, g) := by
  have ok := o.checked h
  cases intro : introductionOf sc r ws with
  | none => simp [group, take, intro] at ok
  | some pair => exact ⟨pair.1, pair.2, rfl⟩

theorem Head.ordinary (o : Head sc pt s root pre q k rest) (h : Clean sc)
    (names : ArgumentNamesResolved sc) (plain : groupTarget sc pt s q = none)
    (take : takeItems (rest.length + 1) k rest = some (ws, tail)) :
    (∃ found, lookup sc (typeNameUse q pt s) = .ok found) ∧
      typeApplicationFault sc pt (sc.d.sitesAt root pre.length s).argument q ws = none := by
  have ok := o.checked h
  simp only [plain, take, Option.bind_some] at ok
  refine ⟨?_, ok⟩
  cases hit : lookup sc (typeNameUse q pt s) with
  | ok found => exact ⟨found, rfl⟩
  | error miss =>
    have allowed := names.2.1 root pre.length pt _ s q k o.written
      (by simp) (o.position.imp_right And.left) plain
    have fail : lookup sc (typeNameUse q pt (sc.d.sitesAt root pre.length s).argument) =
        .error miss := hit
    simp only [typeApplicationFault, fail] at ok
    cases miss with
    | qualified => exact (allowed hit).elim
    | _ => cases ok

/-- An atomic head expects no positions. The executable success
premise is essential because a failed child suppresses the outer FN-2. -/
theorem emptyKinds {found : Found} {args : List TArg} {as : List XArg} {a : Argument}
    (hit : lookup sc (typeNameUse q pt s) = .ok found)
    (atom : ∀ id ts cs, namedTy found args sc ≠ .named id ts cs)
    (part : typePart a = some (namedTy found args sc))
    (success : (expandArgs sc pt s ws).1 = some as)
    (ok : typeApplicationFault sc pt s q ws = none) : as = [] := by
  have empty : namedTy found [] sc = .unit ∨ ∃ j, namedTy found [] sc = .param j := by
    cases found with
    | «local» => exact .inr ⟨_, rfl⟩
    | target t cls =>
      cases t with
      | module | variant => exact .inl rfl
      | decl => exact (atom _ _ _ rfl).elim
      | prelude name dom =>
        by_cases run : name = "Run"
        · subst name
          cases a <;> cases part
        · apply False.elim
          apply atom (.prelude name)
            (args.filterMap fun | .ty t => some t | _ => none)
            (args.filterMap fun | .c c => some c | _ => none)
          simp [namedTy]
          constructor <;> apply congrArg (fun f => args.filterMap f) <;> funext x <;> cases x <;> rfl
  cases as with
  | nil => rfl
  | cons x xs =>
    rcases empty with unit | ⟨j, param⟩
    · simp [typeApplicationFault, hit, success, unit, kindsAgree] at ok
    · simp [typeApplicationFault, hit, success, param, kindsAgree] at ok

section Callables

variable {qualifier items : List TyW} {qs : Site}

/-- A member whose table is unavailable is the only failure left to
check at a different declaration. In particular an ordinary function
found by name may still fail selection at a qualified use. -/
def MissingTable (sc : NameScope) (q : Modules.Path) (pt : Point) (s : Site)
    (qualifier : List TyW) : Prop :=
  qualifier = [] ∧ ∃ r b, fnArgGroup sc q pt s = some (.binding r b) ∧
    bindingInterface sc r b = none ∧
    ∀ i, declaredBindingInterface sc r b = some i → ∃ j, DeclaredMember sc pt s q r b j

/-- A failed target that FN-3 reports nothing for names a binding member
whose table is unavailable, with no qualifier. -/
theorem missingTable_of_failed {miss : Miss}
    (hit : fnArgTarget sc q pt s qualifier = .error miss)
    (resolved : lookup sc (fnArgNameUse q pt s) ≠ .error .qualified)
    (silent : fnArgNameFaults sc q pt s qs qualifier miss = []) :
    MissingTable sc q pt s qualifier := by
  unfold fnArgNameFaults at silent
  cases group : fnArgGroup sc q pt s with
  | some g =>
    cases g with
    | iface r d =>
      simp only [group] at silent
      split at silent <;> contradiction
    | binding r b =>
      simp only [group] at silent
      split at silent
      · contradiction
      rename_i empty
      have eq : qualifier = [] := by simpa using empty
      have member (i : Modules.DeclView) (decl : declaredBindingInterface sc r b = some i) :
          ∃ j, i.members.findIdx? (·.name == q.comps.getLast?.getD "") = some j := by
        cases idx : i.members.findIdx? (·.name == q.comps.getLast?.getD "") with
        | some j => exact ⟨j, rfl⟩
        | none =>
          rw [decl, Option.any_some, idx] at silent
          cases silent
      refine ⟨eq, r, b, group, ?_, ?_⟩
      · cases table : bindingInterface sc r b with
        | none => rfl
        | some i =>
          obtain ⟨j, idx⟩ := member i (bindingInterface_declared table)
          simp [fnArgTarget, eq, group, table, idx] at hit
      · intro i decl
        obtain ⟨j, idx⟩ := member i decl
        exact ⟨j, DeclaredMember.of_interface group decl idx⟩
  | none =>
    have same : lookup sc (fnArgNameUse q pt (if qualifier.isEmpty then s else qs)) =
        lookup sc (fnArgNameUse q pt s) := by
      simp only [fnArgNameUse]
      split <;> rfl
    simp only [group, same] at silent
    cases hit : lookup sc (fnArgNameUse q pt s) with
    | error m =>
      simp only [hit] at silent
      cases m with
      | qualified => exact (resolved hit).elim
      | _ =>
        cases qual : q.memberQualifier? <;>
          simp [fnArgNameUse, qual, groupUse, fnArgUse, missRejection] at silent
    | ok x =>
      simp only [hit] at silent
      cases miss with
      | qualified => contradiction
      | _ =>
        cases qual : q.memberQualifier? <;>
          simp [fnArgNameUse, qual, groupUse, fnArgUse, missRejection] at silent

def Selected (sc : NameScope) (q : Modules.Path) (pt : Point) (s : Site)
    (qualifier items : List TyW) : Prop :=
  ∃ t, fnArgTarget sc q pt s qualifier = .ok t ∧
    (t.takesArguments sc = false → items = [])

private theorem silent {xs : List Staged} (check : ∀ r ∈ xs, r ∈ ([] : List Staged)) : xs = [] := by
  cases xs with
  | nil => rfl
  | cons r rs => exact (List.not_mem_nil (check r List.mem_cons_self)).elim

theorem raw_selection (reports : ApplicationReports sc) (ok : argumentFaults sc = [])
    (names : ArgumentNamesResolved sc) (atRaw : RawFunction sc pt s qs q qualifier items) :
    Selected sc q pt s qualifier items ∨ MissingTable sc q pt s qualifier := by
  have check := reports.raw pt s qs q qualifier items atRaw
  rw [ok] at check
  obtain ⟨_, _, _, _, _, token, _, _⟩ := atRaw
  cases hit : fnArgTarget sc q pt s qualifier with
  | ok t =>
    rw [hit] at check
    refine .inl ⟨t, hit, fun noArgs => ?_⟩
    apply Classical.byContradiction
    intro extra
    exact List.not_mem_nil (check.1 noArgs extra)
  | error miss =>
    simp only [hit] at check
    split at check
    · obtain ⟨_, bad⟩ := check
      exact (List.not_mem_nil bad).elim
    · right
      apply missingTable_of_failed (qs := qs) hit
        (names.2.2.1 _ _ _ _ _ _ (List.mem_of_getElem? token))
      exact silent check

theorem entry_selection (reports : ApplicationReports sc) (ok : argumentFaults sc = [])
    (names : ArgumentNamesResolved sc) {e : Modules.BindEntry} (mem : e ∈ sc.d.entries) :
    Selected sc e.fn none e.site e.qualifier e.targs ∨ MissingTable sc e.fn none e.site e.qualifier := by
  have check := reports.entries.1 e mem
  rw [ok] at check
  cases hit : fnArgTarget sc e.fn none e.site e.qualifier with
  | ok t =>
    rw [hit] at check
    refine .inl ⟨t, hit, fun noArgs => ?_⟩
    apply Classical.byContradiction
    intro extra
    exact List.not_mem_nil (check.1 noArgs extra)
  | error miss =>
    simp only [hit] at check
    right
    apply missingTable_of_failed (qs := e.qualifierSite.getD e.site) hit
      (names.2.2.2 e mem)
    exact silent check

end Callables

end Kernel.L3.ArgumentExpansion
