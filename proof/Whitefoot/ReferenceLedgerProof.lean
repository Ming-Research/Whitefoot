module

public import Whitefoot.SiteLaunches
public import Whitefoot.SourceLaunches
public import Whitefoot.ConcurrencyProof.Invariants
public import Whitefoot.ConcurrencyProof.ObjectEvents
public import Whitefoot.RaceByEvents
public import Whitefoot.SourceRowsProof.Operands
public import Whitefoot.SourceSitesFormed
public import Whitefoot.ConcurrencyProof.FlowRows
public import Whitefoot.ConcurrencyProof.StandingFrames

/-!
# What a reference variable was last bound to is one of its listed targets (REF-1)

[REF-1] gives a reference variable the union of what every way to a statement
gives it. `ReferenceFlow.lean` computes that union by tables whose completeness
it does not assume. This file follows an execution along the finished
table, and `SelectedReferences.lean` proves from its check (`RefFlow.closed`):
in every execution of a source's code with its sites, what the last statement
that bound a variable gave it is one of the targets listed for the variable at
the point of each frame that runs (`referencesFollowed`, `boundIsListed`),
whichever branches, iterations, calls and members the execution went through.
A function whose table does not close gives targets that are not read. For
outside variables the member uses this very table (`memberBoundIsListed`). At a
launch the list in `SiteCode.outerReferences` contains the ledger's place or an
unresolved entry (`launchBoundIsListed`).

Each row goes on along an edge of the table (`FlowRows.sourceRow_flows`), a
strand that launches a run goes past its statements, whose references come back
at their ends, and a member finds the variables as the strand that launched it
did.
-/

@[expose] public section


namespace Kernel

open DescribeProof.Formed

private theorem mapM_ok {A B E : Type} {f : A → Except E B} :
    ∀ {l : List A} {ys : List B}, l.mapM f = .ok ys →
      (∀ y ∈ ys, ∃ x ∈ l, f x = .ok y) ∧ ∀ x ∈ l, ∃ y, f x = .ok y
  | [], ys, h => by
    simp only [List.mapM_nil] at h
    cases h
    exact ⟨fun _ mem => (by cases mem), fun _ mem => (by cases mem)⟩
  | x :: l, ys, h => by
    simp only [List.mapM_cons] at h
    cases first : f x with
    | error e =>
      rw [first] at h
      cases h
    | ok y =>
      cases more : l.mapM f with
      | error e =>
        rw [first, more] at h
        cases h
      | ok zs =>
        rw [first, more] at h
        cases h
        obtain ⟨from_, to_⟩ := mapM_ok more
        refine ⟨fun z hz => ?_, fun z hz => ?_⟩
        · rcases List.mem_cons.mp hz with rfl | hz
          · exact ⟨x, List.mem_cons_self, first⟩
          · obtain ⟨u, hu, eq⟩ := from_ z hz
            exact ⟨u, List.mem_cons_of_mem _ hu, eq⟩
        · rcases List.mem_cons.mp hz with rfl | hz
          · exact ⟨y, first⟩
          · exact to_ z hz

/-! ## The sites of a source -/

/-- Ordinary rows need only the source positions of run exits and the
kind of a loop header. They do not need a restriction on assignments. -/
def SourceSite.HasRows (src : Source) (s : SourceSite) : Prop :=
  ∀ f, src.fn? s.fn = some f →
    match s.form with
    | .run => ∀ p ∈ s.positions, ∃ t, stmtAt f.body p = some t
    | _ => ∃ t, stmtAt f.body s.first = some t ∧ t.stmt.prod = "for_stmt"

private theorem guard_holds {p : Prop} [Decidable p] {u : Unit}
    (h : (guard p : Option Unit) = some u) : p := by
  by_cases hp : p
  · exact hp
  · have none_ : (guard p : Option Unit) = none := ite_eq_right hp
    rw [none_] at h
    cases h

/-- Invert the actual list used by the wrapper. A delivery can be
inside the region even though the declaration it delivers to is p. -/
theorem boundRefs_origin {f : SourceFn} {p : SPos} {names : List String} {x : String}
    (mem : x ∈ boundRefs f p names) :
    isReference f ((fnPositions f).length + 1) x = true ∧
    ∃ q ∈ (SoloMember.statement p p).positions f, ∃ b,
      sourceBindingAt f q = some b ∧ b.name = x ∧ b.declaration.all (· == p) = true := by
  obtain ⟨listed, test⟩ := List.mem_filter.mp mem
  refine ⟨(Bool.and_eq_true_iff.mp test).2, ?_⟩
  obtain ⟨q, atQ, found⟩ := List.mem_filterMap.mp (List.mem_eraseDups.mp listed)
  obtain ⟨_, below, found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨b, binding, found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨_, decl, found⟩ := Option.bind_eq_some_iff.mp found
  exact ⟨q, List.mem_filter.mpr ⟨atQ, guard_holds below⟩, b, binding,
    Option.some.inj found, guard_holds decl⟩

/-- The value delivered by a nested give belongs to the declaration
at the member boundary. A set has no declaration and cannot establish
the first binding by this argument. -/
theorem runMember_bound_source {fn : String} {f : SourceFn} {inside : Option MemberAt}
    {act : ActId} {p : SPos} {pi : PosInfo} {refs : List String} {x : String}
    (mem : x ∈ (runMember fn f inside act p pi refs).bound) :
    x ∈ pi.here ∧ isReference f ((fnPositions f).length + 1) x = true ∧
    ∃ q ∈ (SoloMember.statement p p).positions f, ∃ b,
      sourceBindingAt f q = some b ∧ b.name = x ∧
      (b.declaration = none ∨
        (b.declaration = some p ∧ (q, b.value) ∈ initialValues f x)) := by
  change x ∈ boundRefs f p pi.here at mem
  obtain ⟨ref, q, pos, b, binding, name, decl⟩ := boundRefs_origin mem
  have listed := (Bool.and_eq_true_iff.mp (List.mem_filter.mp mem).2).1
  refine ⟨by simpa using listed, ref, q, pos, b, binding, name, ?_⟩
  cases atDecl : b.declaration with
  | none => exact Or.inl rfl
  | some d =>
    have same : d = p := by simpa [atDecl] using decl
    refine Or.inr ⟨congrArg some same, List.mem_filterMap.mpr
      ⟨q, (List.mem_filter.mp pos).1, ?_⟩⟩
    simp [binding, atDecl, name, guard]

#print axioms runMember_bound_source

/-- Invert a new entry in the give branch of bindingsWith. Both
the formation and the type read belong to this delivery, even when
several arms deliver to the same declaration. -/
theorem deliveryTypes_origin {f : SourceFn} {pos : SPos} {stmt : Tree}
    {acc : List (String × MT)} {read : Tree → Option MT} {name : String} {t : MT}
    (listed : pos ∈ fnPositions f) (atPos : stmtAt f.body pos = some stmt)
    (give : stmt.stmt.prod = "give_stmt") (missing : acc.lookup name = none)
    (after : (deliveryTypes f pos stmt.stmt acc read).lookup name = some t) :
    ∃ q x e, enclosingInit f.body pos = some (q, x) ∧ name = binderName x q ∧
      sourceBindingAt f pos = some ⟨name, some q, some e⟩ ∧
      (pos, some e) ∈ initialValues f name ∧ read e = some t := by
  have unchanged : acc.lookup name ≠ some t := by rw [missing]; nofun
  unfold deliveryTypes at after
  split at after
  · rename_i q x u receiver value
    split at after
    · exact False.elim (unchanged after)
    rw [List.lookup_cons] at after
    split at after
    · rename_i key
      have same : name = binderName x q := eq_of_beq key
      have typed : u = t := Option.some.inj after
      obtain ⟨e, expr, result⟩ := Option.bind_eq_some_iff.mp value
      have binding : sourceBindingAt f pos = some ⟨name, some q, some e⟩ := by
        simp [sourceBindingAt, atPos, give, receiver, expr, same]
      refine ⟨q, x, e, receiver, same, binding, ?_, result.trans (congrArg some typed)⟩
      exact List.mem_filterMap.mpr ⟨pos, listed, by simp [binding, guard]⟩
    · exact False.elim (unchanged after)
  · exact False.elim (unchanged after)

#print axioms deliveryTypes_origin

/-- The executable function and the fallback parameter reader select
the same declaration, even before checking for duplicate declarations. -/
theorem readSource_selectedDeclaration (tree : Tree) (name : String) :
    (readSource tree).fn? name = (secondCaseDecl (readSource tree) name).map readFn := by
  change ((((readSource tree).decls.filter (·.prod == "fn_decl")).map readFn).find?
    (·.name == name)) = (((readSource tree).decls.find? fun d =>
      d.prod == "fn_decl" && (readFn d).name == name).map readFn)
  induction (readSource tree).decls with
  | nil => rfl
  | cons d ds ih =>
    cases isFn : (d.prod == "fn_decl") with
    | false => simpa [isFn] using ih
    | true =>
      cases hit : ((readFn d).name == name) with
      | false => simpa [isFn, hit] using ih
      | true => simp [isFn, hit]

#print axioms readSource_selectedDeclaration

/-- For a match through a reference, each type inserted for an
arm binder is a reference to the selected field. This applies to both
the statement and initializer forms. -/
theorem SiteTypes.throughBinding {d : SiteTypes} {prm : RowParams} {src : Source}
    {fn : String} {env : List (String × MT)} {pos : SPos} {s e : Tree}
    {name : String} {t : MT}
    (stmt : s.prod ≠ "atomic_stmt")
    (found : ((valueForm? s).getD s).kids.find? (·.prod == "expr") = some e)
    (through : (scrutineeThrough? e).isSome = true)
    (inserted : (name, t) ∈ d.inside prm src fn env pos s) :
    ∃ u, t = .ref (.one u) := by
  unfold SiteTypes.inside at inserted
  rw [ite_eq_right (by simpa using stmt)] at inserted
  dsimp only at inserted
  split at inserted
  · cases inserted
  · obtain ⟨⟨arm, i⟩, _, mem⟩ := List.mem_flatMap.mp inserted
    obtain ⟨⟨field, x⟩, _, hit⟩ := List.mem_filterMap.mp mem
    obtain ⟨e', atE, hit⟩ := Option.bind_eq_some_iff.mp hit
    have same : e' = e := Option.some.inj (atE.symm.trans found)
    subst same
    obtain ⟨_, _, hit⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨_, _, hit⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨⟨_, fieldTy⟩, _, hit⟩ := Option.bind_eq_some_iff.mp hit
    have hit := (ite_eq_left through).symm.trans hit
    obtain ⟨mode, atMode, hit⟩ := Option.bind_eq_some_iff.mp hit
    have atMode : firstCaseRefOf fieldTy = some mode := atMode
    have last : mode = t := congrArg Prod.snd (Option.some.inj hit)
    cases fieldTy with
    | owned u => exact ⟨u, last.symm.trans (Option.some.inj atMode).symm⟩
    | ref k => exact absurd atMode (by simp [firstCaseRefOf])
    | unread b => exact absurd atMode (by simp [firstCaseRefOf])

#print axioms SiteTypes.throughBinding

/-- A typed declaration stays first in the filtered expression
environment even if an older binding has the same spelling. -/
private theorem scopedTypePresent {acc : List (String × MT)} {y n : String} {t : MT}
    {scope : List (String × String)} (found : scope.lookup y = some n)
    (present : acc.lookup n = some t) :
    (scope.filterMap fun (k, b) => (acc.lookup b).map (k, ·)).lookup y = some t := by
  induction scope with
  | nil => cases found
  | cons pair tail ih =>
    obtain ⟨k, b⟩ := pair
    by_cases key : y = k
    · subst k
      simp at found
      subst b
      simp [present]
    · have miss : (y == k) = false := beq_eq_false_iff_ne.mpr key
      have rest : tail.lookup y = some n := by
        rw [List.lookup_cons, miss] at found
        exact found
      have last := ih rest
      cases entry : acc.lookup b with
      | none => simpa [entry] using last
      | some u =>
        simp [entry]
        rw [List.lookup_cons, miss]
        simpa using last

/-- A direct alias in an initializer or delivery inherits the selected
root's type in the fold prefix. This also covers a reference payload
inserted by the enclosing match. -/
theorem SiteTypes.aliasAtBinding {d : SiteTypes} {prm : RowParams} {src : Source}
    {f : SourceFn} {pos : SPos} {acc : List (String × MT)} {y : Tok}
    {e : Tree} {n : String} {t : MT}
    (shape : e.kids = [.node "atom" [.node "place" [.node "pbase" [.leaf y]]]])
    (found : (scopeAt f pos).lookup y.text = some n)
    (present : acc.lookup n = some t) :
    d.expr prm src f.name
      ((scopeAt f pos).filterMap fun (k, b) => (acc.lookup b).map (k, ·)) e = some t := by
  simp only [SiteTypes.expr, instanceOf?, shape, exprTyWith]
  exact scopedTypePresent found present

#print axioms SiteTypes.aliasAtBinding

/-- A delivery in the actual table walk reads its alias in the
prefix before the give. Identify both the receiving declaration and
the expression that supplied the new entry. -/
theorem SiteTypes.deliveredAlias {d : SiteTypes} {prm : RowParams} {src : Source}
    {f : SourceFn} {pos : SPos} {stmt : Tree} {before after : List SPos}
    {name n : String} {y : Tok} {t u : MT}
    (walk : bindingPositions f = before ++ pos :: after)
    (listed : pos ∈ fnPositions f) (atPos : stmtAt f.body pos = some stmt)
    (give : stmt.stmt.prod = "give_stmt")
    (shape : ∀ e, stmt.stmt.kids.find? (·.prod == "expr") = some e →
      e.kids = [.node "atom" [.node "place" [.node "pbase" [.leaf y]]]])
    (found : (scopeAt f pos).lookup y.text = some n) :
    let step := bindingStep f d.base.field (d.expr prm src f.name) (d.inside prm src f.name)
    let acc := before.foldl step (d.params src f.name)
    let env := (scopeAt f pos).filterMap fun (k, b) => (acc.lookup b).map (k, ·)
    d.inside prm src f.name env pos stmt.stmt = [] →
    acc.lookup n = some t → acc.lookup name = none →
    (step acc pos).lookup name = some u →
    d.bindings src f prm = after.foldl step (step acc pos) ∧ u = t ∧
      ∃ q x e, enclosingInit f.body pos = some (q, x) ∧ name = binderName x q ∧
        sourceBindingAt f pos = some ⟨name, some q, some e⟩ ∧
        (pos, some e) ∈ initialValues f name := by
  intro step acc env empty present missing inserted
  refine ⟨by simp only [SiteTypes.bindings, bindingsWith, walk, List.foldl_append,
    List.foldl_cons, step, acc], ?_⟩
  have eq : step acc pos = deliveryTypes f pos stmt.stmt acc (d.expr prm src f.name env) := by
    unfold step bindingStep
    unfold env at empty ⊢
    simp [atPos, give, empty]
  rw [eq] at inserted
  obtain ⟨q, x, e, receiver, key, binding, init, read⟩ :=
    deliveryTypes_origin listed atPos give missing inserted
  have expr : stmt.stmt.kids.find? (·.prod == "expr") = some e := by
    simpa [sourceBindingAt, atPos, give, receiver, key] using binding
  have same := SiteTypes.aliasAtBinding (d := d) (prm := prm) (src := src)
    (shape e expr) found present
  exact ⟨Option.some.inj (read.symm.trans same), q, x, e, receiver, key, binding, init⟩

#print axioms SiteTypes.deliveredAlias

/-! ## A step of the table -/

namespace RefFlow

variable {w : RefFlow} {c : FnReads} {n n' : FlowNode} {r : String}

theorem of_reads (c : FnReads) : (RefFlow.of c).reads = c := by
  unfold RefFlow.of
  dsimp only
  split <;> rfl

/-- Every variable a statement of the function binds is one of the table's. -/
theorem of_names {p : SPos} {x : String} {t : Option Tree} (h : c.formsAt p = some (x, t)) :
    (RefFlow.of c).names.contains x = true := by
  have there : ∃ s, stmtAt c.f.body p = some s := by
    unfold FnReads.formsAt at h
    obtain ⟨b, hb, _⟩ := Option.bind_eq_some_iff.mp h
    unfold sourceBindingAt at hb
    obtain ⟨s, at', _⟩ := Option.bind_eq_some_iff.mp hb
    exact ⟨s, at'⟩
  obtain ⟨s, at'⟩ := there
  have mem : x ∈ ((fnPositions c.f).flatMap fun p =>
      (c.formsAt p).toList.map Prod.fst ++ (c.blockForms p).map Prod.fst).eraseDups :=
    List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨p, mem_bodyPositions at',
      List.mem_append_left _ (by simp [h])⟩)
  unfold RefFlow.of
  dsimp only
  split
  · rename_i none_
    rw [List.isEmpty_iff.mp none_] at mem
    cases mem
  · exact List.elem_eq_true_of_mem mem

/-- What holds of the table of a function's references that closes. -/
structure Closes (w : RefFlow) : Prop where
  closed : w.closed = true
  names : ∀ {p x t}, w.reads.formsAt p = some (x, t) → w.names.contains x = true

theorem of_closes (h : (RefFlow.of c).closed = true) : Closes (RefFlow.of c) :=
  ⟨h, fun forms => of_names (by rw [of_reads] at forms; exact forms)⟩

theorem lookup_mem {A B : Type} [BEq A] [LawfulBEq A] {k : A} {v : B} :
    ∀ {l : List (A × B)}, l.lookup k = some v → ∃ k', (k', v) ∈ l ∧ k' = k
  | [], h => by cases h
  | (a, b) :: rest, h => by
    rw [List.lookup_cons] at h
    split at h
    · rename_i eq
      cases h
      exact ⟨a, List.mem_cons_self, (eq_of_beq eq).symm⟩
    · obtain ⟨k', mem, eq⟩ := lookup_mem h
      exact ⟨k', List.mem_cons_of_mem _ mem, eq⟩

theorem passed_other (h : w.names.contains r = false) (all : List BoundTarget) (x : BoundTarget) :
    (w.reads.stepAt w.names n).passed r all x = x := by
  unfold FlowStep.passed FnReads.stepAt
  cases w.reads.headerAt n with
  | none => rfl
  | some q =>
    simp only [Option.map_some]
    split
    · rename_i yes
      have := (List.mem_filter.mp (List.mem_of_elem_eq_true yes)).1
      simp [this] at h
    · rfl

theorem Closes.transfer (C : Closes w) {now : String → BoundTarget}
    (edge : n' ∈ w.reads.flowEdges n) (r : String) (x : BoundTarget)
    (present : (w.at_ n r).isEmpty = false)
    (other : w.names.contains r = false → x = now r ∧ now r ∈ w.at_ n r)
    (mem : x ∈ w.reads.allAfter n.1 (w.reads.stepAt w.names n) (bypass w.reads n n') (w.at_ n) (w.at_ n) r) :
    x ∈ w.at_ n' r := by
  cases named : w.names.contains r with
  | false =>
    rw [(other named).1]
    simpa only [at_, named, Bool.false_eq_true, ↓reduceIte] using (other named).2
  | true =>
    obtain ⟨v, row⟩ : ∃ v, w.table.lookup n = some v := by
      cases row : w.table.lookup n with
      | some v => exact ⟨v, rfl⟩
      | none =>
        have := present
        unfold at_ at this
        rw [named, row] at this
        cases this
    obtain ⟨_, listed, rfl⟩ := lookup_mem row
    have all := List.all_eq_true.mp (Bool.and_eq_true_iff.mp C.closed).2 _ listed
    have there := List.all_eq_true.mp (List.all_eq_true.mp all _ edge) r (List.mem_of_elem_eq_true named)
    exact of_decide_eq_true (List.all_eq_true.mp there _ (List.mem_append_left _ mem))

theorem Closes.step_of_inputs (C : Closes w) {now : String → BoundTarget} {r : String}
    (h : (w.reads.stepAt w.names n).Inputs (through? w.reads.f n.1) (w.at_ n) now r)
    (edge : n' ∈ w.reads.flowEdges n) :
    w.reads.after n.1 (w.reads.stepAt w.names n) (w.at_ n) now r ∈ w.at_ n' r := by
  refine C.transfer (now := now) edge r _ h.present ?_ (w.reads.after_mem_of_inputs _ _ _ h)
  intro named
  unfold FnReads.after
  cases forms : (w.reads.stepAt w.names n).forms.lookup r with
  | none => exact ⟨passed_other named _ _, h.kept (by simp [forms])⟩
  | some t =>
    obtain ⟨_, mem, rfl⟩ := lookup_mem forms
    have found := (List.mem_filter.mp mem).2
    exact absurd found (by simpa using named)

/-- Each row establishes all its bindings from the same input. -/
theorem Closes.step (C : Closes w) {now : String → BoundTarget} (h : ∀ r, now r ∈ w.at_ n r)
    (edge : n' ∈ w.reads.flowEdges n) (r : String) :
    w.reads.after n.1 (w.reads.stepAt w.names n) (w.at_ n) now r ∈ w.at_ n' r :=
  C.step_of_inputs ((w.reads.stepAt w.names n).inputs_of_all _ h r) edge

theorem Closes.entry (C : Closes w) (r : String) : w.reads.atEntry r ∈ w.at_ (RefFlow.entry w.reads) r := by
  cases named : w.names.contains r with
  | false =>
    unfold at_
    rw [named]
    exact List.mem_singleton_self _
  | true =>
    exact of_decide_eq_true
      (List.all_eq_true.mp (Bool.and_eq_true_iff.mp C.closed).1 r (List.mem_of_elem_eq_true named))

/-- A variable's targets are described once where control passes a header. -/
theorem passed_twice (all all' : List BoundTarget) (x : BoundTarget) :
    (w.reads.stepAt w.names n).passed r all' ((w.reads.stepAt w.names n).passed r all x) =
      (w.reads.stepAt w.names n).passed r all x := by
  unfold FlowStep.passed
  cases (w.reads.stepAt w.names n).header with
  | none => rfl
  | some e =>
    obtain ⟨q, rs⟩ := e
    dsimp only
    split
    · have at_ : (x.crossed q r all).loop = some q := by
        unfold BoundTarget.crossed
        split
        · assumption
        · rfl
      generalize x.crossed q r all = y at at_
      unfold BoundTarget.crossed
      rw [ite_eq_left at_]
    · rfl

/-- Passing the same header at member entry does not shorten the saved
numbers again, even if the summary describes just a prefix of the path. -/
theorem leaves_twice (now : String → LastBound) :
    w.leaves n (w.leaves n now) r = w.leaves n now r := by
  simp only [leaves, passed_twice, List.take_take, Nat.min_self]

/-- The second visit at this same input cannot replace the original
snapshot with its summary. -/
theorem arrives_twice (now : String → LastBound) (key : String) :
    w.arrives n (w.leaves n now) key = none := by
  unfold arrives
  cases header : (w.reads.stepAt w.names n).header with
  | none => rfl
  | some pair =>
    obtain ⟨loop, names⟩ := pair
    simp only [Option.bind_some]
    cases found : names.find? (fun x => targetName loop x == key) with
    | none => rfl
    | some x =>
      have mem := List.contains_iff_mem.mpr (List.mem_of_find?_eq_some found)
      have crossed : ((now x).target.crossed loop x (w.at_ n x)).loop = some loop := by
        unfold BoundTarget.crossed
        split
        · assumption
        · rfl
      simp only [Option.bind_some, leaves, FlowStep.passed, header, mem, ↓reduceIte, crossed]

/-- What the ledger keeps after a row is what the table's step gives. -/
theorem binds_target (n : FlowNode) (st : Store) (f : Frame SourcePt) (now : String → LastBound) (r : String) :
    (w.binds n st f now r).target =
      w.reads.after n.1 (w.reads.stepAt w.names n) (w.at_ n) (fun r => (now r).target) r := by
  unfold binds FnReads.after
  dsimp only
  cases (w.reads.stepAt w.names n).forms.lookup r with
  | none => rfl
  | some t =>
    dsimp only
    cases eq : t.base?.bind (through? w.reads.f n.1) <;> rfl

end RefFlow

namespace Ledger

variable {L : Ledger} {v : MemberAt} {own a : ActId} {st : Store} {r key : String}

/-- Delivery preserves the entire record, including an absent record for
a parameter whose binding is still its entry binding. -/
theorem delivered (writes : L.sends v own r = true) (c : FnReads) :
    (L.deliver v own).now c (v.owner own r) r = L.now c own r := by
  simp [now, deliver, writes]

theorem not_delivered (h : a ≠ v.owner own r ∨ L.sends v own r = false) :
    (L.deliver v own).refs a r = L.refs a r := by
  rcases h with other | omitted
  · simp [deliver, other]
  · simp [deliver, omitted]

theorem sent_header {e : LastBound} (writes : L.sends v own r = true)
    (record : L.refs own r = some e) (uses : e.usesHeader key = true) (savedHere : L.saved own key = true) :
    (L.deliver v own).headers (v.owner own r) key = L.headers own key ∧
    (L.deliver v own).saved (v.owner own r) key = true := by
  have bound := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp writes).1).1
  have sends : L.sendsHeader v own (v.owner own r) key = true := by
    refine Bool.and_eq_true_iff.mpr ⟨savedHere, List.any_eq_true.mpr ⟨r, List.mem_of_elem_eq_true bound, ?_⟩⟩
    simp [writes, record, uses]
  simp [deliver, sends]

theorem other_header (h : L.sendsHeader v own a key = false) :
    (L.deliver v own).headers a key = L.headers a key ∧
    (L.deliver v own).saved a key = L.saved a key := by
  simp [deliver, h]

theorem inherited_header (h : L.saved own key = false) :
    (L.deliver v own).headers a key = L.headers a key :=
  (other_header (by simp [sendsHeader, h])).1

theorem prepared {c : SiteCode} {w : RefFlow} {f : Frame SourcePt} {site : SourceSite}
    (atSite : c.siteAt f.point = some site) (run : site.form = .run)
    (read : site.ready w.reads.f f.point = false) : L.row c w f st = L := by
  simp [row, atSite, run, read]

theorem launched {c : SiteCode} {w : RefFlow} {f : Frame SourcePt} {site : SourceSite}
    (atSite : c.siteAt f.point = some site) (ready : site.form = .run → site.ready w.reads.f f.point = true) :
    L.row c w f st = L.leave w f := by
  by_cases run : site.form = .run
  · simp [row, atSite, run, ready run]
  · simp [row, atSite, run]

theorem returning {c : SiteCode} {w : RefFlow} {f : Frame SourcePt}
    (outside : c.siteAt f.point = none) (role : f.point.caller = some (.member v))
    (member : c.hasMember v = true) (last : f.point.phase = memberReturnPhase)
    {d : ReferenceDelivery} (due : L.owed f.act = some d) :
    L.row c w f st = L.deliver v f.act := by
  simp [row, outside, role, member, last, due]

end Ledger

/-! ## The relation every running frame keeps -/

/-- What a variable of an activation at a point was last bound to is one of the
targets listed for the point: that of the statement that bound it last, or
what it had where the function began. A member that is a call evaluates its
operands in the activation that launched it, and one that has ended names
nothing. -/
def AllReferencesListed (prm : RowParams) (src : Source) (L : Ledger) (act : ActId) (pt : SourcePt) : Prop :=
  (∀ a, pt.caller ≠ some (.call a)) → (∀ v, pt.caller = some (.member v) → pt.phase ≠ memberReturnPhase) →
    ∀ w, flowOf prm src pt = some w → w.closed = true → ∀ r, (L.now w.reads act r).target ∈ w.at_ (w.nodeAt pt) r

/-- The points at which a frame of a source's code stands: in the function of
the member it runs, and with a loop's range only where the iterations are
launched. -/
def SourcePt.Rooted (pt : SourcePt) : Prop :=
  (∀ v, pt.inside = some v → v.fn = pt.fn) ∧
    ∀ range refs inside, pt.caller = some (.launch (some range) refs inside) → pt.phase = loopLaunchPhase

namespace FollowedRefs

/-- The relation, with what a step of it needs. -/
def Listed (prm : RowParams) (src : Source) (L : Ledger) (act : ActId) (pt : SourcePt) : Prop :=
  pt.Rooted ∧ AllReferencesListed prm src L act pt

section

variable {prm : RowParams} {src : Source} {L : Ledger} {f0 : SourceFn} {act : ActId} {pt q : SourcePt}

abbrev flow (prm : RowParams) (src : Source) (f0 : SourceFn) : RefFlow := .of (.of prm src f0)

private theorem flow_of (fn : src.fn? pt.fn = some f0) : flowOf prm src pt = some (flow prm src f0) := by
  unfold flowOf
  rw [fn]
  rfl

private theorem nodeAt (pt : SourcePt) : (flow prm src f0).nodeAt pt = (FnReads.of prm src f0).node pt.pos pt.phase := by
  unfold RefFlow.nodeAt
  rw [RefFlow.of_reads]

/-- What the activation's variables refer to is listed at a node, where the
table closes. -/
def HoldsAt (prm : RowParams) (src : Source) (f0 : SourceFn) (L : Ledger) (act : ActId) (n : FlowNode) : Prop :=
  (flow prm src f0).closed = true → ∀ r, (L.now (FnReads.of prm src f0) act r).target ∈ (flow prm src f0).at_ n r

private theorem listed (fn : src.fn? q.fn = some f0) (rooted : q.Rooted)
    (h : HoldsAt prm src f0 L act ((FnReads.of prm src f0).node q.pos q.phase)) : Listed prm src L act q := by
  refine ⟨rooted, fun _ _ w eq closed r => ?_⟩
  rw [flow_of fn] at eq
  cases eq
  rw [nodeAt, RefFlow.of_reads]
  exact h closed r

private theorem rooted_plain (plain : q.caller = none) : q.Rooted := by
  refine ⟨fun v inside => ?_, fun _ _ _ eq => ?_⟩
  · unfold SourcePt.inside at inside
    rw [plain] at inside
    cases inside
  · rw [plain] at eq
    cases eq

private theorem listed_call {a : ActId} (call : q.caller = some (.call a)) : Listed prm src L act q := by
  refine ⟨⟨fun v inside => ?_, fun _ _ _ eq => ?_⟩, fun no => absurd call (no a)⟩
  · unfold SourcePt.inside at inside
    rw [call] at inside
    cases inside
  · rw [call] at eq
    cases eq

/-- Where the source's row goes on at a point, the member's goes on at it as
one of its own, or ends. -/
private theorem listed_next {v : MemberAt} (fn : v.fn = q.fn) (h : Listed prm src L act q)
    (call : ∀ a, q.caller ≠ some (.call a)) (member : ∀ v, q.caller ≠ some (.member v)) :
    Listed prm src L act (v.next q) := by
  obtain ⟨⟨_, launch⟩, holds⟩ := h
  have holds := holds call fun v eq => absurd eq (member v)
  unfold MemberAt.next
  split
  · split
    · rename_i range refs inside role
      refine ⟨⟨fun v' inside => ?_, fun range' refs' inside' eq => ?_⟩, fun _ _ => holds⟩
      · cases inside
        exact fn
      · cases eq
        exact launch _ _ _ role
    · refine ⟨⟨fun v' inside => ?_, fun _ _ _ eq => ?_⟩, fun _ _ => ?_⟩
      · cases inside
        rfl
      · cases eq
      · have same : ({ q with fn := v.fn, caller := some (.member v) } : SourcePt) =
            { q with caller := some (.member v) } := by rw [fn]
        rw [same]
        exact holds
  · refine ⟨⟨fun v' inside => ?_, fun _ _ _ eq => ?_⟩, fun _ ended => absurd rfl (ended v rfl)⟩
    · cases inside
      rfl
    · cases eq

end

/-! ## A step's row -/

/-- What a step from the frame `f` finds and leaves: the ledger before it, `L`,
and after it, `L'`, whose fresh activations `fresh` know nothing and whose
`begun` are the first of a member each. -/
structure Moves (prm : RowParams) (src : Source) (L L' : Ledger) (f : Frame SourcePt) (f0 : SourceFn)
    (fresh begun : ActId → Prop) : Prop where
  fn : src.fn? f.point.fn = some f0
  own : ∀ r, (L'.now (FnReads.of prm src f0) f.act r).target =
    (FnReads.of prm src f0).after ((FnReads.of prm src f0).node f.point.pos f.point.phase).1
      ((FnReads.of prm src f0).stepAt (flow prm src f0).names ((FnReads.of prm src f0).node f.point.pos f.point.phase))
      ((flow prm src f0).at_ ((FnReads.of prm src f0).node f.point.pos f.point.phase))
      (fun r => (L.now (FnReads.of prm src f0) f.act r).target) r
  none_ : ∀ act, fresh act → ∀ r, L'.refs act r = none
  member : ∀ act, begun act → ∀ r, (L'.now (FnReads.of prm src f0) act r).target =
    ((FnReads.of prm src f0).stepAt (flow prm src f0).names
      ((FnReads.of prm src f0).node f.point.pos f.point.phase)).passed r
        ((flow prm src f0).at_ ((FnReads.of prm src f0).node f.point.pos f.point.phase) r)
        (L.now (FnReads.of prm src f0) f.act r).target

namespace Moves

variable {prm : RowParams} {src : Source} {L L' : Ledger} {f : Frame SourcePt} {f0 : SourceFn} {fresh begun : ActId → Prop}
  {c : SiteCode} {q : SourcePt} {n' : FlowNode}

/-- What the row of the frame's point leads to. -/
abbrev Leads (prm : RowParams) (src : Source) (L' : Ledger) (act : ActId) (fresh begun : ActId → Prop) :
    Control SourcePt → Prop :=
  Control.LeadsTo (Listed prm src L' act) (fun p => ∀ act, fresh act → Listed prm src L' act p)
    (fun p => ∀ act, begun act → Listed prm src L' act p)

variable (M : Moves prm src L L' f f0 fresh begun)
include M

theorem goes (at_ : HoldsAt prm src f0 L f.act ((FnReads.of prm src f0).node f.point.pos f.point.phase))
    (edge : n' ∈ (FnReads.of prm src f0).flowEdges ((FnReads.of prm src f0).node f.point.pos f.point.phase)) :
    HoldsAt prm src f0 L' f.act n' := by
  intro closed r
  rw [M.own]
  have C := RefFlow.of_closes closed
  have := C.step (now := fun r => (L.now (FnReads.of prm src f0) f.act r).target) (at_ closed)
    (by rw [RefFlow.of_reads]; exact edge) r
  rw [RefFlow.of_reads] at this
  exact this

theorem enters (h : src.Enters q) {act : ActId} (hf : fresh act) : Listed prm src L' act q := by
  refine ⟨rooted_plain h.1, fun _ _ w eq closed r => ?_⟩
  unfold flowOf at eq
  obtain ⟨g, found, eq⟩ := Option.map_eq_some_iff.mp eq
  subst eq
  have none_ : (L'.now (RefFlow.of (.of prm src g)).reads act r).target = (RefFlow.of (.of prm src g)).reads.atEntry r := by
    unfold Ledger.now
    rw [M.none_ act hf]
    rfl
  rw [none_]
  have := (RefFlow.of_closes closed).entry r
  have node : (RefFlow.of (.of prm src g)).nodeAt q = RefFlow.entry (RefFlow.of (.of prm src g)).reads := by
    unfold RefFlow.nodeAt RefFlow.entry
    rw [h.2 g found, RefFlow.of_reads]
    rfl
  rw [node]
  exact this

/-- A row of the source, run in the frame's activation, with a member's names
moved or not. -/
theorem of_flows (at_ : HoldsAt prm src f0 L f.act ((FnReads.of prm src f0).node f.point.pos f.point.phase))
    {ctl : Control SourcePt}
    (h : FlowRows.Flows (FnReads.of prm src f0) src ((FnReads.of prm src f0).node f.point.pos f.point.phase) ctl) :
    ctl.LeadsTo (fun q => q.caller = none ∧ q.fn = f.point.fn ∧ Listed prm src L' f.act q)
      (fun p => ∀ act, fresh act → Listed prm src L' act p) (fun p => ∀ act, begun act → Listed prm src L' act p) := by
  have name : f0.name = f.point.fn := by simpa using List.find?_some M.fn
  have now : ∀ {q}, (FnReads.of prm src f0).LeadsFrom ((FnReads.of prm src f0).node f.point.pos f.point.phase) q →
      q.caller = none ∧ q.fn = f.point.fn ∧ Listed prm src L' f.act q := by
    rintro q ⟨plain, fn, edge⟩
    have fn : q.fn = f.point.fn := fn.trans name
    exact ⟨plain, fn, listed (by rw [fn]; exact M.fn) (rooted_plain plain) (M.goes at_ edge)⟩
  cases ctl
  case call => exact ⟨now h.1, fun _ hf => M.enters h.2 hf⟩
  case start => exact ⟨now h.1, fun _ hf => M.enters h.2 hf⟩
  case tail => exact fun _ hf => M.enters h hf
  case overlap => exact ⟨now h.1, fun e he => (h.2 e he).elim⟩
  case ret => trivial
  case endExecution => trivial
  all_goals exact now h

/-! ### A row outside a site's launch -/

/-- A point a row of the source or of a loop's header goes on at: outside any
member, and of the function. -/
def Outside (prm : RowParams) (src : Source) (L' : Ledger) (f : Frame SourcePt) (q : SourcePt) : Prop :=
  (∀ a, q.caller ≠ some (.call a)) ∧ (∀ v, q.caller ≠ some (.member v)) ∧ q.fn = f.point.fn ∧
    Listed prm src L' f.act q

theorem of_plainRow {c : SiteCode} (sites : ∀ s ∈ c.sites, s.HasRows src)
    (source : c.base.source = src) (texts : OwedRows.TargetEntries c.base.params src)
    (stages : listStage? c.base.params = listStage? prm)
    (holds : HoldsAt prm src f0 L f.act ((FnReads.of prm src f0).node f.point.pos f.point.phase)) :
    RowFinishes (Control.LeadsTo (Outside prm src L' f) (fun p => ∀ act, fresh act → Listed prm src L' act p)
      (fun _ => False)) (c.plainRow { f.point with caller := none } f.act) := by
  have name : f0.name = f.point.fn := by simpa using List.find?_some M.fn
  have outside : ∀ {q : SourcePt}, q.caller = none → q.fn = f.point.fn → Listed prm src L' f.act q →
      Outside prm src L' f q := fun plain fn h =>
    ⟨fun _ eq => (by rw [plain] at eq; cases eq), fun _ eq => (by rw [plain] at eq; cases eq), fn, h⟩
  have of_source : RowFinishes (Control.LeadsTo (Outside prm src L' f)
      (fun p => ∀ act, fresh act → Listed prm src L' act p) (fun _ => False))
      (sourceRowOf c.base.params src posInfo { f.point with caller := none } f.act) := by
    refine (FlowRows.sourceRow_flows_of_entries (c := FnReads.of prm src f0) (act := f.act)
      (pt := { f.point with caller := none }) texts stages M.fn).mono fun ctl h => ?_
    refine Control.LeadsTo.mono (fun q h => ?_) (fun q h act hf => M.enters h hf) (fun _ no => no) h
    obtain ⟨plain, fn, edge⟩ := h
    have fn : q.fn = f.point.fn := fn.trans name
    exact outside plain fn (listed (by rw [fn]; exact M.fn) (rooted_plain plain) (M.goes holds edge))
  unfold SiteCode.plainRow
  rw [source]
  dsimp only
  rw [M.fn]
  dsimp only
  split
  · rename_i header
    obtain ⟨two, loop⟩ := Bool.and_eq_true_iff.mp header
    have two : f.point.phase = 2 := eq_of_beq two
    obtain ⟨s, hs, here⟩ := List.any_eq_true.mp loop
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at here
    obtain ⟨⟨sameFn, notRun⟩, first⟩ := here
    have counted := sites s hs f0 (by rw [sameFn]; exact M.fn)
    have counted : ∃ t, stmtAt f0.body f.point.pos = some t ∧ t.stmt.prod = "for_stmt" := by
      rw [← first]
      cases form : s.form with
      | run => exact absurd form notRun
      | loop =>
        rw [form] at counted
        exact counted
      | certified =>
        rw [form] at counted
        exact counted
    obtain ⟨t, at', kind⟩ := counted
    have node3 : (FnReads.of prm src f0).node f.point.pos f.point.phase = (f.point.pos, 3) := by
      rw [two]
      exact FlowRows.node_other (by decide)
    have tests : testsValue t.stmt = true := FlowRows.tests_stmt kind (by decide)
    unfold loopHeaderRow
    split
    · exact .outside _
    · refine .read _ _ fun _ => .read _ _ fun _ => ?_
      split
      · split
        · refine readRefs_finishes _ (fun refs => .finish _ ?_) _ _
          refine ⟨fun _ eq => (by cases eq), fun _ eq => (by cases eq), rfl, ?_⟩
          refine listed (by exact M.fn) ⟨fun _ eq => (by cases eq), fun _ _ _ _ => rfl⟩ (M.goes holds ?_)
          rw [node3]
          show (FnReads.of prm src f0).node f.point.pos loopLaunchPhase ∈ _
          rw [FlowRows.node_other (by decide)]
          exact FlowRows.to_other (c := FnReads.of prm src f0) at'
        · refine .finish _ (outside rfl rfl (listed (by exact M.fn) (rooted_plain rfl) (M.goes holds ?_)))
          rw [node3]
          show (FnReads.of prm src f0).node f.point.pos (leavePhase 1) ∈ _
          rcases FlowRows.node_leaves (c := FnReads.of prm src f0) (p := f.point.pos) (ph := leavePhase 1)
            (by unfold leavePhase; omega) with eq | eq
          · rw [eq]
            exact FlowRows.to_other (c := FnReads.of prm src f0) at'
          · rw [eq]
            exact FlowRows.to_leaving (c := FnReads.of prm src f0) at' List.mem_cons_self (.inl rfl) tests
              (FlowRows.two_edges (FlowRows.binary_stmt kind (by decide)) (by decide))
      · exact .outside _
  · split
    · rename_i resume
      obtain ⟨phase, loop⟩ := Bool.and_eq_true_iff.mp resume
      have phase : f.point.phase = loopLaunchPhase := eq_of_beq phase
      obtain ⟨s, hs, here⟩ := List.any_eq_true.mp loop
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at here
      obtain ⟨⟨sameFn, notRun⟩, first⟩ := here
      have counted := sites s hs f0 (by rw [sameFn]; exact M.fn)
      have at_ : ∃ t, stmtAt f0.body f.point.pos = some t ∧ t.stmt.prod = "for_stmt" := by
        rw [← first]
        cases form : s.form with
        | run => exact absurd form notRun
        | loop | certified => rw [form] at counted; exact counted
      obtain ⟨t, at', _⟩ := at_
      unfold loopEndRow
      split
      · exact .outside _
      · refine .read _ _ fun _ => ?_
        split
        · refine .write _ _ _ (.finish _ (outside rfl rfl (listed (by exact M.fn) (rooted_plain rfl) (M.goes holds ?_))))
          show (FnReads.of prm src f0).node f.point.pos 2 ∈
            (FnReads.of prm src f0).flowEdges ((FnReads.of prm src f0).node f.point.pos f.point.phase)
          rw [phase, FlowRows.node_other (by decide), FlowRows.node_other (by decide)]
          exact FlowRows.to_other (c := FnReads.of prm src f0) at'
        · exact .outside _
    · split
      · rename_i leaving
        obtain ⟨eighteen, run⟩ := Bool.and_eq_true_iff.mp leaving
        have eighteen : f.point.phase = runLeavePhase := eq_of_beq eighteen
        obtain ⟨s, hs, here⟩ := List.any_eq_true.mp run
        simp only [Bool.and_eq_true, beq_iff_eq] at here
        obtain ⟨⟨sameFn, form⟩, mem⟩ := here
        have keeps := sites s hs f0 (by rw [sameFn]; exact M.fn)
        rw [form] at keeps
        obtain ⟨t, at'⟩ := keeps _ (List.mem_of_elem_eq_true mem)
        have node4 : (FnReads.of prm src f0).node f.point.pos f.point.phase = (f.point.pos, 4) := by
          rw [eighteen, FlowRows.node_plain (by decide)]
          rfl
        have flows := FlowRows.of_edge (c := FnReads.of prm src f0) (src := src) (info := posInfo) (prm := c.base.params) (act := f.act)
          (f := f0) (p := f.point.pos) (ph := 0) (est := []) (own := []) (first := []) (n := (f.point.pos, 4))
          (target := followingWith f0.body f.point.pos) rfl (FlowRows.to_other (c := FnReads.of prm src f0) at')
          fun a eq => FlowRows.to_after (c := FnReads.of prm src f0) at' eq
        refine flows.mono fun ctl h => ?_
        refine Control.LeadsTo.mono (fun q h => ?_) (fun q h act hf => M.enters h hf) (fun _ no => no) h
        obtain ⟨plain, fn, edge⟩ := h
        have fn : q.fn = f.point.fn := fn.trans name
        exact outside plain fn (listed (by rw [fn]; exact M.fn) (rooted_plain plain) (M.goes holds (by rw [node4]; exact edge)))
      · exact of_source

/-- The row of a member that is a call, evaluated in the launching
activation. -/
theorem of_callRow {caller : ActId} :
    RowFinishes (Leads prm src L' f.act fresh begun) (memberCallRow prm src f.point caller) := by
  unfold memberCallRow
  split
  · exact .outside _
  · split
    · split
      · exact .outside _
      · split
        · rename_i g args found
          refine OwedRows.callRow_ends_at fun e ps _ r entry back => ?_
          obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp back
          obtain ⟨_, _, called⟩ := Option.bind_eq_some_iff.mp found
          have enters := FlowRows.entry_enters (OwedRows.callOf_fn called)
          rw [entry] at enters
          exact ⟨listed_call rfl, fun _ hf => M.enters enters hf⟩
        · exact .outside _
    · exact .outside _

/-- The row of the code at the frame's point. -/
theorem of_rowAtWith {c : SiteCode} (sites : ∀ s ∈ c.sites, s.HasRows src)
    (launch : ∀ s, c.siteAt f.point = some s → False) (params : c.base.params = prm)
    (source : c.base.source = src) (texts : OwedRows.TargetEntries prm src) (before : Listed prm src L f.act f.point) :
    RowFinishes (Leads prm src L' f.act fresh begun) (Code.rowAt c f.point f.act) := by
  have weaken : ∀ {row : Row SourcePt}, RowFinishes (Control.LeadsTo (Outside prm src L' f)
      (fun p => ∀ act, fresh act → Listed prm src L' act p) (fun _ => False)) row →
      RowFinishes (Leads prm src L' f.act fresh begun) row := fun h =>
    h.mono fun _ h => h.mono (fun _ h => h.2.2.2) (fun _ h => h) (fun _ no => no.elim)
  have row_of : (∀ a, f.point.caller ≠ some (.call a)) →
      (∀ v, f.point.caller = some (.member v) → f.point.phase ≠ memberReturnPhase) →
      HoldsAt prm src f0 L f.act ((FnReads.of prm src f0).node f.point.pos f.point.phase) := by
    intro calls ends closed r
    have := before.2 calls ends _ (flow_of M.fn) closed r
    rw [nodeAt, RefFlow.of_reads] at this
    exact this
  have plain_ : f.point.caller = none → ({ f.point with caller := none } : SourcePt) = f.point := fun plain => by
    rw [← plain]
  have of_none : f.point.caller = none →
      RowFinishes (Leads prm src L' f.act fresh begun) (c.plainRow f.point f.act) := by
    intro plain
    have := M.of_plainRow (c := c) sites source (by rw [params]; exact texts) (congrArg listStage? params)
      (row_of (fun _ eq => by rw [plain] at eq; cases eq) (fun _ eq => by rw [plain] at eq; cases eq))
    rw [plain_ plain] at this
    exact weaken this
  have of_source : RowFinishes (Leads prm src L' f.act fresh begun)
      (sourceRowOf c.base.params c.base.source posInfo f.point f.act) := by
    cases plain : f.point.caller with
    | some _ =>
      simp only [sourceRowOf, sourceRowWith, plain]
      exact .outside _
    | none =>
      have holds := row_of (fun _ eq => by rw [plain] at eq; cases eq) (fun _ eq => by rw [plain] at eq; cases eq)
      rw [params, source]
      have name : f0.name = f.point.fn := by simpa using List.find?_some M.fn
      refine (FlowRows.sourceRow_flows_of_entries (c := FnReads.of prm src f0) (act := f.act) (pt := f.point) texts rfl M.fn).mono
        fun ctl h => ?_
      refine Control.LeadsTo.mono (fun q h => ?_) (fun q h act hf => M.enters h hf) (fun _ no => no.elim) h
      obtain ⟨own, fn, edge⟩ := h
      have fn : q.fn = f.point.fn := fn.trans name
      exact listed (by rw [fn]; exact M.fn) (rooted_plain own) (M.goes holds edge)
  by_cases ended : ∃ v, f.point.caller = some (.member v) ∧ f.point.phase = memberReturnPhase
  · obtain ⟨v, role, ten⟩ := ended
    show RowFinishes _ (c.rowAt f.point f.act)
    have none_ : c.siteAt f.point = none := by
      cases site : c.siteAt f.point with
      | none => rfl
      | some s =>
        have at_ := List.find?_some site
        cases form : s.form <;> simp [form, role, ten, memberReturnPhase] at at_
    simp only [SiteCode.rowAt, none_, role]
    split
    · rw [ite_eq_left (by rw [ten]; rfl)]
      exact v.handBack_finishes f.act trivial
    · exact of_source
  · refine c.rowAt_cases f.point f.act (fun s site => ?_) of_source of_none (.finish _ trivial)
      (fun w => w.handBack_finishes f.act trivial) (fun a _ _ _ => ?_)
      fun v role _ => ?_
    · exact (launch s site).elim
    · rw [params, source]
      exact M.of_callRow
    · have fn : v.fn = f.point.fn := before.1.1 v (by unfold SourcePt.inside; rw [role])
      have holds := row_of (fun _ eq => by rw [role] at eq; cases eq) fun v' eq ten => ended ⟨v', eq, ten⟩
      -- Marking changes only the displaced value, so calls and the stages
      -- of a return list still follow the function's reference flow.
      have marked : OwedRows.TargetEntries c.marking.base.params src := by
        have original : OwedRows.TargetEntries c.base.params src := by rw [params]; exact texts
        exact ⟨original.supplied⟩
      have stages : listStage? c.marking.base.params = listStage? prm := by
        exact (show listStage? c.marking.base.params = listStage? c.base.params from rfl).trans
          (congrArg listStage? params)
      refine v.row_finishes f.act (fun ctl h => ?_) (M.of_plainRow (c := c.marking) sites source marked stages holds)
      have now : ∀ {q}, Outside prm src L' f q → Listed prm src L' f.act (v.next q) := fun h =>
        listed_next (fn.trans h.2.2.1.symm) h.2.2.2 h.1 h.2.1
      cases ctl
      case call => exact ⟨now h.1, h.2⟩
      case start => exact ⟨now h.1, h.2⟩
      case tail => exact h
      case overlap ms cells q =>
        refine ⟨now h.1, fun e he => ?_⟩
        obtain ⟨e', he', _⟩ := List.mem_map.mp he
        exact (h.2 e' he').elim
      case ret => trivial
      case endExecution => trivial
      all_goals exact now h

end Moves

/-- No row of a function the source does not have goes on. -/
theorem unknown_row {c : SiteCode} {pt : SourcePt} {act : ActId} (none_ : c.base.source.fn? pt.fn = none)
    {Q : Control SourcePt → Prop} (ret : Q (.ret [])) : RowFinishes Q (Code.rowAt c pt act) := by
  have source : ∀ q : SourcePt, q.fn = pt.fn →
      RowFinishes Q (sourceRowOf c.base.params c.base.source posInfo q act) := by
    intro q eq
    unfold sourceRowOf sourceRowWith
    rw [eq, none_]
    split
    · exact .outside _
    · exact .outside _
    · rename_i eq
      cases eq
  have plain : ∀ q : SourcePt, q.fn = pt.fn → RowFinishes Q (c.plainRow q act) := by
    intro q eq
    unfold SiteCode.plainRow
    rw [eq, none_]
    exact source q eq
  refine c.rowAt_cases pt act (fun s site => ?_) (source pt rfl) (fun _ => plain pt rfl) (.finish _ ret)
    (fun w => w.handBack_finishes act ret) (fun a _ _ _ => ?_) fun v _ _ => ?_
  · have at_ := List.find?_some site
    simp only [Bool.and_eq_true, beq_iff_eq] at at_
    unfold siteRow
    rw [at_.1.1, none_]
    exact .outside _
  · unfold memberCallRow
    rw [none_]
    exact .outside _
  · have stops : ∃ why, c.marking.plainRow { pt with caller := none } act = .outside why := by
      unfold SiteCode.plainRow sourceRowOf sourceRowWith
      dsimp only [SiteCode.marking]
      rw [none_]
      exact ⟨_, rfl⟩
    obtain ⟨why, eq⟩ := stops
    rw [eq]
    exact .outside _

end FollowedRefs

open FollowedRefs

/-- A run launches at phase zero. A loop launches at the point reached after
its bounds have been read. Neither is a call member or a returning member. -/
theorem siteNode {c : SiteCode} {pt : SourcePt} {s : SourceSite}
    (site : c.siteAt pt = some s) (rooted : pt.Rooted) (w : RefFlow) :
    s.fn = pt.fn ∧ w.nodeAt pt = s.launchNode ∧ (∀ a, pt.caller ≠ some (.call a)) ∧
      (∀ v, pt.caller = some (.member v) → pt.phase ≠ memberReturnPhase) := by
  have at_ := List.find?_some site
  simp only [Bool.and_eq_true, beq_iff_eq] at at_
  have role := at_.2
  have phase : pt.phase = if s.form == .run then 0 else loopLaunchPhase := by
    split
    · rename_i run
      exact SiteCode.siteAt_run site (eq_of_beq run)
    · rename_i other
      cases form : s.form with
      | run => simp [form] at other
      | loop | certified =>
        cases caller : pt.caller with
        | none => simp [form, caller] at role
        | some who =>
          cases who with
          | call _ | member _ => simp [form, caller] at role
          | launch range refs inside =>
            cases range with
            | none => simp [form, caller] at role
            | some bounds => exact rooted.2 bounds refs inside caller
  refine ⟨at_.1.1, ?_, ?_, ?_⟩
  · unfold RefFlow.nodeAt SourceSite.launchNode
    rw [phase, at_.1.2]
    split <;> rfl
  · intro a caller
    cases form : s.form <;> simp [form, caller] at role
  · intro _ _
    rw [phase]
    split <;> decide

/-- The table action of an ordinary row is independent of the groups
chosen elsewhere in this function. -/
theorem FollowedRefs.Moves.ordinaryStep {c : SiteCode} {m n : Machine SourcePt} {s : StepSource}
    {L : Ledger} {f : Frame SourcePt} {f0 : SourceFn}
    (runs : n.ended = none) (frame : rowFrame? m s = some f) (alive : f.act ∈ m.store.acts)
    (known : c.base.source.fn? f.point.fn = some f0)
    (ordinary : L.row c (RefFlow.of (.of c.base.params c.base.source f0)) f m.store =
      L.ordinary (RefFlow.of (.of c.base.params c.base.source f0)) f m.store) :
    Moves c.base.params c.base.source L (L.step c m s n) f f0
      (fun act => act ∉ m.store.acts ∧ firstAmong (n.members.drop m.members.length) act = false)
      (fun act => act ∉ m.store.acts ∧ firstAmong (n.members.drop m.members.length) act = true) := by
  have eq : flowOf c.base.params c.base.source f.point =
      some (RefFlow.of (.of c.base.params c.base.source f0)) := by
    unfold flowOf
    rw [known]
    rfl
  have reads := RefFlow.of_reads (FnReads.of c.base.params c.base.source f0)
  refine ⟨known, fun r => ?_, fun act new_ r => ?_, fun act new_ r => ?_⟩
  · unfold Ledger.step Ledger.stepIn
    rw [ite_eq_left runs, frame]
    dsimp only
    rw [eq]
    dsimp only
    unfold Ledger.now
    dsimp only
    rw [ite_eq_left alive, ordinary]
    dsimp only [Ledger.ordinary]
    rw [ite_eq_left rfl, Option.getD_some, RefFlow.binds_target]
    unfold RefFlow.nodeAt
    rw [reads]
    rfl
  · unfold Ledger.step Ledger.stepIn
    rw [ite_eq_left runs, frame]
    dsimp only
    rw [eq]
    dsimp only
    rw [ite_eq_right new_.1, new_.2]
    rfl
  · unfold Ledger.step Ledger.stepIn
    rw [ite_eq_left runs, frame]
    dsimp only
    rw [eq]
    dsimp only
    unfold Ledger.now
    dsimp only
    rw [ite_eq_right new_.1, new_.2, ite_eq_left rfl]
    unfold Ledger.leave
    dsimp only
    rw [ite_eq_left rfl, Option.getD_some]
    unfold RefFlow.leaves RefFlow.nodeAt
    dsimp only
    rw [reads]
    rfl

theorem initialListed (c : Started SiteCode) :
    StandingFrames.On (FollowedRefs.Listed c.code.base.params c.code.base.source {}) (Machine.start c) := by
  intro y hy
  have hy : y = { id := [], frames := [{ point := c.code.base.source.entryPt, act := c.start.act, origin := [] }] } :=
    List.mem_singleton.mp hy
  subst hy
  refine StandingFrames.at_run rfl fun g hg => ?_
  rw [List.mem_singleton.mp hg]
  show FollowedRefs.Listed _ _ _ _ c.code.base.source.entryPt
  unfold Source.entryPt
  cases main : c.code.base.source.fn? "main" with
  | none =>
    refine ⟨⟨fun v eq => (by cases eq), fun _ _ _ eq => (by cases eq)⟩, fun _ _ w eq => ?_⟩
    unfold flowOf at eq
    dsimp only at eq
    rw [main] at eq
    cases eq
  | some f =>
    have name : f.name = "main" := by simpa using List.find?_some main
    have enters := FlowRows.entry_enters (src := c.code.base.source) (g := f) (by rw [name]; exact main)
    refine ⟨⟨fun v eq => ?_, fun _ _ _ eq => ?_⟩, fun _ _ w eq closed r => ?_⟩
    · have eq : (entryWith f).1.inside = some v := eq
      unfold SourcePt.inside at eq
      rw [enters.1] at eq
      cases eq
    · have eq : (entryWith f).1.caller = _ := eq
      rw [enters.1] at eq
      cases eq
    · unfold flowOf at eq
      obtain ⟨g, found, eq⟩ := Option.map_eq_some_iff.mp eq
      subst eq
      have := (RefFlow.of_closes closed).entry r
      have node : (RefFlow.of (.of c.code.base.params c.code.base.source g)).nodeAt (entryWith f).1 =
          RefFlow.entry (RefFlow.of (.of c.code.base.params c.code.base.source g)).reads := by
        unfold RefFlow.nodeAt RefFlow.entry
        rw [enters.2 g found, RefFlow.of_reads]
        rfl
      show _ ∈ (RefFlow.of (.of c.code.base.params c.code.base.source g)).at_
        ((RefFlow.of (.of c.code.base.params c.code.base.source g)).nodeAt (entryWith f).1) r
      rw [node]
      exact this

/-- At any node, the ledger and the list cross the same header before a
statement binds a variable or a site passes references to its members. -/
theorem Ledger.listedAfterHeader {L : Ledger} {g : Frame SourcePt} {w : RefFlow} {r : String}
    (listed : w.closed = true → (L.now w.reads g.act r).target ∈ w.at_ (w.nodeAt g.point) r) :
    w.targetsAt (w.nodeAt g.point) r = [none] ∨
      ((L.leave w g).now w.reads g.act r).target.place ∈ w.targetsAt (w.nodeAt g.point) r := by
  unfold RefFlow.targetsAt
  dsimp only
  split
  · rename_i reads
    right
    have mem := listed (Bool.and_eq_true_iff.mp reads).1
    have same : ((L.leave w g).now w.reads g.act r).target =
        (w.reads.stepAt w.names (w.nodeAt g.point)).passed r (w.at_ (w.nodeAt g.point) r)
          (L.now w.reads g.act r).target := by
      unfold Ledger.leave Ledger.now
      dsimp only
      rw [ite_eq_left rfl, Option.getD_some]
      rfl
    rw [same]
    exact List.mem_eraseDups.mpr (List.mem_map.mpr ⟨_, mem, rfl⟩)
  · exact .inl rfl

/-- Lifting a target to its referent type preserves the target. If the
member cannot read it, the list explicitly contains an unresolved place. -/
private theorem outerPlaceListed (ctx : MemberCtx) (n : FlowNode) (r : String) (t : Option TargetPlace)
    (listed : ctx.flow.targetsAt n r = [none] ∨ t ∈ ctx.flow.targetsAt n r) :
    none ∈ ctx.outerPlaces n r ∨ ∃ q : ResolvedPlace, some q ∈ ctx.outerPlaces n r ∧ some q.toTargetPlace = t := by
  unfold MemberCtx.outerPlaces
  rcases listed with missing | mem
  · rw [missing]
    exact .inl List.mem_cons_self
  · cases t with
    | none => exact .inl (List.mem_map.mpr ⟨none, mem, rfl⟩)
    | some q =>
      have kept : ctx.fromOutside q = none ∨ ctx.fromOutside q = some q := by
        dsimp only [MemberCtx.fromOutside]
        split
        · exact .inl rfl
        · exact .inr rfl
      rcases kept with missing | same
      · left
        exact List.mem_map.mpr ⟨some q, mem, by simp only [Option.bind_some, missing, Option.map_none]⟩
      · right
        refine ⟨{ toTargetPlace := q, ty := referentTy ctx.tys r }, List.mem_map.mpr ⟨some q, mem, ?_⟩, rfl⟩
        simp only [Option.bind_some, same, Option.map_some]

theorem Followed.reached {c : Started SiteCode} {env : Env} {m : Machine SourcePt} {L : Ledger}
    (h : Followed c env m L) : Reaches c env (Machine.start c) m := by
  induction h with
  | start => exact .refl _
  | step _ step ih => exact ih.tail step

/-- The last step preserves the frames and their input ledger. Its row may
write the store. A launch row, however, needs no store to yield its control,
so the same site was ready immediately before the end. -/
theorem Followed.beforeEnd {c : Started SiteCode} {env : Env} {m : Machine SourcePt} {L : Ledger}
    (h : Followed c env m L) {f : Frame SourcePt} (launch : LaunchingAt c env m f) (done : m.ended ≠ none) :
    ∃ u src, Followed c env u L ∧ u.ended = none ∧ stepAt c env u src = some m ∧
      m.strands = u.strands ∧ LaunchingAt c env u f := by
  cases h with
  | start => exact (done rfl).elim
  | @step u m L src past step =>
    have live : u.ended = none := by
      cases ended : u.ended with
      | none => rfl
      | some v =>
        exfalso
        cases src <;> simp [stepAt, stepBy, stepStrand, Machine.hostMay, ended] at step
    have same := (Invariants.endKeeps step live done).1
    have kept : L.step c.code u src m = L := by
      unfold Ledger.step Ledger.stepIn
      rw [ite_eq_right done]
    rw [kept]
    refine ⟨u, src, past, live, step, same, past.reached, ?_, ?_⟩
    · intro race
      exact launch.raceFree (race_of_prefix race
        (ObjectPlaces.tracePrefix past.reached (Reaches.step u m m src step (.refl m))))
    · obtain ⟨st, ms, cells, next, present, pending, mode, frames, t, evs, ran⟩ := launch.site
      rw [StrandOrigins.strand?_same same] at present
      exact ⟨st, ms, cells, next, present, pending, mode, frames,
        siteCode_sitesAnyStore c.code st.reach f.point f.act m.store t evs ms cells next ran u.store⟩

/-- A fact about the launch point and its ledger can always be checked at
a running prefix of this history, even if the last machine has ended. -/
theorem Followed.launchPrefix {c : Started SiteCode} {env : Env} {m : Machine SourcePt} {L : Ledger}
    (h : Followed c env m L) {f : Frame SourcePt} (launch : LaunchingAt c env m f) :
    ∃ u, Followed c env u L ∧ u.ended = none ∧ LaunchingAt c env u f := by
  by_cases live : m.ended = none
  · exact ⟨m, h, live, launch⟩
  obtain ⟨u, _, past, running, _, _, site⟩ := h.beforeEnd launch live
  exact ⟨u, past, running, site⟩

/-- Only the name in the launch request needs a table entry. In particular
a different name copied into the same member may still have an old target. -/
theorem Ledger.outerListed {c : SiteCode} {L : Ledger} {g : Frame SourcePt} {s : SourceSite}
    (site : c.siteAt g.point = some s) (rooted : g.point.Rooted)
    {x : String × List (Option ResolvedPlace)} (mem : x ∈ c.outerReferences s)
    (input : ∀ w, flowOf c.base.params c.base.source g.point = some w → w.closed = true →
      (L.now w.reads g.act x.1).target ∈ w.at_ (w.nodeAt g.point) x.1) :
    ∃ w, flowOf c.base.params c.base.source g.point = some w ∧
      (none ∈ x.2 ∨ ∃ q : ResolvedPlace, some q ∈ x.2 ∧ some q.toTargetPlace =
        ((L.atLaunch c.base.params c.base.source g).now w.reads g.act x.1).target.place) := by
  cases fn : c.base.source.fn? s.fn with
  | none => simp [SiteCode.outerReferences, fn] at mem
  | some f =>
    cases solo : s.solo with
    | nil => simp [SiteCode.outerReferences, fn, solo] at mem
    | cons member rest =>
      simp only [SiteCode.outerReferences, fn, solo] at mem
      obtain ⟨r, _, rfl⟩ := List.mem_map.mp mem
      let ctx := MemberCtx.of c.base.params c.base.source f s.outer member
      obtain ⟨name, node, _, _⟩ := siteNode site rooted ctx.flow
      have flow : flowOf c.base.params c.base.source g.point = some ctx.flow := by
        unfold flowOf
        rw [← name, show c.base.source.fn? s.fn = some f from fn]
        rfl
      refine ⟨ctx.flow, flow, ?_⟩
      unfold Ledger.atLaunch
      rw [flow]
      apply outerPlaceListed ctx s.launchNode r
      have listed := Ledger.listedAfterHeader (g := g) (L := L) (r := r) (w := ctx.flow) (input _ flow)
      rw [node] at listed
      exact listed

end Kernel
