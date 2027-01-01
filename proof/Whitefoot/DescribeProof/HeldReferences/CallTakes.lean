module

public import Whitefoot.DescribeProof.EntryCalls
public import Whitefoot.DescribeProof.HeldReferences.Consumed

/-!
# The arguments a call's edge and its row evaluate

The acts of an edge with a call evaluate the arguments of the call the row of
its point makes. Where they consume a binding whole, the evaluation of one of
those arguments takes the binding's place (`edge_takes`).
-/

@[expose] public section


namespace Kernel.DescribeProof.HeldReferences

open CallEdges EntryCalls
open RootTypes (among letParts)

/-! ## The calls of a statement -/

/-- An argument of the call the expression makes, of a function of the source,
of an instance or of an operation the row applies, takes the place. -/
def CallTakes (c : Taking SourcePt) (caller : String) (e : Tree) : Prop :=
  (∀ g as, callOf c.prm c.src e = some (g, as) → ∃ x ∈ as, c.Atom x.2) ∧
    (∀ t as, instanceOf? c.prm c.src caller none e = some (t, as) → ∃ a ∈ as, c.Atom a) ∧
    ∀ ck row, callOf c.prm c.src e = none → instanceOf? c.prm c.src caller none e = none →
      e.kids = [.node "call" ck] → resolveCall c.prm c.src (.node "call" ck) = .operation row →
        ∃ a ∈ (callArgs ck).map (·.2), c.Atom a

/-- So does the call the first row of the statement makes: an in-place update's,
whose first argument is the updated place, or one an expression makes. -/
structure StatementTakes (c : Taking SourcePt) (caller : String) (s : Tree) : Prop where
  calls : ∀ e, RowCall s e →
    (s.prod = "set_stmt" → updateOf c.prm c.src s = none ∧ targetUpdateOf? c.prm c.src caller s = none) →
      CallTakes c caller e
  updates : s.prod = "set_stmt" → ∀ u, updateOf c.prm c.src s = some u → c.Way u.place ∨ ∃ x ∈ u.rest, c.Atom x.2
  targets : s.prod = "set_stmt" → ∀ u, targetUpdateOf? c.prm c.src caller s = some u →
    c.Way u.place ∨ ∃ a ∈ u.rest, c.Atom a

/-- The statement whose first row the row at a point is, with the scope the row
reads it in (`Rowed`). -/
def RowedIn (f : SourceFn) (pt : SourcePt) (s0 s : Tree) (names : List (String × String)) : Prop :=
  pt.phase = 0 ∧ partMove? (scopeAt f pt.pos) s0.stmt = none ∧ s = s0.stmt ∧ names = scopeAt f pt.pos ∨
    pt.phase = afterPartMove ∧ (∃ m, partMove? (scopeAt f pt.pos) s0.stmt = some m ∧ s = m.stmt ∧
      names = m.names pt.pos ++ scopeAt f pt.pos) ∨
    AtGuard pt s0.stmt ∧ ∃ g, atomicGuard? s0.stmt = some g ∧ g.prod = "expr" ∧ s = guardTest g ∧
      names = boundIn s0.stmt 0 (pt.pos ++ [0]) ++ scopeAt f pt.pos

/-- The expression a stage of a result list evaluates (`listedExpr`), with the
scope the row reads it in. -/
def ListedIn (scope : List (String × String)) (pos : SPos) (es : List Tree) (i : Nat) (second : Bool) (e : Tree)
    (names : List (String × String)) : Prop :=
  ∃ e0, es[i]? = some e0 ∧
    (partMove? scope (.node "return_stmt" [e0]) = none ∧ e = e0 ∧ names = scope ∨
      ∃ m, partMove? scope (.node "return_stmt" [e0]) = some m ∧ second = true ∧ e = (rowExprs m.stmt).headD e0 ∧
        names = m.names pos ++ scope)

/-! ## Which arguments a call has -/

section Arguments

variable {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {caller : String} {e s : Tree}
  {dc : DeclaredCall σ}

/-- A call of a function of the source is of no instance. -/
theorem instance_alone {x : SourceFn × List (String × Tree)} (h : callOf prm src e = some x) :
    instanceOf? prm src caller none e = none := by
  unfold callOf at h
  split at h
  · rename_i ck kids
    split at h
    · cases h
    · split at h
      · rename_i name resolved
        unfold instanceOf?
        simp only [kids, resolved, ite_self]
      · cases h
  · cases h

theorem source_args {g : SourceFn} {as : List (String × Tree)} (h : declaredCall? prm sp src caller e = some dc)
    (call : callOf prm src e = some (g, as)) : dc.args = as := by
  unfold declaredCall? at h
  simp only [call] at h
  obtain ⟨_, _, eq⟩ := Option.map_eq_some_iff.1 h
  subst eq
  rfl

theorem instance_args {t : CallTarget} {as : List Tree} (h : declaredCall? prm sp src caller e = some dc)
    (found : instanceOf? prm src caller none e = some (t, as)) : dc.args = (t.params.map (·.1)).zip as := by
  cases call : callOf prm src e with
  | some x => cases (instance_alone call).symm.trans found
  | none =>
    unfold declaredCall? at h
    simp only [call, found] at h
    obtain ⟨_, _, eq⟩ := Option.map_eq_some_iff.1 h
    subst eq
    rfl

/-- The arguments of an operation the row applies are the call's own. -/
theorem operation_args {ck : List Tree} {row : String} (h : declaredCall? prm sp src caller e = some dc)
    (call : callOf prm src e = none) (found : instanceOf? prm src caller none e = none)
    (kids : e.kids = [.node "call" ck]) (resolved : resolveCall prm src (.node "call" ck) = .operation row) :
    ∀ x ∈ dc.args, x.2 ∈ (callArgs ck).map (·.2) := by
  unfold declaredCall? at h
  simp only [call, found, kids, resolved] at h
  split at h
  · cases h
  · obtain ⟨_, _, eq⟩ := Option.map_eq_some_iff.1 h
    subst eq
    intro x mem
    obtain ⟨⟨⟨n, a⟩, q⟩, inZip, rfl⟩ := List.mem_map.1 mem
    exact List.mem_map.2 ⟨(n, a), (List.of_mem_zip inZip).1, rfl⟩

theorem args_call {c : Taking SourcePt} (h : declaredCall? c.prm sp c.src caller e = some dc)
    (has : ∃ x ∈ dc.args, c.Atom x.2) : CallTakes c caller e := by
  refine ⟨fun g as call => ?_, fun t as found => ?_, fun ck row call found kids resolved => ?_⟩
  · rwa [source_args h call] at has
  · rw [instance_args h found] at has
    obtain ⟨⟨n, a⟩, mem, atom⟩ := has
    exact ⟨a, (List.of_mem_zip mem).2, atom⟩
  · obtain ⟨x, mem, atom⟩ := has
    exact ⟨x.2, operation_args h call found kids resolved x mem, atom⟩

theorem update_parts {u : UpdateCall} (h : updateOf prm src s = some u) :
    ∃ e a, s.kids.find? (·.prod == "expr") = some e ∧ callOf prm src e = some (u.fn, (u.param, a) :: u.rest) := by
  unfold updateOf at h
  split at h
  · rename_i g x a rest found
    split at h
    · obtain ⟨⟨_, _⟩, _, eq⟩ := Option.map_eq_some_iff.1 h
      subst eq
      obtain ⟨e, expr, call⟩ := Option.bind_eq_some_iff.1 found
      exact ⟨e, a, expr, call⟩
    · cases h
  · cases h

theorem target_parts {u : TargetUpdate} (h : targetUpdateOf? prm src caller s = some u) :
    ∃ e a, s.kids.find? (·.prod == "expr") = some e ∧
      instanceOf? prm src caller none e = some (u.target, a :: u.rest) := by
  unfold targetUpdateOf? at h
  split at h
  · rename_i t a rest found
    split at h
    · obtain ⟨⟨_, _⟩, _, eq⟩ := Option.map_eq_some_iff.1 h
      subst eq
      obtain ⟨e, expr, call⟩ := Option.bind_eq_some_iff.1 found
      exact ⟨e, a, expr, call⟩
    · cases h
  · cases h

end Arguments

/-! ## The arguments of an edge's call -/

section Edges

variable {σ : StateSetting} {sp : SourceStateParams σ} {r : String}

/-- The call a statement's edge has takes the place whose root the edge's acts
consume. -/
theorem called_takes {c : Taking SourcePt} {caller : String} {s : Tree} {rd : ActReads σ} {fuel : Nat}
    {acts : List (Act σ)} {info : CallInfo σ} (made : ∃ dc, CallEdges.Making c.prm sp c.src caller s dc ∧
      CallEdges.ReadBy c.prm c.src caller rd fuel s dc acts info)
    (names : rd.names = c.scope) (measures : rd.measure = measured? c.prm c.src) (keys : rd.key = c.prm.key c.src)
    (at_ : ∀ x, List.lookup x c.scope = some r → c.place = Place.binding c.act r)
    (one : s.prod = "let_stmt" → (among letParts s.kids).length ≤ 1) (cons : Consumes r acts) :
    StatementTakes c caller s := by
  have walks := walks_take names measures keys at_ fuel
  obtain ⟨dc, ⟨e, stands, declared⟩, how⟩ := made
  rcases how with ⟨plain, _, _, _, given⟩ | ⟨⟨param, place⟩, _, _, _, _, _, kind, updated, given, _⟩
  · have has := info_take walks given cons
    refine ⟨fun e' at' _ => ?_, fun kind u is => ?_, fun kind u is => ?_⟩
    · obtain rfl := rowCall_same one stands at'
      exact args_call declared has
    · have none_ := plain kind
      simp [updatedBy?, is] at none_
    · have none_ := plain kind
      obtain ⟨e', a, expr, found⟩ := target_parts is
      obtain rfl := rowCall_same one stands (.assigned kind expr)
      cases source : updateOf c.prm c.src s with
      | some u' => simp [updatedBy?, source] at none_
      | none =>
        have empty : u.target.params = [] := by
          cases params : u.target.params with
          | nil => rfl
          | cons p ps => simp [updatedBy?, source, is, params] at none_
        rw [instance_args declared found, empty] at has
        obtain ⟨_, mem, _⟩ := has
        cases mem
  · have has := update_take walks given cons
    refine ⟨fun e' at' none_ => ?_, fun _ u is => ?_, fun _ u is => ?_⟩
    · simp [updatedBy?, none_ kind] at updated
    · obtain ⟨e', a, expr, call⟩ := update_parts is
      obtain rfl := rowCall_same one stands (.assigned kind expr)
      simp only [updatedBy?, is, Option.some.injEq, Prod.mk.injEq] at updated
      obtain ⟨rfl, rfl⟩ := updated
      refine has.imp id fun ⟨x, mem, other, atom⟩ => ?_
      rw [source_args declared call] at mem
      rcases List.mem_cons.1 mem with rfl | mem
      · exact absurd rfl other
      · exact ⟨x, mem, atom⟩
    · obtain ⟨e', a, expr, found⟩ := target_parts is
      obtain rfl := rowCall_same one stands (.assigned kind expr)
      cases source : updateOf c.prm c.src s with
      | some u' =>
        obtain ⟨e'', _, expr', call⟩ := update_parts source
        obtain rfl := Option.some.inj (expr.symm.trans expr')
        cases (instance_alone call).symm.trans found
      | none =>
        cases params : u.target.params with
        | nil => simp [updatedBy?, source, is, params] at updated
        | cons p ps =>
          simp only [updatedBy?, source, is, params, Option.bind_some, List.head?_cons, Option.map_some,
            Option.some.injEq, Prod.mk.injEq] at updated
          obtain ⟨rfl, rfl⟩ := updated
          refine has.imp id fun ⟨x, mem, other, atom⟩ => ?_
          rw [instance_args declared found, params, List.map_cons, List.zip_cons_cons] at mem
          rcases List.mem_cons.1 mem with rfl | mem
          · exact absurd rfl other
          · obtain ⟨n, b⟩ := x
            exact ⟨b, (List.of_mem_zip mem).2, atom⟩

/-- A return whose expression is a self-tail transfer makes no call that goes on
with the statement. -/
theorem transfer_takes {c : Taking SourcePt} {caller n : String} {s e : Tree} (kind : s.prod = "return_stmt")
    (sole : s.kids.filter (·.prod == "expr") = [e]) (transfers : Transfers c.prm c.src n e) :
    StatementTakes c caller s := by
  obtain ⟨ck, kids, marked, callee⟩ := transfers
  refine ⟨fun e' at_ _ => ?_, fun other => ?_, fun other => ?_⟩
  · obtain rfl : e' = e := by simpa using (returned_sole kind at_).symm.trans sole
    refine ⟨fun g as call => ?_, fun t as found => ?_, fun ck' row _ _ kids' resolved => ?_⟩
    · simp [callOf, kids, marked] at call
    · rw [instance_unmarked found kids] at marked
      cases marked
    · obtain rfl : ck = ck' := by simpa using kids.symm.trans kids'
      rw [callee] at resolved
      cases resolved
  · simp [kind] at other
  · simp [kind] at other

variable {prm : RowParams} {src : Source} {f : SourceFn} {pt : SourcePt} {act : ActId} {ends : Control SourcePt → Prop}
  {ed : SymEdge σ} {cl : SymCall σ}

/-- `p` is the place of the root `r` where a statement's scope, or that of its
second row, names it. Of a root neither names it says nothing. -/
def RootAt (scope : List (String × String)) (pos : SPos) (act : ActId) (r : String) (p : Place) : Prop :=
  ∀ names, (names = scope ∨ (∃ m : PartMove, names = m.names pos ++ scope) ∨
    ∃ s, names = boundIn s 0 (pos ++ [0]) ++ scope) → ∀ x, List.lookup x names = some r →
    p = Place.binding act r

/-- So does the call of a stage of a result list. -/
theorem listEdges_take {rd : ActReads σ} {fuel : Nat} {es : List Tree} {i : Nat} {second : Bool}
    (measures : rd.measure = measured? prm src) (keys : rd.key = prm.key src)
    (mem : ed ∈ listEdges prm sp src f pt rd fuel es i second)
    (called : ed.call = some cl) (cons : Consumes r ed.acts) {e : Tree} {names : List (String × String)}
    {p : Place} (at_ : RootAt rd.names pt.pos act r p) (listed : ListedIn rd.names pt.pos es i second e names) :
    CallTakes ⟨prm, src, act, names, p, ends⟩ f.name e := by
  unfold listEdges at mem
  extract_lets nm value at mem
  have hValue : ∀ (rd' : ActReads σ) e leaves, rd'.measure = measured? prm src → rd'.key = prm.key src →
      (∀ x, List.lookup x rd'.names = some r → p = Place.binding act r) → ed ∈ value rd' e leaves →
      CallTakes ⟨prm, src, act, rd'.names, p, ends⟩ f.name e := by
    intro rd' e leaves measures keys at_ mem
    simp only [value] at mem
    split at mem
    · rename_i declared
      split at mem
      · rename_i given
        unfold mkEdge at mem
        obtain ⟨_, _, rfl⟩ := List.mem_map.1 mem
        exact args_call declared (info_take (walks_take rfl measures keys at_ fuel) given cons)
      · cases mem
    · split at mem
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 mem
        have none_ := (quiet_mk x hx).1
        cases none_.symm.trans called
      · cases mem
    · cases mem
    · split at mem
      · have none_ := (quiet_mk ed mem).1
        cases none_.symm.trans called
      · cases mem
  obtain ⟨e0, there, how⟩ := listed
  simp only [there] at mem
  rcases how with ⟨whole, rfl, rfl⟩ | ⟨m, whole, second_, rfl, rfl⟩
  · simp only [whole] at mem
    exact hValue _ _ _ measures keys (at_ _ (.inl rfl)) mem
  · simp only [whole, second_, ↓reduceIte] at mem
    exact hValue { rd with names := m.names pt.pos ++ rd.names, exprTy := fun e => rd.exprTy (m.written e) } _ _
      measures keys (at_ _ (.inr (.inl ⟨m, rfl⟩))) mem

/-- The call the row at a point makes takes the place whose root the acts of an
edge of the point with a call consume. -/
theorem edge_takes {s0 : Tree} (stands : stmtAt f.body pt.pos = some s0) (h : ed ∈ symEdgesOf prm sp src f pt)
    (called : ed.call = some cl) (cons : Consumes r ed.acts)
    {p : Place} (at_ : RootAt (scopeAt f pt.pos) pt.pos act r p)
    (one : ∀ s, Rowed f pt s0 s → s.prod = "let_stmt" → (among letParts s.kids).length ≤ 1) :
    (listStage? prm src f.name s0.stmt pt.phase = none → ∀ s names, RowedIn f pt s0 s names →
      StatementTakes ⟨prm, src, act, names, p, ends⟩ f.name s) ∧
    ∀ es i second, listStage? prm src f.name s0.stmt pt.phase = some (es, i, second) →
      ∀ e names, ListedIn (scopeAt f pt.pos) pt.pos es i second e names →
        CallTakes ⟨prm, src, act, names, p, ends⟩ f.name e := by
  unfold symEdgesOf at h
  simp only [stands] at h
  refine ⟨fun stage s names rowed => ?_, fun es i second stage e names listed => ?_⟩
  · simp only [stage] at h
    rcases rowed with ⟨zero, moved, rfl, rfl⟩ | ⟨eleven, m, moved, rfl, rfl⟩ | ⟨guard, g, found, expr, rfl, rfl⟩
    · simp only [moved] at h
      rcases stmtEdges_sited (by exact rfl) (fun guard => absurd (zero.symm.trans guard.1) (by decide)) ed h with sited | ⟨kind, _, _, _, e, dc, _, _, _, _, sole, made, _⟩
      rotate_left
      · exact transfer_takes kind sole (tail_transfers (declared_tail made).2.2.2)
      rcases sited.1 cl called with ⟨_, none_⟩ | ⟨_, made⟩
      · rw [none_] at cons
        exact (still_nil cons).elim
      · exact called_takes made rfl rfl rfl (at_ _ (.inl rfl)) (one _ (.inl ⟨zero, moved, rfl⟩)) cons
    · simp only [moved] at h
      split at h
      · rename_i zero
        have zero : pt.phase = 0 := by simpa using zero
        exact absurd (eleven.symm.trans zero) (by decide)
      · split at h
        · obtain ⟨x, hx, eq⟩ := List.mem_map.1 h
          cases hc : x.call with
          | none =>
            simp only [hc] at eq
            subst eq
            cases called
          | some c' =>
            simp only [hc] at eq
            subst eq
            have cons : Consumes r x.acts := cons
            rcases stmtEdges_sited (by exact rfl) (fun guard => Kernel.partMove_not_atomic moved guard.2) x hx with sited | ⟨kind, _, _, _, e, dc, _, _, _, _, sole, made, _⟩
            rotate_left
            · exact transfer_takes kind sole (tail_transfers (declared_tail made).2.2.2)
            rcases sited.1 c' hc with ⟨_, none_⟩ | ⟨_, made⟩
            · rw [none_] at cons
              exact (still_nil cons).elim
            · exact called_takes made rfl rfl rfl (at_ _ (.inr (.inl ⟨m, rfl⟩)))
                (one _ (.inr (.inl ⟨eleven, m, moved, rfl⟩))) cons
        · rename_i other
          exact absurd (beq_iff_eq.2 eleven) other
    · have whole : partMove? (scopeAt f pt.pos) s0.stmt = none := by
        cases moved : partMove? (scopeAt f pt.pos) s0.stmt with
        | none => rfl
        | some m =>
          exact (Kernel.partMove_not_atomic moved ((Formed.partMove_prod moved).trans guard.2)).elim
      simp only [whole] at h
      obtain ⟨g', dc, nm, result, site, info, call, declared, read, _⟩ := stmtEdges_guard guard h
      obtain rfl := Option.some.inj (found.symm.trans (guardCall_facts call).1)
      exact called_takes ⟨dc, ⟨g, guardTest_call expr, declared⟩,
          .inl ⟨fun is => absurd is (by decide), nm, result, site, read⟩⟩
        rfl rfl rfl (at_ _ (.inr (.inr ⟨_, rfl⟩))) (fun is => absurd is (by decide)) cons
  · simp only [stage] at h
    exact listEdges_take rfl rfl h called cons at_ listed

end Edges

end Kernel.DescribeProof.HeldReferences
