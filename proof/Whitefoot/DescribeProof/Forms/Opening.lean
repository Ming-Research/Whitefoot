module

public import Whitefoot.DescribeProof.Forms.AtomicPhases
public import Whitefoot.DescribeProof.Forms.Start
public import Whitefoot.DescribeProof.RootTypes.Edges
public import Whitefoot.SyntaxProof.ReferentOperand

/-!
# The rows that open an atomic statement's state (part L8, #2123)

An atomic statement's first row opens its objects' states, one root per
binding (`atomic_opens`). Every other row opens none
(`symEdges_shut`) and declares only roots that are bindings of their own
(`symEdges_own`). So the places the symbolic code records at a point
(`SrcCode.opens`) are there only at the statement itself (`opens_at`), and none elsewhere (`opens_away`).

Nothing here formalizes a sentence of the specification: it is proof machinery
over the acts `symEdgesOf` gives.
-/

@[expose] public section


namespace Kernel

namespace DescribeProof.Opening

open DescribeProof.Formed

variable {σ : StateSetting}

/-! ## Lists of acts that open no state -/

/-- Whether an act writes a call's effect or gives the state another place's
root. Such a root names an open object, a referent or a constant. -/
def opening : Act σ → Bool
  | .atomic .. | .constant .. => true
  | .declare _ root _ _ => (referentBinding root).isSome
  | a => writesEffect a

/-- A declaration of a binding gives the state a root of its own. -/
theorem opening_binder (x y : String) (pos : SPos) (v ver : String) :
    opening (.declare (σ := σ) y (binderName x pos) v ver) = false := by
  simp [opening, FormsProof.binder_own]

/-- No act of a list gives the state a root of another place or writes an effect. -/
def Closed (acts : List (Act σ)) : Prop := ∀ a ∈ acts, opening a = false

theorem closed_append {xs ys : List (Act σ)} (h : Closed xs) (h' : Closed ys) : Closed (xs ++ ys) :=
  fun a mem => (List.mem_append.1 mem).elim (h a) (h' a)

theorem closed_nil : Closed ([] : List (Act σ)) := fun _ h => by cases h

theorem closed_rootless {acts : List (Act σ)} (h : Rootless acts) : Closed acts := fun a mem => by
  have := h a mem
  cases a <;> first | rfl | exact this | exact absurd this (by simp [rooting])

theorem opens_closed {e : SymEdge σ} (h : Closed e.acts) : e.opens = [] := by
  unfold SymEdge.opens
  refine List.filterMap_eq_nil_iff.2 fun a mem => ?_
  have := h a mem
  cases a <;> first | rfl | exact absurd this (by simp [opening])

theorem mkEdge_closed {f : SourceFn} {pt : SourcePt} {established : List String} {k : Nat} {q : Option Arrival}
    {acts : List (Act σ)} {call : Option (SymCall σ)} {owns : List (String × String)} (h : Closed acts) :
    ∀ e ∈ mkEdge f pt established k q acts call owns, Closed e.acts := by
  intro e he
  unfold mkEdge at he
  obtain ⟨⟨⟨pos, phase⟩, passed⟩, _, he⟩ := List.mem_map.1 he
  have leaves : ∀ l : List String, Closed (l.map (Act.leave (σ := σ))) := by
    intro l a mem
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 mem
    rfl
  cases call with
  | none =>
    subst he
    exact closed_append h (leaves _)
  | some c =>
    subst he
    exact h

theorem call_rootless {rd : ActReads σ} {fuel : Nat} {dc : DeclaredCall σ} {nm : String → String}
    {result site : String} {acts : List (Act σ)} {info : CallInfo σ}
    (h : callInfoOf rd fuel dc nm result site = some (acts, info)) : Rootless acts := by
  suffices Gives (callInfoOf rd fuel dc nm result site) fun x => Rootless x.1 from this _ h
  unfold callInfoOf callInfoBy
  dsimp only
  refine gives_map (Q := fun ys => ∀ y ∈ ys, Rootless y.2.1) (gives_mapM _ fun ⟨n, a⟩ _ => ?_) fun ys hys =>
    rootless_flat fun y hy => hys y hy
  refine gives_bind (gives_any _) fun ty _ => ?_
  refine gives_bind ((walks_rootless rd fuel).atom _ _) fun ⟨_, _⟩ ha => ?_
  exact gives_some ha

theorem start_rootless {caller : String} {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {rd : ActReads σ} {fuel : Nat}
    {e : Tree} {launch : String → String} {result site : String} {acts : List (Act σ)} {info : CallInfo σ}
    (h : startCall prm sp src caller rd fuel e launch result site = some (acts, info)) : Rootless acts := by
  suffices Gives (startCall prm sp src caller rd fuel e launch result site) fun x => Rootless x.1 from this _ h
  unfold startCall
  refine gives_bind (gives_any _) fun ⟨_, _⟩ _ => ?_
  refine gives_bind (gives_any _) fun _ _ => ?_
  dsimp only
  refine gives_bind (Q := fun x => Rootless x.1) (fun x found => call_rootless (info := x.2) found) fun ⟨_, _⟩ h => ?_
  exact gives_bind (gives_any _) fun _ _ => gives_some h

theorem closed_cons {a : Act σ} {acts : List (Act σ)} (h : opening a = false) (rest : Closed acts) :
    Closed (a :: acts) := fun b mem => (List.mem_cons.1 mem).elim (fun e => e ▸ h) (rest b)

theorem closed_map {α : Type _} {l : List α} {g : α → Act σ} (h : ∀ x, opening (g x) = false) : Closed (l.map g) := by
  intro a mem
  obtain ⟨x, _, rfl⟩ := List.mem_map.1 mem
  exact h x

theorem closed_pairs {α : Type _} {l : List α} {g : α → Act σ} (h : ∀ x ∈ l, opening (g x) = false) :
    Closed (l.map g) := by
  intro a mem
  obtain ⟨x, there, rfl⟩ := List.mem_map.1 mem
  exact h x there

theorem closed_flat {α : Type _} {l : List α} {g : α → List (Act σ)} (h : ∀ x ∈ l, Closed (g x)) :
    Closed (l.flatMap g) := by
  intro a mem
  obtain ⟨x, there, mem⟩ := List.mem_flatMap.1 mem
  exact h x there a mem

theorem closed_flatten {l : List (List (Act σ))} (h : ∀ x ∈ l, Closed x) : Closed l.flatten := by
  intro a mem
  obtain ⟨x, there, mem⟩ := List.mem_flatten.1 mem
  exact h x there a mem

theorem closed_take {acts : List (Act σ)} {n : Nat} (h : Closed acts) : Closed (acts.take n) :=
  fun a mem => h a (List.mem_of_mem_take mem)

theorem closed_drop {acts : List (Act σ)} {n : Nat} (h : Closed acts) : Closed (acts.drop n) :=
  fun a mem => h a (List.mem_of_mem_drop mem)

theorem closed_filter {acts : List (Act σ)} {q : Act σ → Bool} (h : Closed acts) : Closed (acts.filter q) :=
  fun a mem => h a (List.mem_filter.1 mem).1

/-- What a value has where the option that gave it gives only such values. -/
theorem gives_use {α : Type _} {o : Option α} {x : α} {Q : α → Prop} (h : o = some x) (all : Gives o Q) : Q x :=
  all x h

theorem closed_parts {α : Type _} {l : List α} {g : α → Option (List (Act σ) × String)}
    {parts : List (List (Act σ) × String)} (h : l.mapM g = some parts) (each : ∀ x ∈ l, Gives (g x) fun y => Closed y.1) :
    Closed (parts.flatMap (·.1)) :=
  closed_flat (gives_use h (gives_mapM l each))

/-! ## The acts of calls, part moves and payloads -/

theorem update_closed {rd : ActReads σ} {fuel : Nat} {dc : DeclaredCall σ} {param : String} {place : Tree} {nm : String → String}
    {result site ver : String} {acts : List (Act σ)} {info : CallInfo σ} {put : Act σ}
    (h : updateActs rd fuel dc param place nm result site ver = some (acts, info, put)) : Closed acts := by
  suffices Gives (updateActs rd fuel dc param place nm result site ver) fun x => Rootless x.1 from closed_rootless (this _ h)
  have each : ∀ (old : String) (as : List (Act σ)) (take : Act σ), Rootless as → rooting take = false →
      Gives (callInfoBy (fun name a => if name == old then some (as ++ [take], old) else atomActs rd name fuel a) dc nm
        result site) fun x => Rootless x.1 := by
    intro old as take has ht
    unfold callInfoBy
    dsimp only
    refine gives_map (Q := fun ys => ∀ y ∈ ys, Rootless y.2.1) (gives_mapM _ fun ⟨n, a⟩ _ => ?_) fun ys hys =>
      rootless_flat fun y hy => hys y hy
    refine gives_bind (gives_any _) fun ty _ => ?_
    refine gives_bind (Q := fun x => Rootless x.1) ?_ fun ⟨_, _⟩ ha => gives_some ha
    split
    · exact gives_some (rootless_append has (rootless_one ht))
    · exact (walks_rootless rd fuel).atom _ _
  unfold updateActs
  refine gives_bind ((walks_rootless rd fuel).place _ _) fun ⟨as, q⟩ has => ?_
  dsimp only
  split <;> first
    | exact gives_none
    | exact gives_bind (Q := fun x => Rootless x.1) (each _ as _ has rfl) fun ⟨_, _⟩ h => gives_some h
    | exact gives_bind (Q := fun x : Act σ × Act σ => rooting x.1 = false) (gives_some rfl) fun ⟨_, _⟩ ht =>
        gives_bind (Q := fun x => Rootless x.1) (each _ as _ has ht) fun ⟨_, _⟩ h => gives_some h

theorem partMove_closed {rd : ActReads σ} {fuel : Nat} {pos : SPos} {m : PartMove} {nm : String → String}
    {acts : List (Act σ)} (h : partMoveActs rd fuel pos m nm = some acts) : Closed acts := by
  suffices Gives (partMoveActs rd fuel pos m nm) Closed from this _ h
  unfold partMoveActs
  refine gives_bind (Q := fun holds => ∀ x ∈ holds, Closed x) (gives_mapM _ fun ⟨x, a⟩ _ => ?_) fun holds each =>
    gives_some (closed_append (closed_flatten each) (closed_map fun _ => rfl))
  dsimp only
  refine gives_bind (gives_any _) fun _ _ => ?_
  exact gives_bind ((walks_rootless rd fuel).atom _ _) fun ⟨_, _⟩ ha =>
    gives_some (closed_append (closed_rootless ha) (closed_cons (opening_binder _ _ _ _ _) closed_nil))

/-- What an arm binds its payloads from holds and drops with acts that open no
state. -/
def HoldsClosed (m : Option (Matched σ)) : Prop := Gives m fun m => Closed m.hold ∧ Closed m.drop

theorem value_holds (x : String) (pos : SPos) (v : String) :
    HoldsClosed (σ := σ) (some (.value (binderName x pos) v)) :=
  gives_some ⟨closed_cons (opening_binder _ _ _ _ _) closed_nil, closed_cons rfl closed_nil⟩

theorem matched_holds (rd : ActReads σ) (refOf : σ.Ty → Option σ.Ty) (fuel : Nat) (x : String) (pos : SPos)
    (v : String) (e : Tree) : HoldsClosed (matchedOf rd refOf fuel (binderName x pos) v e) := by
  have plain : ∀ m : Matched σ, m.hold = [] → m.drop = [] → HoldsClosed (some m) := fun m hh hd =>
    gives_some ⟨hh ▸ closed_nil, hd ▸ closed_nil⟩
  have place : ∀ p : Tree, HoldsClosed ((placeActs rd v fuel p).bind fun (_, q) =>
      match q.root, q.through.or (if (scrutineeThrough? e).isSome then some v else none) with
      | some root, none => some { root := some root, path := q.path }
      | root, some ref => some
        { root, path := q.path, through := some ref, values := !(scrutineeThrough? e).isSome,
          refTy := fun variant field =>
            ((rd.exprTy (dispatchedExpr e)).bind (σ.payloadField · variant field)).bind fun (_, ty) => refOf ty }
      | none, none => none) := by
    intro p
    refine gives_bind (gives_any _) fun ⟨_, q⟩ _ => ?_
    dsimp only
    split
    · exact plain _ rfl rfl
    · exact plain _ rfl rfl
    · exact gives_none
  unfold matchedOf
  dsimp only
  split
  · exact place _
  · split
    · exact place _
    · exact value_holds _ _ _
  · exact value_holds _ _ _

theorem bind_closed {m : Matched σ} {nm : String → String} {blk : SPos} {arm : Tree} {after : List (Act σ)}
    (held : Closed m.hold ∧ Closed m.drop) (h : Closed after) : Gives (bindPayloads m nm blk arm after) Closed := by
  have payload : ∀ name variant field, Gives (m.payload name variant field) fun a => opening a = false := by
    intro name variant field
    unfold Matched.payload
    split
    · exact gives_map (gives_any _) fun _ _ => rfl
    · exact gives_map (gives_any _) fun _ _ => rfl
    · split
      · exact gives_some rfl
      · exact gives_map (gives_any _) fun _ _ => rfl
  unfold bindPayloads
  split
  · refine gives_bind (Q := fun ys => ∀ y ∈ ys, opening y.1 = false ∧ opening y.2 = false)
      (gives_mapM _ fun ⟨_, _⟩ _ => ?one) fun takes each => ?all
    case one => exact gives_bind (payload _ _ _) fun _ ha => gives_some ⟨ha, opening_binder _ _ _ _ _⟩
    case all => exact gives_some (closed_append (closed_append (closed_append (closed_append held.1
        (closed_pairs fun y hy => (each y hy).1)) h) (closed_pairs fun y hy => (each y hy).2)) held.2)
  · exact gives_some h

/-! ## The edges that open no state -/

/-- No edge of a list opens a state. -/
def Shut (es : List (SymEdge σ)) : Prop := ∀ e ∈ es, Closed e.acts

theorem shut_nil : Shut ([] : List (SymEdge σ)) := fun _ h => by cases h

theorem shut_append {xs ys : List (SymEdge σ)} (h : Shut xs) (h' : Shut ys) : Shut (xs ++ ys) :=
  fun e mem => (List.mem_append.1 mem).elim (h e) (h' e)

theorem shut_flat {α : Type _} {l : List α} {g : α → List (SymEdge σ)} (h : ∀ x ∈ l, Shut (g x)) :
    Shut (l.flatMap g) := by
  intro e mem
  obtain ⟨x, there, mem⟩ := List.mem_flatMap.1 mem
  exact h x there e mem

theorem shut_zip {α : Type _} {l : List α} {g : α × Nat → List (SymEdge σ)} (h : ∀ x ∈ l, ∀ k, Shut (g (x, k))) :
    Shut (l.zipIdx.flatMap g) := by
  have all : ∀ (l : List α) (n : Nat), (∀ x ∈ l, ∀ k, Shut (g (x, k))) → Shut ((l.zipIdx n).flatMap g) := by
    intro l
    induction l with
    | nil => intro _ _; exact shut_nil
    | cons x rest ih =>
      intro n h
      simp only [List.zipIdx_cons, List.flatMap_cons]
      exact shut_append (h x List.mem_cons_self n) (ih (n + 1) fun y hy => h y (List.mem_cons_of_mem _ hy))
  exact all l 0 h

theorem shut_map {es : List (SymEdge σ)} {g : SymEdge σ → SymEdge σ} (same : ∀ e, (g e).acts = e.acts) (h : Shut es) :
    Shut (es.map g) := by
  intro e mem
  obtain ⟨e', there, rfl⟩ := List.mem_map.1 mem
  rw [same]
  exact h e' there

theorem is_atomic {s : Tree} (h : (testKind? s).getD s.prod = "atomic_stmt") : s.prod = "atomic_stmt" := by
  unfold testKind? at h
  split at h <;> first
    | (simp at h; done)
    | exact h

variable {f : SourceFn} {pt : SourcePt}

set_option maxHeartbeats 2000000 in
/-- A statement's edges open no state, but where it is an atomic statement at its
first phase. -/
theorem stmtEdges_shut (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (s : Tree) (rd : ActReads σ)
    (fuel : Nat) (away : s.prod = "atomic_stmt" → pt.phase ≠ 0) : Shut (stmtEdges prm sp src f pt s rd fuel) := by
  unfold stmtEdges
  extract_lets nm nm0 next resume edge again expr? callEdgeWith callEdge taken onEdge branches
    armPattern armSteps held armEdges returned outcome outcomeArms succeeded resultTy failure failed
    exitValue ending returning returningCall objectEdge startEdge names list listed b site discarding alone
    form i moved fields apart values tag targets binders guard
  have hEdge : ∀ (k : Nat) q acts call owns, Closed acts → Shut (edge k q acts call owns) :=
    fun _ _ _ _ _ h => mkEdge_closed h
  have hWith : ∀ est (k : Nat) q dc after, Shut (callEdgeWith est k q dc after) := by
    intro est k q dc after
    simp only [callEdgeWith]
    split
    · exact mkEdge_closed (closed_rootless (call_rootless (by assumption)))
    · exact shut_nil
  have hCall : ∀ (k : Nat) q dc after, Shut (callEdge k q dc after) :=
    fun k q dc after => hWith [] k q dc after
  have hBranches : ∀ acts c, Closed acts → Shut (branches acts c) := fun acts c h =>
    shut_append (hEdge _ _ _ _ _ (closed_append h (closed_cons rfl closed_nil)))
      (hEdge _ _ _ _ _ (closed_append h (closed_cons rfl closed_nil)))
  have hSteps : ∀ after v m, Closed after → HoldsClosed m → ∀ y ∈ armSteps after v m, Closed y.1 := by
    intro after v m ha hm
    simp only [armSteps]
    have getD_all : ∀ {o : Option (List (List (Act σ) × List String))}, (Gives o fun ys => ∀ y ∈ ys, Closed y.1) →
        ∀ y ∈ o.getD [], Closed y.1 := by
      intro o h
      cases o with
      | none => exact fun _ no => absurd no List.not_mem_nil
      | some ys => exact h ys rfl
    refine getD_all (gives_bind (gives_any _) fun pats _ => gives_mapM _ fun ⟨a, k⟩ _ => ?_)
    dsimp only
    cases m with
    | none =>
      cases armBinders a with
      | nil => exact gives_some (closed_cons rfl ha)
      | cons _ _ => exact gives_none
    | some m => exact gives_map (bind_closed (hm m rfl) ha) fun _ h => closed_cons rfl h
  have hArms : ∀ acts after v m, Closed acts → Closed after → HoldsClosed m → Shut (armEdges acts after v m) := by
    intro acts after v m h ha hm
    simp only [armEdges]
    exact shut_zip fun ⟨steps, est⟩ there k => mkEdge_closed (closed_append h (hSteps after v m ha hm _ there))
  have hReturned : ∀ x ∈ returned, Closed x.2 := by
    intro x hx
    simp only [returned, List.mem_map, Option.mem_toList] at hx
    obtain ⟨p, _, rfl⟩ := hx
    dsimp only
    split
    · exact closed_map fun _ => rfl
    · exact closed_nil
  have hSucceeded : ∀ v, Closed (succeeded v) := fun v => closed_flat fun x _ =>
    closed_cons rfl (closed_cons (opening_binder _ _ _ _ _) (closed_cons rfl
      (closed_cons (opening_binder _ _ _ _ _) (closed_cons rfl closed_nil))))
  have hFailed : ∀ v, Closed (failed v) := by
    intro v
    simp only [failed]
    refine closed_cons rfl ?_
    cases failure with
    | none => exact closed_nil
    | some p =>
      obtain ⟨ty, k⟩ := p
      exact closed_cons (opening_binder _ _ _ _ _) (closed_cons rfl (closed_cons rfl (closed_cons rfl closed_nil)))
  have hEnding : ∀ (k : Nat) acts call, Closed acts → Shut (ending k acts call) := by
    intro k acts call h e he
    simp only [ending] at he
    obtain ⟨x, _, rfl⟩ := List.mem_map.1 he
    exact h
  have hReturning : ∀ (k : Nat) acts, Closed acts → Shut (returning k acts) := by
    intro k acts h
    simp only [returning]
    split
    · exact hEnding _ _ _ h
    · exact shut_flat fun x hx => hEdge _ _ _ _ _ (closed_append h (hReturned x hx))
  have hReturningCall : ∀ (k : Nat) dc after, Shut (returningCall k dc after) := by
    intro k dc after
    simp only [returningCall]
    split
    · split
      · exact hEnding _ _ _ (closed_rootless (call_rootless (by assumption)))
      · exact shut_nil
    · exact shut_flat fun x _ => hCall _ _ _ _
  have hObject : ∀ q e name holder after, Closed after → Shut (objectEdge q e name holder after) := by
    intro q e name holder after h
    simp only [objectEdge]
    split
    · split
      · exact shut_map (fun _ => rfl) (hEdge _ _ _ _ _ (closed_append (closed_append
          (closed_rootless (atom_rootless (by assumption))) (closed_cons rfl closed_nil)) h))
      · exact shut_nil
    · exact shut_nil
  have hStart : ∀ q e, Shut (startEdge q e) := by
    intro q e
    simp only [startEdge]
    split
    · exact shut_map (fun _ => rfl) (hEdge _ _ _ _ _ (closed_rootless (start_rootless (by assumption))))
    · exact shut_nil
  have hApart : ∀ es, apart = some es → Shut es := by
    intro es h
    simp only [apart] at h
    split at h
    · cases h
      split
      · split
        · refine hEdge _ _ _ _ _ (closed_append (closed_append (closed_append
            (closed_rootless (place_rootless (by assumption))) ?_) ?_) ?_)
          · refine closed_append (xs := [_])
              (closed_rootless (rootless_one (reading_rootless _ _ _ (by assumption)))) (closed_pairs
                (gives_use (Q := fun ys : List (Act σ × Act σ) => ∀ y ∈ ys, opening y.1 = false) (by assumption) ?_))
            refine gives_mapM (P := fun y : Act σ × Act σ => opening y.1 = false) _ ?_
            rintro ⟨_, _⟩ _
            try dsimp only
            split <;> first | exact gives_some rfl | exact gives_none
          · refine gives_use (Q := Closed (σ := σ)) (by assumption) ?_
            repeat' first
              | exact gives_none
              | exact gives_some closed_nil
              | exact gives_some (closed_cons rfl closed_nil)
              | split
          · refine closed_pairs (gives_use (Q := fun ys : List (Act σ × Act σ) => ∀ y ∈ ys, opening y.2 = false)
              (by assumption) ?_)
            refine gives_mapM (P := fun y : Act σ × Act σ => opening y.2 = false) _ ?_
            rintro ⟨_, _⟩ _
            try dsimp only
            split <;> first | exact gives_some (opening_binder _ _ _ _ _) | exact gives_none
        · exact shut_nil
      · exact shut_nil
    · cases h
  have hListed : ∀ acts, listed = some acts → Closed acts := by
    intro acts made
    simp only [listed] at made
    obtain ⟨_, _, made⟩ := Option.bind_eq_some_iff.1 made
    obtain ⟨_, _, made⟩ := Option.bind_eq_some_iff.1 made
    obtain ⟨_, made⟩ := RootTypes.guarded made
    cases made
    refine closed_cons (opening_binder _ _ _ _ _) (closed_append ?_ (closed_cons rfl closed_nil))
    exact closed_flat fun ⟨_, _⟩ _ => closed_cons rfl (closed_cons (opening_binder _ _ _ _ _) closed_nil)
  clear_value callEdgeWith callEdge onEdge branches armSteps armEdges ending returning returningCall objectEdge
    startEdge edge apart site listed discarding alone succeeded failed returned
  by_cases leaving : leavePhase 0 ≤ pt.phase
  · rw [ite_eq_left leaving]
    exact hEdge _ _ _ _ _ closed_nil
  rw [ite_eq_right leaving]
  clear leaving
  generalize dispatched : (testKind? s).getD s.prod = d
  generalize at_ : pt.phase = phase
  split
  -- Each branch is a few matches around edges of the shapes above.
  all_goals
    repeat' first
      | with_reducible exact shut_nil
      | with_reducible exact closed_nil
      | exact absurd at_ (away (is_atomic dispatched))
      | with_reducible exact hWith _ _ _ _ _
      | with_reducible exact hCall _ _ _ _
      | with_reducible exact hStart _ _
      | with_reducible exact hReturningCall _ _ _
      | with_reducible exact hApart _ rfl
      | with_reducible exact hApart _ (by assumption)
      | with_reducible exact hListed _ rfl
      | with_reducible exact hSucceeded _
      | with_reducible exact hFailed _
      | with_reducible exact closed_rootless (expr_rootless (by assumption))
      | with_reducible exact closed_rootless (atom_rootless (by assumption))
      | with_reducible exact closed_rootless (target_rootless (by assumption))
      | with_reducible exact update_closed (by assumption)
      | exact matched_holds _ _ _ _ _ _ _
      | exact value_holds _ _ _
      | with_reducible refine hBranches _ _ ?_
      | with_reducible refine hArms _ _ _ _ ?_ ?_ ?_
      | with_reducible refine hEnding _ _ _ ?_
      | with_reducible refine hReturning _ _ ?_
      | with_reducible refine hObject _ _ _ _ _ ?_
      | with_reducible refine hEdge _ _ _ _ _ ?_
      | with_reducible refine shut_append ?_ ?_
      | with_reducible refine closed_append ?_ ?_
      | with_reducible refine closed_take ?_
      | with_reducible refine closed_filter ?_
      | with_reducible refine closed_drop ?_
      | exact shut_zip fun ⟨_, _⟩ _ _ => hWith _ _ _ _ _
      | (refine closed_parts (by assumption) ?_
         rintro ⟨_, _⟩ _ ⟨_, _⟩ found
         exact closed_rootless (expr_rootless found))
      | exact closed_map fun _ => rfl
      | refine closed_cons (opening_binder _ _ _ _ _) ?_
      | refine closed_cons rfl ?_
      | split
      | (dsimp only)

theorem listEdges_shut (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (rd : ActReads σ)
    (fuel : Nat) (es : List Tree) (i : Nat) (second : Bool) :
    Shut (listEdges prm sp src f pt rd fuel es i second) := by
  unfold listEdges
  extract_lets nm value
  have hValue : ∀ rd e leaves, Closed leaves → Shut (value rd e leaves) := by
    intro rd e leaves h
    simp only [value]
    split
    · split
      · exact mkEdge_closed (closed_rootless (call_rootless (by assumption)))
      · exact shut_nil
    · split
      · exact shut_map (fun _ => rfl) (mkEdge_closed (closed_append (closed_append
          (closed_rootless (atom_rootless (by assumption))) (closed_cons rfl closed_nil)) h))
      · exact shut_nil
    · exact shut_nil
    · split
      · exact mkEdge_closed (closed_append (closed_rootless (expr_rootless (by assumption))) h)
      · exact shut_nil
  split
  · exact shut_nil
  · dsimp only [listedItem, ListedItem.resume]
    split
    · exact hValue _ _ _ closed_nil
    · split
      · exact hValue _ _ _ (closed_map fun _ => rfl)
      · split
        · exact mkEdge_closed (partMove_closed (by assumption))
        · exact shut_nil

/-- The acts of a point's edges open no state, but where the point is an atomic
statement's first. -/
theorem symEdges_shut (prm : RowParams) (sp : SourceStateParams σ) (src : Source)
    (away : prodAt f.body pt.pos = some "atomic_stmt" → pt.phase ≠ 0) : Shut (symEdgesOf prm sp src f pt) := by
  unfold symEdgesOf
  split
  · exact shut_nil
  · rename_i s0 at'
    dsimp only
    have prod : prodAt f.body pt.pos = some s0.stmt.prod := by simp [prodAt, at']
    split
    · exact listEdges_shut _ _ _ _ _ _ _ _
    · split
      · exact stmtEdges_shut _ _ _ _ _ _ fun kind => away (prod.trans (congrArg some kind))
      · rename_i m moved
        have plain : m.stmt.prod ≠ "atomic_stmt" := fun kind => by
          have moved := statementMove_some moved
          rw [whole_atomic ((partMove_prod moved).symm.trans kind)] at moved
          cases moved
        split
        · split
          · intro e he
            obtain rfl := List.mem_singleton.1 he
            exact partMove_closed (by assumption)
          · exact shut_nil
        · split
          · intro e he
            obtain ⟨e0, mem, rfl⟩ := List.mem_map.1 he
            have inner := stmtEdges_shut (f := f) (pt := { pt with phase := 0 }) prm sp src m.stmt _ _
              (fun kind => absurd kind plain) e0 mem
            split
            · exact inner
            · exact closed_append inner (closed_map fun _ => rfl)
          · exact stmtEdges_shut _ _ _ _ _ _ fun kind => absurd kind plain

/-- A root an edge's acts declare is a binding of its own, but where the point is
an atomic statement's first. -/
theorem symEdges_own (prm : RowParams) (sp : SourceStateParams σ) (src : Source)
    (away : prodAt f.body pt.pos = some "atomic_stmt" → pt.phase ≠ 0) {e : SymEdge σ}
    (edge : e ∈ symEdgesOf prm sp src f pt) {x root v ver : String} (act : Act.declare x root v ver ∈ e.acts) :
    referentBinding root = none := by
  have own : (referentBinding root).isSome = false := symEdges_shut prm sp src away e edge _ act
  simpa using own

/-! ## The edge that opens one -/

/-- The roots a list of acts gives the state of an atomic statement, each with its
statement's binding. -/
def opensOf (acts : List (Act σ)) : List (String × String) :=
  acts.filterMap fun
    | .atomic root _ _ _ => (referentBinding root).map (root, ·)
    | _ => none

theorem opensOf_closed {acts : List (Act σ)} (h : Closed acts) : opensOf acts = [] := by
  unfold opensOf
  refine List.filterMap_eq_nil_iff.2 fun a mem => ?_
  have := h a mem
  cases a <;> first | rfl | exact absurd this (by simp [opening])

theorem opensOf_append (xs ys : List (Act σ)) : opensOf (xs ++ ys) = opensOf xs ++ opensOf ys :=
  List.filterMap_append

theorem mkEdge_opens {established : List String} {k : Nat} {q : Option Arrival} {acts : List (Act σ)}
    {owns : List (String × String)} :
    ∀ e ∈ mkEdge f pt established k q acts none owns, e.opens = opensOf acts ∧ e.exit = none := by
  intro e he
  unfold mkEdge at he
  obtain ⟨⟨⟨pos, phase⟩, passed⟩, _, rfl⟩ := List.mem_map.1 he
  refine ⟨?_, rfl⟩
  show opensOf (acts ++ _) = _
  rw [opensOf_append, opensOf_closed (closed_map fun _ => rfl), List.append_nil]

/-- The pair a position's atomic statement opens, whose binding is `x`: the root of
the state the statement works on, with the binding's own. -/
def openedAt (c : SPos) (x : String) : String × String :=
  (referentName (binderName x (c ++ [0])), binderName x (c ++ [0]))

/-- Each target contributes its state root and the binding that names it. -/
theorem binds_open {sp : SourceStateParams σ} {rd : ActReads σ} {tag : Nat → String → String} :
    ∀ (l : List ((Tree × String × String) × Nat)) {acts : List (Act σ)}, stateBinds sp rd tag l = some acts →
      opensOf acts = (l.map Prod.fst).map fun y => (referentName y.2.2, y.2.2)
  | [], _, h => by
    rw [stateBinds] at h
    obtain rfl := Option.some.inj h
    rfl
  | ((target, x, binder), i) :: rest, _, h => by
    rw [stateBinds] at h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
    dsimp only at h
    obtain ⟨more, hr, h⟩ := Option.bind_eq_some_iff.1 h
    obtain rfl := Option.some.inj h
    rw [opensOf_append, binds_open rest hr]
    simp [opensOf, referentBinding_referentName]

theorem stmtEdges_opens {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {s : Tree} {rd : ActReads σ}
    {fuel : Nat} (phase : pt.phase = 0) (kind : s.prod = "atomic_stmt") :
    ∀ e ∈ stmtEdges prm sp src f pt s rd fuel,
      e.opens = (atomicTargets s).map (fun t => openedAt pt.pos t.1) ∧ e.exit = none := by
  obtain ⟨name, pos, ph, caller⟩ := pt
  dsimp only at phase ⊢
  subst phase
  have test : testKind? s = none := by simp [testKind?, valueForm?, kind]
  intro e he
  simp only [stmtEdges, early0, test, kind, Option.getD_none, ↓reduceIte] at he
  split at he
  · rename_i b bs handles binds gs entry _ read made guard_ _
    obtain ⟨opens, exit⟩ := mkEdge_opens e he
    have closed : Closed gs := by
      refine gives_use (Q := Closed) guard_ ?_
      split
      · exact gives_map (Q := fun x => Closed x.1) (fun ⟨_, _⟩ found => closed_rootless (expr_rootless found))
          fun ⟨_, _⟩ h => closed_append h (closed_cons rfl closed_nil)
      · exact gives_some closed_nil
    refine ⟨?_, exit⟩
    rw [opens, opensOf_append, opensOf_append, opensOf_closed (closed_rootless (RootTypes.reads_rootless _ read)),
      List.nil_append, opensOf_closed closed, List.append_nil, binds_open _ made, List.zipIdx_map_fst,
      atomicBindings, List.zip_map', List.map_map]
    rfl
  · cases he

/-- The first edge opens one root per binding in source order. -/
theorem atomic_opens {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {s0 : Tree}
    (stands : stmtAt f.body pt.pos = some s0) (phase : pt.phase = 0) (kind : s0.stmt.prod = "atomic_stmt") :
    ∀ e ∈ symEdgesOf prm sp src f pt,
      e.opens = ((atomicTargets s0.stmt).map fun t => openedAt pt.pos t.1) ∧ e.exit = none := by
  intro e he
  have listed : listStage? prm src f.name s0.stmt pt.phase = none := by simp [listStage_eq, kind]
  simp only [symEdgesOf, stands, listed, statementMove_none (whole_atomic kind)] at he
  exact stmtEdges_opens phase kind e he

/-- An atomic statement has no edge at the phase after a part move, since it moves
none. -/
theorem no_second {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {s0 : Tree}
    (stands : stmtAt f.body pt.pos = some s0) (kind : s0.stmt.prod = "atomic_stmt") (phase : pt.phase = 11) :
    symEdgesOf prm sp src f pt = [] := by
  obtain ⟨name, pos, ph, caller⟩ := pt
  dsimp only at stands phase
  have listed : listStage? prm src f.name s0.stmt ph = none := by simp [listStage_eq, kind]
  have test : testKind? s0.stmt = none := by simp [testKind?, valueForm?, kind]
  have early : (leavePhase 0 ≤ ph) = False := by
    rw [phase]
    exact eq_false (by decide)
  simp only [symEdgesOf, stands, listed, statementMove_none (whole_atomic kind), stmtEdges, early, test, Option.getD_none, ↓reduceIte]
  split <;> first
    | rfl
    | (exact absurd phase (by decide))
    | (exact absurd (kind.symm.trans (by assumption)) (by decide))
    | (simp only [kind] at *; contradiction)
    | (simp_all; done)

/-! ## What the code records at a point -/

section Code

variable {R : Reader} {src : SourceProgram}

theorem mem_of_lookup {α β : Type} [BEq α] [LawfulBEq α] {k : α} {b : β} : ∀ {l : List (α × β)},
    l.lookup k = some b → (k, b) ∈ l
  | [], h => by cases h
  | (a, c) :: l, h => by
    rw [List.lookup_cons] at h
    split at h
    · rename_i same
      rw [eq_of_beq same]
      cases h
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_of_lookup h)

/-- A function of a source's symbolic code is built with some settled
headers. -/
theorem part_opened (R : Reader) (src : SourceProgram) (reads : R.Reads src) {f : SourceFn}
    (hf : f ∈ (R.source src).fns) :
    (partOf R src f).opened = (liveEdges (R.params src) (R.stateParams src) (R.source src) f).filterMap
        (fun e => if e.opens.isEmpty then none else some (e.src, e.opens)) ∧
      (partOf R src f).joins = ((fnJoined (R.params src) (R.stateParams src) (R.source src) f).filterMap (·.2.2)).map
        fun (q, j, _) => (q, j) := by
  obtain ⟨sig, entry, _⟩ := reads.entry f hf
  have built : ∀ settled : List (SPt × HeaderInfo),
      (buildFn (R.params src) (R.stateParams src) (R.source src) f settled).opened =
        (liveEdges (R.params src) (R.stateParams src) (R.source src) f).filterMap
          (fun e => if e.opens.isEmpty then none else some (e.src, e.opens)) ∧
      (buildFn (R.params src) (R.stateParams src) (R.source src) f settled).joins =
        ((fnJoined (R.params src) (R.stateParams src) (R.source src) f).filterMap (·.2.2)).map
          fun (q, j, _) => (q, j) := by
    intro settled
    unfold buildFn
    rw [entry]
    exact ⟨rfl, rfl⟩
  unfold partOf settledFn
  dsimp only
  split
  · exact built []
  · split
    · exact built _
    · exact built []

theorem symbolic_opened : (R.symbolic src).opened = (R.source src).fns.flatMap fun f => (partOf R src f).opened := by
  change ((R.source src).fns.map (partOf R src)).flatMap (·.opened) = _
  rw [List.flatMap_map]

/-- What the code records at a point comes from an edge of the point. -/
theorem opened_edge (reads : R.Reads src) {p : SourcePt} {ps : List (String × String)}
    (h : (p, ps) ∈ (R.symbolic src).opened) (hf : f ∈ (R.source src).fns) (named : p.fn = f.name) :
    ∃ e ∈ symEdgesOf (R.params src) (R.stateParams src) (R.source src) f p, e.opens = ps := by
  rw [symbolic_opened] at h
  obtain ⟨g, hg, h⟩ := List.mem_flatMap.1 h
  rw [(part_opened R src reads hg).1] at h
  obtain ⟨e, he, eq⟩ := List.mem_filterMap.1 h
  have he := (List.mem_filter.1 he).1
  rw [fnEdges_eq] at he
  obtain ⟨he, gfn, _, _⟩ := edge_at _ _ _ g (List.mem_filter.1 he).1
  split at eq
  · cases eq
  · have eq := Option.some.inj eq
    have at_ : e.src = p := congrArg Prod.fst eq
    rw [at_] at he gfn
    obtain rfl : f = g := same_of_nodup_map reads.functionKeys f hf g hg (named.symm.trans gfn)
    exact ⟨e, he, congrArg Prod.snd eq⟩

/-- The code records nothing at a point that is not an atomic statement's first. -/
theorem opens_away (reads : R.Reads src) {p : SourcePt} (hf : f ∈ (R.source src).fns) (named : p.fn = f.name)
    (away : prodAt f.body p.pos = some "atomic_stmt" → p.phase ≠ 0) : (R.symbolic src).opens p = [] := by
  unfold SrcCode.opens
  cases found : (R.symbolic src).opened.lookup p with
  | none => rfl
  | some ps =>
    obtain ⟨e, he, rfl⟩ := opened_edge reads (mem_of_lookup found) hf named
    exact opens_closed (symEdges_shut _ _ _ away e he)

/-- At a point the program reaches that is an atomic statement's first the code
records all the roots the statement opens. -/
theorem opens_at (accepts : R.Accepts src) (reads : R.Reads src) {p : SourcePt} (caller : p.caller = none)
    {st : State (R.setting src)} (state : R.stateAt src (SPt.of p) = some st) (hf : f ∈ (R.source src).fns)
    (named : p.fn = f.name) {s0 : Tree} (stands : stmtAt f.body p.pos = some s0) (phase : p.phase = 0)
    (kind : s0.stmt.prod = "atomic_stmt") :
    (R.symbolic src).opens p = ((atomicTargets s0.stmt).map fun t => openedAt p.pos t.1) := by
  obtain ⟨g, hg, gfn, s1, stands1, edge⟩ := point_edge accepts reads caller state
  obtain rfl : f = g := same_of_nodup_map reads.functionKeys f hf g hg (named.symm.trans gfn)
  obtain rfl : s0 = s1 := Option.some.inj (stands.symm.trans stands1)
  obtain ⟨e, live, at_⟩ := edge
  have mem : e ∈ symEdgesOf (R.params src) (R.stateParams src) (R.source src) f p := by
    have : e ∈ (fnPoints f).flatMap (symEdgesOf (R.params src) (R.stateParams src) (R.source src) f) := by
      rcases live with live | live <;>
        · have mem := (List.mem_filter.1 live).1
          rw [fnEdges_eq] at mem
          exact (List.mem_filter.1 mem).1
    exact at_ ▸ (edge_at _ _ _ f this).1
  obtain ⟨opens, exit⟩ := atomic_opens stands phase kind e mem
  have live : e ∈ liveEdges (R.params src) (R.stateParams src) (R.source src) f := by
    refine live.elim id fun ends => ?_
    have mem := (List.mem_filter.1 ends).1
    rw [fnEdges_eq] at mem
    have := (List.mem_filter.1 mem).2
    simp [exit] at this
  rw [← opens]
  by_cases empty : e.opens = []
  · rw [empty]
    unfold SrcCode.opens
    cases found : (R.symbolic src).opened.lookup p with
    | none => rfl
    | some ps =>
      obtain ⟨e', he', rfl⟩ := opened_edge reads (mem_of_lookup found) hf named
      exact (atomic_opens stands phase kind e' he').1.trans (opens.symm.trans empty)
  have listed : (p, e.opens) ∈ (R.symbolic src).opened := by
    rw [symbolic_opened]
    refine List.mem_flatMap.2 ⟨f, hf, ?_⟩
    rw [(part_opened R src reads hf).1]
    refine List.mem_filterMap.2 ⟨e, live, ?_⟩
    cases he : e.opens with
    | nil => exact absurd he empty
    | cons => simp [at_]
  unfold SrcCode.opens
  cases found : (R.symbolic src).opened.lookup p with
  | none =>
    exfalso
    have absent : ∀ (l : List (SourcePt × List (String × String))) (ps : List (String × String)), (p, ps) ∈ l →
        l.lookup p ≠ none := by
      intro l
      induction l with
      | nil => exact fun _ no => absurd no List.not_mem_nil
      | cons y l ih =>
        obtain ⟨a, b⟩ := y
        intro ps there none_
        rw [List.lookup_cons] at none_
        split at none_
        · cases none_
        · rename_i other
          rcases List.mem_cons.1 there with same | there
          · rw [(Prod.mk.inj same).1, beq_self_eq_true] at other
            cases other
          · exact ih ps there none_
    exact absent _ _ listed found
  | some ps =>
    obtain ⟨e', he', rfl⟩ := opened_edge reads (mem_of_lookup found) hf named
    exact (atomic_opens stands phase kind e' he').1.trans opens.symm

end Code

end DescribeProof.Opening

end Kernel
