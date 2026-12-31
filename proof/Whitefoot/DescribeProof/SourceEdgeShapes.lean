module

public import Whitefoot.StateProof.PointedNames
public import Whitefoot.DescribeProof.EdgeMeasures
public import Whitefoot.DescribeProof.RootTypes.Edges

/-! # Shapes of the acts before and after a source call

Follow the source constructors, including the acts that move to a
continuation when a call is present. The expression cases use the
same induction that establishes root preservation. Each operation is
named by the program point of its edge (`Shaped`).
-/

@[expose] public section


namespace Kernel.StateProof.SourceEdges
open DescribeProof.Formed
variable {σ : StateSetting} {f : SourceFn} {pt : SourcePt}

/-- An act of the shape a source edge gives it, an operation named by the
point it stands at. -/
def Shaped : Act σ → Prop
  | .row name _ _ _ => Pointed name
  | act => EdgeShape act

theorem Shaped.edge {act : Act σ} (h : Shaped act) : EdgeShape act := by
  cases act <;> first | exact h | exact rfl

def Batch (acts : List (Act σ)) : Prop := ∀ a ∈ acts, Shaped a

/-- Whether an act is none of an evaluation's, or an operation. -/
def operates : Act σ → Bool
  | .row .. => true
  | act => outsideEvaluation act

/-- The acts are an evaluation without an operation, as that of an operand. -/
def Rowless (acts : List (Act σ)) : Prop := ∀ a ∈ acts, operates a = false

theorem of_rowless {acts : List (Act σ)} (h : Rowless acts) : Batch acts := by
  intro a ha
  have eq := h a ha
  have out : outsideEvaluation a = false := by
    cases a <;> first | exact eq | cases eq
  have shape := (Bool.or_eq_false_iff.mp out).2
  rw [Bool.not_eq_false'] at shape
  cases a <;> first
    | exact shape
    | (cases shape; done)
    | (cases eq; done)

theorem rowless_append {xs ys : List (Act σ)} (h : Rowless xs) (h' : Rowless ys) : Rowless (xs ++ ys) :=
  fun a mem => (List.mem_append.1 mem).elim (h a) (h' a)

theorem rowless_one {a : Act σ} (h : operates a = false) : Rowless [a] := fun b mem => by
  rw [List.mem_singleton] at mem
  rw [mem, h]

theorem rowless_flat {α : Type _} {l : List α} {f : α → List (Act σ)} (h : ∀ x ∈ l, Rowless (f x)) :
    Rowless (l.flatMap f) := by
  intro a mem
  obtain ⟨x, hx, mem⟩ := List.mem_flatMap.1 mem
  exact h x hx a mem

theorem argument_rowless {acts : List (Act σ)} (h : ArgumentActs acts) : Rowless acts := fun a mem => by
  have is := h a mem
  unfold argumentAct at is
  split at is <;> first | rfl | cases is

theorem gives_atom (rd : ActReads σ) (fuel : Nat) (name : String) (a : Tree) :
    Gives (atomActs rd name fuel a) fun x => Rowless x.1 :=
  fun x made => argument_rowless ((argument_walks rd fuel).atom name a x made)

theorem gives_place (rd : ActReads σ) (fuel : Nat) (name : String) (p : Tree) :
    Gives (placeActs rd name fuel p) fun x => Rowless x.1 :=
  fun x made => argument_rowless ((argument_walks rd fuel).place name p x made)

theorem atom_rowless {rd : ActReads σ} {fuel : Nat} {name x : String} {a : Tree} {acts : List (Act σ)}
    (h : atomActs rd name fuel a = some (acts, x)) : Rowless acts := gives_atom rd fuel name a _ h

theorem place_rowless {rd : ActReads σ} {fuel : Nat} {name : String} {p : Tree} {acts : List (Act σ)} {q : PlaceAt}
    (h : placeActs rd name fuel p = some (acts, q)) : Rowless acts := gives_place rd fuel name p _ h

theorem reading_rowless (q : PlaceAt) (name : String) :
    Gives (q.reading (σ := σ) name) fun a => operates a = false := by
  unfold PlaceAt.reading
  split
  · exact gives_some rfl
  · exact gives_map (gives_any _) fun _ _ => rfl

theorem writing_rowless (q : PlaceAt) (v ver : String) :
    Gives (q.writing (σ := σ) v ver) fun a => operates a = false := by
  unfold PlaceAt.writing
  split
  · exact gives_some rfl
  · exact gives_map (gives_any _) fun _ _ => rfl

theorem target_rowless {rd : ActReads σ} {fuel : Nat} {name v : String} {p : Tree} {acts : List (Act σ)}
    (h : targetActs rd fuel name v p = some acts) : Rowless acts := by
  suffices Gives (targetActs rd fuel name v p) Rowless from this _ h
  unfold targetActs
  refine gives_bind (gives_place rd fuel _ _) fun ⟨_, _⟩ h => ?_
  exact gives_bind (writing_rowless _ v name) fun _ h' => gives_some (rowless_append h (rowless_one h'))

def After : Option (SymCall σ) → Prop
  | none => True
  | some c => Batch c.after

def Edges (es : List (SymEdge σ)) : Prop := ∀ e ∈ es, Batch e.acts ∧ After e.call

theorem batch_append {xs ys : List (Act σ)} (h : Batch xs) (h' : Batch ys) : Batch (xs ++ ys) :=
  fun a mem => (List.mem_append.1 mem).elim (h a) (h' a)

theorem batch_nil : Batch ([] : List (Act σ)) := fun _ h => by cases h

theorem mkEdge_batch {f : SourceFn} {pt : SourcePt} {established : List String} {k : Nat} {q : Option Arrival}
    {acts : List (Act σ)} {call : Option (SymCall σ)} {owns : List (String × String)} (h : Batch acts) (post : After call) :
    Edges (mkEdge f pt established k q acts call owns) := by
  intro e he
  unfold mkEdge at he
  obtain ⟨⟨⟨pos, phase⟩, passed⟩, _, he⟩ := List.mem_map.1 he
  have leaves : ∀ l : List String, Batch (l.map (Act.leave (σ := σ))) := by
    intro l a mem
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 mem
    rfl
  cases call with
  | none =>
    subst he
    exact ⟨batch_append h (leaves _),trivial⟩
  | some c =>
    subst he
    exact ⟨h,batch_append post (leaves _)⟩

theorem call_rowless {rd : ActReads σ} {fuel : Nat} {dc : DeclaredCall σ} {nm : String → String}
    {result site : String} {acts : List (Act σ)} {info : CallInfo σ}
    (h : callInfoOf rd fuel dc nm result site = some (acts, info)) : Rowless acts := by
  suffices Gives (callInfoOf rd fuel dc nm result site) fun x => Rowless x.1 from this _ h
  unfold callInfoOf callInfoBy
  dsimp only
  refine gives_map (Q := fun ys => ∀ y ∈ ys, Rowless y.2.1) (gives_mapM _ fun ⟨n, a⟩ _ => ?_) fun ys hys =>
    rowless_flat fun y hy => hys y hy
  refine gives_bind (gives_any _) fun ty _ => ?_
  refine gives_bind (gives_atom rd fuel _ _) fun ⟨_, _⟩ ha => ?_
  exact gives_some ha

theorem start_rowless {caller : String} {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {rd : ActReads σ} {fuel : Nat}
    {e : Tree} {launch : String → String} {result site : String} {acts : List (Act σ)} {info : CallInfo σ}
    (h : startCall prm sp src caller rd fuel e launch result site = some (acts, info)) : Rowless acts := by
  suffices Gives (startCall prm sp src caller rd fuel e launch result site) fun x => Rowless x.1 from this _ h
  unfold startCall
  refine gives_bind (gives_any _) fun ⟨_, _⟩ _ => ?_
  refine gives_bind (gives_any _) fun _ _ => ?_
  dsimp only
  refine gives_bind (Q := fun x => Rowless x.1) (fun x found => call_rowless (info := x.2) found) fun ⟨_, _⟩ h => ?_
  exact gives_bind (gives_any _) fun _ _ => gives_some h

theorem batch_cons {a : Act σ} {acts : List (Act σ)} (h : Shaped a) (rest : Batch acts) :
    Batch (a :: acts) := fun b mem => (List.mem_cons.1 mem).elim (fun e => e ▸ h) (rest b)

theorem batch_map {α : Type _} {l : List α} {g : α → Act σ} (h : ∀ x, Shaped (g x)) : Batch (l.map g) := by
  intro a mem
  obtain ⟨x, _, rfl⟩ := List.mem_map.1 mem
  exact h x

theorem batch_pairs {α : Type _} {l : List α} {g : α → Act σ} (h : ∀ x ∈ l, Shaped (g x)) :
    Batch (l.map g) := by
  intro a mem
  obtain ⟨x, there, rfl⟩ := List.mem_map.1 mem
  exact h x there

theorem batch_flat {α : Type _} {l : List α} {g : α → List (Act σ)} (h : ∀ x ∈ l, Batch (g x)) :
    Batch (l.flatMap g) := by
  intro a mem
  obtain ⟨x, there, mem⟩ := List.mem_flatMap.1 mem
  exact h x there a mem

theorem batch_flatten {l : List (List (Act σ))} (h : ∀ x ∈ l, Batch x) : Batch l.flatten := by
  intro a mem
  obtain ⟨x, there, mem⟩ := List.mem_flatten.1 mem
  exact h x there a mem

theorem batch_take {acts : List (Act σ)} {n : Nat} (h : Batch acts) : Batch (acts.take n) :=
  fun a mem => h a (List.mem_of_mem_take mem)

theorem batch_drop {acts : List (Act σ)} {n : Nat} (h : Batch acts) : Batch (acts.drop n) :=
  fun a mem => h a (List.mem_of_mem_drop mem)

theorem batch_filter {acts : List (Act σ)} {q : Act σ → Bool} (h : Batch acts) : Batch (acts.filter q) :=
  fun a mem => h a (List.mem_filter.1 mem).1

/-- What a value has where the option that gave it gives only such values. -/
theorem gives_use {α : Type _} {o : Option α} {x : α} {Q : α → Prop} (h : o = some x) (all : Gives o Q) : Q x :=
  all x h

theorem batch_parts {α : Type _} {l : List α} {g : α → Option (List (Act σ) × String)}
    {parts : List (List (Act σ) × String)} (h : l.mapM g = some parts) (each : ∀ x ∈ l, Gives (g x) fun y => Batch y.1) :
    Batch (parts.flatMap (·.1)) :=
  batch_flat (gives_use h (gives_mapM l each))

theorem reading_shape {q : PlaceAt} {name : String} {act : Act σ} (h : q.reading name = some act) : Shaped act := by
  unfold PlaceAt.reading at h
  split at h
  · cases h
    rfl
  · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 h
    rfl

/-! ## The acts of calls, part moves and payloads -/

theorem update_batch {rd : ActReads σ} {fuel : Nat} {dc : DeclaredCall σ} {param : String} {place : Tree} {nm : String → String}
    {result site ver : String} {acts : List (Act σ)} {info : CallInfo σ} {put : Act σ}
    (h : updateActs rd fuel dc param place nm result site ver = some (acts, info, put)) : Batch acts := by
  suffices Gives (updateActs rd fuel dc param place nm result site ver) fun x => Rowless x.1 from of_rowless (this _ h)
  have each : ∀ (old : String) (as : List (Act σ)) (take : Act σ), Rowless as → operates take = false →
      Gives (callInfoBy (fun name a => if name == old then some (as ++ [take], old) else atomActs rd name fuel a) dc nm
        result site) fun x => Rowless x.1 := by
    intro old as take has ht
    unfold callInfoBy
    dsimp only
    refine gives_map (Q := fun ys => ∀ y ∈ ys, Rowless y.2.1) (gives_mapM _ fun ⟨n, a⟩ _ => ?_) fun ys hys =>
      rowless_flat fun y hy => hys y hy
    refine gives_bind (gives_any _) fun ty _ => ?_
    refine gives_bind (Q := fun x => Rowless x.1) ?_ fun ⟨_, _⟩ ha => gives_some ha
    split
    · exact gives_some (rowless_append has (rowless_one ht))
    · exact gives_atom rd fuel _ _
  unfold updateActs
  refine gives_bind (gives_place rd fuel _ _) fun ⟨as, q⟩ has => ?_
  dsimp only
  split <;> first
    | exact gives_none
    | exact gives_bind (Q := fun x => Rowless x.1) (each _ as _ has rfl) fun ⟨_, _⟩ h => gives_some h
    | exact gives_bind (Q := fun x : Act σ × Act σ => operates x.1 = false) (gives_some rfl) fun ⟨_, _⟩ ht =>
        gives_bind (Q := fun x => Rowless x.1) (each _ as _ has ht) fun ⟨_, _⟩ h => gives_some h

theorem partMove_batch {rd : ActReads σ} {fuel : Nat} {pos : SPos} {m : PartMove} {nm : String → String}
    {acts : List (Act σ)} (h : partMoveActs rd fuel pos m nm = some acts) : Batch acts := by
  suffices Gives (partMoveActs rd fuel pos m nm) Batch from this _ h
  unfold partMoveActs
  refine gives_bind (Q := fun holds => ∀ x ∈ holds, Batch x) (gives_mapM _ fun ⟨x, a⟩ _ => ?_) fun holds each =>
    gives_some (batch_append (batch_flatten each) (batch_map fun _ => rfl))
  dsimp only
  refine gives_bind (gives_any _) fun _ _ => ?_
  exact gives_bind (gives_atom rd fuel _ _) fun ⟨_, _⟩ ha =>
    gives_some (batch_append (of_rowless ha) (batch_cons rfl batch_nil))

/-- The acts of an expression, whose operation is named by the expression's name. -/
theorem expr_batch {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {rd : ActReads σ} {truth : σ.Ty}
    {fuel : Nat} {name x : String} {e : Tree} {acts : List (Act σ)} (point : Pointed name)
    (h : exprActs prm sp src rd truth fuel name e = some (acts, x)) : Batch acts := by
  have operands : ∀ (as : List Tree),
      Gives ((as.zipIdx).mapM fun (a, i) => atomActs rd s!"{name} operand {i}" fuel a)
        fun parts => ∀ y ∈ parts, Rowless y.1 := fun as => gives_mapM _ fun ⟨_, _⟩ _ => gives_atom rd fuel _ _
  suffices Gives (exprActs prm sp src rd truth fuel name e) fun x => Batch x.1 from this _ h
  unfold exprActs
  dsimp only
  split
  · refine gives_bind (gives_atom rd fuel _ _) fun ⟨_, _⟩ ha => ?_
    refine gives_bind (gives_atom rd fuel _ _) fun ⟨_, _⟩ hb => ?_
    exact gives_bind (gives_any _) fun _ _ => gives_some
      (batch_append (of_rowless (rowless_append ha hb)) (batch_cons point batch_nil))
  · exact fun x made => of_rowless (gives_atom rd fuel _ _ x made)
  · exact gives_bind (operands _) fun _ h => gives_some
      (batch_append (of_rowless (rowless_flat h)) (batch_cons point batch_nil))
  · split
    · split
      · exact gives_none
      · refine gives_bind (operands _) fun _ h => ?_
        exact gives_bind (gives_any _) fun _ _ => gives_some
          (batch_append (of_rowless (rowless_flat h)) (batch_cons point batch_nil))
    · refine gives_bind (gives_any _) fun ⟨_, _⟩ _ => ?_
      dsimp only
      unfold exchangeActs
      refine gives_bind (gives_place rd fuel _ _) fun ⟨_, _⟩ ha => ?_
      refine gives_bind (gives_place rd fuel _ _) fun ⟨_, _⟩ hb => ?_
      refine gives_bind (gives_any _) fun _ _ => ?_
      refine gives_bind (reading_rowless _ _) fun _ h1 => ?_
      refine gives_bind (reading_rowless _ _) fun _ h2 => ?_
      refine gives_bind (writing_rowless _ _ _) fun _ h3 => ?_
      refine gives_bind (writing_rowless _ _ _) fun _ h4 => ?_
      exact gives_some (of_rowless (rowless_append (rowless_append ha hb)
        (rowless_append (rowless_one h1) (rowless_append (rowless_one h2) (rowless_append (rowless_one h3)
          (rowless_append (rowless_one h4) (rowless_one rfl)))))))
    · exact gives_bind (gives_any _) fun _ _ => gives_some (batch_cons rfl batch_nil)
    · refine gives_bind (operands _) fun _ h => ?_
      refine gives_bind (gives_any _) fun _ _ => ?_
      exact gives_bind (gives_any _) fun _ _ => gives_some
        (batch_append (of_rowless (rowless_flat h)) (batch_cons rfl batch_nil))
    · exact gives_none
  · exact gives_none

def HoldsBatch (m : Option (Matched σ)) : Prop := Gives m fun m => Batch m.hold ∧ Batch m.drop

theorem value_holds (x : String) (pos : SPos) (v : String) :
    HoldsBatch (σ := σ) (some (.value (binderName x pos) v)) :=
  gives_some ⟨batch_cons rfl batch_nil, batch_cons rfl batch_nil⟩

theorem matched_holds (rd : ActReads σ) (refOf : σ.Ty → Option σ.Ty) (fuel : Nat) (x : String) (pos : SPos)
    (v : String) (e : Tree) : HoldsBatch (matchedOf rd refOf fuel (binderName x pos) v e) := by
  have plain : ∀ m : Matched σ, m.hold = [] → m.drop = [] → HoldsBatch (some m) := fun m hh hd =>
    gives_some ⟨hh ▸ batch_nil, hd ▸ batch_nil⟩
  have place : ∀ p : Tree, HoldsBatch ((placeActs rd v fuel p).bind fun (_, q) =>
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

theorem bind_batch {m : Matched σ} {nm : String → String} {blk : SPos} {arm : Tree} {after : List (Act σ)}
    (held : Batch m.hold ∧ Batch m.drop) (h : Batch after) : Gives (bindPayloads m nm blk arm after) Batch := by
  have payload : ∀ name variant field, Gives (m.payload name variant field) fun a => Shaped a := by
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
  · refine gives_bind (Q := fun ys => ∀ y ∈ ys, Shaped y.1 ∧ Shaped y.2)
      (gives_mapM _ fun ⟨_, _⟩ _ => ?one) fun takes each => ?all
    case one => exact gives_bind (payload _ _ _) fun _ ha => gives_some ⟨ha, rfl⟩
    case all => exact gives_some (batch_append (batch_append (batch_append (batch_append held.1
        (batch_pairs fun y hy => (each y hy).1)) h) (batch_pairs fun y hy => (each y hy).2)) held.2)
  · exact gives_some h

theorem edges_nil : Edges ([] : List (SymEdge σ)) := fun _ h => by cases h

theorem edges_append {xs ys : List (SymEdge σ)} (h : Edges xs) (h' : Edges ys) : Edges (xs ++ ys) :=
  fun e mem => (List.mem_append.1 mem).elim (h e) (h' e)

theorem edges_flat {α : Type _} {l : List α} {g : α → List (SymEdge σ)} (h : ∀ x ∈ l, Edges (g x)) :
    Edges (l.flatMap g) := by
  intro e mem
  obtain ⟨x, there, mem⟩ := List.mem_flatMap.1 mem
  exact h x there e mem

theorem edges_zip {α : Type _} {l : List α} {g : α × Nat → List (SymEdge σ)} (h : ∀ x ∈ l, ∀ k, Edges (g (x, k))) :
    Edges (l.zipIdx.flatMap g) := by
  have all : ∀ (l : List α) (n : Nat), (∀ x ∈ l, ∀ k, Edges (g (x, k))) → Edges ((l.zipIdx n).flatMap g) := by
    intro l
    induction l with
    | nil => intro _ _; exact edges_nil
    | cons x rest ih =>
      intro n h
      simp only [List.zipIdx_cons, List.flatMap_cons]
      exact edges_append (h x List.mem_cons_self n) (ih (n + 1) fun y hy => h y (List.mem_cons_of_mem _ hy))
  exact all l 0 h

theorem edges_map {es : List (SymEdge σ)} {g : SymEdge σ → SymEdge σ} (same : ∀ e, (g e).acts = e.acts ∧ (g e).call = e.call) (h : Edges es) :
    Edges (es.map g) := by
  intro e mem
  obtain ⟨e', there, rfl⟩ := List.mem_map.1 mem
  rw [(same e').1, (same e').2]
  exact h e' there

theorem handles {inner : List (String × String)} {rd : ActReads σ} {fuel : Nat} {nm : Nat → String → String} :
    ∀ {l : List (Tree × Nat)} {acts}, handleReads inner rd fuel nm l = some acts → Batch acts
  | [], _, h => by rw [handleReads] at h; cases h; exact batch_nil
  | (_,_) :: rest, _, h => by
    rw [handleReads] at h
    obtain ⟨⟨_,_⟩,p,h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    split at h
    · obtain ⟨_, hr, restRead⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_, tail, eq⟩ := Option.bind_eq_some_iff.mp restRead
      cases eq
      have one := of_rowless (rowless_one (reading_rowless _ _ _ hr))
      exact batch_append (of_rowless (place_rowless p)) (batch_cons (one _ List.mem_cons_self) (handles tail))
    · cases h

theorem binds {sp : SourceStateParams σ} {rd : ActReads σ} {tag : Nat → String → String} :
    ∀ {l : List ((Tree × String × String) × Nat)} {acts}, stateBinds sp rd tag l = some acts → Batch acts
  | [], _, h => by rw [stateBinds] at h; cases h; exact batch_nil
  | ((_,_,_),_) :: rest, _, h => by
    rw [stateBinds] at h
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    obtain ⟨_,r,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    exact batch_cons rfl (batch_cons rfl (batch_cons rfl (binds r)))

theorem put_shape {rd : ActReads σ} {fuel : Nat} {dc : DeclaredCall σ} {param : String} {place : Tree}
    {nm : String → String} {result site ver : String} {acts : List (Act σ)} {info : CallInfo σ} {put : Act σ}
    (h : updateActs rd fuel dc param place nm result site ver = some (acts, info, put)) : Shaped put := by
  unfold updateActs at h
  obtain ⟨⟨_,_⟩,_,h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  split at h
  all_goals
    obtain ⟨⟨_,_⟩,take,h⟩ := Option.bind_eq_some_iff.mp h
    cases take
  all_goals
    obtain ⟨⟨_,_⟩,_,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    rfl

theorem afterPut {info : CallInfo σ} {put : Act σ} (h : Shaped put) :
    After (some { info, after := [put] }) := batch_cons h batch_nil

set_option maxHeartbeats 4000000 in
theorem stmtEdges_edges (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (s : Tree) (rd : ActReads σ)
    (fuel : Nat) : Edges (stmtEdges prm sp src f pt s rd fuel) := by
  unfold stmtEdges
  extract_lets nm nm0 next resume edge again expr? callEdgeWith callEdge taken onEdge branches
    armPattern armSteps held armEdges returned outcome outcomeArms succeeded resultTy failure failed
    exitValue ending returning returningCall objectEdge startEdge names list listed b site discarding alone
    form i moved fields apart values tag targets binders guard
  have hnm : ∀ tag, Pointed (nm tag) := fun tag => pointed_name pt.pos pt.phase tag
  have hEdge : ∀ (k : Nat) q acts call owns, Batch acts → After call → Edges (edge k q acts call owns) :=
    fun _ _ _ _ _ h post => mkEdge_batch h post
  have hWith : ∀ est (k : Nat) q dc after, Batch after → Edges (callEdgeWith est k q dc after) := by
    intro est k q dc after post
    simp only [callEdgeWith]
    split
    · exact mkEdge_batch (of_rowless (call_rowless (by assumption))) post
    · exact edges_nil
  have hCall : ∀ (k : Nat) q dc after, Batch after → Edges (callEdge k q dc after) :=
    fun k q dc after => hWith [] k q dc after
  have hBranches : ∀ acts c, Batch acts → Edges (branches acts c) := fun acts c h =>
    edges_append (hEdge _ _ _ _ _ (batch_append h (batch_cons rfl batch_nil)) trivial)
      (hEdge _ _ _ _ _ (batch_append h (batch_cons rfl batch_nil)) trivial)
  have hSteps : ∀ after v m, Batch after → HoldsBatch m → ∀ y ∈ armSteps after v m, Batch y.1 := by
    intro after v m ha hm
    simp only [armSteps]
    have getD_all : ∀ {o : Option (List (List (Act σ) × List String))}, (Gives o fun ys => ∀ y ∈ ys, Batch y.1) →
        ∀ y ∈ o.getD [], Batch y.1 := by
      intro o h
      cases o with
      | none => exact fun _ no => absurd no List.not_mem_nil
      | some ys => exact h ys rfl
    have pat : ∀ a : Tree, Gives (armPattern a) ArmLiteral := by
      intro a
      simp only [armPattern]
      repeat' first | exact gives_none | exact gives_some trivial | exact gives_some ⟨_,_,_,rfl⟩ | split
    refine getD_all (gives_bind (gives_mapM _ fun a _ => pat a) fun pats good => gives_mapM _ fun ⟨a, k⟩ _ => ?_)
    dsimp only
    cases m with
    | none =>
      cases armBinders a with
      | nil => exact gives_some (batch_cons good ha)
      | cons _ _ => exact gives_none
    | some m => exact gives_map (bind_batch (hm m rfl) ha) fun _ h => batch_cons good h
  have hArms : ∀ acts after v m, Batch acts → Batch after → HoldsBatch m → Edges (armEdges acts after v m) := by
    intro acts after v m h ha hm
    simp only [armEdges]
    exact edges_zip fun ⟨steps, est⟩ there k => mkEdge_batch (batch_append h (hSteps after v m ha hm _ there)) trivial
  have hReturned : ∀ x ∈ returned, Batch x.2 := by
    intro x hx
    simp only [returned, List.mem_map, Option.mem_toList] at hx
    obtain ⟨p, _, rfl⟩ := hx
    dsimp only
    split
    · exact batch_map fun _ => rfl
    · exact batch_nil
  have outcomeShape : ∀ p ∈ outcomeArms, ArmLiteral p := by
    simp [outcomeArms, ArmLiteral]
  have hSucceeded : ∀ v, Batch (succeeded v) := fun v => batch_flat fun x _ =>
    batch_cons outcomeShape (batch_cons rfl (batch_cons rfl
      (batch_cons rfl (batch_cons rfl batch_nil))))
  have hFailed : ∀ v, Batch (failed v) := by
    intro v
    simp only [failed]
    refine batch_cons outcomeShape ?_
    cases failure with
    | none => exact batch_nil
    | some p =>
      obtain ⟨ty, k⟩ := p
      exact batch_cons rfl (batch_cons rfl (batch_cons rfl (batch_cons rfl batch_nil)))
  have hEnding : ∀ (k : Nat) acts call, Batch acts → After call → Edges (ending k acts call) := by
    intro k acts call h post e he
    simp only [ending] at he
    obtain ⟨x, _, rfl⟩ := List.mem_map.1 he
    exact ⟨h,post⟩
  have hReturning : ∀ (k : Nat) acts, Batch acts → Edges (returning k acts) := by
    intro k acts h
    simp only [returning]
    split
    · exact hEnding _ _ _ h trivial
    · exact edges_flat fun x hx => hEdge _ _ _ _ _ (batch_append h (hReturned x hx)) trivial
  have hReturningCall : ∀ (k : Nat) dc after, Batch after → Edges (returningCall k dc after) := by
    intro k dc after post
    simp only [returningCall]
    split
    · split
      · exact hEnding _ _ _ (of_rowless (call_rowless (by assumption))) post
      · exact edges_nil
    · exact edges_flat fun x hx => hCall _ _ _ _ (batch_append post (hReturned x hx))
  have hObject : ∀ q e name holder after, Batch after → Edges (objectEdge q e name holder after) := by
    intro q e name holder after h
    simp only [objectEdge]
    split
    · split
      · exact edges_map (fun _ => ⟨rfl,rfl⟩) (hEdge _ _ _ _ _ (batch_append (batch_append
          (of_rowless (atom_rowless (by assumption))) (batch_cons rfl batch_nil)) h) trivial)
      · exact edges_nil
    · exact edges_nil
  have hStart : ∀ q e, Edges (startEdge q e) := by
    intro q e
    simp only [startEdge]
    split
    · exact edges_map (fun _ => ⟨rfl,rfl⟩) (hEdge _ _ _ _ _ (of_rowless (start_rowless (by assumption))) trivial)
    · exact edges_nil
  have hApart : ∀ es, apart = some es → Edges es := by
    intro es h
    simp only [apart] at h
    split at h
    · cases h
      split
      · split
        · refine hEdge _ _ _ _ _ (batch_append (batch_append (batch_append
            (of_rowless (place_rowless (by assumption))) ?_) ?_) ?_) trivial
          · refine batch_cons (reading_shape (by assumption)) (batch_pairs
              (gives_use (Q := fun ys : List (Act σ × Act σ) => ∀ y ∈ ys, Shaped y.1)
              (by assumption) ?_))
            refine gives_mapM (P := fun y : Act σ × Act σ => Shaped y.1) _ ?_
            rintro ⟨_, _⟩ _
            try dsimp only
            split <;> first | exact gives_some rfl | exact gives_none
          · refine gives_use (Q := Batch (σ := σ)) (by assumption) ?_
            repeat' first
              | exact gives_none
              | exact gives_some batch_nil
              | exact gives_some (batch_cons rfl batch_nil)
              | split
          · refine batch_pairs (gives_use (Q := fun ys : List (Act σ × Act σ) => ∀ y ∈ ys, Shaped y.2)
              (by assumption) ?_)
            refine gives_mapM (P := fun y : Act σ × Act σ => Shaped y.2) _ ?_
            rintro ⟨_, _⟩ _
            try dsimp only
            split <;> first | exact gives_some (rfl) | exact gives_none
        · exact edges_nil
      · exact edges_nil
    · cases h
  have hListed : ∀ acts, listed = some acts → Batch acts := by
    intro acts made
    simp only [listed] at made
    obtain ⟨_, _, made⟩ := Option.bind_eq_some_iff.1 made
    obtain ⟨_, _, made⟩ := Option.bind_eq_some_iff.1 made
    obtain ⟨_, made⟩ := DescribeProof.RootTypes.guarded made
    cases made
    refine batch_cons rfl (batch_append ?_ (batch_cons rfl batch_nil))
    exact batch_flat fun ⟨_, _⟩ _ => batch_cons rfl (batch_cons rfl batch_nil)
  have guardBatch : ∀ acts, guard = some acts → Batch acts := by
    intro acts h
    simp only [guard] at h
    split at h
    · obtain ⟨⟨_,_⟩,eval,rfl⟩ := Option.map_eq_some_iff.mp h
      exact batch_append (expr_batch (hnm _) eval) (batch_cons rfl batch_nil)
    · cases h
      exact batch_nil
  clear_value callEdgeWith callEdge onEdge branches armSteps armEdges ending returning returningCall objectEdge
    startEdge edge apart site listed discarding alone succeeded failed returned guard
  by_cases leaving : leavePhase 0 ≤ pt.phase
  · rw [ite_eq_left leaving]
    exact hEdge _ _ _ _ _ batch_nil trivial
  rw [ite_eq_right leaving]
  clear leaving
  generalize dispatched : (testKind? s).getD s.prod = d
  generalize at_ : pt.phase = phase
  split
  -- Each branch is a few matches around edges of the shapes above.
  all_goals
    repeat' first
      | with_reducible exact edges_nil
      | with_reducible exact batch_nil
      | exact trivial
      | with_reducible exact handles (by assumption)
      | with_reducible exact binds (by assumption)
      | with_reducible exact guardBatch _ rfl
      | with_reducible exact afterPut (put_shape (by assumption))
      | with_reducible refine hWith _ _ _ _ _ ?_
      | with_reducible refine hCall _ _ _ _ ?_
      | with_reducible exact hStart _ _
      | with_reducible refine hReturningCall _ _ _ ?_
      | with_reducible exact hApart _ rfl
      | with_reducible exact hApart _ (by assumption)
      | with_reducible exact hListed _ rfl
      | with_reducible exact hSucceeded _
      | with_reducible exact hFailed _
      | with_reducible exact expr_batch (hnm _) (by assumption)
      | with_reducible exact of_rowless (atom_rowless (by assumption))
      | with_reducible exact of_rowless (target_rowless (by assumption))
      | with_reducible exact update_batch (by assumption)
      | exact matched_holds _ _ _ _ _ _ _
      | exact value_holds _ _ _
      | with_reducible refine hBranches _ _ ?_
      | with_reducible refine hArms _ _ _ _ ?_ ?_ ?_
      | with_reducible refine hEnding _ _ _ ?_ ?_
      | with_reducible refine hReturning _ _ ?_
      | with_reducible refine hObject _ _ _ _ _ ?_
      | with_reducible refine hEdge _ _ _ _ _ ?_ ?_
      | with_reducible refine edges_append ?_ ?_
      | with_reducible refine batch_append ?_ ?_
      | with_reducible refine batch_take ?_
      | with_reducible refine batch_filter ?_
      | with_reducible refine batch_drop ?_
      | exact edges_zip fun ⟨_, _⟩ mem _ => hWith _ _ _ _ _ (hSteps _ _ _ batch_nil (value_holds _ _ _) _ mem)
      | (refine batch_parts (by assumption) ?_
         rintro ⟨_, _⟩ _ ⟨_, _⟩ found
         exact expr_batch (hnm _) found)
      | exact batch_map fun _ => rfl
      | refine batch_cons rfl ?_
      | refine batch_cons (hnm _) ?_
      | split
      | (dsimp only)

theorem listEdges_edges (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (rd : ActReads σ)
    (fuel : Nat) (es : List Tree) (i : Nat) (second : Bool) :
    Edges (listEdges prm sp src f pt rd fuel es i second) := by
  unfold listEdges
  extract_lets nm value
  have hnm : ∀ tag, Pointed (nm tag) := fun tag => pointed_name pt.pos pt.phase tag
  have hValue : ∀ rd e leaves, Batch leaves → Edges (value rd e leaves) := by
    intro rd e leaves h
    simp only [value]
    split
    · split
      · exact mkEdge_batch (of_rowless (call_rowless (by assumption))) h
      · exact edges_nil
    · split
      · exact edges_map (fun _ => ⟨rfl,rfl⟩) (mkEdge_batch (batch_append (batch_append
          (of_rowless (atom_rowless (by assumption))) (batch_cons rfl batch_nil)) h) trivial)
      · exact edges_nil
    · exact edges_nil
    · split
      · exact mkEdge_batch (batch_append (expr_batch (hnm _) (by assumption)) h) trivial
      · exact edges_nil
  split
  · exact edges_nil
  · split
    · exact hValue _ _ _ batch_nil
    · split
      · exact hValue _ _ _ (batch_map fun _ => rfl)
      · split
        · exact mkEdge_batch (partMove_batch (by assumption)) trivial
        · exact edges_nil



end Kernel.StateProof.SourceEdges

namespace Kernel.StateProof
open SourceEdges
variable {σ : StateSetting}

theorem symEdges_shaped (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn) (pt : SourcePt)
    (edge : SymEdge σ) (mem : edge ∈ symEdgesOf prm sp src f pt) :
    Batch edge.acts ∧ ∀ call, edge.call = some call → Batch call.after := by
  suffices Edges (symEdgesOf prm sp src f pt) by
    obtain ⟨batch,post⟩ := this edge mem
    refine ⟨batch, fun call eq => ?_⟩
    rw [eq] at post
    exact post
  unfold symEdgesOf
  split
  · exact edges_nil
  · dsimp only
    split
    · exact listEdges_edges _ _ _ _ _ _ _ _
    · split
      · exact stmtEdges_edges _ _ _ _ _ _
      · rename_i m moved
        split
        · split
          · intro e he
            obtain rfl := List.mem_singleton.1 he
            exact ⟨partMove_batch (by assumption),trivial⟩
          · exact edges_nil
        · split
          · intro e he
            obtain ⟨e0, mem, rfl⟩ := List.mem_map.1 he
            obtain ⟨inner,post⟩ := stmtEdges_edges (f := f) (pt := { pt with phase := 0 }) prm sp src m.stmt _ _ e0 mem
            split
            · next c eq =>
              rw [eq] at post
              exact ⟨inner,batch_append post (batch_map fun _ => rfl)⟩
            · next eq => exact ⟨batch_append inner (batch_map fun _ => rfl),by simp [eq,After]⟩
          · exact stmtEdges_edges _ _ _ _ _ _

theorem symEdges_shape (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn) (pt : SourcePt)
    (edge : SymEdge σ) (mem : edge ∈ symEdgesOf prm sp src f pt) :
    (∀ act ∈ edge.acts, EdgeShape act) ∧
      ∀ call, edge.call = some call → ∀ act ∈ call.after, EdgeShape act := by
  obtain ⟨before, after⟩ := symEdges_shaped prm sp src f pt edge mem
  exact ⟨fun act mem => (before act mem).edge, fun call eq act mem => (after call eq act mem).edge⟩

end Kernel.StateProof
