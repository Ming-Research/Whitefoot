module

public import Whitefoot.StateProof.TabledNames
public import Whitefoot.DescribeProof.EdgeMeasures
public import Whitefoot.DescribeProof.RootTypes.Edges
public import Whitefoot.SoloArgumentNames

/-! # Shapes of the acts before and after a source call

Follow the source constructors, including the acts that move to a
continuation when a call is present. The expression cases use the
same induction that establishes root preservation. Each operation is
named by the program point of its edge, every name an act gives is unlike
the variable a quotient's certificate binds, and an arm and a counted binder's
edge name their facts as no operation's row does (`Shaped`).
-/

@[expose] public section


namespace Kernel.StateProof.SourceEdges
open DescribeProof.Formed SoloArgumentNames
variable {σ : StateSetting} {f : SourceFn} {pt : SourcePt}

/-- An operation is named by the point it stands at, and an arm, a branch and a
counted binder's edge have no name of a fact of an operation's row. -/
def Operated : Act σ → Prop
  | .row name _ _ _ => Pointed name
  | .arm _ _ _ site | .branch _ _ site | .binder _ _ _ site => ¬ Tabled site
  | _ => True

/-- An act of the shape a source edge gives it, with the names it gives. -/
structure Shaped (act : Act σ) : Prop where
  edge : EdgeShape act
  names : ActNames Unlike act
  point : Operated act

theorem Shaped.site {act : Act σ} (h : Shaped act) : PlainSite act := by
  cases act <;> first
    | exact h.point
    | exact trivial

def Batch (acts : List (Act σ)) : Prop := ∀ a ∈ acts, Shaped a

/-- A name an edge makes at its point, which begins with the point and has the
dot between its position and its phase. -/
structure PointName (name : String) : Prop where
  pointed : Pointed name
  marked : Marked name

theorem PointName.unlike {name : String} (h : PointName name) : Unlike name := h.pointed.unlike

theorem atPoint_name (pos : SPos) (phase : Nat) (tag : String) : PointName s!"{pos}.{phase} {tag}" := by
  refine ⟨pointed_name pos phase tag, ?_⟩
  have dot : '.' ∈ (toString pos ++ ".").toList := by
    rw [String.toList_append]
    exact List.mem_append_right _ (by decide)
  exact ((Marked.more dot (toString phase)).more " ").more tag

/-- A name made at a statement's first point, whose phase the source writes out. -/
theorem atStart_name (pos : SPos) (tag : String) : PointName s!"{pos}.0 {tag}" := by
  refine ⟨((pointed_position pos).append ".0 ").append tag, ?_⟩
  have dot : '.' ∈ (toString pos ++ ".0 ").toList := by
    rw [String.toList_append]
    exact List.mem_append_right _ (by decide)
  exact Marked.more dot tag

/-- A name at a point that ends with a word is none of a fact of a row. -/
theorem site_word (pos : SPos) (phase : Nat) (w : String) {c : Char} (last : w.toList.reverse.head? = some c)
    (no : c.isDigit = false) (one : c ≠ 't') (two : c ≠ 'n') : ¬ Tabled s!"{pos}.{phase} {w}" :=
  untabled (stem_word (toString pos ++ "." ++ toString phase ++ " ") w last no) one two

/-- Nor is the name of an arm, which ends with its number. -/
theorem site_arm (pos : SPos) (phase k : Nat) : ¬ Tabled s!"{pos}.{phase} {s!"arm {k}"}" := by
  show ¬ Tabled (toString pos ++ "." ++ toString phase ++ " " ++ ("arm " ++ toString k))
  rw [← String.append_assoc]
  exact untabled ((stem_number _ k).trans (stem_word _ "arm " (c := ' ') (by decide) (by decide))) (by decide) (by decide)

theorem _root_.Kernel.SoloArgumentNames.Marked.unlike {name : String} (h : Marked name) : Unlike name :=
  ⟨'.', h, by decide⟩

/-- Whether an act is none of an evaluation's, or an operation, a branch or a
counted binder's edge. -/
def operates : Act σ → Bool
  | .row .. | .branch .. | .binder .. => true
  | act => outsideEvaluation act

/-- The acts are an evaluation without an operation, as that of an operand. -/
def Rowless (acts : List (Act σ)) : Prop := ∀ a ∈ acts, operates a = false ∧ ActNames Unlike a

theorem of_rowless {acts : List (Act σ)} (h : Rowless acts) : Batch acts := by
  intro a ha
  obtain ⟨eq, names⟩ := h a ha
  have out : outsideEvaluation a = false := by
    cases a <;> first | exact eq | cases eq
  have shape := (Bool.or_eq_false_iff.mp out).2
  rw [Bool.not_eq_false'] at shape
  refine ⟨?_, names, ?_⟩
  · cases a <;> first
      | exact shape
      | (cases shape; done)
  · cases a <;> first
      | exact trivial
      | (cases eq; done)

theorem rowless_append {xs ys : List (Act σ)} (h : Rowless xs) (h' : Rowless ys) : Rowless (xs ++ ys) :=
  fun a mem => (List.mem_append.1 mem).elim (h a) (h' a)

theorem rowless_one {a : Act σ} (h : operates a = false ∧ ActNames Unlike a) : Rowless [a] := fun b mem => by
  rw [List.mem_singleton] at mem
  rw [mem]
  exact h

theorem rowless_flat {α : Type _} {l : List α} {f : α → List (Act σ)} (h : ∀ x ∈ l, Rowless (f x)) :
    Rowless (l.flatMap f) := by
  intro a mem
  obtain ⟨x, hx, mem⟩ := List.mem_flatMap.1 mem
  exact h x hx a mem

theorem named_unlike {a : Act σ} (h : named a) : ActNames Unlike a := by
  cases a with
  | formRange | slice | entries => exact ⟨Marked.unlike h.1, Marked.unlike h.2⟩
  | form _ _ _ _ extent =>
    cases extent with
    | none => exact Marked.unlike h
    | some => cases h
  | _ => first | exact Marked.unlike h | cases h

theorem argument_rowless {acts : List (Act σ)} (h : ArgumentActs acts) (h' : SoloArgumentNames.Named acts) :
    Rowless acts := fun a mem => by
  refine ⟨?_, named_unlike (h' a mem)⟩
  have is := h a mem
  unfold argumentAct at is
  split at is <;> first | rfl | cases is

theorem gives_atom (rd : ActReads σ) (fuel : Nat) (name : String) (point : Marked name) (a : Tree) :
    Gives (atomActs rd name fuel a) fun x => Rowless x.1 :=
  fun x made => argument_rowless ((argument_walks rd fuel).atom name a x made)
    ((named_walks rd fuel).atom name point a x made)

theorem gives_place (rd : ActReads σ) (fuel : Nat) (name : String) (point : Marked name) (p : Tree) :
    Gives (placeActs rd name fuel p) fun x => Rowless x.1 :=
  fun x made => argument_rowless ((argument_walks rd fuel).place name p x made)
    ((named_walks rd fuel).place name point p x made)

theorem atom_rowless {rd : ActReads σ} {fuel : Nat} {name x : String} {a : Tree} {acts : List (Act σ)}
    (point : Marked name) (h : atomActs rd name fuel a = some (acts, x)) : Rowless acts :=
  gives_atom rd fuel name point a _ h

theorem place_rowless {rd : ActReads σ} {fuel : Nat} {name : String} {p : Tree} {acts : List (Act σ)} {q : PlaceAt}
    (point : Marked name) (h : placeActs rd name fuel p = some (acts, q)) : Rowless acts :=
  gives_place rd fuel name point p _ h

theorem reading_rowless (q : PlaceAt) (name : String) (point : Unlike name) :
    Gives (q.reading (σ := σ) name) fun a => operates a = false ∧ ActNames Unlike a := by
  unfold PlaceAt.reading
  split
  · exact gives_some ⟨rfl, point⟩
  · exact gives_map (gives_any _) fun _ _ => ⟨rfl, point⟩

theorem writing_rowless (q : PlaceAt) (v ver : String) (point : Unlike ver) :
    Gives (q.writing (σ := σ) v ver) fun a => operates a = false ∧ ActNames Unlike a := by
  unfold PlaceAt.writing
  split
  · exact gives_some ⟨rfl, point⟩
  · exact gives_map (gives_any _) fun _ _ => ⟨rfl, point⟩

theorem target_rowless {rd : ActReads σ} {fuel : Nat} {name v : String} {p : Tree} {acts : List (Act σ)}
    (point : Marked name) (h : targetActs rd fuel name v p = some acts) : Rowless acts := by
  suffices Gives (targetActs rd fuel name v p) Rowless from this _ h
  unfold targetActs
  refine gives_bind (gives_place rd fuel _ point _) fun ⟨_, _⟩ h => ?_
  exact gives_bind (writing_rowless _ v name point.unlike) fun _ h' => gives_some (rowless_append h (rowless_one h'))

/-- What a call's edge does once the call returns, and the name of its result. -/
def After : Option (SymCall σ) → Prop
  | none => True
  | some c => Batch c.after ∧ Unlike c.info.result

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
    exact ⟨rfl, trivial, trivial⟩
  cases call with
  | none =>
    subst he
    exact ⟨batch_append h (leaves _),trivial⟩
  | some c =>
    subst he
    exact ⟨h, batch_append post.1 (leaves _), post.2⟩

theorem call_rowless {rd : ActReads σ} {fuel : Nat} {dc : DeclaredCall σ} {nm : String → String}
    {result site : String} {acts : List (Act σ)} {info : CallInfo σ}
    (marks : ∀ tag, Marked (nm tag)) (h : callInfoOf rd fuel dc nm result site = some (acts, info)) :
    Rowless acts := by
  suffices Gives (callInfoOf rd fuel dc nm result site) fun x => Rowless x.1 from this _ h
  unfold callInfoOf callInfoBy
  dsimp only
  refine gives_map (Q := fun ys => ∀ y ∈ ys, Rowless y.2.1) (gives_mapM _ fun ⟨n, a⟩ _ => ?_) fun ys hys =>
    rowless_flat fun y hy => hys y hy
  refine gives_bind (gives_any _) fun ty _ => ?_
  refine gives_bind (gives_atom rd fuel _ (marks _) _) fun ⟨_, _⟩ ha => ?_
  exact gives_some ha

/-- A call's result has the name its edge gives it. -/
theorem info_result {value : String → Tree → Option (List (Act σ) × String)} {dc : DeclaredCall σ}
    {nm : String → String} {result site : String} :
    Gives (callInfoBy value dc nm result site) fun x => x.2.result = result := by
  unfold callInfoBy
  exact gives_map (gives_any _) fun _ _ => rfl

theorem call_result {rd : ActReads σ} {fuel : Nat} {dc : DeclaredCall σ} {nm : String → String}
    {result site : String} {acts : List (Act σ)} {info : CallInfo σ} (named : Unlike result)
    (h : callInfoOf rd fuel dc nm result site = some (acts, info)) : Unlike info.result := by
  have eq : info.result = result := info_result (acts, info) h
  rw [eq]
  exact named

theorem start_result {caller : String} {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {rd : ActReads σ} {fuel : Nat}
    {e : Tree} {launch : String → String} {result site : String} {acts : List (Act σ)} {info : CallInfo σ}
    (named : Unlike result)
    (h : startCall prm sp src caller rd fuel e launch result site = some (acts, info)) : Unlike info.result := by
  suffices Gives (startCall prm sp src caller rd fuel e launch result site) fun x => Unlike x.2.result from this _ h
  unfold startCall
  refine gives_bind (gives_any _) fun ⟨_, _⟩ _ => ?_
  refine gives_bind (gives_any _) fun _ _ => ?_
  dsimp only
  refine gives_bind (Q := fun x => Unlike x.2.result) (fun x found => call_result (acts := x.1) named found)
    fun ⟨_, _⟩ h => ?_
  exact gives_bind (gives_any _) fun _ _ => gives_some h

theorem start_rowless {caller : String} {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {rd : ActReads σ} {fuel : Nat}
    {e : Tree} {launch : String → String} {result site : String} {acts : List (Act σ)} {info : CallInfo σ}
    (marks : ∀ tag, Marked (launch tag))
    (h : startCall prm sp src caller rd fuel e launch result site = some (acts, info)) : Rowless acts := by
  suffices Gives (startCall prm sp src caller rd fuel e launch result site) fun x => Rowless x.1 from this _ h
  unfold startCall
  refine gives_bind (gives_any _) fun ⟨_, _⟩ _ => ?_
  refine gives_bind (gives_any _) fun _ _ => ?_
  dsimp only
  refine gives_bind (Q := fun x => Rowless x.1) (fun x found => call_rowless (info := x.2) marks found) fun ⟨_, _⟩ h => ?_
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

theorem reading_shape {q : PlaceAt} {name : String} {act : Act σ} (point : Unlike name)
    (h : q.reading name = some act) : Shaped act :=
  of_rowless (rowless_one (reading_rowless q name point act h)) act List.mem_cons_self

/-! ## The acts of calls, part moves and payloads -/

theorem update_batch {rd : ActReads σ} {fuel : Nat} {dc : DeclaredCall σ} {param : String} {place : Tree} {nm : String → String}
    {result site ver : String} {acts : List (Act σ)} {info : CallInfo σ} {put : Act σ}
    (marks : ∀ tag, Marked (nm tag))
    (h : updateActs rd fuel dc param place nm result site ver = some (acts, info, put)) : Batch acts := by
  suffices Gives (updateActs rd fuel dc param place nm result site ver) fun x => Rowless x.1 from of_rowless (this _ h)
  have each : ∀ (old : String) (as : List (Act σ)) (take : Act σ), Rowless as → operates take = false ∧ ActNames Unlike take →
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
    · exact gives_atom rd fuel _ (marks _) _
  unfold updateActs
  have old : Unlike (nm s!"argument {param}") := (marks _).unlike
  refine gives_bind (gives_place rd fuel _ (marks _) _) fun ⟨as, q⟩ has => ?_
  dsimp only
  split <;> first
    | exact gives_none
    | exact gives_bind (Q := fun x => Rowless x.1) (each _ as _ has ⟨rfl, old⟩) fun ⟨_, _⟩ h => gives_some h
    | exact gives_bind (Q := fun x : Act σ × Act σ => operates x.1 = false ∧ ActNames Unlike x.1)
        (gives_some ⟨rfl, old⟩) fun ⟨_, _⟩ ht =>
        gives_bind (Q := fun x => Rowless x.1) (each _ as _ has ht) fun ⟨_, _⟩ h => gives_some h

theorem partMove_batch {rd : ActReads σ} {fuel : Nat} {pos : SPos} {m : PartMove} {nm : String → String}
    {acts : List (Act σ)} (marks : ∀ tag, Marked (nm tag)) (h : partMoveActs rd fuel pos m nm = some acts) :
    Batch acts := by
  suffices Gives (partMoveActs rd fuel pos m nm) Batch from this _ h
  unfold partMoveActs
  refine gives_bind (Q := fun holds => ∀ x ∈ holds, Batch x) (gives_mapM _ fun ⟨x, a⟩ _ => ?_) fun holds each =>
    gives_some (batch_append (batch_flatten each) (batch_map fun _ => ⟨rfl, (marks _).unlike, trivial⟩))
  dsimp only
  refine gives_bind (gives_any _) fun _ _ => ?_
  exact gives_bind (gives_atom rd fuel _ (marks _) _) fun ⟨_, _⟩ ha =>
    gives_some (batch_append (of_rowless ha) (batch_cons ⟨rfl, (marks _).unlike, trivial⟩ batch_nil))

/-- The acts of an expression, whose operation is named by the expression's name. -/
theorem expr_batch {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {rd : ActReads σ} {truth : σ.Ty}
    {fuel : Nat} {name x : String} {e : Tree} {acts : List (Act σ)} (point : PointName name)
    (h : exprActs prm sp src rd truth fuel name e = some (acts, x)) : Batch acts := by
  have operands : ∀ (as : List Tree),
      Gives ((as.zipIdx).mapM fun (a, i) => atomActs rd s!"{name} operand {i}" fuel a)
        fun parts => ∀ y ∈ parts, Rowless y.1 := fun as => gives_mapM _ fun ⟨_, i⟩ _ =>
          gives_atom rd fuel _ ((point.marked.more " operand ").more (toString i)) _
  have made : ∀ {r args ty}, Batch [Act.row (σ := σ) name r args ty] := fun {_ _ _} =>
    batch_cons ⟨rfl, point.unlike, point.pointed⟩ batch_nil
  suffices Gives (exprActs prm sp src rd truth fuel name e) fun x => Batch x.1 from this _ h
  unfold exprActs
  dsimp only
  split
  · refine gives_bind (gives_atom rd fuel _ (point.marked.more " lhs") _) fun ⟨_, _⟩ ha => ?_
    refine gives_bind (gives_atom rd fuel _ (point.marked.more " rhs") _) fun ⟨_, _⟩ hb => ?_
    exact gives_bind (gives_any _) fun _ _ => gives_some
      (batch_append (of_rowless (rowless_append ha hb)) made)
  · exact fun x made => of_rowless (gives_atom rd fuel _ point.marked _ x made)
  · exact gives_bind (operands _) fun _ h => gives_some
      (batch_append (of_rowless (rowless_flat h)) made)
  · split
    · split
      · exact gives_none
      · refine gives_bind (operands _) fun _ h => ?_
        exact gives_bind (gives_any _) fun _ _ => gives_some
          (batch_append (of_rowless (rowless_flat h)) made)
    · refine gives_bind (gives_any _) fun ⟨_, _⟩ _ => ?_
      dsimp only
      unfold exchangeActs
      have one := point.marked.more " operand 0"
      have two := point.marked.more " operand 1"
      refine gives_bind (gives_place rd fuel _ one _) fun ⟨_, _⟩ ha => ?_
      refine gives_bind (gives_place rd fuel _ two _) fun ⟨_, _⟩ hb => ?_
      refine gives_bind (gives_any _) fun _ _ => ?_
      refine gives_bind (reading_rowless _ _ one.unlike) fun _ h1 => ?_
      refine gives_bind (reading_rowless _ _ two.unlike) fun _ h2 => ?_
      refine gives_bind (writing_rowless _ _ _ (point.unlike.append " first written")) fun _ h3 => ?_
      refine gives_bind (writing_rowless _ _ _ (point.unlike.append " second written")) fun _ h4 => ?_
      exact gives_some (of_rowless (rowless_append (rowless_append ha hb)
        (rowless_append (rowless_one h1) (rowless_append (rowless_one h2) (rowless_append (rowless_one h3)
          (rowless_append (rowless_one h4) (rowless_one ⟨rfl, point.unlike⟩)))))))
    · exact gives_bind (gives_any _) fun _ _ => gives_some (batch_cons ⟨rfl, point.unlike, trivial⟩ batch_nil)
    · refine gives_bind (operands _) fun _ h => ?_
      refine gives_bind (gives_any _) fun _ _ => ?_
      exact gives_bind (gives_any _) fun _ _ => gives_some
        (batch_append (of_rowless (rowless_flat h)) (batch_cons ⟨rfl, point.unlike, trivial⟩ batch_nil))
    · exact gives_none
  · exact gives_none

def HoldsBatch (m : Option (Matched σ)) : Prop := Gives m fun m => Batch m.hold ∧ Batch m.drop

theorem value_holds (x : String) (pos : SPos) (v : String) :
    HoldsBatch (σ := σ) (some (.value (binderName x pos) v)) :=
  gives_some ⟨batch_cons ⟨rfl, Unlike.after (x := " held") ⟨'h', by decide, by decide⟩ v, trivial⟩ batch_nil,
    batch_cons ⟨rfl, trivial, trivial⟩ batch_nil⟩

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
    (marks : ∀ tag, Marked (nm tag)) (held : Batch m.hold ∧ Batch m.drop) (h : Batch after) :
    Gives (bindPayloads m nm blk arm after) Batch := by
  have payload : ∀ name variant field, Unlike name → Gives (m.payload name variant field) fun a => Shaped a := by
    intro name variant field named
    unfold Matched.payload
    split
    · exact gives_map (gives_any _) fun _ _ => ⟨rfl, named, trivial⟩
    · exact gives_map (gives_any _) fun _ _ => ⟨rfl, named, trivial⟩
    · split
      · exact gives_some ⟨rfl, named, trivial⟩
      · exact gives_map (gives_any _) fun _ _ => ⟨rfl, named, trivial⟩
  unfold bindPayloads
  split
  · refine gives_bind (Q := fun ys => ∀ y ∈ ys, Shaped y.1 ∧ Shaped y.2)
      (gives_mapM _ fun ⟨_, _⟩ _ => ?one) fun takes each => ?all
    case one => exact gives_bind (payload _ _ _ (marks _).unlike) fun _ ha =>
      gives_some ⟨ha, rfl, (marks _).unlike, trivial⟩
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

theorem handles {inner : List (String × String)} {rd : ActReads σ} {fuel : Nat} {nm : Nat → String → String}
    (marks : ∀ i tag, Marked (nm i tag)) :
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
      have one := of_rowless (rowless_one (reading_rowless _ _ (marks _ _).unlike _ hr))
      exact batch_append (of_rowless (place_rowless (marks _ _) p)) (batch_cons (one _ List.mem_cons_self) (handles marks tail))
    · cases h

theorem binds {sp : SourceStateParams σ} {rd : ActReads σ} {tag : Nat → String → String}
    (marks : ∀ i t, Marked (tag i t)) :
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
    exact batch_cons ⟨rfl, (marks _ _).unlike, trivial⟩ (batch_cons ⟨rfl, (marks _ _).unlike, trivial⟩
      (batch_cons ⟨rfl, (marks _ _).unlike, trivial⟩ (binds marks r)))

theorem put_shape {rd : ActReads σ} {fuel : Nat} {dc : DeclaredCall σ} {param : String} {place : Tree}
    {nm : String → String} {result site ver : String} {acts : List (Act σ)} {info : CallInfo σ} {put : Act σ}
    (named : Unlike ver) (h : updateActs rd fuel dc param place nm result site ver = some (acts, info, put)) :
    Shaped put := by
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
    exact ⟨rfl, named, trivial⟩

theorem put_result {rd : ActReads σ} {fuel : Nat} {dc : DeclaredCall σ} {param : String} {place : Tree}
    {nm : String → String} {result site ver : String} {acts : List (Act σ)} {info : CallInfo σ} {put : Act σ}
    (named : Unlike result) (h : updateActs rd fuel dc param place nm result site ver = some (acts, info, put)) :
    Unlike info.result := by
  unfold updateActs at h
  obtain ⟨⟨_,_⟩,_,h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  split at h
  all_goals
    obtain ⟨⟨_,_⟩,take,h⟩ := Option.bind_eq_some_iff.mp h
    cases take
  all_goals
    obtain ⟨⟨as,made⟩,found,h⟩ := Option.bind_eq_some_iff.mp h
    have eq : made.result = result := info_result (as, made) found
    cases h
    rw [eq]
    exact named

theorem afterPut {info : CallInfo σ} {put : Act σ} (h : Shaped put) (named : Unlike info.result) :
    After (some { info, after := [put] }) := ⟨batch_cons h batch_nil, named⟩

set_option maxHeartbeats 4000000 in
theorem stmtEdges_edges (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (s : Tree) (rd : ActReads σ)
    (fuel : Nat) : Edges (stmtEdges prm sp src f pt s rd fuel) := by
  unfold stmtEdges
  extract_lets nm nm0 next resume edge again expr? callEdgeWith callEdge taken onEdge branches
    armPattern armSteps held armEdges returned outcome outcomeArms succeeded resultTy failure failed
    exitValue ending returning returningCall objectEdge startEdge names list listed b site discarding alone
    form i moved fields apart values tag targets binders guard
  have hnm : ∀ tag, PointName (nm tag) := fun tag => atPoint_name pt.pos pt.phase tag
  have hnm0 : ∀ tag, PointName (nm0 tag) := fun tag => atStart_name pt.pos tag
  have hM : ∀ tag, Marked (nm tag) := fun tag => (hnm tag).marked
  have hU : ∀ tag, Unlike (nm tag) := fun tag => (hnm tag).unlike
  have hU0 : ∀ tag, Unlike (nm0 tag) := fun tag => (hnm0 tag).unlike
  have hArm : ∀ k : Nat, ¬ Tabled (nm s!"arm {k}") := fun k => site_arm pt.pos pt.phase k
  have hSuccess : ¬ Tabled (nm "success") :=
    site_word pt.pos pt.phase "success" (c := 's') (by decide) (by decide) (by decide) (by decide)
  have hFailure : ¬ Tabled (nm "failure") :=
    site_word pt.pos pt.phase "failure" (c := 'e') (by decide) (by decide) (by decide) (by decide)
  have hTrue : ¬ Tabled (nm "true") :=
    site_word pt.pos pt.phase "true" (c := 'e') (by decide) (by decide) (by decide) (by decide)
  have hFalse : ¬ Tabled (nm "false") :=
    site_word pt.pos pt.phase "false" (c := 'e') (by decide) (by decide) (by decide) (by decide)
  have hHolds : ¬ Tabled (nm "guard holds") :=
    site_word pt.pos pt.phase "guard holds" (c := 's') (by decide) (by decide) (by decide) (by decide)
  have hInside : ¬ Tabled (nm "inside") :=
    site_word pt.pos pt.phase "inside" (c := 'e') (by decide) (by decide) (by decide) (by decide)
  have hOutside : ¬ Tabled (nm "outside") :=
    site_word pt.pos pt.phase "outside" (c := 'e') (by decide) (by decide) (by decide) (by decide)
  have hTag : ∀ i t, Marked (tag i t) := fun i t => hM (if i = 0 then t else s!"{t} {i}")
  have hEdge : ∀ (k : Nat) q acts call owns, Batch acts → After call → Edges (edge k q acts call owns) :=
    fun _ _ _ _ _ h post => mkEdge_batch h post
  have hWith : ∀ est (k : Nat) q dc after, Batch after → Edges (callEdgeWith est k q dc after) := by
    intro est k q dc after post
    simp only [callEdgeWith]
    split
    · next found => exact mkEdge_batch (of_rowless (call_rowless hM found)) ⟨post, call_result (hU0 _) found⟩
    · exact edges_nil
  have hCall : ∀ (k : Nat) q dc after, Batch after → Edges (callEdge k q dc after) :=
    fun k q dc after => hWith [] k q dc after
  have hBranches : ∀ acts c, Batch acts → Edges (branches acts c) := fun acts c h =>
    edges_append (hEdge _ _ _ _ _ (batch_append h (batch_cons ⟨rfl, trivial, hTrue⟩ batch_nil)) trivial)
      (hEdge _ _ _ _ _ (batch_append h (batch_cons ⟨rfl, trivial, hFalse⟩ batch_nil)) trivial)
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
      | nil => exact gives_some (batch_cons ⟨good, trivial, hArm k⟩ ha)
      | cons _ _ => exact gives_none
    | some m =>
      exact gives_map (bind_batch (fun t => hM s!"arm {k} {t}") (hm m rfl) ha) fun _ h =>
        batch_cons ⟨good, trivial, hArm k⟩ h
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
    · exact batch_map fun _ => ⟨rfl, hU _, trivial⟩
    · exact batch_nil
  have outcomeShape : ∀ p ∈ outcomeArms, ArmLiteral p := by
    simp [outcomeArms, ArmLiteral]
  have hSucceeded : ∀ v, Batch (succeeded v) := fun v => batch_flat fun x _ =>
    batch_cons ⟨outcomeShape, trivial, hSuccess⟩ (batch_cons ⟨rfl, hU _, trivial⟩ (batch_cons ⟨rfl, hU _, trivial⟩
      (batch_cons ⟨rfl, hU _, trivial⟩ (batch_cons ⟨rfl, trivial, trivial⟩ batch_nil))))
  have hFailed : ∀ v, Batch (failed v) := by
    intro v
    simp only [failed]
    refine batch_cons ⟨outcomeShape, trivial, hFailure⟩ ?_
    cases failure with
    | none => exact batch_nil
    | some p =>
      obtain ⟨ty, k⟩ := p
      exact batch_cons ⟨rfl, hU _, trivial⟩ (batch_cons ⟨rfl, hU _, trivial⟩
        (batch_cons ⟨rfl, trivial, trivial⟩ (batch_cons ⟨rfl, hU0 _, trivial⟩ batch_nil)))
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
      · next found =>
        exact hEnding _ _ _ (of_rowless (call_rowless hM found)) ⟨post, call_result (hU0 _) found⟩
      · exact edges_nil
    · exact edges_flat fun x hx => hCall _ _ _ _ (batch_append post (hReturned x hx))
  have hObject : ∀ q e name holder after, Unlike name → Batch after → Edges (objectEdge q e name holder after) := by
    intro q e name holder after named h
    simp only [objectEdge]
    split
    · split
      · exact edges_map (fun _ => ⟨rfl,rfl⟩) (hEdge _ _ _ _ _ (batch_append (batch_append
          (of_rowless (atom_rowless (hM _) (by assumption))) (batch_cons ⟨rfl, named, trivial⟩ batch_nil)) h) trivial)
      · exact edges_nil
    · exact edges_nil
  have hStart : ∀ q e, Edges (startEdge q e) := by
    intro q e
    simp only [startEdge]
    split
    · exact edges_map (fun _ => ⟨rfl,rfl⟩) (hEdge _ _ _ _ _ (of_rowless (start_rowless hM (by assumption))) trivial)
    · exact edges_nil
  have hApart : ∀ es, apart = some es → Edges es := by
    intro es h
    simp only [apart] at h
    split at h
    · cases h
      split
      · split
        · refine hEdge _ _ _ _ _ (batch_append (batch_append (batch_append
            (of_rowless (place_rowless (hM _) (by assumption))) ?_) ?_) ?_) trivial
          · refine batch_cons (reading_shape (hU _) (by assumption)) (batch_pairs
              (gives_use (Q := fun ys : List (Act σ × Act σ) => ∀ y ∈ ys, Shaped y.1)
              (by assumption) ?_))
            refine gives_mapM (P := fun y : Act σ × Act σ => Shaped y.1) _ ?_
            rintro ⟨_, _⟩ _
            try dsimp only
            split <;> first | exact gives_some ⟨rfl, hU _, trivial⟩ | exact gives_none
          · refine gives_use (Q := Batch (σ := σ)) (by assumption) ?_
            repeat' first
              | exact gives_none
              | exact gives_some batch_nil
              | exact gives_some (batch_cons ⟨rfl, hU _, trivial⟩ batch_nil)
              | split
          · refine batch_pairs (gives_use (Q := fun ys : List (Act σ × Act σ) => ∀ y ∈ ys, Shaped y.2)
              (by assumption) ?_)
            refine gives_mapM (P := fun y : Act σ × Act σ => Shaped y.2) _ ?_
            rintro ⟨_, _⟩ _
            try dsimp only
            split <;> first | exact gives_some ⟨rfl, hU _, trivial⟩ | exact gives_none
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
    refine batch_cons ⟨rfl, hU _, trivial⟩ (batch_append ?_ (batch_cons ⟨rfl, trivial, trivial⟩ batch_nil))
    exact batch_flat fun ⟨_, _⟩ _ => batch_cons ⟨rfl, hU _, trivial⟩ (batch_cons ⟨rfl, hU _, trivial⟩ batch_nil)
  have guardBatch : ∀ acts, guard = some acts → Batch acts := by
    intro acts h
    simp only [guard] at h
    split at h
    · obtain ⟨⟨_,_⟩,eval,rfl⟩ := Option.map_eq_some_iff.mp h
      exact batch_append (expr_batch (hnm _) eval) (batch_cons ⟨rfl, trivial, hHolds⟩ batch_nil)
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
      | with_reducible exact handles hTag (by assumption)
      | with_reducible exact binds hTag (by assumption)
      | with_reducible exact guardBatch _ rfl
      | with_reducible exact afterPut (put_shape (hU _) (by assumption)) (put_result (hU0 _) (by assumption))
      | refine And.intro ?_ (start_result (hU _) (by assumption))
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
      | with_reducible exact of_rowless (atom_rowless (hM _) (by assumption))
      | with_reducible exact of_rowless (target_rowless (hM _) (by assumption))
      | with_reducible exact update_batch hM (by assumption)
      | exact matched_holds _ _ _ _ _ _ _
      | exact value_holds _ _ _
      | with_reducible refine hBranches _ _ ?_
      | with_reducible refine hArms _ _ _ _ ?_ ?_ ?_
      | with_reducible refine hEnding _ _ _ ?_ ?_
      | with_reducible refine hReturning _ _ ?_
      | with_reducible refine hObject _ _ _ _ _ (hU _) ?_
      | with_reducible refine hObject _ _ _ _ _ (hU0 _) ?_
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
      | exact batch_map fun _ => ⟨rfl, hU _, trivial⟩
      | exact batch_map fun _ => ⟨rfl, hU0 _, trivial⟩
      | exact batch_map fun _ => ⟨rfl, trivial, trivial⟩
      | (unfold heldAtTransfer; exact batch_map fun _ => ⟨rfl, trivial, trivial⟩)
      | refine batch_cons ⟨rfl, hU _, trivial⟩ ?_
      | refine batch_cons ⟨rfl, trivial, trivial⟩ ?_
      | refine batch_cons ⟨rfl, trivial, hTrue⟩ ?_
      | refine batch_cons ⟨rfl, trivial, hFalse⟩ ?_
      | refine batch_cons ⟨rfl, trivial, hInside⟩ ?_
      | refine batch_cons ⟨rfl, trivial, hOutside⟩ ?_
      | refine batch_cons ⟨rfl, hU _, (hnm _).pointed⟩ ?_
      | split
      | (dsimp only)

theorem listEdges_edges (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (rd : ActReads σ)
    (fuel : Nat) (es : List Tree) (i : Nat) (second : Bool) :
    Edges (listEdges prm sp src f pt rd fuel es i second) := by
  unfold listEdges
  extract_lets nm value
  have hnm : ∀ tag, PointName (nm tag) := fun tag => atPoint_name pt.pos pt.phase tag
  have hM : ∀ tag, Marked (nm tag) := fun tag => (hnm tag).marked
  have hU : ∀ tag, Unlike (nm tag) := fun tag => (hnm tag).unlike
  have hValue : ∀ rd e leaves, Batch leaves → Edges (value rd e leaves) := by
    intro rd e leaves h
    simp only [value]
    split
    · split
      · next found => exact mkEdge_batch (of_rowless (call_rowless hM found)) ⟨h, call_result (hU _) found⟩
      · exact edges_nil
    · split
      · exact edges_map (fun _ => ⟨rfl,rfl⟩) (mkEdge_batch (batch_append (batch_append
          (of_rowless (atom_rowless (hM _) (by assumption))) (batch_cons ⟨rfl, hU _, trivial⟩ batch_nil)) h) trivial)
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
      · exact hValue _ _ _ (batch_map fun _ => ⟨rfl, trivial, trivial⟩)
      · split
        · exact mkEdge_batch (partMove_batch hM (by assumption)) trivial
        · exact edges_nil



end Kernel.StateProof.SourceEdges

namespace Kernel.StateProof
open SourceEdges
variable {σ : StateSetting}

theorem symEdges_shaped (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn) (pt : SourcePt)
    (edge : SymEdge σ) (mem : edge ∈ symEdgesOf prm sp src f pt) :
    Batch edge.acts ∧ ∀ call, edge.call = some call → Batch call.after ∧ Unlike call.info.result := by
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
            exact ⟨partMove_batch (fun tag => (atStart_name pt.pos tag).marked) (by assumption),trivial⟩
          · exact edges_nil
        · split
          · intro e he
            obtain ⟨e0, mem, rfl⟩ := List.mem_map.1 he
            obtain ⟨inner,post⟩ := stmtEdges_edges (f := f) (pt := { pt with phase := 0 }) prm sp src m.stmt _ _ e0 mem
            split
            · next c eq =>
              rw [eq] at post
              exact ⟨inner,batch_append post.1 (batch_map fun _ => ⟨rfl, trivial, trivial⟩),post.2⟩
            · next eq => exact ⟨batch_append inner (batch_map fun _ => ⟨rfl, trivial, trivial⟩),by simp [eq,After]⟩
          · exact stmtEdges_edges _ _ _ _ _ _

theorem symEdges_shape (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn) (pt : SourcePt)
    (edge : SymEdge σ) (mem : edge ∈ symEdgesOf prm sp src f pt) :
    (∀ act ∈ edge.acts, EdgeShape act) ∧
      ∀ call, edge.call = some call → ∀ act ∈ call.after, EdgeShape act := by
  obtain ⟨before, after⟩ := symEdges_shaped prm sp src f pt edge mem
  exact ⟨fun act mem => (before act mem).edge, fun call eq act mem => ((after call eq).1 act mem).edge⟩

end Kernel.StateProof
