module

public import Whitefoot.DescribeProof.Forms.MatchTrees
public import Whitefoot.DescribeProof.Forms.Opening
public import Whitefoot.DescribeProof.Forms.Selection
public import Whitefoot.DescribeProof.Forms.Returning.ScopeDue
public import Whitefoot.DescribeProof.Forms.Returning.ScopeStates

/-!
# What the acts of an edge bind and let leave (part L8, #2124)

The acts that let a root leave name a root of the machine's own, a slot of a
held value or what a binding refers to, and so none of a function's bindings
(`off_machine`, `off_referent`, `off_held`). What a statement binds is declared
by acts of its row: the names of a `let` (`let_name`, `destructure_field`,
`listed_acts`) and an arm's payload binders (`arm_acts`).

`kept_mk` puts the acts of an edge beside where it goes on (`Flows`): the edge
carries a binding that is due where it arrives (`Carries`).
-/

@[expose] public section


namespace Kernel.DescribeProof.Scope

open _root_.Kernel.DescribeProof.Formed
open _root_.Kernel.FormsProof (mapM_at)

variable {deferred : Tree → Prop}

variable {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
  {bound : List (String × Owned)} {f : SourceFn} {pos q : SPos} {s s0 : Tree} {z : String}

/-! ## Acts that let the root stay -/

/-- No act of the list lets the root leave the state. -/
def Off (z : String) (acts : List (Act σ)) : Prop := ∀ a ∈ acts, a ≠ .leave z

theorem off_nil : Off z ([] : List (Act σ)) := fun _ h => by cases h

theorem off_append {xs ys : List (Act σ)} (h : Off z xs) (h' : Off z ys) : Off z (xs ++ ys) :=
  fun a mem => (List.mem_append.1 mem).elim (h a) (h' a)

theorem off_cons {a : Act σ} {acts : List (Act σ)} (h : a ≠ .leave z) (rest : Off z acts) : Off z (a :: acts) :=
  fun b mem => (List.mem_cons.1 mem).elim (fun e => e ▸ h) (rest b)

theorem off_one {a : Act σ} (h : a ≠ .leave z) : Off z [a] := off_cons h off_nil

theorem off_pairs {α : Type _} {l : List α} {g : α → Act σ} (h : ∀ x ∈ l, g x ≠ .leave z) : Off z (l.map g) := by
  intro a mem
  obtain ⟨x, there, rfl⟩ := List.mem_map.1 mem
  exact h x there

theorem off_flat {α : Type _} {l : List α} {g : α → List (Act σ)} (h : ∀ x ∈ l, Off z (g x)) : Off z (l.flatMap g) := by
  intro a mem
  obtain ⟨x, there, mem⟩ := List.mem_flatMap.1 mem
  exact h x there a mem

theorem off_take {acts : List (Act σ)} {n : Nat} (h : Off z acts) : Off z (acts.take n) :=
  fun a mem => h a (List.mem_of_mem_take mem)

theorem off_drop {acts : List (Act σ)} {n : Nat} (h : Off z acts) : Off z (acts.drop n) :=
  fun a mem => h a (List.mem_of_mem_drop mem)

theorem off_filter {acts : List (Act σ)} {p : Act σ → Bool} (h : Off z acts) : Off z (acts.filter p) :=
  fun a mem => h a (List.mem_filter.1 mem).1

theorem off_rootless {acts : List (Act σ)} (h : Rootless acts) : Off z acts := fun a mem e => by
  have := h a mem
  rw [e] at this
  cases this

theorem off_plain {acts : List (Act σ)} (h : Formed.Plain acts) : Off z acts := fun a mem e => by
  have := h a mem
  rw [e] at this
  cases this

theorem off_within {acts : List (Act σ)} (h : Within acts) : Off z acts := fun a mem e => by
  have := h a mem
  rw [e] at this
  cases this

theorem Binds.left {xs ys : List (Act σ)} (h : Binds z xs) : Binds z (xs ++ ys) := by
  obtain ⟨x, v, ver, mem⟩ := h
  exact ⟨x, v, ver, List.mem_append_left _ mem⟩

theorem Binds.right {xs ys : List (Act σ)} (h : Binds z ys) : Binds z (xs ++ ys) := by
  obtain ⟨x, v, ver, mem⟩ := h
  exact ⟨x, v, ver, List.mem_append_right _ mem⟩

theorem binds_one {x v ver : String} : Binds z ([.declare x z v ver] : List (Act σ)) :=
  ⟨x, v, ver, List.mem_cons_self⟩

section Real

variable (reads : StateReading src prm sp bound) (hf : f ∈ src.fns) (real : z ∈ bindingRoots f)
include reads hf real

theorem off_machine {w : String} (hw : w ∈ RootTypes.machineWords) (p : SPos) :
    (Act.leave (binderName w p) : Act σ) ≠ .leave z := fun e => by
  have e := Act.leave.inj e
  exact RootTypes.machine_no_binding reads hf ⟨w, hw, p, rfl⟩ (e ▸ real)

theorem off_referent (y : String) : (Act.leave (referentName y) : Act σ) ≠ .leave z := fun e =>
  RootTypes.binding_no_referent reads hf real y (Act.leave.inj e).symm

theorem off_held {m : PartMove} (held : RootTypes.Numbered m.held) (p : SPos) :
    Off z ((m.names p).map fun (_, r) => (Act.leave r : Act σ)) := by
  refine off_pairs fun x mem e => ?_
  obtain ⟨y, there, rfl⟩ := List.mem_map.1 mem
  obtain ⟨i, hi⟩ := List.getElem?_of_mem there
  have e := Act.leave.inj e
  exact RootTypes.slot_no_binding reads hf ⟨(i, none), p, by rw [held i y hi]⟩ (e ▸ real)

/-- Collection ends only indexed operand slots, disjoint from source bindings. -/
theorem off_collection {p : SPos} {s : Tree} (stands : stmtAt f.body p = some s)
    (kind : s.stmt.prod = "return_stmt") :
    Off z ((listedEndsAt f p).map (Act.leave (σ := σ))) := by
  refine off_pairs fun r mem eq => ?_
  simp only [listedEndsAt, stands, Option.map_some, Option.getD_some, listedOperandEnds,
    List.mem_reverse, List.mem_flatMap] at mem
  obtain ⟨⟨e, i⟩, item, inside⟩ := mem
  obtain ⟨m, saved, x, hx, root⟩ := ListedItem.mem_operandRoots.mp inside
  have moved : partMove? (scopeAt f p) (.node "return_stmt" [e]) = some m := saved
  have numbered : RootTypes.Numbered m.held := by
    refine (RootTypes.partMove_restored moved fun t ht => ?_).1
    have ht : t ∈ [e].filter (·.prod == "expr") := ht
    rw [List.mem_singleton.mp (List.mem_filter.mp ht).1]
    refine RootTypes.row_written (RootTypes.root_of (RootTypes.stmt_derived reads hf stands)) ?_
    rw [rowExprs, kind]
    exact List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp item)
  have key : z = binderName (listedKey i x.1) p := (Act.leave.inj eq).symm.trans root
  exact RootTypes.slot_no_binding reads hf (RootTypes.saved_slot numbered hx (some i) p) (key ▸ real)

/-- Nor is a slot that leaves before a transfer. -/
theorem off_transfer (p : SPos) : Off z (heldAtTransfer (σ := σ) f p) := by
  intro act listed e
  unfold heldAtTransfer at listed
  obtain ⟨⟨_, root⟩, named, rfl⟩ := List.mem_map.1 listed
  obtain ⟨m, hm, mem⟩ := List.mem_flatMap.1 named
  obtain ⟨s0, stands, moves⟩ := Option.bind_eq_some_iff.1 (Option.mem_toList.1 hm)
  have held := (RootTypes.partMove_restored moves fun e he =>
    RootTypes.row_written (RootTypes.root_of (RootTypes.stmt_derived reads hf stands)) he).1
  exact off_held (σ := σ) reads hf real held p _ (List.mem_map.2 ⟨_, mem, rfl⟩) e

end Real

/-! ## The edges that carry the root -/

/-- Each edge of the list carries the root. -/
def Kept (deferred : Tree → Prop) (f : SourceFn) (z : String) (es : List (SymEdge σ)) : Prop := ∀ e ∈ es, Carries (Due deferred f z) z e

theorem kept_nil : Kept deferred f z ([] : List (SymEdge σ)) := fun _ h => by cases h

theorem kept_append {xs ys : List (SymEdge σ)} (h : Kept deferred f z xs) (h' : Kept deferred f z ys) : Kept deferred f z (xs ++ ys) :=
  fun e mem => (List.mem_append.1 mem).elim (h e) (h' e)

theorem kept_flat {α : Type _} {l : List α} {g : α → List (SymEdge σ)} (h : ∀ x ∈ l, Kept deferred f z (g x)) :
    Kept deferred f z (l.flatMap g) := by
  intro e mem
  obtain ⟨x, there, mem⟩ := List.mem_flatMap.1 mem
  exact h x there e mem

theorem kept_map {es : List (SymEdge σ)} {g : SymEdge σ → SymEdge σ}
    (same : ∀ e, (g e).src = e.src ∧ (g e).dst = e.dst ∧ (g e).acts = e.acts ∧ (g e).call = e.call)
    (h : Kept deferred f z es) : Kept deferred f z (es.map g) := by
  intro e mem
  obtain ⟨e', there, rfl⟩ := List.mem_map.1 mem
  obtain ⟨at_, to, acts, call⟩ := same e'
  unfold Carries
  rw [at_, to, acts, call]
  exact h e' there

theorem kept_mk {pt : SourcePt} {est : List String} {k : Nat} {to : Option Arrival} {acts : List (Act σ)}
    {call : Option (SymCall σ)} {owns : List (String × String)} {b : Prop}
    (flows : Flows deferred f z pt.pos pt.phase est to b) (off : Off z acts) (offCall : ∀ c, call = some c → Off z c.after)
    (binds : b → Due deferred f z pt.pos pt.phase ∨ Binds z acts ∨ ∃ c, call = some c ∧ Binds z c.after) :
    Kept deferred f z (mkEdge f pt est k to acts call owns) := by
  intro e he
  unfold mkEdge at he
  obtain ⟨⟨⟨p, phase⟩, passed⟩, there, he⟩ := List.mem_map.1 he
  obtain ⟨a, eq, through⟩ := Option.map_eq_some_iff.1 (Option.mem_toList.1 there)
  have flow := flows a eq
  rw [through] at flow
  have leaves : z ∉ leavingRootsBy posInfo f pt.pos pt.phase p phase est →
      Off z ((leavingRootsBy posInfo f pt.pos pt.phase p phase est).map (Act.leave (σ := σ))) := fun no =>
    off_pairs fun x mem e => no (Act.leave.inj e ▸ mem)
  cases call with
  | none =>
    subst he
    intro due
    obtain ⟨no, from_⟩ := flow due
    refine ⟨fun mem => off_append off (leaves no) _ mem rfl, fun c h => ?_, ?_⟩
    · have h : (none : Option (SymCall σ)) = some c := h
      cases h
    · rcases from_ with h | h
      · exact .inl h
      · rcases binds h with h | h | ⟨_, h, _⟩
        · exact .inl h
        · exact .inr (.inl h.left)
        · cases h
  | some c =>
    subst he
    intro due
    obtain ⟨no, from_⟩ := flow due
    refine ⟨fun mem => off _ mem rfl, fun c' h => ?_, ?_⟩
    · have h : some { c with after := c.after ++ (leavingRootsBy posInfo f pt.pos pt.phase p phase est).map Act.leave } =
        some c' := h
      cases h
      exact fun mem => off_append (offCall c rfl) (leaves no) _ mem rfl
    · rcases from_ with h | h
      · exact .inl h
      · rcases binds h with h | h | ⟨c1, h, made⟩
        · exact .inl h
        · exact .inr (.inl h)
        · cases h
          exact .inr (.inr ⟨_, rfl, made.left⟩)

/-! ## The names of a statement -/

theorem mapM_image {α β : Type} {g : α → Option β} {l : List α} {bs : List β} (h : l.mapM g = some bs) {x : α}
    (mem : x ∈ l) : ∃ y ∈ bs, g x = some y := by
  obtain ⟨i, hi⟩ := List.getElem?_of_mem mem
  obtain ⟨y, at_, eq⟩ := (mapM_at h i).1 x hi
  exact ⟨y, List.mem_of_getElem? at_, eq⟩

theorem zip_image {α β : Type} {l : List α} {l' : List β} (len : l'.length = l.length) {y : β} (mem : y ∈ l') :
    ∃ x, (x, y) ∈ l.zip l' := by
  obtain ⟨i, hi⟩ := List.getElem?_of_mem mem
  have lt := (List.getElem?_eq_some_iff.1 hi).1
  exact ⟨l[i]'(len ▸ lt), List.mem_of_getElem? (i := i)
    (List.getElem?_zip_eq_some.2 ⟨List.getElem?_eq_getElem (len ▸ lt), hi⟩)⟩

theorem value_kind {v : Tree} (h : valueForm? s = some v) : v.prod = "value_if" ∨ v.prod = "value_match" := by
  unfold valueForm? at h
  split at h
  · have kind : (v.prod == "value_if" || v.prod == "value_match") = true := by
      have is := List.find?_some h
      exact is
    exact (Bool.or_eq_true_iff.1 kind).imp eq_of_beq eq_of_beq
  · cases h

/-- A row of a `let`'s own takes no value of a conditional or a `match`. -/
theorem let_plain (h : (testKind? s).getD s.prod = "let_stmt") : valueForm? s = none := by
  cases found : valueForm? s with
  | none => rfl
  | some v =>
    unfold testKind? at h
    rw [found, Option.getD_some] at h
    rcases value_kind found with e | e
    · rw [e] at h
      exact absurd (show ("if_stmt" : String) = "let_stmt" from h) (by decide)
    · rw [e] at h
      exact absurd (show ("match_stmt" : String) = "let_stmt" from h) (by decide)

/-- A statement of another kind is dispatched by its production. -/
theorem kind_of {p : String} (is : s.prod = p)
    (no : ["let_stmt", "if_stmt", "value_if", "match_stmt", "value_match"].contains p = false) :
    (testKind? s).getD s.prod = p := by
  have ne : ∀ w ∈ ["let_stmt", "if_stmt", "value_if", "match_stmt", "value_match"], s.prod ≠ w := fun w mem e => by
    rw [← is, e, List.contains_iff_mem.2 mem] at no
    cases no
  have none_ : valueForm? s = none := by
    unfold valueForm?
    rw [ite_eq_right (by simpa using ne "let_stmt" (by simp))]
  unfold testKind?
  rw [none_, Option.getD_none]
  split
  · next e => exact absurd e (ne _ (by simp))
  · next e => exact absurd e (ne _ (by simp))
  · next e => exact absurd e (ne _ (by simp))
  · next e => exact absurd e (ne _ (by simp))
  · exact is

theorem let_kind (is : s.prod = "let_stmt") (none_ : valueForm? s = none) :
    (testKind? s).getD s.prod = "let_stmt" := by
  unfold testKind?
  rw [none_, Option.getD_none, is] <;> rfl

theorem if_kind (h : (testKind? s).getD s.prod = "if_stmt") :
    ((valueForm? s).getD s).prod = "if_stmt" ∨ ((valueForm? s).getD s).prod = "value_if" := by
  unfold testKind? at h
  split at h
  · next e => exact .inl e
  · next e => exact .inr e
  · exact absurd (show ("match_stmt" : String) = "if_stmt" from h) (by decide)
  · exact absurd (show ("match_stmt" : String) = "if_stmt" from h) (by decide)
  · have is : s.prod = "if_stmt" := h
    have none_ : valueForm? s = none := by
      unfold valueForm?
      rw [is] <;> rfl
    rw [none_]
    exact .inl is

/-- A `match` has a block for each arm. -/
theorem match_blocks (self : s.stmt = s)
    (h : (RootTypes.matched s).prod = "match_stmt" ∨ (RootTypes.matched s).prod = "value_match") :
    (blocksOf s).length = (armsOf s).length := by
  have each : ∀ t : Tree, t.prod = "match_stmt" ∨ t.prod = "value_match" →
      (formBlocks t).length = (t.kids.filter fun k : Tree => k.prod == "arm").length := by
    intro t is
    unfold formBlocks
    rcases is with e | e
    · rw [e]
      exact List.length_map _
    · rw [e]
      exact List.length_map _
  unfold RootTypes.matched at h
  unfold blocksOf armsOf
  dsimp only
  rw [self]
  cases found : valueForm? s with
  | none =>
    rw [found] at h
    exact each _ h
  | some v =>
    rw [found] at h
    exact each _ h

section Rows

variable (reads : StateReading src prm sp bound) (hf : f ∈ src.fns) (stands : stmtAt f.body pos = some s0)

/-- A name a statement binds after it is one its row does. -/
theorem own_row (B : SameBinds s0 s) (stands : stmtAt f.body pos = some s0) (mem : z ∈ own f pos) :
    ∃ x ∈ bindsAfter s, z = binderName x pos := by
  unfold own at mem
  rw [stands] at mem
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 mem
  exact ⟨x, by rw [B.after]; exact hx, rfl⟩

theorem inner_row (B : SameBinds s0 s) (other : s.prod ≠ "expr_stmt") {k : Nat} {blk : SPos}
    (mem : z ∈ (boundIn s0 k blk).map (·.2)) : ∃ x ∈ bindsIn s k, z = binderName x blk := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 mem
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he
  exact ⟨x, by rw [B.inside other]; exact List.mem_reverse.1 hx, rfl⟩

/-- What a row's `let` takes a value of is what its statement does. -/
theorem row_form : ∃ g : Tree → Tree, (∀ k, (g k).prod = k.prod) ∧
    valueForm? (RootTypes.rowStmt f pos s0) = (valueForm? s0.stmt).map g := by
  have prod := RootTypes.rowStmt_prod f pos s0
  by_cases is : s0.stmt.prod = "let_stmt"
  · obtain ⟨g, eq, _, same, _⟩ := row_let (f := f) (pos := pos) is
    refine ⟨g, same, ?_⟩
    unfold valueForm?
    rw [ite_eq_left (by rw [prod, is]; decide), ite_eq_left (by rw [is]; decide), eq, List.find?_map]
    have comp : ((fun k : Tree => k.prod == "value_if" || k.prod == "value_match") ∘ g) =
        fun k : Tree => k.prod == "value_if" || k.prod == "value_match" :=
      funext fun k => by simp only [Function.comp_apply, same]
    rw [comp]
  · refine ⟨id, fun _ => rfl, ?_⟩
    unfold valueForm?
    rw [ite_eq_right (by rw [prod]; simpa using is), ite_eq_right (by simpa using is)]
    rfl

theorem form_prod : ((valueForm? s0.stmt).getD s0.stmt).prod =
    ((valueForm? (RootTypes.rowStmt f pos s0)).getD (RootTypes.rowStmt f pos s0)).prod := by
  obtain ⟨g, same, eq⟩ := row_form (f := f) (pos := pos) (s0 := s0)
  rw [eq]
  cases valueForm? s0.stmt with
  | none => exact (RootTypes.rowStmt_prod f pos s0).symm
  | some v => exact (same v).symm

include reads hf stands

/-- A `let` that takes a value by one of the parts that say how binds one name,
which its row has where the source does. -/
theorem let_name (is : (RootTypes.rowStmt f pos s0).prod = "let_stmt") {r a : Tree} {x : Tok} {rest : List Tree}
    (mem : r ∈ (RootTypes.rowStmt f pos s0).kids) (right : r.prod ∈ letRights)
    (kids : (RootTypes.rowStmt f pos s0).kids = a :: .leaf x :: rest) :
    bindsAfter (RootTypes.rowStmt f pos s0) = [x.text] := by
  have is0 : s0.stmt.prod = "let_stmt" := by rwa [RootTypes.rowStmt_prod] at is
  obtain ⟨g, eq, leaf, prod, _⟩ := row_let (f := f) (pos := pos) is0
  rw [eq] at mem
  obtain ⟨r0, mem0, rfl⟩ := List.mem_map.1 mem
  obtain ⟨k', x', o, shape, _, _, binds⟩ := RootTypes.name_after
    (RootTypes.root_of (RootTypes.stmt_derived reads hf stands)) is0 mem0 (prod r0 ▸ right)
  rw [eq, shape] at kids
  have kids : [g (.leaf k'), g (.leaf x'), g (.leaf o), g r0] = a :: .leaf x :: rest := kids
  have same := (List.cons.inj (List.cons.inj kids).2).1
  rw [leaf] at same
  cases same
  rw [(row_binds reads hf stands).after, binds]

/-- What a starting call's statement binds. -/
theorem spawn_name {x : String} {ck : List Tree} (h : spawnBinding? (RootTypes.rowStmt f pos s0) = some (x, ck)) :
    bindsAfter (RootTypes.rowStmt f pos s0) = [x] := by
  obtain ⟨is, k, t, rest, rhs, _, kids, rfl, right, _, _⟩ :=
    RootTypes.spawn_let h (row_binds reads hf stands).self
  exact let_name reads hf stands is (List.mem_of_find?_eq_some right)
    (by rw [RootTypes.found_prod right]; decide) kids

/-- A name a destructuring binds is one of a field the row reads. -/
theorem destructure_field (is : (RootTypes.rowStmt f pos s0).prod = "let_stmt") {k : String}
    (form : formOf (RootTypes.rowStmt f pos s0) = some (k, "destructure")) {b : String}
    (mem : b ∈ bindsAfter (RootTypes.rowStmt f pos s0)) :
    ∃ fld, (fld, b) ∈ (((RootTypes.rowStmt f pos s0).kids.filter (·.prod == "fieldbind_list")).flatMap Tree.kids).filterMap
      fun fb => match fb.kids with
        | [.leaf fld, _, .leaf b] => some (fld.text, b.text)
        | _ => none := by
  have is0 : s0.stmt.prod = "let_stmt" := by rwa [RootTypes.rowStmt_prod] at is
  obtain ⟨g, eq, _, prod, lists⟩ := row_let (f := f) (pos := pos) is0
  unfold bindsAfter at mem
  dsimp only at mem
  rw [(row_binds reads hf stands).self, ite_eq_right (by rw [is]; decide), form] at mem
  have mem : b ∈ (match (RootTypes.rowStmt f pos s0).kids.find? (·.prod == "fieldbind_list") with
      | some (fl : Tree) => (fl.kids.filter (fun k : Tree => k.prod == "fieldbind")).filterMap fun (fb : Tree) =>
          match fb.kids with
          | [_, _, .leaf b] => some b.text
          | _ => none
      | none => []) := mem
  cases found : (RootTypes.rowStmt f pos s0).kids.find? (·.prod == "fieldbind_list") with
  | none =>
    rw [found] at mem
    cases mem
  | some fl =>
    rw [found] at mem
    obtain ⟨fb, hfb, e⟩ := List.mem_filterMap.1 mem
    obtain ⟨hfb, isb⟩ := List.mem_filter.1 hfb
    have isList := RootTypes.found_prod found
    have inside := List.mem_of_find?_eq_some found
    have written : fl ∈ s0.stmt.kids := by
      rw [eq] at inside
      obtain ⟨fl0, there, same⟩ := List.mem_map.1 inside
      have bare := lists fl0 (by rw [← prod, same]; exact isList)
      rwa [← same, bare]
    have derived := (((RootTypes.stmt_derived reads hf stands).kid written).kid hfb).self
    obtain ⟨ks, node⟩ := RootTypes.node_of (x := fb) (q := "fieldbind") (eq_of_beq isb) (by decide)
    subst node
    obtain ⟨pr, hp, shape⟩ := derived
    have rhs : pr.rhs = .seq [.term .ident, .k ":", .term .ident] :=
      DeliveryProof.rhs_of (n := "fieldbind") (by decide +kernel) hp
    rw [rhs] at shape
    obtain ⟨_, _, rfl, first, _⟩ := DeliveryProof.inv_seqCons shape
    obtain ⟨fld, rfl, _⟩ := DeliveryProof.inv_term first
    dsimp only [Tree.kids] at e
    split at e
    · next y y' b' kids =>
      cases e
      refine ⟨fld.text, List.mem_filterMap.2 ⟨_, List.mem_flatMap.2 ⟨fl, List.mem_filter.2
        ⟨inside, by simpa using isList⟩, hfb⟩, ?_⟩⟩
      have first : y = .leaf fld := (List.cons.inj kids).1.symm
      show (match ([Tree.leaf fld] ++ _ : List Tree) with
        | [.leaf fld, _, .leaf b] => some (fld.text, b.text)
        | _ => none) = _
      rw [kids, first] <;> rfl
    · cases e

omit stands in
/-- What a delivery binds is what the statement that takes the value does. -/
theorem init_own {x : String} (h : enclosingInit f.body pos = some (q, x)) (mem : z ∈ own f q) : z = binderName x q := by
  unfold enclosingInit at h
  obtain ⟨at_, _, found⟩ := List.exists_of_findSome?_eq_some h
  cases hs : stmtAt f.body at_ with
  | none =>
    rw [hs] at found
    cases found
  | some s1 =>
    rw [hs] at found
    dsimp only at found
    split at found
    · next v k y rest value hk =>
      cases found
      obtain ⟨is, mem', right⟩ := RootTypes.value_right value
      obtain ⟨k', y', o, shape, _, _, binds⟩ :=
        RootTypes.name_after (RootTypes.root_of (RootTypes.stmt_derived reads hf hs)) is mem' right
      have same : y' = y := by
        rw [shape] at hk
        have e := (List.cons.inj (List.cons.inj hk).2).1
        cases e
        rfl
      unfold own at mem
      rw [hs] at mem
      dsimp only at mem
      rw [binds] at mem
      rw [← same]
      exact List.mem_singleton.1 mem
    · cases found

/-- What a conditional's row says of its statement: it binds nothing in its
blocks, and has a block for each way where it gives a value. -/
theorem if_row (h : (testKind? (RootTypes.rowStmt f pos s0)).getD (RootTypes.rowStmt f pos s0).prod = "if_stmt") :
    s0.stmt.prod ≠ "for_stmt" ∧ s0.stmt.prod ≠ "atomic_stmt" ∧ (∀ k blk, boundIn s0 k blk = []) ∧
      (z ∈ own f pos → 2 ≤ (blocksOf s0).length) := by
  have kind := if_kind h
  rw [← form_prod] at kind
  have derived := RootTypes.stmt_derived reads hf stands
  have noFor : s0.stmt.prod ≠ "for_stmt" := fun e => by
    have none_ : valueForm? s0.stmt = none := by simp [valueForm?, e]
    rw [none_, Option.getD_none, e] at kind
    exact absurd kind (by decide)
  have noAtomic : s0.stmt.prod ≠ "atomic_stmt" := fun e => by
    have none_ : valueForm? s0.stmt = none := by simp [valueForm?, e]
    rw [none_, Option.getD_none, e] at kind
    exact absurd kind (by decide)
  have bare := RootTypes.stmt_same (RootTypes.stmt_bare_at reads hf stands)
  refine ⟨noFor, noAtomic, fun k blk => ?_, fun mem => ?_⟩
  · rcases kind with e | e
    · exact bound_none derived bare e (by decide) if_no_arm noFor noAtomic
    · exact bound_none derived bare e (by decide) value_if_no_arm noFor noAtomic
  · have is : s0.stmt.prod = "let_stmt" := by
      by_cases is : s0.stmt.prod = "let_stmt"
      · exact is
      · rw [own_none stands is] at mem
        cases mem
    cases found : valueForm? s0.stmt with
    | none =>
      rw [found, Option.getD_none, is] at kind
      exact absurd kind (by decide)
    | some v =>
      rw [found, Option.getD_some] at kind
      have form : v.prod = "value_if" := by
        rcases value_kind found with e | e
        · exact e
        · rw [e] at kind
          exact absurd kind (by decide)
      obtain ⟨ks, rfl⟩ := RootTypes.node_of form (by decide)
      have inner := StatementNodes.down_value (RootTypes.each_down RootTypes.Derived) derived found
      unfold blocksOf
      dsimp only
      rw [found]
      exact value_if_blocks inner.self

/-- What a `match`'s row says of its statement. -/
theorem match_row (h : (testKind? (RootTypes.rowStmt f pos s0)).getD (RootTypes.rowStmt f pos s0).prod = "match_stmt") :
    s0.stmt.prod ≠ "for_stmt" ∧ s0.stmt.prod ≠ "atomic_stmt" ∧ (RootTypes.rowStmt f pos s0).prod ≠ "expr_stmt" ∧
      (armsOf (RootTypes.rowStmt f pos s0)).length = (blocksOf s0).length ∧
      ∀ a ∈ armsOf (RootTypes.rowStmt f pos s0), ∃ tk rest, a.kids = .leaf tk :: rest := by
  have B := row_binds reads hf stands
  have no : ∀ p, ["let_stmt", "if_stmt", "value_if", "match_stmt", "value_match"].contains p = false →
      p ≠ "match_stmt" → (RootTypes.rowStmt f pos s0).prod ≠ p := fun p other ne is =>
    ne ((kind_of is other).symm.trans h)
  have expr := no "expr_stmt" (by decide) (by decide)
  refine ⟨fun e => no "for_stmt" (by decide) (by decide) (B.prod.trans e),
    fun e => no "atomic_stmt" (by decide) (by decide) (B.prod.trans e), expr,
    (match_blocks B.self (RootTypes.matched_kind h)).symm.trans B.blocks, fun a mem => ?_⟩
  rw [B.arms expr] at mem
  have derived := RootTypes.stmt_derived reads hf stands
  unfold armsOf at mem
  dsimp only at mem
  obtain ⟨mem, isArm⟩ := List.mem_filter.1 mem
  have inner : RootTypes.Each RootTypes.Derived ((valueForm? s0.stmt).getD s0.stmt) := by
    cases found : valueForm? s0.stmt with
    | none => exact derived
    | some v => exact StatementNodes.down_value (RootTypes.each_down RootTypes.Derived) derived found
  have arm := (inner.kid mem).self
  obtain ⟨ks, rfl⟩ := RootTypes.node_of (eq_of_beq isArm) (by decide)
  obtain ⟨pr, hp, shape⟩ := arm
  obtain ⟨tk, rest, eq, _⟩ := _root_.Kernel.FormsProof.arm_kids (.ref hp shape)
  exact ⟨tk, rest, eq⟩

omit reads in
/-- A row that starts a call in a `let` is that of a statement which does. -/
theorem started_binds {ty : SourceTyping} (accepts : sourceRejections prm src ty = [])
    (is : (RootTypes.rowStmt f pos s0).prod = "let_stmt") {rhs e : Tree}
    (right : (RootTypes.rowStmt f pos s0).kids.find? (·.prod == "ordinary_let_rhs") = some rhs)
    (expr : rhs.kids.find? (·.prod == "expr") = some e) {x : String × List (String × Tree)}
    (call : startedCall? prm src f.name e = some x) : spawnBinding? s0 ≠ none := by
  have carries : SourceStarts.Carries (scopeAt f pos) s0.stmt (RootTypes.rowStmt f pos s0) := by
    unfold RootTypes.rowStmt
    split
    · next m moved => exact .inr ⟨m, moved, rfl⟩
    · exact .inl rfl
  have marked : ∃ ck, spawnCall? e = some ck := by
    unfold startedCall? at call
    split at call
    · rename_i spawned
      exact SourceStarts.spawnOf_marked spawned
    · obtain ⟨⟨t, args⟩, found, _⟩ := Option.map_eq_some_iff.1 call
      exact SourceStarts.instance_call found
  obtain ⟨ck, started⟩ := marked
  have some_ := (SourceStarts.let_start accepts hf stands carries is right expr started).1
  intro none_
  rw [none_] at some_
  cases some_

end Rows

/-! ## The acts of a `match`'s arm -/

/-- What an arm binds its payloads from holds and drops without letting the root
leave. -/
def HoldsOff (z : String) (m : Option (Matched σ)) : Prop := Gives m fun m => Off z m.hold ∧ Off z m.drop

theorem value_off {r v : String} (h : (Act.leave r : Act σ) ≠ .leave z) :
    HoldsOff (σ := σ) z (some (.value r v)) :=
  gives_some ⟨off_one nofun, off_one h⟩

theorem matched_off (rd : ActReads σ) (refOf : σ.Ty → Option σ.Ty) (fuel : Nat) {r : String} (v : String) (e : Tree)
    (h : (Act.leave r : Act σ) ≠ .leave z) : HoldsOff z (matchedOf rd refOf fuel r v e) := by
  have plain : ∀ m : Matched σ, m.hold = [] → m.drop = [] → HoldsOff z (some m) := fun m hh hd =>
    gives_some ⟨hh ▸ off_nil, hd ▸ off_nil⟩
  have place : ∀ p : Tree, HoldsOff z ((placeActs rd v fuel p).bind fun (_, q) =>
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
    · exact value_off h
  · exact value_off h

theorem getD_at {α β : Type _} {o : Option α} {F : α → Option (List β)} {k : Nat} {x : β}
    (h : ((o.bind F).getD [])[k]? = some x) : ∃ a l, o = some a ∧ F a = some l ∧ l[k]? = some x := by
  cases o with
  | none =>
    have h : ([] : List β)[k]? = some x := h
    simp at h
  | some a =>
    have h : ((F a).getD [])[k]? = some x := h
    cases made : F a with
    | none =>
      rw [made] at h
      have h : ([] : List β)[k]? = some x := h
      simp at h
    | some l =>
      rw [made] at h
      exact ⟨a, l, rfl, made, h⟩

theorem payload_stays (m : Matched σ) (name variant field : String) :
    Gives (m.payload name variant field) fun a => a ≠ .leave z := by
  unfold Matched.payload
  split
  · exact gives_map (gives_any _) fun _ _ => nofun
  · exact gives_map (gives_any _) fun _ _ => nofun
  · split
    · exact gives_some nofun
    · exact gives_map (gives_any _) fun _ _ => nofun

/-- The acts of each arm's edge declare what the arm binds. -/
theorem arm_acts {t : Tree} {v : String} {m : Option (Matched σ)} {pattern : Tree → Option ArmPattern}
    {A : Nat → String} {N : Nat → String → String} {after : List (Act σ)} (self : t.stmt = t)
    (plain : t.prod ≠ "for_stmt") (still : t.prod ≠ "atomic_stmt")
    (words : ∀ a ∈ armsOf t, ∃ tk rest, a.kids = .leaf tk :: rest) (off : Off z after) (holds : HoldsOff z m)
    {steps : List (Act σ)} {est : List String} {k : Nat}
    (h : ((steps, est), k) ∈ ((((armsOf t).mapM pattern).bind fun pats => (armsOf t).zipIdx.mapM fun (a, k) =>
      let blk := pos ++ [k]
      let fact : Act σ := .arm v pats k (A k)
      match (generalizing := false) m, armBinders a with
      | none, _ :: _ => none
      | none, [] => some (fact :: after, [])
      | some m, _ => (bindPayloads m (N k) blk a after).map fun binds =>
        (fact :: binds, (boundIn t k blk).map (·.2))).getD []).zipIdx) :
    k < (armsOf t).length ∧ Off z steps ∧ ∀ x ∈ bindsIn t k, Binds (binderName x (pos ++ [k])) steps := by
  obtain ⟨pats, l, _, made, at_⟩ := getD_at (List.mem_zipIdx_iff_getElem?.1 h)
  obtain ⟨⟨a, k'⟩, hy, e⟩ := (mapM_at made k).2 _ at_
  rw [List.getElem?_zipIdx] at hy
  obtain ⟨a', ha, same⟩ := Option.map_eq_some_iff.1 hy
  simp only [Nat.zero_add, Prod.mk.injEq] at same
  obtain ⟨rfl, rfl⟩ := same
  have names : bindsIn t k = (armBinders a').map (·.2) := by
    unfold bindsIn
    dsimp only
    rw [self, ite_eq_right (by simpa using plain), ite_eq_right (by simpa using still), ha]
    rfl
  refine ⟨(List.getElem?_eq_some_iff.1 ha).1, ?_⟩
  dsimp only at e
  cases m with
  | none =>
    cases none_ : armBinders a' with
    | cons b bs =>
      rw [none_] at e
      cases e
    | nil =>
      rw [none_] at e
      cases e
      refine ⟨off_cons nofun off, fun x hx => ?_⟩
      rw [names, none_] at hx
      cases hx
  | some mat =>
    obtain ⟨hold, drop⟩ := holds mat rfl
    obtain ⟨binds, hb, e⟩ := Option.map_eq_some_iff.1 e
    cases e
    unfold bindPayloads at hb
    split at hb
    · next tok rest b bs kids binders =>
      obtain ⟨takes, ht, hb⟩ := Option.bind_eq_some_iff.1 hb
      cases hb
      have each : ∀ y ∈ takes, y.1 ≠ .leave z ∧ y.2 ≠ .leave z := by
        refine gives_mapM (P := fun y : Act σ × Act σ => y.1 ≠ .leave z ∧ y.2 ≠ .leave z) _
          (fun ⟨_, _⟩ _ => ?_) takes ht
        exact gives_bind (payload_stays _ _ _ _) fun _ ha => gives_some ⟨ha, nofun⟩
      refine ⟨off_cons nofun (off_append (off_append (off_append (off_append hold (off_pairs fun y hy => (each y hy).1))
        off) (off_pairs fun y hy => (each y hy).2)) drop), fun x hx => ?_⟩
      rw [names, binders] at hx
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
      obtain ⟨y, hy, made'⟩ := mapM_image ht hp
      obtain ⟨take, _, made'⟩ := Option.bind_eq_some_iff.1 made'
      cases made'
      exact ⟨_, _, _, List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _
        (List.mem_map.2 ⟨_, hy, rfl⟩)))⟩
    · next no =>
      cases hb
      refine ⟨off_cons nofun off, fun x hx => ?_⟩
      obtain ⟨tk, rest, kids⟩ := words a' (List.mem_of_getElem? ha)
      rw [names] at hx
      cases binders : armBinders a' with
      | nil =>
        rw [binders] at hx
        cases hx
      | cons b bs => exact (no _ _ _ _ kids binders).elim

/-! ## The points after a return -/

/-- Past the join of the activation's calls a return goes to their end or to the
release of its owners. -/
theorem via_late {pt : SourcePt} {taken : List String} {p : Nat} (at_ : pt.phase = 9 ∨ pt.phase = 14)
    (h : leavesVia prm f s pt taken = some p) : p = 4 ∨ p = 9 := by
  unfold leavesVia at h
  dsimp only at h
  rcases at_ with e | e
  · rw [e] at h
    repeat' split at h
    all_goals first
      | (cases h
         simp
         done)
      | (simp at h
         done)
      | (exfalso
         omega)
      | (exfalso
         simp_all
         done)
  · rw [e] at h
    repeat' split at h
    all_goals first
      | (cases h
         simp
         done)
      | (simp at h
         done)
      | (exfalso
         omega)
      | (exfalso
         simp_all
         done)

end Kernel.DescribeProof.Scope
