import Whitefoot.TypeProof.ArgumentChildren
import Whitefoot.TypeProof.ArgumentLists

/-! # Local induction over a complete written prefix

The two projections used here concern type elaboration and TYPE-8.
Functions carry their children in the expansion tree even though the
type reader skips their entire prefix. -/

namespace Kernel.L3.ArgumentExpansion

open Modules (BoundUnit Site TyW WTok)

variable {sc : NameScope} {u : BoundUnit} {pt : Point} {s : Site}
    {q : Modules.Path} {w : TyW} {ws qualifier : List TyW}

/-- The first token uses one recursion step. Its child read therefore
starts with exactly the same fuel and empty memo as the list projection. -/
theorem TypeInputs.named {ts : List Ty} {found : Found} (inputs : TypeInputs sc pt s ws ts)
    (columns : TypeColumns) (hit : lookup sc (typeNameUse q pt s) = .ok found) :
    ∃ args, elabTy sc pt s (.name q ws.length :: ws.flatten) = .ok (namedTy found args sc) ∧
      args.filterMap (fun | .ty t => some t | _ => none) = ts := by
  obtain ⟨args, read, types⟩ := columns inputs
  refine ⟨args, ?_, types⟩
  simp only [elabArgs] at read
  simp only [elabTy, elabArgs, List.length_cons, elabItems, Bool.false_eq_true, ↓reduceIte, hit,
    StateT.run_bind]
  let binding := fun r b => bindingItems (FullArguments.bound sc.p) sc r b
  cases step : (elabItems binding sc pt s true (ws.flatten.length + 1) ws.length ws.flatten).run [] with
  | error => rw [step] at read; cases read
  | ok pair =>
    obtain ⟨⟨as, rest⟩, memo⟩ := pair
    rw [step] at read
    cases read
    first | rfl | (rw [step] <;> rfl)

private theorem Children.named (children : Children sc pt s ws) (encoding : ArgumentEncoding)
    (columns : TypeColumns) (resolved : ∃ found, lookup sc (typeNameUse q pt s) = .ok found) :
    ∃ t, elabTy sc pt s (.name q ws.length :: ws.flatten) = .ok t ∧
      ∀ d ts cs, t = .named d ts cs → ContainsTypes sc pt s ws ts := by
  obtain ⟨found, hit⟩ := resolved
  obtain ⟨_, ts, _, inputs, contains, _⟩ := children.project encoding s
  obtain ⟨args, ok, rfl⟩ := inputs.named columns hit
  refine ⟨_, ok, ?_⟩
  intro d us cs eq
  unfold namedTy at eq
  split at eq <;> cases eq <;> exact contains

def RawPlacements (sc : NameScope) : Prop :=
  ∀ pt site qs q qualifier items, RawFunction sc pt site qs q qualifier items →
    PlacedItems sc pt site items

private theorem placed_child {inv : Inventory} {ts : List Ty} {t : Ty}
    (empty : noPlaceFormsList inv ts = []) (mem : t ∈ ts) : noPlaceForms inv t = [] := by
  induction ts with
  | nil => contradiction
  | cons x ts ih =>
    rw [noPlaceFormsList, List.append_eq_nil_iff] at empty
    rcases List.mem_cons.mp mem with rfl | later
    · exact empty.1
    · exact ih empty.2 later

private theorem primitive {kw : String} (known : (primTy kw).isSome = true) :
    ItemResult sc pt s [.prim kw] := by
  obtain ⟨t, hit⟩ := Option.isSome_iff_exists.mp known
  have part : ∃ a, (∀ d ts cs, t ≠ .named d ts cs) ∧ typePart a = some t := by
    have table := hit
    unfold primTy at table
    obtain ⟨entry, _, eq⟩ := Option.bind_eq_some_iff.mp table
    split at eq <;> cases eq
    · exact ⟨.int _ true, by simp, rfl⟩
    · exact ⟨.int _ false, by simp, rfl⟩
    · exact ⟨.float _, by simp, rfl⟩
    · exact ⟨.unit, by simp, rfl⟩
  obtain ⟨a, atom, part⟩ := part
  have ok : elabTy sc pt s [.prim kw] = .ok t := by
    simp only [elabTy, elabArgs, List.length_cons, List.length_nil, elabItems, hit]
    all_goals rfl
  exact .inl ⟨[a], .noCallbacks (.atom _ _ _ _ _ _ (by simp) ok atom part) (by simp)⟩

private theorem type_cases (t : Ty) :
    (∃ d ts cs, t = .named d ts cs) ∨ (∃ b e, t = .run b e) ∨
      ∃ a, (∀ d ts cs, t ≠ .named d ts cs) ∧ typePart a = some t := by
  cases t with
  | named d ts cs => exact .inl ⟨d, ts, cs, rfl⟩
  | run b e => exact .inr (.inl ⟨b, e, rfl⟩)
  | int b sign => exact .inr (.inr ⟨.int b sign, by simp, rfl⟩)
  | float b => exact .inr (.inr ⟨.float b, by simp, rfl⟩)
  | unit => exact .inr (.inr ⟨.unit, by simp, rfl⟩)
  | param j => exact .inr (.inr ⟨.typeParam j, by simp, rfl⟩)

/-- At arity zero even an erased type position has a complete reading.
In particular a bare Run would give FN-2 at this very token. -/
private theorem nullary {found : Found} {site : Site}
    (plain : groupTarget sc pt s q = none)
    (hit : lookup sc (typeNameUse q pt s) = .ok found)
    (ok : typeApplicationFault sc pt site q [] = none) :
    ∃ xs, Tracked sc pt s [[.name q 0]] xs := by
  have read : elabTy sc pt s [.name q 0] = .ok (namedTy found [] sc) := by
    simp only [elabTy, elabArgs, List.length_cons, List.length_nil, elabItems,
      Bool.false_eq_true, ↓reduceIte, hit]
    all_goals rfl
  rcases type_cases (namedTy found [] sc) with ⟨d, ts, cs, eq⟩ | ⟨b, e, eq⟩ | ⟨a, atom, part⟩
  · rw [eq] at read
    exact ⟨[.nominal d []], .noCallbacks
      (.nominal sc pt s q 0 [] [] d ts cs [] plain rfl read (.nil ..)) (by simp)⟩
  · have lookupOk : lookup sc (typeNameUse q pt site) = .ok found := hit
    have empty : (expandArgs sc pt site []).1 = some [] :=
      Scope.fromNil (sc := sc) (pt := pt) (s := site) []
    simp [typeApplicationFault, lookupOk, empty, eq, kindsAgree] at ok
  · exact ⟨[a], .noCallbacks (.atom _ _ _ _ _ _
      (by intro p n more h; cases h; exact plain) read atom part) (by simp)⟩

private theorem named (h : Checked u sc) (encoding : ArgumentEncoding) (columns : TypeColumns)
    (src : Slice sc.d pt s (.name q ws.length :: ws.flatten))
    (ok : ∀ v ∈ ws, SourceRecord.arguments 1 v = true)
    (can : CanEnter sc pt s (.name q ws.length :: ws.flatten))
    (children : Children sc pt s ws) : ItemResult sc pt s (.name q ws.length :: ws.flatten) := by
  obtain ⟨root, pre, rest, tail, pos, cut⟩ := src.name (sc := sc) ok
  have checks := clean h.ok
  cases group : groupTarget sc pt s q with
  | some target =>
    cases target with
    | binding r b =>
      have len := pos.binding checks group
      have empty := List.length_eq_zero_iff.mp len
      subst ws
      obtain ⟨xs, read⟩ := can q List.mem_cons_self r b group
      exact .inl ⟨xs, .noCallbacks read (by simp)⟩
    | iface r d =>
      obtain ⟨i, g, found⟩ := pos.introduction checks group cut
      exact .inl ⟨forwards sc i g, .forward
        (.group _ _ _ _ _ _ _ _ _ _ _ group (Prefix.whole ok) found) (introduction_names found)⟩
  | none =>
    obtain ⟨resolved, noFault⟩ := pos.ordinary checks h.names group cut
    by_cases zero : ws.length = 0
    · have nil := List.length_eq_zero_iff.mp zero
      subst ws
      obtain ⟨found, hit⟩ := resolved
      exact .inl (nullary group hit noFault)
    obtain ⟨ty, read, types⟩ := children.named encoding columns resolved
    rcases type_cases ty with ⟨d, ts, cs, rfl⟩ | ⟨b, e, rfl⟩ | ⟨a, atom, part⟩
    · rcases children.inspect with ⟨args, inner⟩ | ⟨p, k, more, t, mem, plain, okTy, path, bad⟩
      · have node : Expands sc pt s [.name q ws.length :: ws.flatten] [.nominal d args] :=
          .nominal _ _ _ _ _ _ _ _ _ _ _ group (Prefix.whole ok) read inner.read
        exact .inl ⟨_, .typeName node inner (.inl ⟨d, rfl⟩)⟩
      · refine .inr ⟨q, ws.length, ws.flatten, _, rfl, zero, group, read,
          .child ok mem path, .inr ?_⟩
        intro empty
        exact bad (placed_child empty (types d ts cs rfl p k more mem plain t okTy))
    · exact .inr ⟨q, ws.length, ws.flatten, _, rfl, zero, group, read,
        .here (elabTy_at_site read), .inl ⟨b, e, rfl⟩⟩
    · have inner := pos.atomic checks h.names encoding group cut children read atom part
      have node : Expands sc pt s [.name q ws.length :: ws.flatten] [a] :=
        .atom _ _ _ _ _ _ (by intro p n more eq; cases eq; exact group) read atom part
      exact .inl ⟨[a], .typeName node inner (.inr rfl)⟩

/-- The identity suffix of a literal is a single name token. Its
spelling is judged by FORM-5. Reading it only needs the arity and
the checks at this occurrence, including FN-2 for a bare Run. -/
theorem Checked.zeroName (h : Checked u sc) (encoding : ArgumentEncoding)
    (columns : TypeColumns) (src : Slice sc.d pt s [.name q 0])
    (can : CanEnter sc pt s [.name q 0]) :
    ∃ xs, Tracked sc pt s [[.name q 0]] xs := by
  have result := named (ws := []) (q := q) h encoding columns src (by simp) can
    (by intro _ mem; contradiction)
  rcases result with done | ⟨p, k, rest, t, eq, ne, _⟩
  · exact done
  · cases eq
    exact (ne rfl).elim

private theorem function (h : Checked u sc) (reports : ApplicationReportChecks)
    (pass : ArgumentsPass sc.pr sc.l3 sc.p) (records : CompleteRecords sc.p)
    (members : MemberResults sc) (placements : RawPlacements sc)
    (src : Slice sc.d pt s (.fnArg q ws.length qualifier.length :: (qualifier ++ ws).flatten))
    (ok : ∀ v ∈ qualifier ++ ws, SourceRecord.arguments 1 v = true)
    (children : Children sc pt s ws) :
    ItemResult sc pt s (.fnArg q ws.length qualifier.length :: (qualifier ++ ws).flatten) := by
  obtain ⟨site, qs, raw⟩ := src.function (sc := sc) ok
  have call := CallableAt.raw raw
  have sel := h.selected reports pass records members call
  have placed : PlacedItems sc pt s ws := by
    intro path k rest mem plain t read
    exact placements pt site qs q qualifier ws raw path k rest mem plain t (elabTy_at_site read site)
  obtain ⟨args, inner⟩ := children.placed placed
  obtain ⟨a, node⟩ := sel.expand members call ok (expansion_at inner.read site)
  have here : FunctionNode sc pt s q qualifier ws args a := ⟨expansion_at node.1 s, node.2⟩
  exact .inl ⟨[a], .callable here ok sel.names inner⟩

/-- Induct on written length. Qualifiers are checked by selection.
Recursion at a function visits just its trailing arguments. -/
theorem Checked.item (h : Checked u sc) (reports : ApplicationReportChecks)
    (pass : ArgumentsPass sc.pr sc.l3 sc.p) (records : CompleteRecords sc.p)
    (encoding : ArgumentEncoding) (columns : TypeColumns) (members : MemberResults sc)
    (placements : RawPlacements sc) (src : Slice sc.d pt s w)
    (ok : SourceRecord.arguments 1 w = true) (can : CanEnter sc pt s w) :
    ItemResult sc pt s w := by
  suffices step : ∀ fuel : Nat, ∀ v : TyW, v.length < fuel → Slice sc.d pt s v →
      SourceRecord.arguments 1 v = true → CanEnter sc pt s v → ItemResult sc pt s v from
    step _ w (Nat.lt_succ_self _) src ok can
  intro fuel
  induction fuel with
  | zero => intro v lt; omega
  | succ fuel ih =>
    rintro (_ | ⟨tok, ts⟩) lt loc valid allowed
    · simp [SourceRecord.arguments] at valid
    have nested {items : List TyW} (eq : ts = items.flatten)
        (each : ∀ v ∈ items, SourceRecord.arguments 1 v = true) :
        Children sc pt s items := by
      subst ts
      intro v mem
      have shorter := child_length tok mem
      apply ih v (by omega) (loc.child mem) (each v mem)
      exact allowed.slice (fun t ht => List.mem_cons_of_mem _ (List.mem_flatten.mpr ⟨v, mem, ht⟩)) s
    cases tok with
    | run => simp [SourceRecord.arguments] at valid
    | prim kw =>
      simp only [SourceRecord.arguments, Bool.and_eq_true, List.isEmpty_iff] at valid
      obtain ⟨known, rfl⟩ := valid
      exact primitive known
    | const c =>
      simp only [SourceRecord.arguments, Bool.and_eq_true, List.isEmpty_iff] at valid
      obtain ⟨_, rfl⟩ := valid
      obtain ⟨pre, tail, row⟩ := loc.raw
      obtain ⟨a, read⟩ := (clean h.ok).constant row (c := c) (by simp) s
      exact .inl ⟨_, .noCallbacks read (by simp)⟩
    | name path k =>
      simp only [SourceRecord.arguments, Bool.and_eq_true, Nat.zero_add] at valid
      obtain ⟨items, eq, size, each⟩ := Prefix.children_of valid.2
      have children := nested eq each
      subst ts k
      exact named h encoding columns loc each allowed children
    | fnArg path k a =>
      simp only [SourceRecord.arguments, Bool.and_eq_true, Nat.zero_add] at valid
      obtain ⟨qual, args, eq, qlen, len, each⟩ := Prefix.function_of valid.2
      have children := nested eq each
      subst ts a k
      exact function h reports pass records members placements loc each
        (fun v mem => children v (List.mem_append_right _ mem))

/-- Whole lists use TYPE-8 at the same site as the written arguments.
Each occurrence gets only those binding hypotheses available to its list. -/
theorem Checked.actuals (h : Checked u sc) (reports : ApplicationReportChecks)
    (pass : ArgumentsPass sc.pr sc.l3 sc.p) (records : CompleteRecords sc.p)
    (encoding : ArgumentEncoding) (columns : TypeColumns) (members : MemberResults sc)
    (placements : RawPlacements sc) (role : Actuals sc.d pt s ws)
    (can : CanEnter sc pt s ws.flatten) : ∃ xs, Tracked sc pt s ws xs := by
  have each : Children sc pt s ws := by
    intro v mem
    exact h.item reports pass records encoding columns members placements
      (role.slice mem) (role.complete h.shape v mem)
      (can.slice (fun t ht => List.mem_flatten.mpr ⟨v, mem, ht⟩) s)
  apply each.placed
  intro path k rest mem _ t ok _
  exact role.placed (clean h.ok) mem ok

/-- Close the dependency induction using the local prefix proof for
the application and every entry, including the zero-entry case. -/
theorem suppliers {pr l3 p} (cycles : BindingCycleChecks) (reports : ApplicationReportChecks)
    (encoding : ArgumentEncoding) (project : BodyProjection) (columns : TypeColumns)
    (placements : ∀ sc, Checked u sc → RawPlacements sc)
    (pass : ArgumentsPass pr l3 p) (records : CompleteRecords p) :
    ∀ ref, SuppliedAt pr l3 p u ref := by
  apply supply_all cycles reports encoding project pass records
  intro m f d sc h members site items role can
  obtain ⟨xs, tr⟩ := h.actuals reports pass records encoding columns members (placements sc h)
    (.binding role) can
  exact ⟨xs, tr.read⟩

theorem Checked.ordered (h : Checked u sc) (reports : ApplicationReportChecks)
    (pass : ArgumentsPass sc.pr sc.l3 sc.p) (records : CompleteRecords sc.p)
    (encoding : ArgumentEncoding) (columns : TypeColumns) (members : MemberResults sc)
    (placements : RawPlacements sc)
    (done : ∀ ref, SuppliedAt sc.pr sc.l3 sc.p u ref)
    (role : Actuals sc.d pt s ws) : ∃ xs, Tracked sc pt s ws xs := by
  have source : Selection.Written sc.d ws.flatten := by
    intro tok ht
    obtain ⟨v, mem, inside⟩ := List.mem_flatten.mp ht
    exact Selection.written_expansion (role.written mem) tok inside
  exact h.actuals reports pass records encoding columns members placements role
    (h.can_enter reports pass records source (fun _ _ ref _ _ => done ref))

end Kernel.L3.ArgumentExpansion
