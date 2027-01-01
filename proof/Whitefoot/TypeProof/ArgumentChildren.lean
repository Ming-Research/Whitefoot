module

public import Whitefoot.TypeProof.ArgumentReplay
public import Whitefoot.TypeProof.ElaboratedShapes
public import Whitefoot.TypeProof.ArgumentStream
public import Whitefoot.TypeProof.ArgumentTraces

/-! # Children of a type argument

An ordinary type token can elaborate to a type containing a run even
though no Argument represents that type. Keep its successful type reading
until its enclosing position has been checked. At a type parameter, FN-2
alone excludes such a child, since it contributes one position. -/

@[expose] public section


namespace Kernel.L3.ArgumentExpansion

open Modules (TyW WTok Site)
variable {sc : NameScope} {pt : Point} {s : Site} {ws : List TyW} {w : TyW}

/-- A run reached through type arguments only. A raw function starts
its own TYPE-8 judgment, so this path never crosses a function token. -/
inductive RunPath (sc : NameScope) (pt : Point) : TyW → Prop where
  | here {q : Modules.Path} {k : Nat} {rest : TyW} {b : Bool} {u : Ty} :
      (∀ s, shapeTy sc pt s (.name q k :: rest) = .ok (.run b u)) →
      RunPath sc pt (.name q k :: rest)
  | child {q : Modules.Path} {items : List TyW} {item : TyW} :
      (∀ v ∈ items, SourceRecord.arguments 1 v = true) → item ∈ items →
      RunPath sc pt item → RunPath sc pt (.name q items.length :: items.flatten)

/-- At an ordinary nominal, a failed child leaves an unplaced argument.
The outer placement of the nominal itself is immaterial here. -/
def Unrepresented (inv : Inventory) (t : Ty) : Prop :=
  (∃ b u, t = .run b u) ∨ argumentForms inv t ≠ []

theorem Unrepresented.unplaced {inv : Inventory} {t : Ty} (h : Unrepresented inv t) :
    noPlaceForms inv t ≠ [] := by
  rcases h with ⟨b, u, rfl⟩ | bad
  · simp [noPlaceForms]
  cases t <;> simp_all [argumentForms, noPlaceForms]

/-- The second alternative is confined to ordinary type names. It
carries a positive reading, not a default value on an elaboration error. -/
def ItemResult (sc : NameScope) (pt : Point) (s : Site) (w : TyW) : Prop :=
  (∃ xs, Tracked sc pt s [w] xs) ∨
  ∃ q k rest t, w = WTok.name q k :: rest ∧ k ≠ 0 ∧ groupTarget sc pt s q = none ∧
    shapeTy sc pt s w = .ok t ∧ RunPath sc pt w ∧
    Unrepresented (Inventory.ofProgram sc.pr sc.l3 sc.p) t

def Children (sc : NameScope) (pt : Point) (s : Site) (ws : List TyW) : Prop :=
  ∀ w ∈ ws, ItemResult sc pt s w

/-- TYPE-8 needs to exclude the second alternative of ItemResult
only at a plain type name, where the checker takes a type column. -/
def PlacedItems (sc : NameScope) (pt : Point) (s : Site) (ws : List TyW) : Prop :=
  ∀ q k rest, WTok.name q k :: rest ∈ ws → groupTarget sc pt s q = none →
    ∀ t, shapeTy sc pt s (.name q k :: rest) = .ok t → RunPath sc pt (.name q k :: rest) →
      noPlaceForms (Inventory.ofProgram sc.pr sc.l3 sc.p) t = []

/-- Either assemble the ordered list, or retain the position and
positive type reading of a specific child that prevents assembly. -/
theorem Children.inspect (each : Children sc pt s ws) :
    (∃ xs, Tracked sc pt s ws xs) ∨
    ∃ q k rest t, WTok.name q k :: rest ∈ ws ∧ groupTarget sc pt s q = none ∧
      shapeTy sc pt s (.name q k :: rest) = .ok t ∧ RunPath sc pt (.name q k :: rest) ∧
      noPlaceForms (Inventory.ofProgram sc.pr sc.l3 sc.p) t ≠ [] := by
  induction ws with
  | nil => exact .inl ⟨[], .nil ..⟩
  | cons w ws ih =>
    rcases ih (fun v h => each v (List.mem_cons_of_mem _ h)) with
      ⟨ys, more⟩ | ⟨q, k, rest, t, mem, fail⟩
    · rcases each w List.mem_cons_self with
        ⟨xs, first⟩ | ⟨q, k, rest, t, rfl, _, plain, ok, path, bad⟩
      · exact .inl ⟨_, first.cons more⟩
      · exact .inr ⟨q, k, rest, t, List.mem_cons_self, plain, ok, path, bad.unplaced⟩
    · exact .inr ⟨q, k, rest, t, List.mem_cons_of_mem _ mem, fail⟩

theorem Children.placed (each : Children sc pt s ws)
    (valid : PlacedItems sc pt s ws) : ∃ xs, Tracked sc pt s ws xs := by
  rcases each.inspect with done | ⟨q, k, rest, t, mem, plain, ok, path, bad⟩
  · exact done
  · exact (bad (valid q k rest mem plain t ok path)).elim

/-- FN-3 matches each binder against a single name. A name with
children cannot serve as a binder, even if the children have zero width. -/
theorem ItemResult.binder (result : ItemResult sc pt s w) {n : String}
    (name : itemName w = some n) : ∃ xs, Tracked sc pt s [w] xs := by
  rcases result with done | ⟨q, k, rest, t, rfl, ne, _⟩
  · exact done
  cases k with
  | zero => exact (ne rfl).elim
  | succ => cases rest <;> cases name

theorem Children.binders (each : Children sc pt s ws)
    (names : ∀ w ∈ ws, ∃ n, itemName w = some n) : ∃ xs, Tracked sc pt s ws xs := by
  induction ws with
  | nil => exact ⟨[], .nil ..⟩
  | cons w ws ih =>
    obtain ⟨_, name⟩ := names w List.mem_cons_self
    obtain ⟨_, first⟩ := (each w List.mem_cons_self).binder name
    obtain ⟨_, more⟩ := ih (List.forall_mem_cons.mp each).2 (List.forall_mem_cons.mp names).2
    exact ⟨_, first.cons more⟩

/-- Inputs to the shape projection are already derived. A plain type
that contains a run still has a shape, even when no Argument
can represent it. Such a shape occupies one type position. -/
inductive TypeInputs (sc : NameScope) (pt : Point) (s : Site) : List TyW → List Ty → Prop where
  | expanded {ws : List TyW} {xs : List Argument} :
      Expands sc pt s ws xs → TypeInputs sc pt s ws ((typeParts xs).map strip)
  | plain {q : Modules.Path} {k : Nat} {rest : TyW} {t : Ty} :
      groupTarget sc pt s q = none → shapeTy sc pt s (.name q k :: rest) = .ok t →
      TypeInputs sc pt s [.name q k :: rest] [t]
  | append {ws vs : List TyW} {ts us : List Ty} :
      TypeInputs sc pt s ws ts → TypeInputs sc pt s vs us →
      TypeInputs sc pt s (ws ++ vs) (ts ++ us)

/-- Concatenate the projections in the stable table before returning
to the checker. This preserves the memo shared between siblings. -/
theorem TypeInputs.parsed {ts : List Ty} (inputs : TypeInputs sc pt s ws ts) :
    ∃ args, BindingProjection.Parsed sc pt s true ws.length ws.flatten args [] ∧
      args.filterMap (fun | .ty t => some t | _ => none) = ts := by
  induction inputs with
  | @expanded ws xs read =>
    exact ⟨_, BindingProjection.parsed read s, (BindingProjection.projected_columns xs).1⟩
  | @plain q k rest t group read =>
    obtain ⟨_, ok⟩ := BindingProjection.scan_type (by
      intro q k rest eq
      cases eq
      exact group) read
    refine ⟨[.ty t], ?_, rfl⟩
    simpa using BindingProjection.parsed_of ok
  | append _ _ left right =>
    obtain ⟨a, first, ta⟩ := left
    obtain ⟨b, next, tb⟩ := right
    refine ⟨a ++ b, ?_, ?_⟩
    · rw [List.length_append, List.flatten_append]
      exact BindingProjection.join first next
    · rw [List.filterMap_append, ta, tb]

theorem TypeInputs.columns {ts : List Ty} (inputs : TypeInputs sc pt s ws ts) :
    ∃ args, shapeArgs sc pt s true ws.length ws.flatten = .ok (args, []) ∧
      args.filterMap (fun | .ty t => some t | _ => none) = ts := by
  obtain ⟨args, result, types⟩ := inputs.parsed
  exact ⟨args, result.elaborates, types⟩

def ContainsTypes (sc : NameScope) (pt : Point) (s : Site) (ws : List TyW) (ts : List Ty) : Prop :=
  ∀ q k rest, WTok.name q k :: rest ∈ ws → groupTarget sc pt s q = none →
    ∀ t, shapeTy sc pt s (.name q k :: rest) = .ok t → t ∈ ts

private theorem contains_cons {ts us : List Ty}
    (first : ContainsTypes sc pt s [w] ts) (later : ContainsTypes sc pt s ws us) :
    ContainsTypes sc pt s (w :: ws) (ts ++ us) := by
  intro q k rest mem plain t ok
  rcases List.mem_cons.mp mem with eq | inside
  · exact List.mem_append_left _ (first q k rest (List.mem_singleton.mpr eq) plain t ok)
  · exact List.mem_append_right _ (later q k rest inside plain t ok)

private theorem contains_expanded {xs : List Argument}
    (read : Expands sc pt s [w] xs) : ContainsTypes sc pt s [w] ((typeParts xs).map strip) := by
  intro q k rest mem plain t ok
  obtain rfl := (List.mem_singleton.mp mem).symm
  rw [BindingProjection.expanded_shape read (by intro _ _ _ h; cases h; exact plain) ok]
  exact List.mem_cons_self

private theorem width (xs : List Argument) : (typeParts xs).length ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rw [typeParts, List.length_append, List.length_cons]
    cases typePart x <;> simp <;> omega

/-- The ordinary type branch of expandItemAt leaves the binding
memo intact. Reinsert these items around the other arguments, which
must still share their original memo. The last inequality charges each
reinserted type to the extra position it supplies. -/
theorem Children.stream (each : Children sc pt s ws) (site : Site) :
    ∃ vs xs ts, Tracked sc pt s vs xs ∧ TypeInputs sc pt s ws ts ∧ ContainsTypes sc pt s ws ts ∧
      ∀ m ys, Scope.fromMemo sc pt site m vs = some ys →
        ∃ zs, Scope.kindsFrom sc pt site m ws = some zs ∧ (zs = [] → vs = ws) ∧
          ts.length + ys.length ≤ zs.length + xs.length := by
  induction ws with
  | nil =>
    exact ⟨[], [], [], .nil .., .expanded (.nil ..), by intro _ _ _ h; contradiction,
      fun m ys ok => ⟨[], Scope.kindsNil m, fun _ => rfl, by
        rw [Scope.fromNil] at ok
        cases ok
        simp⟩⟩
  | cons w ws ih =>
    obtain ⟨vs, xs, ts, more, inputs, contains, insert⟩ :=
      ih (fun v hv => each v (List.mem_cons_of_mem _ hv))
    rcases each w List.mem_cons_self with ⟨bs, head⟩ | ⟨q, k, rest, t, rfl, _, plain, ok, _⟩
    · refine ⟨w :: vs, bs ++ xs, (typeParts bs).map strip ++ ts, head.cons more,
        .append (.expanded head.read) inputs, contains_cons (contains_expanded head.read) contains, ?_⟩
      intro m ys read
      obtain ⟨front, next, tail, first, later, rfl⟩ := Scope.splitExpansion read
      obtain ⟨zs, result, empty, le⟩ := insert next tail later
      refine ⟨front.map XArg.kindOf ++ zs, ?_, fun zero =>
        congrArg (List.cons w) (empty (List.append_eq_nil_iff.mp zero).2), ?_⟩
      · rw [Scope.kindsCons first, result]
        rfl
      · have bound := width bs
        simp only [List.length_append, List.length_map]
        omega
    · have single : ContainsTypes sc pt s [.name q k :: rest] [t] := by
        intro p n suffix mem _ u read
        cases List.mem_singleton.mp mem
        rw [ok] at read
        cases read
        exact List.mem_cons_self
      refine ⟨vs, xs, t :: ts, more, .append (.plain plain ok) inputs,
        contains_cons single contains, ?_⟩
      intro m ys read
      obtain ⟨zs, result, _, le⟩ := insert m ys read
      have group : groupTarget sc pt site q = none := plain
      have step : (expandItemAt (FullArguments.bound sc.p + 1) sc pt site (.name q k :: rest)).run m =
          ((elabTy sc pt site (.name q k :: rest)).map fun a => [XArg.ty a], m) := by
        simp only [expandItemAt, expandItemWith, group]
        rfl
      have kinds : itemKinds sc pt site (.name q k :: rest)
          ((elabTy sc pt site (.name q k :: rest)).map fun a => [XArg.ty a]) = some [.ty] := by
        cases elabTy sc pt site (.name q k :: rest) with
        | ok => rfl
        | error =>
          simp only [itemKinds, Except.map, shapeTy_at_site ok site]
          rfl
      refine ⟨.ty :: zs, ?_, by simp, by simp only [List.length_cons]; omega⟩
      rw [Scope.kindsCons step, kinds, result]
      rfl

/-- The named projection law is used only on a list that already
has a derivation. Every reinserted item would make the result nonempty. -/
theorem Children.project (each : Children sc pt s ws) (encoding : ArgumentEncoding)
    (site : Site) :
    ∃ ks ts, argumentKinds sc pt site ws = some ks ∧ TypeInputs sc pt s ws ts ∧
      ContainsTypes sc pt s ws ts ∧ ts.length ≤ ks.length ∧ (ks = [] → Tracked sc pt s ws []) := by
  obtain ⟨vs, xs, ts, tr, inputs, contains, insert⟩ := each.stream site
  obtain ⟨_, law⟩ := encoding
  obtain ⟨ys, ok, kinds⟩ := law.expandedKinds (expansion_at tr.read site)
  obtain ⟨as, success, all, le⟩ := insert [] ys (congrArg Prod.fst ok)
  have lengths : ys.length = xs.length := by simpa using congrArg List.length kinds
  refine ⟨as, ts, success, inputs, contains, by omega, ?_⟩
  intro zero
  subst as
  have same := all rfl
  subst vs
  change argumentKinds sc pt site ws = some [] at success
  rw [Scope.argumentKinds_of (congrArg Prod.fst ok)] at success
  have empty : ys = [] := List.map_eq_nil_iff.mp (Option.some.inj success)
  subst ys
  have noArgs : xs = [] := by simpa using kinds.symm
  subst xs
  exact tr

/-- An atomic type name may have written arguments, including
zero-width groups. Recover their entire list at the original site. -/
theorem Head.atomic {root : Nat} {pre rest tail : TyW} {q : Modules.Path} {t : Ty}
    {a : Argument} (o : Head sc pt s root pre q ws.length rest)
    (h : Clean sc) (names : ArgumentNamesResolved sc) (encoding : ArgumentEncoding)
    (plain : groupTarget sc pt s q = none)
    (take : takeItems (rest.length + 1) ws.length rest = some (ws, tail))
    (children : Children sc pt s ws)
    (elaborated : shapeTy sc pt s (.name q ws.length :: ws.flatten) = .ok t)
    (atom : ∀ d ts cs fs, t ≠ .named d ts cs fs) (part : typePart a = some t) :
    Tracked sc pt s ws [] := by
  obtain ⟨found, args, lookupOk, rfl⟩ := shapeTy_name elaborated
  obtain ⟨_, noFault⟩ := o.ordinary h names plain take
  let site := (sc.d.sitesAt root pre.length s).argument
  have resolved : lookup sc (typeNameUse q pt site) = .ok found := lookupOk
  obtain ⟨as, _, success, _, _, _, empty⟩ := children.project encoding site
  exact empty (emptyKinds (args := args) resolved atom part success noFault)

end Kernel.L3.ArgumentExpansion
