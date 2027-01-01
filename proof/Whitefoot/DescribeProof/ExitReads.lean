module

public import Whitefoot.EntryReturnStatements
public import Whitefoot.StateProof.ExitView
public import Whitefoot.StateProof.Header.Invariants

/-!
# What an exit's obligations read is there (part L8, #1994)

An exit derives its postconditions from reads that reach a value
(`exitReads`). A name of the parameters or the result reaches one, and so does
a route's binder, whose field the returned value has (`payloadFrame_made`). A
read through a reference parameter needs that the reference is valid and that
its place holds something. `ReturnedReferencesValid` gives both of the machine
in which the function returned, and `Reader.EndReads` carries them to the
arrival at the end (`EndReads.valid`). `exitReads_of` puts these together. It
also takes `RouteFits` and `ExitNamed`, which #2189 is to give. What they say of
names, types and variants is of the contract's formation [REL-5]. Two parts of
`ExitNamed` are of the run: a parameter of a reference's type holds a reference,
and a named constant that does not fold to an integer has a value in the store.
-/

@[expose] public section


namespace Kernel

namespace FormsProof

open StateProof ExitProof

/-! ## One read -/

section Reads

variable {τ : RelSetting} {f : RelFrame τ}

/-- A referent selection from a root's entry reaches a place: the root holds a
valid reference, and a plain one's place holds something in the store the
selection reads. -/
def Selects (f : RelFrame τ) (atEntry : Bool) (e : RootEntry τ) : Prop :=
  (τ.referent e.ty).isSome = true ∧ τ.refValid f.history e.root = true ∧ (∀ w, e.held ≠ .owned w) ∧
    ∀ q formed, e.held = .ref q formed → ((if atEntry then f.entry else f.now).get? q).isSome = true

/-- A constant reaches a value: an integer const generic has the one it folds
to, and a named const the one the store holds. -/
def ConstantReads (τ : RelSetting) (now : Store) (x : String) : Prop :=
  ∃ ty k, τ.constant x = some (ty, k) ∧ (k.isSome = true ∨ (now.get? ⟨.constant x, []⟩).isSome = true)

theorem readHolds_deref {t : Term} {e : RootEntry τ} {flag : Bool}
    (read : readAt τ f false t = some (.held e.root e.held, e.ty, flag)) (selects : Selects f flag e) :
    readHolds τ f (.deref t) = true := by
  obtain ⟨refers, valid, plain, held⟩ := selects
  obtain ⟨ty', refers⟩ := Option.isSome_iff_exists.1 refers
  have step : readAt τ f false (.deref t) = stepDeref τ f false (.held e.root e.held, e.ty, flag) := by
    rw [rel_readAt_deref, read]
    rfl
  unfold readHolds
  rw [step]
  cases content : e.held with
  | owned w => exact absurd content (plain w)
  | ref q ks =>
    have here := held q ks content
    cases flag <;> simpa [stepDeref, refers, valid, derefStep] using here
  | range b es ks => cases flag <;> simp [stepDeref, refers, valid, derefStep]

theorem readHolds_root (bound : f.bound = []) {t : Term} {x : String} {e : RootEntry τ}
    (name : t.rootName? = some x) (look : f.lookup x = some e)
    (through : ∀ atEntry, t.throughParameter? = some (x, atEntry) → Selects f atEntry e) :
    readHolds τ f t = true := by
  have read : ∀ a, readAt τ f a (.name x) = some (.held e.root e.held, e.ty, false) := fun a => by
    simp [readAt, bound, look]
  have entry : ∀ a, readAt τ f a (.entry (.name x)) = some (.held e.root e.held, e.ty, true) := fun a => by
    simp [readAt, bound, look]
  rcases HeaderInvariants.rootName_cases name with rfl | rfl | rfl | rfl
  · unfold readHolds
    rw [read false]
  · unfold readHolds
    rw [entry false]
  · exact readHolds_deref (read false) (through false rfl)
  · exact readHolds_deref (entry false) (through true rfl)

theorem readHolds_constant (bound : f.bound = []) {x : String} (look : f.lookup x = none)
    (reads : ConstantReads τ f.now x) : readHolds τ f (.name x) = true := by
  obtain ⟨ty, k, constant, reads⟩ := reads
  by_cases here : (f.now.get? ⟨.constant x, []⟩).isSome = true
  · simp [readHolds, readAt, bound, look, constRead, constant, here]
  · rcases reads with folded | held
    · obtain ⟨z, rfl⟩ := Option.isSome_iff_exists.1 folded
      simp [readHolds, readAt, evalVal, bound, look, constRead, constant, here]
    · exact absurd held here

/-- Normalizing a read at entry can put the entry flag on the name
itself. Such a read uses the constant stored at entry. -/
def ConstantRoot (τ : RelSetting) (entry now : Store) (x : String) (t : Term) : Prop :=
  (t = .name x ∧ ConstantReads τ now x) ∨
    (t = .entry (.name x) ∧ (τ.constant x).isSome = true ∧ (entry.get? ⟨.constant x, []⟩).isSome = true)

theorem readHolds_constantRoot (bound : f.bound = []) {x : String} {t : Term} (look : f.lookup x = none)
    (reads : ConstantRoot τ f.entry f.now x t) : readHolds τ f t = true := by
  rcases reads with ⟨rfl, h⟩ | ⟨rfl, constant, here⟩
  · exact readHolds_constant bound look h
  obtain ⟨⟨ty, k⟩, hk⟩ := Option.isSome_iff_exists.1 constant
  simp [readHolds, readAt, bound, look, constRead, hk, here]

end Reads

/-! ## A route's fields -/

theorem bind_made {α β : Type} {o : Option α} {g : α → Option β} {P : α → Prop} {Q : β → Prop}
    (made : ∃ a, o = some a ∧ P a) (next : ∀ a, P a → ∃ b, g a = some b ∧ Q b) : ∃ b, o.bind g = some b ∧ Q b := by
  obtain ⟨a, rfl, h⟩ := made
  exact next a h

theorem guard_made {p : Prop} [Decidable p] (h : p) : ∃ u, (guard p : Option Unit) = some u ∧ True :=
  ⟨(), by simp [guard, h], trivial⟩

theorem mapM_made {α β γ : Type} {g : α → Option β} {key : α → γ} {name : β → γ} :
    ∀ (l : List α), (∀ x ∈ l, ∃ y, g x = some y ∧ name y = key x) →
      ∃ r, l.mapM g = some r ∧ r.map name = l.map key
  | [], _ => ⟨[], rfl, rfl⟩
  | x :: l, each => by
    obtain ⟨y, made, named⟩ := each x List.mem_cons_self
    obtain ⟨r, rest, names⟩ := mapM_made l fun z mem => each z (List.mem_cons_of_mem _ mem)
    exact ⟨y :: r, by simp [List.mapM_cons, made, rest], by simp [named, names]⟩

variable {σ : StateSetting}

/-- A route of a contract names a variant of the result's type, and binds
fields of it to names apart from one another, from the function's own roots and
from the constants [REL-5]. -/
structure RouteFits (σ : StateSetting) (c : Contract) (ty : σ.Ty) (rt : Route) : Prop where
  variant : ∃ vs n, σ.variants ty = some vs ∧ indexIn rt.variant vs = some n
  fields : ∀ b ∈ rt.binds, (σ.payloadField ty rt.variant b.field).isSome = true
  apart : (rt.binds.map (·.bound)).Nodup
  fresh : ∀ b ∈ rt.binds, b.bound ≠ c.result ∧ b.bound ∉ c.params ∧ (σ.constant b.bound).isNone = true

/-- A value of a type holds each field of the variant it holds, a value of the
field's type. -/
theorem payload_present (laws : StateLaws σ) {w : Owned} {ty el : σ.Ty} {vs : List String} {variant field : String}
    {n i : Nat} (typed : σ.typed w ty = true) (variants : σ.variants ty = some vs) (index : indexIn variant vs = some n)
    (tag : w.tag? = some n) (declared : σ.payloadField ty variant field = some (i, el)) :
    ∃ w', w.at? [i] = some w' ∧ σ.typed w' el = true := by
  have part : (ObservationStep.payload variant field).part σ w ty = some ([i], el) := by
    simp [ObservationStep.part, variants, declared, index, tag]
  obtain ⟨w', here⟩ := Option.isSome_iff_exists.1 (laws.part_present ty el w _ [i] typed part)
  refine ⟨w', here, laws.parts (fun _ => none) w ty [.payload variant field] [i] el w' typed ?_ here⟩
  simp [walkPath, variants, declared, index, tag, here]

/-- The frame of a route's fields exists where the returned value holds the
variant. -/
theorem payloadFrame_made (laws : StateLaws σ) {f : RelFrame σ.toRelSetting} {c : Contract} {rt : Route}
    {result : RootEntry σ.toRelSetting} {w : Owned} {vs : List String} {n : Nat}
    (look : f.lookup c.result = some result) (held : result.held = .owned w) (typed : σ.typed w result.ty = true)
    (fits : RouteFits σ c result.ty rt) (variants : σ.variants result.ty = some vs)
    (index : indexIn rt.variant vs = some n) (tag : w.tag? = some n)
    (free : ∀ b ∈ rt.binds, (f.lookup b.bound).isNone = true) :
    ∃ g, payloadFrame σ f c.result rt = some g ∧ True := by
  unfold payloadFrame
  simp only [Option.bind_eq_bind]
  refine bind_made (P := fun e => result = e) ⟨result, look, rfl⟩ ?_
  rintro _ rfl
  refine bind_made (P := fun fields => fields.map (·.name) = rt.binds.map (·.bound)) (mapM_made _ fun b mem => ?_)
    fun fields names => ?_
  · obtain ⟨⟨i, el⟩, declared⟩ := Option.isSome_iff_exists.1 (fits.fields b mem)
    obtain ⟨w', here, typed'⟩ := payload_present laws typed variants index tag declared
    have stepped : stepPayload σ.toRelSetting rt.variant b.field (.held result.root result.held, result.ty, false) =
        some (.value w', el, false) := by
      simp [stepPayload, held, variants, index, tag, declared, Cursor.value?, Cursor.part, here]
    refine bind_made (P := fun r => r = (.value w', el, false)) ⟨_, stepped, rfl⟩ ?_
    rintro _ rfl
    refine bind_made (P := fun v => w' = v) ⟨w', rfl, rfl⟩ ?_
    rintro _ rfl
    have whole : typedHeld σ (.owned w') el = true := by
      unfold typedHeld
      rw [Bool.and_eq_true]
      exact ⟨inTypeRange_of_typed laws typed', typed'⟩
    refine bind_made (P := fun _ => True) (guard_made ?_) fun _ _ => ⟨_, rfl, rfl⟩
    simp only [Bool.and_eq_true]
    exact ⟨⟨whole, free b mem⟩, (fits.fresh b mem).2.2⟩
  · refine bind_made (P := fun _ => True) (guard_made ?_) fun _ _ => ⟨_, rfl, trivial⟩
    rw [decide_eq_true_eq, names]
    exact fits.apart

/-! ## All that an exit's obligation reads -/

/-- Each read of a root that an exit's obligation makes reads the result, a
parameter, a binder of its route or a constant, and one that selects a referent
reads a reference parameter: what the contract's formation gives [REL-5]. Of
the run, a constant reaches a value in the store `now` or by its folding, and a
parameter of a reference's type holds a reference. -/
structure ExitNamed (σ : StateSetting) (c : Contract) (params : List (RootEntry σ.toRelSetting)) (entry now : Store)
    (o : Obligation) : Prop where
  roots : ∀ t ∈ o.rootReads, ∃ x, t.rootName? = some x ∧
    (x = c.result ∨ x ∈ c.params ∨ (∃ i rt, exitRoute c o = some (i, rt) ∧ ∃ b ∈ rt.binds, b.bound = x) ∨
      ConstantRoot σ.toRelSetting entry now x t)
  through : ∀ t ∈ o.rootReads, ∀ x atEntry, t.throughParameter? = some (x, atEntry) →
    x ∈ c.params ∧ ∀ e ∈ params, e.name = x → (σ.referent e.ty).isSome = true ∧ ∀ w, e.held ≠ .owned w

theorem lookup_named {τ : RelSetting} {l : List (RootEntry τ)} (nodup : (l.map (·.name)).Nodup) {e : RootEntry τ}
    (mem : e ∈ l) : l.find? (·.name == e.name) = some e := by
  cases found : l.find? (·.name == e.name) with
  | none => simpa using List.find?_eq_none.1 found e mem
  | some e' =>
    have same : e'.name = e.name := by simpa using List.find?_some found
    rw [eq_of_name (·.name) nodup (List.mem_of_find?_eq_some found) mem same]

private theorem rootHeld_of_read {c : Contract} {g : RelFrame σ.toRelSetting}
    {o : ExitOccurrence} {t : Term} (h : readHolds σ.toRelSetting g t = true) :
    o.rootHeld σ c g t = true := by
  unfold ExitOccurrence.rootHeld
  split <;> simp [h]

/-- What an exit's obligation reads reaches a value in the frame of the return,
or in that of its route's fields. A count can use the retained argument
only when every selection of that version in this occurrence is a count. -/
theorem exitReads_of (laws : StateLaws σ) {sig : EntrySig σ} {st : State σ} {r : String} {a : ArrivalAt σ}
    {v : SValuation} {params : List (RootEntry σ.toRelSetting)} {result : RootEntry σ.toRelSetting}
    {own : String → Root} {o : Obligation} (purpose : Option (String × Bool)) (names : sig.contract.params = sig.params.map (·.1))
    (nodup : (sig.contract.result :: sig.contract.params).Nodup)
    (frame : ExitReturnFrame σ sig st r a v params result)
    (kept : ∀ e ∈ params, (∀ w, e.held ≠ .owned w) → e.root = own e.name)
    (named : ExitNamed σ sig.contract params a.entry a.store o)
    (route : ∀ i rt, exitRoute sig.contract o = some (i, rt) → RouteFits σ sig.contract result.ty rt)
    (valid : ∀ t ∈ o.rootReads, ∀ x atEntry, t.throughParameter? = some (x, atEntry) →
      (∀ i rt, exitRoute sig.contract o = some (i, rt) → ∀ b ∈ rt.binds, b.bound ≠ x) →
      ((ExitOccurrence.mk o purpose).onlyLengths x atEntry = true ∧
        (contractCount σ sig.contract (returnFrame σ params result a.entry a.store a.history) x).isSome = true) ∨
      ∀ p held, a.place x = some p → a.entry.get? p = some held → (∀ w, held ≠ .owned w) →
        σ.refValid a.history (own x) = true ∧
          ∀ q formed, held = .ref q formed → ((if atEntry then a.entry else a.store).get? q).isSome = true) :
    (ExitOccurrence.mk o purpose).readsHeld σ sig.contract
      (returnFrame σ params result a.entry a.store a.history) = true := by
  obtain ⟨sorts, contents, _, resultName, _, _, resultTyped⟩ := frame
  have paramNames : params.map (·.name) = sig.contract.params := by
    have fsts := congrArg (List.map Prod.fst) sorts
    simp only [List.map_map] at fsts
    rw [names]
    exact fsts
  have apart : ((result :: params).map (·.name)).Nodup := by
    rw [List.map_cons, paramNames, resultName]
    exact nodup
  generalize whole : returnFrame σ params result a.entry a.store a.history = f
  rw [whole] at valid
  have bound : f.bound = [] := by rw [← whole]; rfl
  have found : ∀ e ∈ result :: params, f.lookup e.name = some e := fun e mem => by
    rw [← whole]
    exact lookup_named apart mem
  have among : ∀ x e, f.lookup x = some e → e ∈ result :: params ∧ e.name = x := fun x e look => by
    rw [← whole] at look
    have look : (result :: params).find? (·.name == x) = some e := look
    exact ⟨List.mem_of_find?_eq_some look, by simpa using List.find?_some look⟩
  have resultHere : f.lookup sig.contract.result = some result := by
    rw [← resultName]
    exact found result List.mem_cons_self
  have paramHere : ∀ x ∈ sig.contract.params, ∃ e ∈ params, e.name = x ∧ f.lookup x = some e := by
    intro x mem
    rw [← paramNames] at mem
    obtain ⟨e, here, rfl⟩ := List.mem_map.1 mem
    exact ⟨e, here, rfl, found e (List.mem_cons_of_mem _ here)⟩
  -- A selection from a parameter reaches a place, in the frame of the return and in that of a route.
  have selects : ∀ (g : RelFrame σ.toRelSetting), g.entry = f.entry → g.now = f.now → g.history = f.history →
      ∀ t ∈ o.rootReads, ∀ x e, f.lookup x = some e → ∀ atEntry, t.throughParameter? = some (x, atEntry) →
        ((ExitOccurrence.mk o purpose).onlyLengths x atEntry = true ∧
          (contractCount σ sig.contract f x).isSome = true) ∨ Selects g atEntry e := by
    intro g entry now history t mem x e look atEntry through
    obtain ⟨param, reference⟩ := named.through t mem x atEntry through
    obtain ⟨e', here, name, look'⟩ := paramHere x param
    rw [look] at look'
    cases look'
    obtain ⟨refers, plain⟩ := reference e here name
    obtain ⟨p, place, held⟩ := contents e here
    rw [name] at place
    rcases valid t mem x atEntry through
      (fun i rt eq b hb same => ((route i rt eq).fresh b hb).2.1 (same ▸ param)) with count | live
    · exact .inl count
    right
    obtain ⟨good, places⟩ := live p e.held place held plain
    refine ⟨refers, ?_, plain, fun q formed eq => ?_⟩
    · rw [history, kept e here plain, name, ← whole]
      exact good
    · rw [entry, now, ← whole]
      exact places q formed eq
  have root : ∀ (g : RelFrame σ.toRelSetting), g.entry = f.entry → g.now = f.now →
      g.history = f.history → g.bound = [] → ∀ t ∈ o.rootReads, ∀ x e, t.rootName? = some x →
        f.lookup x = some e → g.lookup x = some e →
        (ExitOccurrence.mk o purpose).rootHeld σ sig.contract g t = true := by
    intro g entry now history empty t mem x e name left right
    by_cases done : (ExitOccurrence.mk o purpose).rootHeld σ sig.contract g t = true
    · exact done
    apply rootHeld_of_read
    apply readHolds_root empty name right
    intro early through
    rcases selects g entry now history t mem x e left early through with ⟨onlyCounts, count⟩ | live
    · have same : contractCount σ sig.contract g x = contractCount σ sig.contract f x := by
        have held : g.retainedLength x = f.retainedLength x := by
          simp only [RelFrame.retainedLength, empty, bound, left, right]
        simp only [contractCount, left, right, held]
      exact False.elim (done (by simp [ExitOccurrence.rootHeld, through, onlyCounts, same, count]))
    · exact live
  cases routed : exitRoute sig.contract o with
  | none =>
    simp only [ExitOccurrence.readsHeld, exitCheck, routed]
    refine List.all_eq_true.2 fun t mem => ?_
    obtain ⟨x, name, sort⟩ := named.roots t mem
    cases look : f.lookup x with
    | some e => exact root f rfl rfl rfl bound t mem x e name look look
    | none =>
      rcases sort with rfl | param | ⟨i, rt, some_, _⟩ | constant
      · rw [resultHere] at look
        cases look
      · obtain ⟨_, _, _, look'⟩ := paramHere x param
        rw [look'] at look
        cases look
      · rw [routed] at some_
        cases some_
      · exact rootHeld_of_read (readHolds_constantRoot bound look (by rw [← whole]; exact constant))
  | some pair =>
    obtain ⟨i, rt⟩ := pair
    have fits := route i rt routed
    obtain ⟨vs, n, variants, index⟩ := fits.variant
    obtain ⟨w, content⟩ : ∃ w, result.held = .owned w := by
      have ranged := inTypeRange_of_typedHeld resultTyped
      cases held : result.held with
      | owned w => exact ⟨w, rfl⟩
      | _ =>
        exfalso
        rw [held] at ranged
        unfold inTypeRange at ranged
        cases bounds : σ.range result.ty with
        | some lohi => simp [bounds] at ranged
        | none =>
          cases vs with
          | nil => simp [indexIn] at index
          | cons y ys => simp [bounds, variants] at ranged
    have typed : σ.typed w result.ty = true := by
      unfold typedHeld at resultTyped
      rw [Bool.and_eq_true, content] at resultTyped
      exact resultTyped.2
    obtain ⟨hp, tag, ps, rfl, _⟩ := laws.variants w result.ty vs typed variants
    have free : ∀ b ∈ rt.binds, (f.lookup b.bound).isNone = true := by
      intro b mem
      cases look : f.lookup b.bound with
      | none => rfl
      | some e =>
        obtain ⟨here, name⟩ := among _ e look
        obtain ⟨notResult, notParam, _⟩ := fits.fresh b mem
        rcases List.mem_cons.1 here with rfl | here
        · exact absurd (name.symm.trans resultName) notResult
        · refine absurd ?_ notParam
          rw [← name, ← paramNames]
          exact List.mem_map_of_mem (f := (·.name)) here
    have holds := evalRel_isV (f := f) (x := sig.contract.result) (by rw [bound]; rfl) resultHere variants content index
    simp only [ExitOccurrence.readsHeld, exitCheck, routed, holds]
    by_cases same : tag = n
    · subst same
      obtain ⟨g, made, _⟩ := payloadFrame_made laws resultHere content typed fits variants index rfl free
      simp only [beq_self_eq_true, made, Option.any_some]
      obtain ⟨e, fields, _, _, shape, all, each⟩ := payloadFrame_spec made
      have other : ∀ x, (∀ fe ∈ fields, fe.name ≠ x) → g.lookup x = f.lookup x := by
        intro x off
        rw [shape]
        exact find?_append_none fields f.roots _ fun fe mem => beq_eq_false_iff_ne.2 (off fe mem)
      have stores : g.entry = f.entry ∧ g.now = f.now ∧ g.history = f.history ∧ g.bound = [] := by
        rw [shape]
        exact ⟨rfl, rfl, rfl, bound⟩
      refine List.all_eq_true.2 fun t mem => ?_
      obtain ⟨x, name, sort⟩ := named.roots t mem
      by_cases binder : ∃ fe ∈ fields, fe.name = x
      · obtain ⟨fe, here, rfl⟩ := binder
        obtain ⟨b, bmem, bname, _⟩ := each fe here
        have look : ∃ e', g.lookup fe.name = some e' := by
          cases look : g.lookup fe.name with
          | some e' => exact ⟨e', rfl⟩
          | none =>
            rw [shape] at look
            have none_ := List.find?_eq_none.1 look fe (List.mem_append_left _ here)
            simp at none_
        obtain ⟨e', look⟩ := look
        apply rootHeld_of_read
        refine readHolds_root stores.2.2.2 name look fun atEntry through => ?_
        have param := (named.through t mem _ atEntry through).1
        rw [bname] at param
        exact absurd param (fits.fresh b bmem).2.1
      · have off : ∀ fe ∈ fields, fe.name ≠ x := fun fe here eq => binder ⟨fe, here, eq⟩
        cases look : f.lookup x with
        | some e' =>
          exact root g stores.1 stores.2.1 stores.2.2.1 stores.2.2.2 t mem x e' name look
            ((other x off).trans look)
        | none =>
          rcases sort with rfl | param | ⟨i', rt', some_, b, bmem, rfl⟩ | constant
          · rw [resultHere] at look
            cases look
          · obtain ⟨_, _, _, look'⟩ := paramHere x param
            rw [look'] at look
            cases look
          · rw [routed] at some_
            cases some_
            obtain ⟨fe, here, bname, _⟩ := all b bmem
            exact absurd bname (off fe here)
          · apply rootHeld_of_read
            exact readHolds_constantRoot stores.2.2.2 ((other x off).trans look)
                (by rw [stores.1, stores.2.1, ← whole]; exact constant)
    · have differs : (tag == n) = false := beq_eq_false_iff_ne.2 same
      simp only [differs]

/-! ## The references of the machine that returned -/

/-- What `ReturnedReferenceValid` gives of the machine after a function's last
row holds of the arrival at its end. -/
theorem EndReads.valid {R : Reader} {src : SourceProgram} {act : ActId} {fn : String}
    {last a : ArrivalAt (R.setting src)} {atEnd : Machine SourcePt} (reads : R.EndReads src act fn last a atEnd)
    {start : SPt} {sig : EntrySig (R.setting src)} (into : SymCode.into (R.symbolic src) start = .entry sig)
    (same : start.fn = fn) {x : String} (param : x ∈ sig.params.map (·.1)) {atEntry : Bool}
    (valid : ∀ p held, a.place x = some p → a.entry.get? p = some held → (∀ w, held ≠ .owned w) →
      (R.setting src).refValid (R.history src atEnd.trace) (.binding act (entryName x)) = true ∧
        ∀ q formed, held = .ref q formed → ((if atEntry then a.entry else atEnd.store).get? q).isSome = true) :
    ∀ p held, last.place x = some p → last.entry.get? p = some held → (∀ w, held ≠ .owned w) →
      (R.setting src).refValid last.history (.binding act (entryName x)) = true ∧
        ∀ q formed, held = .ref q formed → ((if atEntry then last.entry else last.store).get? q).isSome = true := by
  intro p held place entry plain
  obtain ⟨entries, each⟩ := reads
  obtain ⟨places, contents⟩ := each start sig into same x param
  obtain ⟨stores, history⟩ := contents p held place entry plain
  obtain ⟨good, holds⟩ := valid p held (places ▸ place) (entries ▸ entry) plain
  refine ⟨history.trans good, fun q formed eq => ?_⟩
  have here := holds q formed eq
  subst eq
  cases atEntry with
  | true =>
    simp only [↓reduceIte] at here ⊢
    rw [entries]
    exact here
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at here ⊢
    rw [stores q (List.mem_singleton.2 rfl)]
    exact here

end FormsProof

end Kernel
