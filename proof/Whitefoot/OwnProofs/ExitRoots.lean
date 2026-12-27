import Whitefoot.OwnProofs.ExitFacts
import Whitefoot.OwnProofs.Joins
import Whitefoot.OwnProofs.LiveSelectors
import Whitefoot.OwnProofs.LiveTargets
import Whitefoot.OwnProofs.ReleaseOwners
import Whitefoot.OwnProofs.RowEstablished
import Whitefoot.OwnProofs.RowEntryHolder
import Whitefoot.OwnProofs.RowLastBinding
import Whitefoot.OwnProofs.RowOwners
import Whitefoot.OwnProofs.StackOrder

/-!
# The roots of references

For a scope end or a release of a binding, only the name of the local
root matters. For a shared state, only the kind of root matters. The
analysis can shorten paths at a join and change target identities at a
loop head. Both operations retain the root a location is compatible with
(`RootOK`), of a target and of a key set a reference depends on [PRE-1].

`RootTracks` says this of every root a valid reference actually selects or
depends on, whatever its kind. `Tracks` says it of the local roots and follows from it
(`RootTracks.tracks`), so the induction over rows, joins, backedges, calls
and returns is written once, in `ExitLanding.lean` and `ExitFrames.lean`.
-/

namespace Kernel.ExitHistory

open ExitFacts

variable {C P Ty : Type} {act : ActId} {a o : AState Ty} {u v : Store}

/-- A range selects its base even if there are no elements to select. -/
def Selects (ts : List Place) (base : Option RunBase) (r : Root) : Prop :=
  (∃ q ∈ ts, q.root = r) ∨ ∃ q, base = some q ∧ q.root = r

/-- The reference held at `name` selects a place of binding `x`, or
depends on a key set there [PRE-1]. -/
def Points (store : Store) (act : ActId) (name x : String) : Prop :=
  ∃ held ts, store.root? (.binding act name) = some held ∧ held.targets = some ts ∧
    (Selects ts held.base (.binding act x) ∨ ∃ q ∈ held.selectors, q.root = .binding act x)

/-- Every local root a valid reference actually selects or depends on is
among the possible targets or key sets the analysis retains for that holder. -/
def Tracks (store : Store) (act : ActId) (a : AState Ty) : Prop :=
  ∀ h ∈ a.holders, h.invalid = none → ∀ x, Points store act h.name x →
    Joins.Has (fun l => l.root = .binding x) h.targets ∨
      Joins.HasSet (fun l => l.root = .binding x) h.dependencies

def Aligned [DecidableEq Ty] (R : Realized C P Ty) (store : Store) (f : Frame P) : Prop :=
  atFrame R f fun _ a => Tracks store f.act a

/-- The reference bound to `name` of activation `act` actually selects the
root `r`, even if only as the base of an empty range, or depends on a key
set there [PRE-1]. -/
def RootPoints (store : Store) (act : ActId) (name : String) (r : Root) : Prop :=
  ∃ held ts, store.root? (.binding act name) = some held ∧ held.targets = some ts ∧
    (Selects ts held.base r ∨ ∃ q ∈ held.selectors, q.root = r)

/-- Every root outside the frozen values a valid reference actually selects has a possible target the
analysis retains for that holder, compatible with it. A binding of this
activation is compatible with its own name only, a reference parameter's
target with every root that is no binding of this activation, a constant
with itself and a shared state with every state. A root a key set lies
under has such a dependency instead [PRE-1]. -/
def RootTracks (store : Store) (act : ActId) (a : AState Ty) : Prop :=
  ∀ h ∈ a.holders, h.invalid = none → ∀ r, r.isFrozen = false → RootPoints store act h.name r →
    Joins.Has (fun l => RootOK act l.root r) h.targets ∨
      Joins.HasSet (fun l => RootOK act l.root r) h.dependencies

def RootAligned [DecidableEq Ty] (R : Realized C P Ty) (store : Store) (f : Frame P) : Prop :=
  atFrame R f fun _ a => RootTracks store f.act a

/-- A location compatible with a binding of this activation is rooted at
that binding. -/
theorem RootOK.local {l : Loc Ty} {x : String} (ok : RootOK act l.root (.binding act x)) :
    l.root = .binding x := by
  generalize l.root = r at ok ⊢
  cases r
  case binding y =>
    have eq : Root.binding act x = .binding act y := ok
    rw [(Root.binding.inj eq).2]
  case refParam => exact (ok x rfl).elim
  case constant => simp [RootOK] at ok
  case state => simp [RootOK] at ok

/-- The local roots are the instance of `RootTracks` at the roots that are
bindings of this activation. -/
theorem RootTracks.tracks (h : RootTracks u act a) : Tracks u act a := by
  intro g hg valid x p
  rcases h g hg valid (.binding act x) rfl p with ⟨l, hl, ok⟩ | ⟨d, hd, ok⟩
  · exact .inl ⟨l, hl, RootOK.local ok⟩
  · exact .inr ⟨d, hd, RootOK.local ok⟩

theorem RootAligned.tracks [DecidableEq Ty] {R : Realized C P Ty} {f : Frame P}
    (h : RootAligned R u f) : Aligned R u f :=
  fun fn j b a pt hb ha => (h fn j b a pt hb ha).tracks

theorem RootTracks.keep (h : RootTracks u act a)
    (preserved : ∀ name r, RootPoints v act name r → RootPoints u act name r) :
    RootTracks v act a := fun g hg valid r nf p => h g hg valid r nf (preserved _ _ p)

theorem Tracks.keep (h : Tracks u act a)
    (preserved : ∀ name x, Points v act name x → Points u act name x) :
    Tracks v act a := fun g hg valid x p => h g hg valid x (preserved _ _ p)

theorem Tracks.away (h : Tracks u act a) {g : Holder Ty} (hg : g ∈ a.holders)
    (valid : g.invalid = none) {x : String} (miss : ∀ l ∈ g.targets, l.root ≠ .binding x)
    (missKeys : ∀ d ∈ g.dependencies, d.selector.root ≠ .binding x)
    {held : Held} {ts : List Place} (hv : u.root? (.binding act g.name) = some held)
    (ht : held.targets = some ts) : rootsOf ts held.support (· ≠ .binding act x) := by
  have no : ¬ (Selects ts held.base (.binding act x) ∨
      ∃ q ∈ held.selectors, q.root = .binding act x) := by
    intro sel
    rcases h g hg valid x ⟨held, ts, hv, ht, sel⟩ with ⟨l, hl, eq⟩ | ⟨d, hd, eq⟩
    · exact miss l hl eq
    · exact missKeys d hd eq
  refine ⟨fun q hq eq => no (Or.inl (Or.inl ⟨q, hq, eq⟩)), fun q hq eq => ?_⟩
  have hq' : q ∈ held.base.toList.map (·.toPlace) ++ held.selectors := hq
  rcases List.mem_append.mp hq' with hb | hk
  · obtain ⟨b, hm, rfl⟩ := List.mem_map.mp hb
    exact no (Or.inl (Or.inr ⟨b, Option.mem_toList.mp hm, eq⟩))
  · exact no (Or.inr ⟨q, hk, eq⟩)

/-! ## The root selected at formation -/

section

variable {ts : List Place} {base : Option RunBase}

private theorem selected_root {r : SRoot} {q : Place} (outside : passedRefsOutside u act = true)
    (sel : Joins.Under (rootSel (formationStore u v act r) act r) q) : RootOK act r q.root := by
  obtain ⟨p, hp, cover⟩ := sel.reach
  rw [(ov_covers_iff.mp cover).1]
  exact RowOwners.root_ok_formation outside r p hp

private theorem selected_base {r : SRoot} {q : RunBase} (outside : passedRefsOutside u act = true)
    (sel : Joins.UnderBase (rootSel (formationStore u v act r) act r) q) :
    RootOK act r q.root := by
  rcases sel with under | ⟨es, elems⟩
  · exact selected_root (v := v) outside under
  cases r with
  | binding | constant => cases elems
  | state => simp only [rootSel] at elems; split at elems <;> cases elems
  | refParam name =>
    simp only [formationStore, rootSel, Store.root?_setRoot_self] at elems
    cases get : u.root? (.binding act (entryName name)) with
    | none => simp [get] at elems
    | some held =>
      cases held with
      | owned | ref => simp [get] at elems
      | range b ps ks =>
        have h : passedOutside act (.binding act (entryName name), .range b ps ks) = true :=
          List.all_eq_true.mp outside _ (ov_root?_mem get)
        have hne : (act != act) = false := by simp
        simp only [passedOutside, ov_isEntryName, Bool.true_or, Bool.not_true, hne,
          Bool.false_or, Bool.and_eq_true] at h
        have out : outsideAct act b = true :=
          List.all_eq_true.mp h.2 b (by simp [Held.support, RefSupport.places, Held.base])
        simp [get] at elems
        intro x eq
        simp [outsideAct, elems.1, eq] at out

/-- A key set a parameter brings in lies outside this activation, as each
entry copy's support does. -/
private theorem inherited_apart {q : Place} {r : SRoot} {x : String}
    (outside : passedRefsOutside u act = true) (inh : inheritedSelector u act q r = true) :
    q.root ≠ .binding act x := by
  cases r with
  | refParam y =>
    cases get : u.root? (.binding act (entryName y)) with
    | none => simp [inheritedSelector, get] at inh
    | some held =>
      simp only [inheritedSelector, get, Option.any] at inh
      have hq : q ∈ held.selectors := List.contains_iff_mem.mp inh
      have h : passedOutside act (.binding act (entryName y), held) = true :=
        List.all_eq_true.mp outside _ (ov_root?_mem get)
      have hne : (act != act) = false := by simp
      simp only [passedOutside, ov_isEntryName, Bool.true_or, Bool.not_true, hne,
        Bool.false_or, Bool.and_eq_true] at h
      have out : outsideAct act q = true :=
        List.all_eq_true.mp h.2 q (by simp [Held.support, RefSupport.places, hq])
      intro eq
      simp [outsideAct, eq] at out
  | _ => simp [inheritedSelector] at inh

/-- A key set a parameter brings in is compatible with the parameter's
location. -/
private theorem inherited_ok {q : Place} {r : SRoot} (outside : passedRefsOutside u act = true)
    (inh : inheritedSelector u act q r = true) : RootOK act r q.root := by
  cases r
  case refParam y =>
    intro x
    exact inherited_apart outside inh
  all_goals simp [inheritedSelector] at inh

variable [DecidableEq Ty]

/-- Every root a location's selection reaches is compatible with the
location, including when the only selected place is the base of an empty
range. -/
private theorem selection_root {l : Loc Ty} {tc : TypeCells Ty} {val : Valuation} {r : Root}
    (outside : passedRefsOutside u act = true) (resolved : Joins.Resolved l)
    (holds : locHolds tc val (formationStore u v act l.known.root) act l ts base = true)
    (sel : Selects ts base r) (nf : r.isFrozen = false) : RootOK act l.root r := by
  have encl := Joins.encloses_of_selects (Bool.and_eq_true_iff.mp holds).1
  rw [ov_conc_fold] at encl
  have atRoot := Joins.enclose_prefix _ _ resolved encl
  have ok : RootOK act l.known.root r := by
    rcases sel with ⟨q, hq, eq⟩ | ⟨q, hq, eq⟩
    · rw [← eq]
      exact selected_root (v := v) outside (atRoot.1 q hq ((congrArg Root.isFrozen eq).trans nf))
    · rw [← eq]
      exact selected_base (v := v) outside (atRoot.2 q hq ((congrArg Root.isFrozen eq).trans nf))
  rwa [Joins.known_root] at ok

/-- A key set a dependency location selects lies under a root compatible
with that location. -/
private theorem selector_root {l : Loc Ty} {tc : TypeCells Ty} {val : Valuation} {r : Root}
    {q : Place} (outside : passedRefsOutside u act = true)
    (direct : argLocHolds tc val (formationStore u v act l.known.root) act l [q] none = true)
    (root : q.root = r) (nf : r.isFrozen = false) : RootOK act l.root r := by
  have parts := direct
  simp only [argLocHolds, Bool.and_eq_true] at parts
  obtain ⟨⟨plain, _⟩, holds⟩ := parts
  have resolved : Joins.Resolved l := by
    intro s hs he
    subst s
    simp [RPlace.hasDeref] at plain
    exact plain.1 hs
  exact selection_root outside resolved holds (Or.inl ⟨q, List.mem_singleton_self q, root⟩) nf

/-- So does a handle the location crosses. -/
private theorem crossed_root {l : Loc Ty} {tc : TypeCells Ty} {val : Valuation} {r : Root}
    {q : Place} (outside : passedRefsOutside u act = true) (crossed : selectorCrossed tc val u v act q l = true)
    (root : q.root = r) (nf : r.isFrozen = false) : RootOK act l.root r := by
  obtain ⟨k, part, holds⟩ := any_witness crossed
  have ok := selector_root outside holds root nf
  rwa [← Joins.known_root k, Loc.handle_root part, Joins.known_root] at ok

end

variable [DecidableEq Ty]

theorem RootTracks.transfer {k : Nat} {rb : List String} (h : RootTracks u act o)
    (tr : Joins.Transfer k (o.atHeader k rb) a) : RootTracks u act a := by
  intro g hg valid r nf p
  obtain ⟨y, hy, eq, good, keeps⟩ := tr.refs g hg valid
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
  rw [Holder.atHeader_name] at eq
  rw [Holder.atHeader_invalid] at good
  have stable : ∀ t : Nat × String, Joins.StableAt t (fun l : Loc Ty => RootOK act l.root r) := by
    intro t loc path _ ok prefixRoot _ _
    show RootOK act path.root r
    rw [prefixRoot, Joins.known_root]
    exact ok
  rcases h z hz good r nf (eq.symm ▸ p) with ⟨l, hl, root⟩ | ⟨d, hd, root⟩
  · left
    apply keeps.1 (stable _)
    unfold Holder.atHeader
    split
    · exact ⟨_, List.mem_eraseDups.mpr (List.mem_map.mpr ⟨l, hl, rfl⟩),
        by simpa only [Joins.root_atHeader] using root⟩
    · exact ⟨l, hl, root⟩
  · right
    apply keeps.2 (stable _)
    unfold Holder.atHeader
    split
    · exact ⟨_, List.mem_eraseDups.mpr (List.mem_map.mpr ⟨d, hd, rfl⟩),
        by simpa only [Joins.root_atHeader] using root⟩
    · exact ⟨d, hd, root⟩

/-- A name a scope exit ends is no name, target or selector of a holder that is
valid after it. -/
theorem misses_scope (c : Ctx Ty) (a : AState Ty) (scopes : List (List String))
    {x : String} (hx : x ∈ scopes.flatten) {g : Holder Ty}
    (hg : g ∈ (evStep c a (.scopeExit scopes)).1.holders) (valid : g.invalid = none) :
    g.name ≠ x ∧ (∀ l ∈ g.targets, l.root ≠ .binding x) ∧
      ∀ d ∈ g.dependencies, d.selector.root ≠ .binding x := by
  simp only [evStep, AState.exit, List.mem_filter] at hg
  obtain ⟨_, no⟩ := LiveTargets.mem_invalidate hg.1 valid
  obtain ⟨_, keys⟩ := LiveSelectors.mem_invalidate_selectors hg.1 valid
  refine ⟨?_, ?_, ?_⟩
  · intro eq
    have miss := hg.2
    simp [eq, hx] at miss
  · intro l hl eq
    have miss := List.any_eq_false.mp (no l hl) x hx
    simp [staticRel, eq] at miss
  · intro d hd eq
    have miss := List.any_eq_false.mp (keys d hd) x hx
    simp [staticRel, eq] at miss

variable {ts : List Place} {base : Option RunBase}

/-! ## The last capture of a valid holder -/

private def Accurate (s : CaptureState Ty) : Prop :=
  Joins.Good (fun _ => True) s.input ∧
    ∀ g ∈ s.input.holders, g.invalid = none → ∀ b,
      s.rev.find? (·.name == g.name) = some b → b.targets = g.targets

private theorem Accurate.event {s : CaptureState Ty} (h : Accurate s) (c : Ctx Ty)
    (val : Valuation) (act : ActId) (before : Nat → Option Store) (e : Ev Ty)
    (formed : e.referentFormed c = true ∧ Joins.FormationRoot (fun _ => True) e)
    (ordinary : refWrites e = e.boundRefs) :
    Accurate (captureEvent c val act before s e) := by
  let a := (evStep c s.input e).1
  have good : Joins.Good (fun _ => True) a := h.1.event c e formed
  refine ⟨good, ?_⟩
  intro g hg valid b found
  let captureOf := fun x => (⟨x, ((a.holders.find? (·.name == x)).map (·.targets)).getD [],
    captureSelection c val act s (if e.boundRefs.isEmpty then none else before s.accesses) e x,
    captureSelectors c val act s (if e.boundRefs.isEmpty then none else before s.accesses) e x⟩ :
      RefCapture Ty)
  let batch := (e.boundRefs.map captureOf).reverse
  change (batch ++ s.rev).find? (·.name == g.name) = some b at found
  cases hit : batch.find? (·.name == g.name) with
  | some y =>
    have same : y = b := by simpa [List.find?_append, hit] using found
    subst b
    have name : y.name = g.name := by simpa using List.find?_some hit
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp (List.mem_of_find?_eq_some hit))
    change x = g.name at name
    subst x
    have seen := good.holders.lookup (x := g) hg
    simp [captureOf, seen]
  | none =>
    have free : g.name ∉ e.boundRefs := by
      intro mem
      have absent := List.find?_eq_none.mp hit (captureOf g.name)
        (List.mem_reverse.mpr (List.mem_map.mpr ⟨_, mem, rfl⟩))
      simp [captureOf] at absent
    have prev : g ∈ s.input.holders :=
      EntryHolder.earlier_of_unbound c [e] (by simpa [ordinary] using free) valid hg
    exact h.2 g prev valid b (by simpa [List.find?_append, hit] using found)

omit [DecidableEq Ty] in
private theorem last_held {tc : TypeCells Ty} {val : Valuation} {name : String}
    {bs : List (RefCapture Ty)} {b : RefCapture Ty} {held : Held}
    (all : boundRefsHeld tc val u act v bs = true)
    (last : bs.reverse.find? (·.name == name) = some b)
    (get : v.root? (.binding act name) = some held) (ht : held.targets = some ts) :
    ∃ now sel reads, b.formed = some (now, sel, reads) ∧
      ∃ l ∈ b.targets, locHolds tc val (formationStore u now act l.known.root) act l ts held.base = true := by
  induction bs with
  | nil => cases last
  | cons y ys ih =>
    simp only [boundRefsHeld, Bool.and_eq_true] at all
    cases hit : ys.reverse.find? (·.name == name) with
    | some z =>
      have same : z = b := by simpa [List.reverse_cons, List.find?_append, hit] using last
      exact ih all.2 (same ▸ hit)
    | none =>
      have eq : b.name = name := by simpa using List.find?_some last
      have only : y = b := by
        by_cases he : y.name = name
        · simpa [List.reverse_cons, List.find?_append, hit, he] using last
        · simp [List.reverse_cons, List.find?_append, hit, he] at last
      subst y
      have miss : ys.any (·.name == name) = false := by
        apply List.any_eq_false.mpr
        intro z hz
        simpa using List.find?_eq_none.mp hit z (List.mem_reverse.mpr hz)
      have checked := all.1
      cases form : b.formed with
      | none => simp [form] at checked
      | some data =>
        obtain ⟨now, sel, reads⟩ := data
        simp only [form, eq, miss, Bool.false_or, get, ht, Option.any, Bool.and_eq_true] at checked
        exact ⟨now, sel, reads, rfl, List.any_eq_true.mp checked.2.2⟩

/-- The last binding of a name holds key sets its holder records. -/
private theorem last_covered {tc : TypeCells Ty} {val : Valuation} {name : String}
    {out : AState Ty} {bs : List (RefCapture Ty)} {b : RefCapture Ty} {held : Held} {g : Holder Ty}
    {now : Store} {sel : Sel} {reads : List (Nat × Place)}
    (all : boundSelectorsCovered tc val u v act out bs = true)
    (last : bs.reverse.find? (·.name == name) = some b)
    (form : b.formed = some (now, sel, reads))
    (get : v.root? (.binding act name) = some held)
    (hg : out.holders.find? (·.name == name) = some g) :
    heldSelectorsCovered tc val u now act g held.selectors = true := by
  induction bs with
  | nil => cases last
  | cons y ys ih =>
    simp only [boundSelectorsCovered, Bool.and_eq_true] at all
    cases hit : ys.reverse.find? (·.name == name) with
    | some z =>
      have same : z = b := by simpa [List.reverse_cons, List.find?_append, hit] using last
      exact ih all.2 (same ▸ hit)
    | none =>
      have eq : b.name = name := by simpa using List.find?_some last
      have only : y = b := by
        by_cases he : y.name = name
        · simpa [List.reverse_cons, List.find?_append, hit, he] using last
        · simp [List.reverse_cons, List.find?_append, hit, he] at last
      subst y
      have miss : ys.any (·.name == name) = false := by
        apply List.any_eq_false.mpr
        intro z hz
        simpa using List.find?_eq_none.mp hit z (List.mem_reverse.mpr hz)
      have checked := all.1
      simpa only [form, eq, miss, Bool.false_or, get, hg] using checked

variable [Code C P]

private theorem from_capture (d : RowWhole C P Ty) {g : Holder Ty} (hg : g ∈ d.output.holders)
    (valid : g.invalid = none) (written : g.name ∈ d.node.evs.flatMap Ev.boundRefs)
    {r : Root} (nf : r.isFrozen = false) (points : RootPoints d.store d.f.act g.name r) :
    Joins.Has (fun l => RootOK d.f.act l.root r) g.targets ∨
      Joins.HasSet (fun l => RootOK d.f.act l.root r) g.dependencies := by
  obtain ⟨_, pass⟩ := Joins.final_pass d.reached.1.1 d.reached.1.2.1 d.body
  have lt := (List.getElem?_eq_some_iff.mp d.atNode).1
  have start := (pass.goodAt lt).1
  have eqi := Option.some.inj (Option.some.inj
    ((pass.atNode lt).before.symm.trans (Realized.ins_of_stateAt d.body d.state)))
  rw [eqi] at start
  have formed := pass.formed.2 d.j lt
  rw [d.atNode, Option.getD_some] at formed
  have good : Accurate (d.captures d.node.evs) := by
    unfold RowRun.captures capturesThrough
    apply Joins.fold_inv Accurate
    · exact ⟨start, by simp⟩
    intro s hs e he
    apply hs.event _ _ _ _ _ (formed e he)
    cases e <;> try simp [refWrites]
    case atomicBegin =>
      have one := d.atomic_only he
      simp [one, Ev.boundRefs] at written
  have output : (d.captures d.node.evs).input = d.output :=
    (d.capturePositions d.node.evs).2.2.1.trans d.output_after.symm
  have mem : g ∈ (d.captures d.node.evs).input.holders := by rw [output]; exact hg
  let bs := nodeCaptures d.context (d.R.val d.m d.f) d.f.act d.snapshot d.input d.node.evs
  have names : g.name ∈ bs.map RefCapture.name := by
    unfold bs
    rwa [nodeCaptures_names]
  obtain ⟨b, last⟩ : ∃ b, bs.reverse.find? (·.name == g.name) = some b := by
    cases last : bs.reverse.find? (·.name == g.name) with
    | some b => exact ⟨b, rfl⟩
    | none =>
      obtain ⟨b, hb, eq⟩ := List.mem_map.mp names
      have absent := List.find?_eq_none.mp last b (List.mem_reverse.mpr hb)
      simp [eq] at absent
  have targets := good.2 g mem valid b (by simpa only [bs, nodeCaptures, List.reverse_reverse,
    RowRun.captures] using last)
  obtain ⟨held, ts, get, ht, sel⟩ := points
  obtain ⟨now, _, _, form, l, hl, holds⟩ :=
    last_held (stepLeaves_parts d.stepChecks.2).boundRefsHeld last get ht
  have outside := StackOrder.passedOutsideAt d.reached d.f.act
  rcases sel with sel | ⟨q, hq, root⟩
  · left
    rw [targets] at hl
    exact ⟨l, hl, selection_root outside (good.1.holders.paths g mem l hl).known holds sel nf⟩
  · subst root
    have lookup : (capturesThrough d.context (d.R.val d.m d.f) d.f.act d.snapshot d.input
        d.node.evs).input.holders.find? (·.name == g.name) = some g := good.1.holders.lookup mem
    have covered := last_covered (stepLeaves_selectors d.stepChecks.2) last form get lookup
    unfold heldSelectorsCovered at covered
    have one := List.all_eq_true.mp covered q hq
    rcases Bool.or_eq_true_iff.mp one with viaTarget | viaDep
    · obtain ⟨t, ht', inh⟩ := List.any_eq_true.mp viaTarget
      rcases Bool.or_eq_true_iff.mp inh with inh | crossed
      · exact .inl ⟨t, ht', inherited_ok outside inh⟩
      · exact .inl ⟨t, ht', crossed_root outside crossed rfl nf⟩
    · obtain ⟨dep, hdep, found⟩ := List.any_eq_true.mp viaDep
      rcases Bool.or_eq_true_iff.mp found with found | crossed
      · rcases Bool.or_eq_true_iff.mp found with inh | direct
        · exact .inr ⟨dep, hdep, inherited_ok outside inh⟩
        · exact .inr ⟨dep, hdep, selector_root outside direct rfl nf⟩
      · exact .inr ⟨dep, hdep, crossed_root outside crossed rfl nf⟩

/-! ## Selections that were already in the store -/

omit [Code C P] [DecidableEq Ty] in
theorem Selects.not_outside {x : String} (sel : Selects ts base (.binding act x))
    (places : ts.all (outsideAct act) = true) (bottom : base.all (fun b => outsideAct act b.toPlace) = true) : False := by
  rcases sel with ⟨q, hq, eq⟩ | ⟨q, hq, eq⟩
  · have hit := List.all_eq_true.mp places q hq
    simp [outsideAct, eq] at hit
  · simp [hq, outsideAct, eq] at bottom

omit [Code C P] [DecidableEq Ty] in
/-- A reference whose targets and support lie outside an activation neither
selects nor depends on a binding of it. -/
theorem Points.not_outside {x : String} {held : Held}
    (sel : Selects ts held.base (.binding act x) ∨ ∃ q ∈ held.selectors, q.root = .binding act x)
    (places : ts.all (outsideAct act) = true)
    (support : held.support.places.all (outsideAct act) = true) : False := by
  have mem : ∀ q, q ∈ held.base.toList.map (·.toPlace) ∨ q ∈ held.selectors → q ∈ held.support.places := by
    intro q hq
    exact List.mem_append.mpr hq
  rcases sel with sel | ⟨q, hq, root⟩
  · have bottom : held.base.all (fun b => outsideAct act b.toPlace) = true := by
      cases hb : held.base with
      | none => rfl
      | some q =>
        have hit := List.all_eq_true.mp support q (mem q (.inl (by simp [hb])))
        simpa using hit
    exact sel.not_outside places bottom
  · have hit := List.all_eq_true.mp support q (mem q (.inr hq))
    simp [outsideAct, root] at hit

/-- Only a source binder can introduce a reference to a local binding.
A prepared argument is the only other record of this activation outside the
atomic and source ones, and it is written to a machine name, which no holder
of the analysis has. An atomic reference names a shared state, and every
other record names a source binder. -/
theorem inherited_held (d : RowRun C P Ty) {a : ActId} {name : String}
    (free : a = d.f.act → name ∉ d.node.evs.flatMap refWrites ∧ machineName name = false) :
    ∀ held ts, d.store.root? (.binding a name) = some held → held.targets = some ts →
      d.m.store.root? (.binding a name) = some held := by
  refine execRow_induction d.st.reach d.start d.m.store
    d.store d.events d.ctl d.result
    (fun s _ => ∀ held ts, s.root? (.binding a name) = some held → held.targets = some ts →
      d.m.store.root? (.binding a name) = some held) (fun _ _ h _ => h) ?_
  intro row s acc z added next t path step rest ih held ts hv ht
  let w : RowAccess d := ⟨row, s, acc, z, added, next, t, path, step, rest⟩
  obtain ⟨_, events⟩ := own_execRow_extends _ _ _ _ _ _ _ rest
  have claims k value (mem : RowEvent.access k value ∈ added) (claim : k.claim = true) :
      (value.bind Held.targets).isNone = true := by
    refine d.claims k value ?_ claim
    rw [events]
    exact List.mem_append_left _ (List.mem_append_right acc mem)
  rcases step.reference_origin claims hv ht with prior | record
  · exact ih held ts prior ht
  rcases d.source_records.2 w _ _ _ record with tr | atomic |
      ⟨pre, e, post, i, y, split, binder, eq, _⟩
  · obtain ⟨i, _, _, eq, _⟩ :=
      RowPrefixReferencesProof.tail_record d (StackOrder.passedOutsideAt d.reached d.f.act) tr
    obtain ⟨ea, en⟩ := Root.binding.inj eq
    have user := (free ea).2
    rw [en, Creation.argument_machine i] at user
    exact absurd user (by decide)
  · obtain ⟨y, p, guards, last, eq⟩ := atomicBindMatches_root atomic
    obtain ⟨ea, en⟩ := Root.binding.inj eq
    subst y
    exact ((free ea).1 (List.mem_flatMap.mpr ⟨_, Ev.mem_of_getLast? last, by simp [refWrites]⟩)).elim
  · obtain ⟨ea, en⟩ := Root.binding.inj eq
    subst y
    exact ((free ea).1 (List.mem_flatMap.mpr ⟨e, by simp [split],
      List.mem_append_left _ (List.mem_of_getElem? binder)⟩)).elim

/-- The same read as the roots the binding selects or depends on. -/
theorem inherited (d : RowWhole C P Ty) {a : ActId} {name : String}
    (free : a = d.f.act → name ∉ d.node.evs.flatMap refWrites ∧ machineName name = false) :
    ∀ r, RootPoints d.store a name r → RootPoints d.m.store a name r := by
  rintro r ⟨held, ts, get, ht, sel⟩
  exact ⟨held, ts, inherited_held d.toRowRun free held ts get ht, ht, sel⟩

/-- The holder an atomic begin binds selects the state of its statement. -/
private theorem atomic_holder {c : Ctx Ty} {st : AState Ty} {x : String} {p : RPlace Ty}
    {gs : List (RPlace Ty)} {g : Holder Ty}
    (hg : g ∈ (evStep c st (.atomicBegin x p gs)).1.holders) (name : g.name = x) :
    g.targets = [Loc.path ⟨.state x, []⟩] := by
  have bound : g ∈ (st.bindRef x [Loc.path ⟨.state x, []⟩]).holders := by
    first
    | exact hg
    | (simp only [evStep] at hg; exact hg)
  simp only [AState.bindRef, List.mem_append, List.mem_filter, List.mem_singleton] at bound
  rcases bound with ⟨_, ne⟩ | rfl
  · simp [name] at ne
  · rfl

/-- A surviving holder either selects what the last source capture recorded,
names shared state or was carried unchanged from the input. -/
theorem run_tracks (d : RowWhole C P Ty) (input : RootTracks d.m.store d.f.act d.input) :
    RootTracks d.store d.f.act d.output := by
  intro g hg valid r nf p
  have user : machineName g.name = false := d.output_user hg
  by_cases write : g.name ∈ d.node.evs.flatMap refWrites
  · obtain ⟨e, mem, name⟩ := List.mem_flatMap.mp write
    unfold refWrites at name
    rcases List.mem_append.mp name with source | atomic
    · exact from_capture d hg valid (List.mem_flatMap.mpr ⟨e, mem, source⟩) nf p
    cases e
    case atomicBegin y path guards =>
      have same : g.name = y := List.mem_singleton.mp atomic
      subst y
      have acts := d.stepChecks.1
      simp only [stepActs, Bool.and_eq_true] at acts
      have only := d.atomic_only mem
      have last : d.node.evs.getLast? = some (.atomicBegin g.name path guards) := by
        rw [only]; rfl
      obtain ⟨o, state⟩ := RowOwners.atomic_held acts.2 last
      obtain ⟨held, ts, get, ht, sel⟩ := p
      rw [state] at get
      cases get
      cases ht
      have kind : r = .state o := by
        rcases sel with (⟨q, hq, eq⟩ | ⟨q, hq, eq⟩) | ⟨q, hq, eq⟩
        · rw [List.mem_singleton.mp hq] at eq
          exact eq.symm
        · simp [Held.base] at hq
        · simp [Held.selectors] at hq
      have out := d.output_after
      rw [only] at out
      rw [out] at hg
      have bound : g ∈ (evStep d.context d.input (.atomicBegin g.name path guards)).1.holders := hg
      have targets := atomic_holder bound rfl
      rw [targets]
      refine .inl ⟨_, List.mem_singleton_self _, ?_⟩
      exact ⟨o, kind⟩
    all_goals simp at atomic
  · rw [d.output_after] at hg
    have before := EntryHolder.earlier_of_unbound d.context d.node.evs write valid hg
    exact input g before valid r nf (inherited d (fun _ => ⟨write, user⟩) r p)

/-- A name a scope exit ends is no name, target or selector of a holder the
output keeps valid, before the machine emits the event or takes the edge. -/
theorem scope_names (d : RowWhole C P Ty) {ends : List String}
    {rs : List (Place × (Owned → List ObjId))} {n : P}
    (exit : d.ctl = .scopeExit ends rs n) {g : Holder Ty} (hg : g ∈ d.output.holders)
    (valid : g.invalid = none) {x : String} (hx : x ∈ ends) :
    g.name ≠ x ∧ (∀ l ∈ g.targets, l.root ≠ .binding x) ∧
      ∀ dep ∈ g.dependencies, dep.selector.root ≠ .binding x := by
  have acts := d.stepChecks.1
  simp only [stepActs, Bool.and_eq_true, exit] at acts
  have control := acts.2
  unfold controlMatches at control
  generalize pair : nodeReleases d.context d.input d.node.evs = rels at control
  obtain ⟨rels, names⟩ := rels
  simp only [Bool.and_eq_true, beq_iff_eq] at control
  rw [control.1.1] at hx
  have listed : x ∈ (nodeReleases d.context d.input d.node.evs).2 := by rw [pair]; exact hx
  obtain ⟨pre, scopes, last, gone⟩ :=
    ReleaseOwners.exit_last d.context 0 d.input d.node.evs x listed
  rw [d.output_after, last, List.foldl_append, List.foldl_cons, List.foldl_nil] at hg
  exact misses_scope _ _ scopes gone hg valid

end Kernel.ExitHistory
