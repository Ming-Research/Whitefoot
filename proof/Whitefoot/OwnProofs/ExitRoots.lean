import Whitefoot.OwnProofs.ExitFacts
import Whitefoot.OwnProofs.Joins
import Whitefoot.OwnProofs.LiveTargets
import Whitefoot.OwnProofs.ReleaseOwners
import Whitefoot.OwnProofs.RowEstablished
import Whitefoot.OwnProofs.RowEntryHolder
import Whitefoot.OwnProofs.RowOwners
import Whitefoot.OwnProofs.StackOrder

/-!
# Local roots of references

For a scope end or a release of a binding, only the name of the local
root matters. The analysis can shorten paths at a join and change target
identities at a loop head. Both operations retain this name.
-/

namespace Kernel.ExitHistory

open ExitFacts

variable {C P Ty : Type} {act : ActId} {a o : AState Ty} {u v : Store}

/-- A range selects its base even if there are no elements to select. -/
def Selects (ts : List Place) (base : Option Place) (r : Root) : Prop :=
  (∃ q ∈ ts, q.root = r) ∨ ∃ q, base = some q ∧ q.root = r

def Points (store : Store) (act : ActId) (name x : String) : Prop :=
  ∃ held ts, store.root? (.binding act name) = some held ∧ held.targets = some ts ∧
    Selects ts held.base (.binding act x)

/-- Every local root a valid reference actually selects is among the
possible targets the analysis retains for that holder. -/
def Tracks (store : Store) (act : ActId) (a : AState Ty) : Prop :=
  ∀ h ∈ a.holders, h.invalid = none → ∀ x, Points store act h.name x →
    Joins.Has (fun l => l.root = .binding x) h.targets

def Aligned [DecidableEq Ty] (R : Realized C P Ty) (store : Store) (f : Frame P) : Prop :=
  atFrame R f fun _ a => Tracks store f.act a

theorem Tracks.keep (h : Tracks u act a)
    (preserved : ∀ name x, Points v act name x → Points u act name x) :
    Tracks v act a := fun g hg valid x p => h g hg valid x (preserved _ _ p)

theorem Tracks.away (h : Tracks u act a) {g : Holder Ty} (hg : g ∈ a.holders)
    (valid : g.invalid = none) {x : String} (miss : ∀ l ∈ g.targets, l.root ≠ .binding x)
    {held : Held} {ts : List Place} (hv : u.root? (.binding act g.name) = some held)
    (ht : held.targets = some ts) : rootsOf ts held.support (· ≠ .binding act x) := by
  have no : ¬ Selects ts held.base (.binding act x) := by
    intro sel
    obtain ⟨l, hl, eq⟩ := h g hg valid x ⟨held, ts, hv, ht, sel⟩
    exact miss l hl eq
  refine ⟨fun q hq eq => no (.inl ⟨q, hq, eq⟩), fun q hq eq => ?_⟩
  rcases List.mem_append.mp hq with hb | hk
  · exact no (.inr ⟨q, by simpa [Held.support] using hb, eq⟩)
  · sorry

/-! ## The root selected at formation -/

section

variable {ts : List Place} {base : Option Place}

private theorem selected_root {r : SRoot} {q : Place} (outside : passedRefsOutside u act = true)
    (sel : Joins.UnderBase (rootSel (formationStore u v act r) act r) q) :
    RootOK act r q.root := by
  rcases sel with ⟨p, hp, cover⟩ | ⟨es, elems⟩
  · rw [(ov_covers_iff.mp cover).1]
    exact RowOwners.root_ok_formation outside r p hp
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

variable [DecidableEq Ty]

/-- Following a reference parameter never supplies a local root, including
when the only selected place is the base of an empty range. -/
private theorem binding_source {l : Loc Ty} {tc : TypeCells Ty} {val : Valuation} {x : String}
    (outside : passedRefsOutside u act = true) (resolved : Joins.Resolved l)
    (holds : locHolds tc val (formationStore u v act l.known.root) act l ts base = true)
    (sel : Selects ts base (.binding act x)) : l.root = .binding x := by
  have encl := Joins.encloses_of_selects (Bool.and_eq_true_iff.mp holds).1
  rw [ov_conc_fold] at encl
  have atRoot := Joins.enclose_prefix _ _ resolved encl
  have ok : RootOK act l.known.root (.binding act x) := by
    rcases sel with ⟨q, hq, eq⟩ | ⟨q, hq, eq⟩
    · rw [← eq]
      exact selected_root (v := v) outside (.inl (atRoot.1 q hq))
    · rw [← eq]
      exact selected_root (v := v) outside (atRoot.2 q hq)
  rw [Joins.known_root] at ok
  cases hr : l.root <;> rw [hr] at ok
  case binding y =>
    have eq : Root.binding act x = .binding act y := ok
    rw [(Root.binding.inj eq).2]
  case refParam => exact (ok x rfl).elim
  case constant => simp [RootOK] at ok
  case state => simp [RootOK] at ok

end

variable [DecidableEq Ty]

theorem Tracks.transfer {k : Nat} {rb : List String} (h : Tracks u act o)
    (tr : Joins.Transfer k (o.atHeader k rb) a) : Tracks u act a := by
  intro g hg valid x p
  obtain ⟨y, hy, eq, good, keeps⟩ := tr.refs g hg valid
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
  rw [Holder.atHeader_name] at eq
  rw [Holder.atHeader_invalid] at good
  obtain ⟨l, hl, root⟩ := h z hz good x (eq.symm ▸ p)
  apply keeps.1
  · intro loc path same prefixRoot _
    exact prefixRoot.trans ((Joins.known_root loc).trans same)
  · unfold Holder.atHeader
    split
    · exact ⟨_, List.mem_eraseDups.mpr (List.mem_map.mpr ⟨l, hl, rfl⟩),
        (Joins.root_atHeader _ _ l).trans root⟩
    · exact ⟨l, hl, root⟩

private theorem misses_scope (c : Ctx Ty) (a : AState Ty) (scopes : List (List String))
    {x : String} (hx : x ∈ scopes.flatten) {g : Holder Ty}
    (hg : g ∈ (evStep c a (.scopeExit scopes)).1.holders) (valid : g.invalid = none) :
    g.name ≠ x ∧ ∀ l ∈ g.targets, l.root ≠ .binding x := by
  simp only [evStep, AState.exit, List.mem_filter] at hg
  obtain ⟨_, no⟩ := LiveTargets.mem_invalidate hg.1 valid
  constructor
  · intro eq
    have miss := hg.2
    simp [eq, hx] at miss
  · intro l hl eq
    have miss := List.any_eq_false.mp (no l hl) x hx
    simp [staticRel, eq] at miss

variable {ts : List Place} {base : Option Place}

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
    captureSelection c val act s (if e.boundRefs.isEmpty then none else before s.accesses) e x⟩ : RefCapture Ty)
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
    ∃ now, ∃ l ∈ b.targets, locHolds tc val (formationStore u now act l.known.root) act l ts held.base = true := by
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
        exact ⟨now, List.any_eq_true.mp checked.2⟩

variable [Code C P]

private theorem from_capture (d : RowRun C P Ty) {g : Holder Ty} (hg : g ∈ d.output.holders)
    (valid : g.invalid = none) (written : g.name ∈ d.node.evs.flatMap Ev.boundRefs)
    {x : String} (points : Points d.store d.f.act g.name x) :
    Joins.Has (fun l => l.root = .binding x) g.targets := by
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
  obtain ⟨now, l, hl, holds⟩ := last_held (stepLeaves_parts d.stepChecks.2).2.1 last get ht
  rw [targets] at hl
  exact ⟨l, hl, binding_source (StackOrder.passedOutsideAt d.reached d.f.act)
    (good.1.holders.paths g mem l hl).known holds sel⟩

/-! ## Selections that were already in the store -/

omit [Code C P] [DecidableEq Ty] in
theorem Selects.not_outside {x : String} (sel : Selects ts base (.binding act x))
    (places : ts.all (outsideAct act) = true) (bottom : base.all (outsideAct act) = true) : False := by
  rcases sel with ⟨q, hq, eq⟩ | ⟨q, hq, eq⟩
  · have hit := List.all_eq_true.mp places q hq
    simp [outsideAct, eq] at hit
  · simp [hq, outsideAct, eq] at bottom

/-- Only a source binder can introduce a reference to a local binding.
A prepared argument selects outside this activation. An atomic reference
names a shared state, and every other record names a source binder. -/
theorem inherited (d : RowRun C P Ty) {a : ActId} {name : String}
    (free : a = d.f.act → name ∉ d.node.evs.flatMap refWrites) :
    ∀ x, Points d.store a name x → Points d.m.store a name x := by
  refine execRow_induction d.st.reach (Code.rowAt d.R.code d.f.point d.f.act) d.m.store
    d.store d.events d.ctl d.result
    (fun s _ => ∀ x, Points s a name x → Points d.m.store a name x) (fun _ h => h) ?_
  intro row s acc z added next t path step rest ih x point
  obtain ⟨held, ts, hv, ht, sel⟩ := point
  let w : RowAccess d := ⟨row, s, acc, z, added, next, t, path, step, rest⟩
  obtain ⟨_, events⟩ := own_execRow_extends _ _ _ _ _ _ _ rest
  have claims k value (mem : RowEvent.access k value ∈ added) (claim : k.claim = true) :
      (value.bind Held.targets).isNone = true := by
    have acts := d.stepChecks.1
    simp only [stepActs, Bool.and_eq_true] at acts
    have member : RowEvent.access k value ∈ d.events := by
      rw [events]
      exact List.mem_append_left _ (List.mem_append_right acc mem)
    have check := List.all_eq_true.mp acts.1.1.1 _ member
    simp only [claim, Bool.not_true, Bool.false_or, Bool.and_eq_true] at check
    exact check.1
  rcases step.reference_origin claims hv ht with prior | record
  · exact ih x ⟨held, ts, prior, ht, sel⟩
  rcases d.source_records.2 w _ _ _ record with tr | atomic |
      ⟨pre, e, post, i, y, split, binder, eq, _⟩
  · obtain ⟨_, _, _, eq, _, outside, bottom, _⟩ :=
      RowPrefixReferencesProof.tail_record d (StackOrder.passedOutsideAt d.reached d.f.act) tr
    have same := (Root.binding.inj eq).1
    subst a
    exact (sel.not_outside outside bottom).elim
  · obtain ⟨y, p, guards, last, eq⟩ := atomicBindMatches_root atomic
    obtain ⟨ea, en⟩ := Root.binding.inj eq
    subst y
    exact (free ea (List.mem_flatMap.mpr ⟨_, Ev.mem_of_getLast? last, by simp [refWrites]⟩)).elim
  · obtain ⟨ea, en⟩ := Root.binding.inj eq
    subst y
    exact (free ea (List.mem_flatMap.mpr ⟨e, by simp [split],
      List.mem_append_left _ (List.mem_of_getElem? binder)⟩)).elim

/-- A surviving holder either selects what the last source capture recorded,
names shared state or was carried unchanged from the input. -/
theorem run_tracks (d : RowRun C P Ty) (input : Tracks d.m.store d.f.act d.input) :
    Tracks d.store d.f.act d.output := by
  intro g hg valid x p
  by_cases write : g.name ∈ d.node.evs.flatMap refWrites
  · obtain ⟨e, mem, name⟩ := List.mem_flatMap.mp write
    unfold refWrites at name
    rcases List.mem_append.mp name with source | atomic
    · exact from_capture d hg valid (List.mem_flatMap.mpr ⟨e, mem, source⟩) p
    cases e
    case atomicBegin y path guards =>
      have same : g.name = y := List.mem_singleton.mp atomic
      subst y
      have acts := d.stepChecks.1
      simp only [stepActs, Bool.and_eq_true] at acts
      have last : d.node.evs.getLast? = some (.atomicBegin g.name path guards) := by
        rw [d.atomic_only mem]; rfl
      obtain ⟨o, state⟩ := RowOwners.atomic_held acts.2 last
      obtain ⟨held, ts, get, ht, sel⟩ := p
      rw [state] at get
      cases get
      cases ht
      simp [Selects, Held.base] at sel
    all_goals simp at atomic
  · rw [d.output_after] at hg
    have before := EntryHolder.earlier_of_unbound d.context d.node.evs write valid hg
    exact input g before valid x (inherited d (fun _ => write) x p)

/-- Resolve the names in the scope-end event against the output, before
the machine emits the event or takes the edge. -/
theorem scope_names (d : RowRun C P Ty) {ends : List Root}
    {rs : List (Place × (Owned → List ObjId))} {n : P}
    (exit : d.ctl = .scopeExit ends rs n) {g : Holder Ty} (hg : g ∈ d.output.holders)
    (valid : g.invalid = none) {r : Root} (hr : r ∈ ends) :
    ∃ x, r = .binding d.f.act x ∧ g.name ≠ x ∧ ∀ l ∈ g.targets, l.root ≠ .binding x := by
  have acts := d.stepChecks.1
  simp only [stepActs, Bool.and_eq_true, exit] at acts
  have control := acts.2
  unfold controlMatches at control
  generalize pair : nodeReleases d.context d.input d.node.evs = rels at control
  obtain ⟨rels, names⟩ := rels
  simp only [Bool.and_eq_true, beq_iff_eq] at control
  rw [control.1.1] at hr
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
  have listed : x ∈ (nodeReleases d.context d.input d.node.evs).2 := by rw [pair]; exact hx
  obtain ⟨pre, scopes, last, gone⟩ :=
    ReleaseOwners.exit_last d.context 0 d.input d.node.evs x listed
  rw [d.output_after, last, List.foldl_append, List.foldl_cons, List.foldl_nil] at hg
  exact ⟨x, rfl, misses_scope _ _ scopes gone hg valid⟩

end Kernel.ExitHistory
