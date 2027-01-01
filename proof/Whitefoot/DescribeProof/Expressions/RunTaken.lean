module

public import Whitefoot.DescribeProof.Expressions.LaterUses
public import Whitefoot.DescribeProof.Expressions.RunForms
public import Whitefoot.DescribeProof.Expressions.Evaluated

/-!
# The act that forms a run names the run the row made (part L8, #2200)

The act after a run's endpoints is one of four, by what the code knows of the base
(`runSource`): a run below a root, of the storage there (`root_run`) or a part of a run
that lies there (`root_part`), and a run taken of what a reference refers to, a run
(`slice_part`) or one place (`slice_run`). Each is taken, and its name then stands for
the run the row made of the same base (`RunMade`), with the base's key sets.

The endpoints stand for the row's (`EndsHold`), the base is known, and a reference is
valid and selects one target. When the base is storage, the version of a parameter's
referent must also have the selected slots and the tags above them.
-/

@[expose] public section


namespace Kernel
namespace DescribeProof

open FormsProof StateProof StateProof.Growing StateProof.ValueActs

variable {σ : StateSetting}

/-! ## Counts of completed formations -/

/-- A produced value node and its actual count, even before there is a holder. -/
def CountedValue (st : State σ) (v : SValuation) (name : String) : Prop :=
  st.isVal name = true ∧ ∃ h, contentIn (evalAll σ v st) name = some h ∧ h.counted

/-- The new extent node counts the elements of this particular capture.
This uses only the act already taken, before any read of its length. -/
theorem counted_of_extent (laws : StateLaws σ) {st : State σ} {act : Act σ} {v : SValuation}
    {name len : String} {ts : List RefTarget} {ty : σ.Ty} {e : Term}
    (well : (st.perform act).WellFormed = true)
    (refFresh : st.fresh name = true) (fresh : st.fresh len = true) (ne : name ≠ len)
    (shape : st.perform act = ((st.addValue name (.ref ts) ty).addValue len (.extent name)
      (σ.int 64 false)).addFact s!"{name}:formation" [] (.rel (.cmp .eq (.name len) e)) .formation)
    (taken : NewNodesTaken σ st v act) : CountedValue (st.perform act) v name := by
  have new : (st.addValue name (.ref ts) ty).has len = false := by
    cases found : (st.addValue name (.ref ts) ty).has len with
    | false => rfl
    | true =>
      rcases addValue_has found with eq | old
      · exact absurd eq.symm ne
      · rw [(fresh_parts fresh).1] at old
        cases old
  have mem : (⟨len, .val (.extent name), σ.int 64 false⟩ : SNode σ) ∈ (st.perform act).nodes := by
    rw [shape, addFact_nodes, addValue_new_nodes _ _ _ _ new]
    exact List.mem_cons_self
  obtain ⟨present, typed⟩ := taken _ mem (fresh_parts fresh).1
  obtain ⟨word, content⟩ := Option.isSome_iff_exists.1 present
  obtain ⟨other, k, found, length, rfl⟩ := extent_content well mem content
  have ref : (⟨name, .val (.ref ts), ty⟩ : SNode σ) ∈ (st.perform act).nodes := by
    rw [shape, addFact_nodes, addValue_new_nodes _ _ _ _ new,
      addValue_new_nodes _ _ _ _ (fresh_parts refFresh).1]
    exact List.mem_cons_of_mem _ List.mem_cons_self
  refine ⟨isVal_of_node (wf_parts well).1 ref rfl, other, found, ?_⟩
  have bound := laws.count_range _ (Bool.and_eq_true_iff.1 (typed _ content)).1
  cases other with
  | owned => trivial
  | ref => trivial
  | range b es ks =>
    change some (Sum.inr es.length : Place ⊕ Nat) = some (.inr k) at length
    cases length
    have limit : 0 ≤ Int.ofNat es.length ∧ Int.ofNat es.length < (2 : Int) ^ 64 := of_decide_eq_true bound
    change es.length < 2 ^ 64
    apply Int.ofNat_lt.mp
    change (es.length : Int) < ((2 ^ 64 : Nat) : Int)
    rw [Int.natCast_pow]
    exact limit.2

theorem counted_slice (laws : StateLaws σ) {st : State σ} {a b : ArrivalAt σ} {v : SValuation}
    {name len ref lo hi : String} {mode : RangeMode} {ty : σ.Ty} {e : Term}
    (formed : (Act.slice name len ref mode lo hi ty e).formedIn st = true)
    (taken : ActTaken σ st v a b (.slice name len ref mode lo hi ty e))
    (well : (st.perform (.slice name len ref mode lo hi ty e)).WellFormed = true)
    : CountedValue (st.perform (.slice name len ref mode lo hi ty e)) v name := by
  simp only [Act.formedIn, Bool.and_eq_true] at formed
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨refFresh, fresh⟩, ne⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := formed
  exact counted_of_extent (ts := (st.targetsOf st.nodes.length ref).filterMap
    (st.sliceTarget (st.canon ref) mode (st.canon lo) (st.canon hi))) (ty := ty) (e := st.canonTerm e)
    (name := name) laws well refFresh fresh (bne_iff_ne.1 ne) rfl taken.2.1

theorem counted_entries (laws : StateLaws σ) {st : State σ} {a b : ArrivalAt σ} {v : SValuation}
    {name len map set : String} {ty : σ.Ty} {e : Term}
    (formed : (Act.entries name len map set ty e).formedIn st = true)
    (taken : ActTaken σ st v a b (.entries name len map set ty e))
    (well : (st.perform (.entries name len map set ty e)).WellFormed = true)
    : CountedValue (st.perform (.entries name len map set ty e)) v name := by
  simp only [Act.formedIn, Bool.and_eq_true] at formed
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨refFresh, fresh⟩, ne⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := formed
  exact counted_of_extent (ts := (st.targetsOf st.nodes.length map).filterMap
    (st.entriesTarget (st.canon map) (st.canon set))) (ty := ty) (e := st.canonTerm e)
    (name := name) laws well refFresh fresh (bne_iff_ne.1 ne) rfl taken.2.1

theorem counted_formRange (laws : StateLaws σ) {st : State σ} {a b : ArrivalAt σ} {v : SValuation}
    {name len root : String} {path : SPath} {sel : Capture} {ty : σ.Ty} {e : Term}
    (formed : (Act.formRange name len root path ty sel e).formedIn st = true)
    (taken : ActTaken σ st v a b (.formRange name len root path ty sel e))
    (well : (st.perform (.formRange name len root path ty sel e)).WellFormed = true)
    : CountedValue (st.perform (.formRange name len root path ty sel e)) v name := by
  simp only [Act.formedIn, Bool.and_eq_true] at formed
  cases hv : st.rootVer root with
  | none =>
    have valid := formed.1.1.1.2
    cases cells : σ.rangeCells <;> simp [State.referenceRange, State.versionType, hv, cells] at valid
  | some ver =>
    refine counted_of_extent (ts := [⟨[], root, ver, path.canonical st.canon, sel.canonical st.canon,
      st.projectionOf root, none, false, false, (st.formal? root).isNone⟩]) (ty := ty) (e := st.canonTerm e) (name := name)
      laws well formed.1.1.1.1.1.1 formed.1.1.1.1.1.2 (bne_iff_ne.1 formed.1.1.1.1.2) ?_ taken.2.1
    show st.formRange name len root path ty sel (st.canonTerm e) = _
    unfold State.formRange
    rw [hv]

/-- Both ways of taking a single act retain its value nodes. -/
theorem counted_output {st : State σ} {act : Act σ} {a b : ArrivalAt σ}
    {prior out : SValuation → Prop} {name : String}
    (taken : ActsTaken σ st [act] a b prior out)
    (produced : ∀ v, ActTaken σ st v a b act → CountedValue (st.perform act) v name)
    {w : SValuation} (holds : out w) : CountedValue (st.perform act) w name := by
  obtain ⟨v, batch, _, _, _, step, output⟩ := from_one taken w holds
  obtain ⟨val, h, content, count⟩ := produced (v.supply batch) step
  exact ⟨val, h, (output.2 name val).symm.trans content, count⟩

/-- Subsequent acts can consume a holder. The original value node still
denotes the same capture under every valuation admitted at the later cut. -/
theorem counted_later (laws : StateLaws σ) {st : State σ} {acts : List (Act σ)}
    {a b : ArrivalAt σ} {prior out : SValuation → Prop} {name : String}
    (well : st.WellFormed = true) (formed : st.actsFormed acts = true)
    (taken : ActsTaken σ st acts a b prior out)
    (atStart : ∀ v, prior v → CountedValue st v name)
    {w : SValuation} (holds : out w) : CountedValue (st.applyAll acts) w name := by
  induction acts generalizing st a prior with
  | nil =>
    cases taken
    exact atStart w holds
  | cons act acts ih =>
    obtain ⟨mid, inputs, head, rest⟩ := taken_split [act] taken
    change ActsTaken σ (st.perform act) acts mid b inputs out at rest
    simp only [State.actsFormed, Bool.and_eq_true] at formed
    obtain ⟨extends_, next⟩ := (transfersExtend σ (fun _ _ => false) laws).2.1 st act well formed.1
    refine ih next formed.2 rest ?_
    intro u hu
    obtain ⟨v, hv, _, keeps⟩ := fromAct_keeps (from_one head u hu)
    obtain ⟨val, h, content, count⟩ := atStart v hv
    obtain ⟨n, mem, eq, sv, kind⟩ := isVal_mem val
    subst name
    refine ⟨isVal_of_node (wf_parts next).1 (extends_.1.1 n mem) kind, h, ?_, count⟩
    rw [content_sub u well next extends_.1.1 n mem, ← keeps n mem]
    exact content

/-! ## Naming a formation -/

/-- The names of a run's endpoints stand for the offsets the row found. -/
structure EndsHold (st : State σ) (v : SValuation) (lo hi : String) (z u : Int) : Prop where
  lower : contentIn (evalAll σ v st) (st.canon lo) = some (.owned (.int 64 false z))
  upper : contentIn (evalAll σ v st) (st.canon hi) = some (.owned (.int 64 false u))

/-- A run has at most as many elements as its upper endpoint, so their number is a
`u64`. -/
theorem run_counted (lengths : ∀ (n : Nat) (z : Int) (ty : σ.Ty), σ.typed (.int 64 false z) ty = true → (n : Int) ≤ z →
      typedHeld σ (.owned (.int 64 false n)) (σ.int 64 false) = true) {z u : Int} {uty : σ.Ty}
    (typed : σ.typed (.int 64 false u) uty = true) (order : z ≤ u) (least : 0 ≤ z) {sub? : Option Subscript} {s : Store}
    {base : Held} {b : RunBase} {es keys : List Place} (made : RunMade sub? s z u base (.range b es keys)) :
    σ.typed (.int 64 false (Int.ofNat es.length)) (σ.int 64 false) = true := by
  have count : es.length ≤ u.toNat - z.toNat := by
    cases base with
    | owned => cases made
    | ref q ks =>
      obtain ⟨sub, h, c, _, _, _, same⟩ := made
      cases same
      unfold slotPlaces
      rw [List.length_map, offsets_count]
      exact Nat.le_refl _
    | range r whole ks =>
      obtain ⟨_, same⟩ := made
      cases same
      rw [List.length_take]
      exact Nat.min_le_left _ _
  exact typed_of_typedHeld (lengths es.length u uty typed (by omega))

/-- What an interval selects at a place of the run another reference holds there. -/
theorem selects_part {tc : TypeCells σ.Ty} {s : Store} {ty : σ.Ty} {mode : RangeMode} {get : String → Option Held}
    {parent lo hi : String} {r : RunBase} {es ks : List Place} {z u : Int} (held : get parent = some (.range r es ks))
    (stored : r.keyed = false) (lower : get lo = some (.owned (.int 64 false z)))
    (upper : get hi = some (.owned (.int 64 false u))) (least : 0 ≤ z) (order : z ≤ u) (most : u.toNat ≤ es.length)
    (keys : List Place) :
    selectionAt tc s r.toPlace ty get (.interval mode lo hi (some parent)) keys =
      some (.range (r.advance z.toNat) ((es.drop z.toNat).take (u.toNat - z.toNat)) ks) := by
  have ordered : z.toNat ≤ u.toNat ∧ u.toNat ≤ es.length := by omega
  have picks : selectorPlaces tc s r.toPlace ty get (.interval mode lo hi (some parent)) =
      some (.elems (r.advance z.toNat) ((es.drop z.toNat).take (u.toNat - z.toNat))) := by
    have source : intervalSource tc s r.toPlace ty get mode (some parent) = some (Sel.elems r es, es.length) := by
      unfold intervalSource
      dsimp only
      rw [held]
      exact ite_eq_left rfl
    have step : selStep tc (fun i => if i == 0 then z.toNat else u.toNat) s (.elems r es) (.range ty 0 1) =
        some (.elems (r.advance z.toNat) ((es.drop z.toNat).take (u.toNat - z.toNat))) := by
      show (if r.keyed then none else some _) = _
      rw [stored]
      rfl
    show (offsetIn get lo).bind (fun l' => (offsetIn get hi).bind fun h' =>
      (intervalSource tc s r.toPlace ty get mode (some parent)).bind fun src =>
        (guard (l' ≤ h' ∧ h' ≤ src.2) : Option Unit).bind fun _ =>
          selStep tc (fun i => if i == 0 then l' else h') s src.1 (.range ty 0 1)) = _
    rw [offsetIn_of lower least, offsetIn_of upper (Int.le_trans least order), source]
    show (guard (z.toNat ≤ u.toNat ∧ u.toNat ≤ es.length) : Option Unit).bind (fun _ =>
      selStep tc (fun i => if i == 0 then z.toNat else u.toNat) s (.elems r es) (.range ty 0 1)) = _
    rw [show (guard (z.toNat ≤ u.toNat ∧ u.toNat ≤ es.length) : Option Unit) = some () from ite_eq_left ordered]
    exact step
  unfold selectionAt
  rw [picks]
  dsimp only
  rw [held]
  rfl

section Acts

variable {st : State σ} {a : ArrivalAt σ} {prior : SValuation → Prop} {name len lo hi : String} {ty target el : σ.Ty}
  {mode : RangeMode} {tc : TypeCells σ.Ty} {z u : Int} {run : Held}

/-- What the act's name stands for. -/
abbrev RunNamed (st : State σ) (act : Act σ) (name : String) (run : Held) (a : ArrivalAt σ) (prior : SValuation → Prop) :
    Prop :=
  ∃ last, ActsTaken σ st [act] a a prior last ∧
    ∀ w, last w → contentIn (evalAll σ w (st.perform act)) ((st.perform act).canon name) = some run

/-- The storage at the place `b` that a run is formed of: a typed value, longer than the
upper endpoint. -/
structure Storage (tc : TypeCells σ.Ty) (s : Store) (b : Place) (base el : σ.Ty) (mode : RangeMode) (u : Int)
    (w : Owned) : Prop where
  kind : tc.rangeKind base = some mode
  element : σ.element base = some el
  stored : s.get? b = some (.owned w)
  typed : σ.typed w base = true
  within : ∀ n, σ.measure base "len" w = some n → u ≤ n

theorem Storage.ranges {s : Store} {b : Place} {base : σ.Ty} {w : Owned} (h : Storage tc s b base el mode u w) :
    tc.rangeKind base ≠ none := by
  rw [h.kind]
  exact fun e => by cases e

theorem Storage.selects (laws : StateLaws σ) (cells : σ.rangeCells = some tc) {s : Store}
    {b : Place} {base : σ.Ty} {w : Owned} (h : Storage tc s b base el mode u w) {v : SValuation}
    (ends : EndsHold st v lo hi z u) (least : 0 ≤ z) (order : z ≤ u) (keys : List Place) :
    selectionAt tc s b base (contentIn (evalAll σ v st)) (.interval mode (st.canon lo) (st.canon hi) none) keys =
      some (.range (b.run.advance z.toNat) ((offsets z.toNat u.toNat).map fun j => b.below [Layout.slots, j]) keys) :=
  selects_slots laws cells h.kind h.element h.stored h.typed ends.lower ends.upper least order h.within keys

theorem Storage.captures (laws : StateLaws σ) (cells : σ.rangeCells = some tc) {s : Store}
    {b : Place} {base : σ.Ty} {w : Owned} (h : Storage tc s b base el mode u w) (elements : σ.element target = some el)
    (ordinary : σ.entryElement target = none) (least : 0 ≤ z) (order : z ≤ u) (m : RangeMode) (keys : List Place) : captureTyped σ target (some m) s b
      (.range (b.run.advance z.toNat) ((offsets z.toNat u.toNat).map fun j => b.below [Layout.slots, j]) keys) = true :=
  captured_slots laws cells h.ranges h.element elements ordinary h.stored h.typed
    (fun n measure => by have := h.within n measure; omega) m keys

/-- A run formed below a root, of the storage its path leads to. -/
theorem root_run (laws : StateLaws σ) (well : st.WellFormed = true)
    (cells : σ.rangeCells = some tc) {root : String} {path : SPath}
    (formed : (Act.formRange name len root path ty (.interval mode lo hi none) (.sub (.name hi) (.name lo)) :
      Act σ).formedIn st = true) (refers : σ.referent ty = some target) (elements : σ.element target = some el)
    (ordinary : σ.entryElement target = none) {base : σ.Ty} {w : Owned} {p b : Place} (type : st.versionType root path = some base)
    (storage : Storage tc a.store b base el mode u w) (at_ : a.place root = some p) {source : Held}
    (from_ : rootSource st a root = some source) (least : 0 ≤ z) (order : z ≤ u)
    (made : RunMade (some (tc.subscript base)) a.store z u (.ref b source.selectors) run)
    (counted : ∀ r es ks, run = .range r es ks → σ.typed (.int 64 false (Int.ofNat es.length)) (σ.int 64 false) = true)
    (indexed : ∀ v, prior v → CoversUnder σ st a v → PathCounted σ st v path)
    (within : ∀ v, prior v → CoversUnder σ st a v →
      leadsAlike σ st v a root path = true ∧ runInVersion σ st v a root (some run) = true)
    (each : ∀ v, prior v → CoversUnder σ st a v → EndsHold st v lo hi z u ∧
      ∀ ver, st.rootVer root = some ver → runBase σ st v a ver p source (path.canonical st.canon) = some b) :
    RunNamed st (.formRange name len root path ty (.interval mode lo hi none) (.sub (.name hi) (.name lo))) name run a prior := by
  cases made_slots laws cells storage.ranges made
  exact run_named laws well formed cells refers elements type storage.element (fun _ => ⟨w, storage.typed⟩) at_ from_
    (storage.captures laws cells elements ordinary least order mode _) (counted _ _ _ rfl) fun v holds covers =>
      ⟨(each v holds covers).2, storage.selects laws cells (each v holds covers).1 least order _,
        (fun x none_ => by cases none_), (fun _ => within v holds covers), indexed v holds covers⟩

/-- A run formed below a root, a part of the run that the reference `x` holds there. -/
theorem root_part (laws : StateLaws σ) (well : st.WellFormed = true) (cells : σ.rangeCells = some tc)
    {root x : String} {path : SPath}
    (formed : (Act.formRange name len root path ty (.interval mode lo hi (some x)) (.sub (.name hi) (.name lo)) :
      Act σ).formedIn st = true) (refers : σ.referent ty = some target) (elements : σ.element target = some el)
    (ordinary : σ.entryElement target = none) {base whole : σ.Ty} {p : Place} {r : RunBase} {es ks : List Place} {m : RangeMode}
    (type : st.versionType root path = some base) (element : σ.element base = some el) (at_ : a.place root = some p)
    {source : Held} (from_ : rootSource st a root = some source) (stored : r.keyed = false)
    (captured : captureTyped σ whole (some m) a.store r (.range r es ks) = true) (of_ : σ.element whole = some el)
    (least : 0 ≤ z) (order : z ≤ u) {sub? : Option Subscript} (made : RunMade sub? a.store z u (.range r es ks) run)
    (counted : ∀ r es ks, run = .range r es ks → σ.typed (.int 64 false (Int.ofNat es.length)) (σ.int 64 false) = true)
    (indexed : ∀ v, prior v → CoversUnder σ st a v → PathCounted σ st v path)
    (each : ∀ v, prior v → CoversUnder σ st a v → EndsHold st v lo hi z u ∧
      contentIn (evalAll σ v st) (st.canon x) = some (.range r es ks) ∧
      validReferenceSource st a (evalAll σ v st) (st.canon x) true = true ∧
      ∀ ver, st.rootVer root = some ver →
        runBase σ st v a ver p source (path.canonical st.canon) = some r.toPlace) :
    RunNamed st (.formRange name len root path ty (.interval mode lo hi (some x)) (.sub (.name hi) (.name lo))) name run a
      prior := by
  obtain ⟨most, rfl⟩ := made_part made
  exact run_named laws well formed cells refers elements type element (fun none_ => by cases none_) at_ from_
    (captured_part captured of_ elements ordinary stored _ _) (counted _ _ _ rfl) fun v holds covers => by
      obtain ⟨ends, held, valid, leads⟩ := each v holds covers
      exact ⟨leads, selects_part held stored ends.lower ends.upper least order most _,
        (fun y same => by cases same; exact valid), (fun none_ => by cases none_), indexed v holds covers⟩

/-- A run taken of the run the reference `ref` holds. -/
theorem slice_part (laws : StateLaws σ) (well : st.WellFormed = true) (cells : σ.rangeCells = some tc) {ref : String}
    (formed : (Act.slice name len ref mode lo hi ty (.sub (.name hi) (.name lo)) : Act σ).formedIn st = true)
    (refers : σ.referent ty = some target) (elements : σ.element target = some el)
    (ordinary : σ.entryElement target = none) {whole : σ.Ty} {r : RunBase} (stored : r.keyed = false) {es ks : List Place} {m : RangeMode} (captured : captureTyped σ whole (some m) a.store r (.range r es ks) = true)
    (of_ : σ.element whole = some el) (least : 0 ≤ z) (order : z ≤ u) {sub? : Option Subscript}
    (made : RunMade sub? a.store z u (.range r es ks) run)
    (counted : ∀ r es ks, run = .range r es ks → σ.typed (.int 64 false (Int.ofNat es.length)) (σ.int 64 false) = true)
    (each : ∀ v, prior v → CoversUnder σ st a v → EndsHold st v lo hi z u ∧
      contentIn (evalAll σ v st) (st.canon ref) = some (.range r es ks) ∧ referenceValid st a v ref = true ∧
      ∃ t, (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) = [t]) :
    RunNamed st (.slice name len ref mode lo hi ty (.sub (.name hi) (.name lo))) name run a prior := by
  obtain ⟨most, rfl⟩ := made_part made
  exact slice_named laws well formed cells refers (captured_part captured of_ elements ordinary stored _ _) (counted _ _ _ rfl)
    fun v holds covers => by
      obtain ⟨ends, held, valid, t, one⟩ := each v holds covers
      refine ⟨⟨t, one, ?_⟩, valid, part_of_run held ends.lower ends.upper least order most, ?_⟩
      all_goals
        intro p ps place
        rw [held] at place
        cases place

/-- A run taken of the storage at the one place the reference `ref` names. -/
theorem slice_run (laws : StateLaws σ) (well : st.WellFormed = true)
    (cells : σ.rangeCells = some tc) {ref : String}
    (formed : (Act.slice name len ref mode lo hi ty (.sub (.name hi) (.name lo)) : Act σ).formedIn st = true)
    (refers : σ.referent ty = some target) (elements : σ.element target = some el)
    (ordinary : σ.entryElement target = none) {base : σ.Ty} {w : Owned} {b : Place} {ks : List Place} (type : (st.tyOf (st.canon ref)).bind σ.referent = some base)
    (storage : Storage tc a.store b base el mode u w) (least : 0 ≤ z) (order : z ≤ u)
    (made : RunMade (some (tc.subscript base)) a.store z u (.ref b ks) run)
    (counted : ∀ r es ks, run = .range r es ks → σ.typed (.int 64 false (Int.ofNat es.length)) (σ.int 64 false) = true)
    (each : ∀ v, prior v → CoversUnder σ st a v → EndsHold st v lo hi z u ∧
      contentIn (evalAll σ v st) (st.canon ref) = some (.ref b ks) ∧ referenceValid st a v ref = true ∧
      ∃ t, (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) = [t] ∧
        runInVersion σ st v a t.root (some run) = true) :
    RunNamed st (.slice name len ref mode lo hi ty (.sub (.name hi) (.name lo))) name run a prior := by
  cases made_slots laws cells storage.ranges made
  exact slice_named laws well formed cells refers (storage.captures laws cells elements ordinary least order mode _)
    (counted _ _ _ rfl) fun v holds covers => by
      obtain ⟨ends, held, valid, t, one, within⟩ := each v holds covers
      refine ⟨⟨t, one, fun _ _ _ => within⟩, valid, ?_,
        fun p ps _ => ⟨base, el, type, storage.element, elements, w, storage.typed⟩⟩
      unfold runPartOf
      rw [held, type]
      show (match selectionAt tc a.store b base (contentIn (evalAll σ v st))
          (.interval mode (st.canon lo) (st.canon hi) none) [] with
        | some (.range b es _) => some (Held.range b es ks)
        | _ => none) = _
      rw [storage.selects laws cells ends least order]

end Acts

section Walk

variable {Q : Type} {act : ActId} {E : Prop} {K : Walking σ Q act E} {st : State σ} {a : ArrivalAt σ}
  {held : SValuation → Prop} {acc : List RowEvent}

/-- A row that has made a run goes on with it, where the act that forms it names it. -/
theorem run_given {form : Act σ} {name : String} {run : Held} {k : Held → Row Q} {target : List ActPath}
    (named : RunNamed st form name run a held) (kept : (st.perform form).roots = st.roots)
    (stands : K.Stands (k run) acc st a) :
    Evaluated K (fun k => k run) k [form]
      (fun st1 _ v h => contentIn (evalAll σ v st1) (st1.canon name) = some h) Eq target acc st a held := by
  obtain ⟨last, taken, names⟩ := named
  refine .gives [] run run a last (K.here a.store run) taken (K.left_kept stands kept)
    (fun v holds _ => names v holds) rfl ?_
  rw [List.append_nil]
  exact K.stands_kept stands kept

end Walk

end DescribeProof
end Kernel
