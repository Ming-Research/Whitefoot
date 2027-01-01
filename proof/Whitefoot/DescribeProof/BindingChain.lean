module

public import Whitefoot.DescribeProof.BindingLink
public import Whitefoot.DescribeProof.BindingReturn
public import Whitefoot.DescribeProof.EntrySelections
public import Whitefoot.ReadProgram.Bound

/-!
# A call through a function parameter (FN-4, FN-5, REL-6, #2267)

Such a call is judged by the formal and runs the function that a chain of
bindings leads to: each binds a formal to a function, and a formal that is
passed on is the function of the binding before (`Leads`). The run enters that
function directly, so there is one arrival at its entry and one after its
return. Each signature on the way reads the two under its own parameters, by
position (`seen`).

* `Leads.enters`: the requirements and the parameters' type invariants of the
  function that runs hold at its entry. The caller's judgment gives those of the
  formal, and each binding those of the next function.
* `Leads.delivers`: the postconditions and the type invariants of the formal
  hold at the return. The function that runs gives its own, and each binding
  those of the formal before it.
* `through_entered` and `through_delivered` say the two of an accepted program.

No premise says that a function meets the formal it is bound to. What the run
gives of each binding on the way is in `Returned`, and what the reading gives in
`Signed` and `Meets`.
-/

@[expose] public section


namespace Kernel.BoundActual

open StateProof StateProof.Extend StateProof.Growing DescribeProof ClauseReads

variable {σ : StateSetting}

/-! ## One arrival under the parameters of a signature -/

/-- The names of a signature's parameters. -/
def names (sig : EntrySig σ) : List String := sig.params.map (·.1)

theorem names_once {sig : EntrySig σ} (formed : sig.formed = true) : (names sig).Nodup :=
  List.pairwise_map.2 (params_apart formed).1

theorem names_at {sig : EntrySig σ} {i : Nat} {p : String × σ.Ty × Bool} (at_ : sig.params[i]? = some p) :
    (names sig)[i]? = some p.1 := by
  unfold names
  rw [List.getElem?_map, at_]
  rfl

/-- Each of some parameters beside the one at its position, and the names of
their referents beside each other. -/
def renamed (xs zs : List String) : List (String × String) :=
  xs.zip zs ++ (xs.zip zs).map fun p => (referentName p.1, referentName p.2)

/-- An arrival of a function with the parameters `zs`, as a signature with the
parameters `xs` reads it: each name has the place of the one at its position. -/
def seen (xs zs : List String) (a : ArrivalAt σ) : ArrivalAt σ :=
  { a with place := fun r => ((renamed xs zs).lookup r).bind a.place }

theorem seen_place {xs zs : List String} (once : xs.Nodup) (len : xs.length = zs.length) {i : Nat} {x z : String}
    (hx : xs[i]? = some x) (hz : zs[i]? = some z) (a : ArrivalAt σ) : (seen xs zs a).place x = a.place z := by
  have pair : (x, z) ∈ xs.zip zs := List.mem_of_getElem? (List.getElem?_zip_eq_some.2 ⟨hx, hz⟩)
  have keys : ((xs.zip zs).map (·.1)).Nodup := by
    rw [List.map_fst_zip (Nat.le_of_eq len)]
    exact once
  show ((renamed xs zs).lookup x).bind a.place = a.place z
  unfold renamed
  rw [cert_lookup_append_some (CallReads.lookup_of_mem keys pair)]
  rfl

theorem seen_referent {xs zs : List String} (once : xs.Nodup) (len : xs.length = zs.length) {i : Nat} {x z : String}
    (hx : xs[i]? = some x) (hz : zs[i]? = some z) (free : ∀ y ∈ xs, y ≠ referentName x) (a : ArrivalAt σ) :
    (seen xs zs a).place (referentName x) = a.place (referentName z) := by
  have pair : (x, z) ∈ xs.zip zs := List.mem_of_getElem? (List.getElem?_zip_eq_some.2 ⟨hx, hz⟩)
  have keys : (((xs.zip zs).map fun p => (referentName p.1, referentName p.2)).map (·.1)).Nodup := by
    have same : ((xs.zip zs).map fun p => (referentName p.1, referentName p.2)).map (·.1) = xs.map referentName := by
      rw [List.map_map]
      conv => rhs; rw [← List.map_fst_zip (Nat.le_of_eq len), List.map_map]
      rfl
    rw [same]
    exact List.pairwise_map.2 (once.imp fun other same => other (referentName_inj same))
  have listed : (referentName x, referentName z) ∈ (xs.zip zs).map fun p => (referentName p.1, referentName p.2) :=
    List.mem_map.2 ⟨_, pair, rfl⟩
  have absent : ∀ q ∈ xs.zip zs, q.1 ≠ referentName x := fun ⟨y, _⟩ hq => free y (List.of_mem_zip hq).1
  show ((renamed xs zs).lookup (referentName x)).bind a.place = a.place (referentName z)
  unfold renamed
  rw [lookup_none_append _ _ absent, CallReads.lookup_of_mem keys listed]
  rfl

/-! ## The arrival one binding hands on -/

/-- An arrival that reads the same stores follows the one the formal reads,
where each parameter has the place of the one at its position. -/
theorem follows_seen {b : BoundActual σ} (formed : b.formal.formed = true) {zs : List String}
    (len : b.formal.params.length = zs.length) {a c : ArrivalAt σ} (same : a.entry = a.store)
    (store : c.store = a.store) (entry : c.entry = a.entry) (history : c.history = a.history)
    (place : ∀ (i : Nat) y z, b.declared.params[i]? = some y → zs[i]? = some z → c.place y = a.place z)
    (referents : ∀ (i : Nat) p y z, b.formal.params[i]? = some p → p.2.2 = true → b.declared.params[i]? = some y →
      zs[i]? = some z → c.place (referentName y) = a.place (referentName z)) :
    Follows b (seen (names b.formal) zs a) c := by
  have len' : (names b.formal).length = zs.length := by
    unfold names
    rw [List.length_map]
    exact len
  have at_ : ∀ p y i, ((p, y), i) ∈ b.pairs →
      ∃ z, b.formal.params[i]? = some p ∧ b.declared.params[i]? = some y ∧ zs[i]? = some z := by
    intro p y i mem
    have listed : (b.formal.params.zip b.declared.params)[i]? = some (p, y) :=
      List.mk_mem_zipIdx_iff_getElem?.1 mem
    obtain ⟨one, other⟩ := List.getElem?_zip_eq_some.1 listed
    obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.1 one
    exact ⟨_, one, other, List.getElem?_eq_getElem (len ▸ lt)⟩
  constructor
  · rw [entry, store]
    exact same
  · intro p y i mem q h placed held
    obtain ⟨z, hp, hy, hz⟩ := at_ p y i mem
    rw [seen_place (names_once formed) len' (names_at hp) hz] at placed
    refine ⟨q, (place i y z hy hz).trans placed, ?_, fun _ valid => ?_⟩
    · rw [store]
      exact held
    · rw [history]
      exact valid
  · intro p y i mem isRef
    obtain ⟨z, hp, hy, hz⟩ := at_ p y i mem
    rw [referents i p y z hp isRef hy hz]
    refine (seen_referent (names_once formed) len' (names_at hp) hz (fun w hw => ?_) a).symm
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hw
    exact (params_apart formed).2.1 q hq p (List.mem_of_getElem? hp) isRef
  · intro _ _ _ _ _ _ _ _ r _
    show a.store.get? r = c.store.get? r
    rw [store]
  · intro x _ _ _
    show a.store.get? _ = c.store.get? _
    rw [store]

/-! ## A chain of bindings -/

/-- What an accepted program gives of a listed binding (`bindingRejections_nil`). -/
structure Accepted (derives : State σ → Obligation → Bool) (b : BoundActual σ) : Prop where
  unread : b.unread = none
  before : callRejection derives (some (stateAtEntry σ b.formal)) b.acts b.call = none
  after : ExitDerived b.formal derives (exitState b.formal b.left (b.left.canon b.call.result)) b.owedAfter

/-- What the reading gives of a binding: the formal's entry and its declaration
are read from one signature, the two signatures have one result type [FN-4], and
the formal's clauses are formed as those of any function are. -/
structure Signed (b : BoundActual σ) : Prop where
  contract : b.given.contract = b.formal.contract
  ctx : b.given.ctx.params = b.formal.params.map fun p => (p.1, p.2.1)
  names : b.declared.params = b.declared.contract.params
  result : b.declared.resultTy = b.given.resultTy
  shape : ReturnShape b.returned
  apart : RouteNamesApart σ b.formal.contract

/-- The entry `next` is that of the function a binding binds. -/
structure Meets (b : BoundActual σ) (next : EntrySig σ) : Prop where
  entered : EntryFrame.Entered next b.call
  ranges : ∀ p y i, ((p, y), i) ∈ b.pairs → next.ranges.lookup y = b.formal.ranges.lookup p.1

theorem Meets.named {b : BoundActual σ} {next : EntrySig σ} (h : Meets b next)
    (named : b.declared.params = b.declared.contract.params) :
    b.declared.params = names next := by
  have same : b.declared.contract.params = next.contract.params := h.entered.named
  exact named.trans (same.trans (CalleeEnds.signature_names h.entered.formed).1)

/-- Bindings that lead from a formal to a function, each signature with its
entry and its declaration: the function a binding binds is the formal of the
next, and the last binds the function that runs. -/
inductive Leads (ok : BoundActual σ → Prop) :
    List (BoundActual σ) → EntrySig σ → DeclaredFn σ → EntrySig σ → DeclaredFn σ → Prop
  | last {b : BoundActual σ} {target : EntrySig σ} : ok b → Meets b target →
      Leads ok [b] b.formal b.given target b.declared
  | next {b : BoundActual σ} {bs : List (BoundActual σ)} {sig target : EntrySig σ} {runs : DeclaredFn σ} :
      ok b → Meets b sig → Leads ok bs sig b.declared target runs → Leads ok (b :: bs) b.formal b.given target runs

variable {ok : BoundActual σ → Prop} {bs : List (BoundActual σ)} {sig target : EntrySig σ} {given runs : DeclaredFn σ}

theorem Leads.head (h : Leads ok bs sig given target runs) : ∃ b ∈ bs, b.formal = sig := by
  cases h with
  | last _ _ => exact ⟨_, List.mem_cons_self, rfl⟩
  | next _ _ _ => exact ⟨_, List.mem_cons_self, rfl⟩

/-- Each signature on the way has as many parameters as the function that runs. -/
theorem Leads.count {derives : State σ → Obligation → Bool}
    (accepted : ∀ b, ok b → Accepted derives b ∧ b.declared.params = b.declared.contract.params)
    (h : Leads ok bs sig given target runs) : sig.params.length = (names target).length := by
  induction h with
  | last yes meets =>
    obtain ⟨one, named⟩ := accepted _ yes
    rw [(read_formed one.unread).1, meets.named named]
  | next yes meets _ ih =>
    obtain ⟨one, named⟩ := accepted _ yes
    rw [(read_formed one.unread).1, meets.named named, ← ih]
    unfold names
    rw [List.length_map]

/-! ## The entry -/

/-- What every store of an execution gives an arrival at an entry. -/
structure EntryStore (a : ArrivalAt σ) : Prop where
  same : a.entry = a.store
  folds : StoresFold a
  stand : ∀ x, (σ.constant x).isSome = true → (a.store.get? ⟨.constant x, []⟩).isSome = true
  counted : ∀ p h, a.store.get? p = some h → h.counted

/-- An arrival that meets an entry is one of it. -/
theorem arrival_of (laws : StateLaws σ) (read : EntryFrame.Read σ) {sig : EntrySig σ} {a : ArrivalAt σ}
    (formed : sig.formed = true) (same : a.entry = a.store) (folds : StoresFold a)
    (stand : ∀ x, (σ.constant x).isSome = true → (a.store.get? ⟨.constant x, []⟩).isSome = true)
    (counted : ∀ p h, a.store.get? p = some h → h.counted) (given : ParametersGiven σ sig a)
    (observed : (comparisonParts σ sig a.entry (entryFrame σ sig a).roots).any (fun _ => true) = true)
    (clauses : (∀ s ∈ sig.contract.requires, Holds σ.toRelSetting (entryFrame σ sig a) s) ∧
      InvariantsAtEntry σ sig a) : BindingArrival σ sig a := by
  have constants : ConstantsInStore σ.toRelSetting (entryFrame σ sig a) := by
    unfold StoresFold at folds
    exact constantsInStore_stores folds rfl rfl
  exact ⟨formed, same, observed, given, constants, clauses.1, clauses.2,
    entry_available laws read.constants read.counts stand counted formed same given⟩

/-- The arrival that the next signature reads follows the one the formal reads. -/
theorem follows_next (laws : StateLaws σ) {b : BoundActual σ} (unread : b.unread = none)
    (named : b.declared.params = b.declared.contract.params)
    {next : EntrySig σ} (meets : Meets b next) {zs : List String} (len : b.formal.params.length = zs.length)
    {a : ArrivalAt σ} (same : a.entry = a.store) (arrival : BindingArrival σ b.formal (seen (names b.formal) zs a)) :
    Follows b (seen (names b.formal) zs a) (seen (names next) zs a) := by
  have params := meets.named named
  have formed := meets.entered.formed
  have len' : (names next).length = zs.length := by
    rw [← params, ← (read_formed unread).1]
    exact len
  refine follows_seen arrival.1 len same rfl rfl rfl
    (fun i y z hy hz => seen_place (names_once formed) len' (params ▸ hy) hz a) fun i p y z hp isRef hy hz => ?_
  have hy' : (names next)[i]? = some y := params ▸ hy
  refine seen_referent (names_once formed) len' hy' hz (fun w hw => ?_) a
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hw
  -- The parameter at the position holds a reference, as the formal's does.
  unfold names at hy'
  rw [List.getElem?_map] at hy'
  obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 hy'
  have mem := List.mem_of_getElem? hq
  refine (params_apart formed).2.1 r hr q mem ?_
  obtain ⟨_, passed, _, _, args, each⟩ := arguments laws unread named arrival
  have listed : (q.1, q.2.1) ∈ passed.map (fun e => (e.name, e.ty)) := by
    rw [args.1, ← meets.entered.params]
    exact List.mem_map.2 ⟨q, mem, rfl⟩
  obtain ⟨e, he, eq⟩ := List.mem_map.1 listed
  have name : e.name = q.1 := congrArg Prod.fst eq
  have type : e.ty = q.2.1 := congrArg Prod.snd eq
  obtain ⟨p', i', _, pair, _, _, type'⟩ := each e he
  rw [name] at pair
  have here : ((p, q.1), i) ∈ b.pairs :=
    List.mk_mem_zipIdx_iff_getElem?.2 (List.getElem?_zip_eq_some.2 ⟨hp, hy⟩)
  rw [← (pair_unique (declared_once unread named) here pair).1] at type'
  rw [← ((params_apart formed).2.2 q mem).2, ← type, type',
    ((params_apart arrival.1).2.2 _ (List.mem_of_getElem? hp)).2]
  exact isRef

/-- **The entry of the function that runs.** Where the formal's entry has the
arrival, so has each signature on the way, and the function that runs is entered
with its parameters as declared, its requirements met and its parameters' type
invariants held. -/
theorem Leads.enters (laws : StateLaws σ) (read : EntryFrame.Read σ) {derives : State σ → Obligation → Bool}
    (sound : DerivesSound σ derives) (accepted : ∀ b, ok b → Accepted derives b ∧ b.declared.params = b.declared.contract.params)
    (h : Leads ok bs sig given target runs) {a : ArrivalAt σ} (store : EntryStore a) :
    BindingArrival σ sig (seen (names sig) (names target) a) →
    (∀ b ∈ bs, (comparisonParts σ b.formal a.entry
      (entryFrame σ b.formal (seen (names b.formal) (names target) a)).roots).any (fun _ => true) = true) →
    (ParametersGiven σ target a ∧
      (∀ s ∈ target.contract.requires, Holds σ.toRelSetting (entryFrame σ target a) s) ∧
      InvariantsAtEntry σ target a) ∧
      ∀ b ∈ bs, BindingArrival σ b.formal (seen (names b.formal) (names target) a) := by
  induction h with
  | @last b target yes meets =>
    intro first _
    obtain ⟨one, named⟩ := accepted _ yes
    have params := meets.named named
    have len : b.formal.params.length = (names target).length := by rw [(read_formed one.unread).1, params]
    have at_ : ∀ (i : Nat) y z, b.declared.params[i]? = some y → (names target)[i]? = some z → y = z := by
      intro i y z hy hz
      rw [params, hz] at hy
      exact (Option.some.inj hy).symm
    refine ⟨entered laws read sound one.unread one.before named meets.entered meets.ranges first
      (follows_seen first.1 len store.same rfl rfl rfl (fun i y z hy hz => by rw [at_ i y z hy hz])
        fun i _ y z _ _ hy hz => by rw [at_ i y z hy hz]) store.folds store.stand store.counted, fun c hc => ?_⟩
    rw [List.mem_singleton.1 hc]
    exact first
  | @next b bs sig target runs yes meets rest ih =>
    intro first observed
    obtain ⟨one, named⟩ := accepted _ yes
    have len : b.formal.params.length = (names target).length := by
      rw [(read_formed one.unread).1, meets.named named, ← rest.count accepted]
      unfold names
      rw [List.length_map]
    obtain ⟨parameters, clauses⟩ := entered laws read sound one.unread one.before named meets.entered
      meets.ranges first (follows_next laws one.unread named meets len store.same first) store.folds store.stand
      store.counted
    obtain ⟨c, hc, formal⟩ := rest.head
    have parts := observed c (List.mem_cons_of_mem _ hc)
    rw [formal] at parts
    obtain ⟨enters, arrivals⟩ := ih (arrival_of laws read meets.entered.formed store.same store.folds store.stand
      store.counted parameters parts clauses) fun c hc => observed c (List.mem_cons_of_mem _ hc)
    refine ⟨enters, fun c hc => ?_⟩
    rcases List.mem_cons.1 hc with rfl | hc
    · exact first
    · exact arrivals c hc

/-! ## The return -/

/-- Parameters with what the store holds of those at their positions, each at the
root under which the function that runs keeps its own. -/
def heldParams (act : ActId) (zs : List String) (a : ArrivalAt σ) (ps : List (String × σ.Ty)) :
    List (RootEntry σ.toRelSetting) :=
  (ps.zip zs).map fun q => { name := q.1.1, root := .binding act (entryName q.2), held := heldOf a q.2, ty := q.1.2 }

/-- The root `heldParams` gives a name. -/
def rootOf (act : ActId) (xs zs : List String) (x : String) : Root :=
  .binding act (entryName (((xs.zip zs).lookup x).getD x))

theorem heldParams_named (act : ActId) {zs : List String} (a : ArrivalAt σ) {ps : List (String × σ.Ty)}
    (len : ps.length = zs.length) : (heldParams act zs a ps).map (fun e => (e.name, e.ty)) = ps := by
  unfold heldParams
  rw [List.map_map]
  show (ps.zip zs).map Prod.fst = ps
  exact List.map_fst_zip (Nat.le_of_eq len)

theorem heldParams_at {act : ActId} {zs : List String} {a : ArrivalAt σ} {ps : List (String × σ.Ty)}
    {e : RootEntry σ.toRelSetting} (he : e ∈ heldParams act zs a ps) :
    ∃ (i : Nat) (z : String), ps[i]? = some (e.name, e.ty) ∧ zs[i]? = some z ∧
      e.root = .binding act (entryName z) ∧ e.held = heldOf a z := by
  obtain ⟨⟨⟨x, ty⟩, z⟩, mem, rfl⟩ := List.mem_map.1 he
  obtain ⟨i, at_⟩ := List.getElem?_of_mem mem
  obtain ⟨one, other⟩ := List.getElem?_zip_eq_some.1 at_
  exact ⟨i, z, one, other, rfl, rfl⟩

theorem heldOf_eq {a : ArrivalAt σ} {z : String} {q : Place} {h : Held} (place : a.place z = some q)
    (held : a.store.get? q = some h) : heldOf a z = h := by
  unfold heldOf
  rw [place, Option.bind_some, held]
  rfl

/-- What a declaration gives its result at a return that hands back `held`. -/
def resultOf (d : DeclaredFn σ) (root : Root) (held : Held) : RootEntry σ.toRelSetting :=
  { name := d.contract.result, root, held, ty := d.resultTy }

/-- The frame in which a declaration's clauses speak of one return of the
function that runs. -/
def returnOf (d : DeclaredFn σ) (act : ActId) (zs : List String) (a a' : ArrivalAt σ) (root : Root) (held : Held) :
    RelFrame σ.toRelSetting :=
  returnFrame σ (heldParams act zs a d.ctx.params) (resultOf d root held) a.store a'.store a'.history

/-- A call of a declaration, for what its clauses say. -/
def callOf (d : DeclaredFn σ) : CallInfo σ :=
  { callee := "", contract := d.contract, values := [], result := "", resultTy := d.resultTy, ctx := d.ctx, site := "" }

/-- The postconditions and the type invariants a declaration gives hold in a
frame of a return. -/
def Guarantees (d : DeclaredFn σ) (f : RelFrame σ.toRelSetting) : Prop :=
  PostconditionsAtReturn σ (callOf d) f ∧ InvariantsAtReturn σ (callOf d) f

/-- What every execution gives of the arrival after a call. -/
structure ReturnStore (a a' : ArrivalAt σ) : Prop where
  entry : a'.entry = a.store
  place : a'.place = a.place
  folds : StoresFold a'
  stand : ∀ x, (σ.constant x).isSome = true → (a'.store.get? ⟨.constant x, []⟩).isSome = true

/-- What the run gives of one binding on the way: the store changed as the row of
the function it binds lets it, and each reference the formal's clauses read
through is there at the return. A direct call takes the same of its callee. -/
structure Returned (act : ActId) (zs : List String) (a a' : ArrivalAt σ) (root : Root) (held : Held)
    (b : BoundActual σ) : Prop where
  row : ∀ v, CoversUnder σ b.called (seen (names b.formal) zs a) v →
    BindingReturned σ b.called b.call v (seen (names b.formal) zs a) (seen (names b.formal) zs a')
      (heldParams act zs a b.declared.ctx.params) (resultOf b.declared root held)
  there : ∀ e ∈ heldParams act zs a b.given.ctx.params, b.returned.readsThrough e.name →
    (σ.referent e.ty).isSome = true → ∀ early, PassedThere σ a.store a'.store a'.history early e
  counts : ReturnCounts σ b.returned (returnOf b.given act zs a a' root held)

/-- One binding at the return: the guarantees of the function it binds give the
formal's. -/
theorem delivers (laws : StateLaws σ) {derives : State σ → Obligation → Bool} (sound : DerivesCountedSound σ derives)
    (plain : ∀ x ty k, σ.constant x = some (ty, k) → σ.referent ty = none) {b : BoundActual σ}
    (accepted : Accepted derives b) (signed : Signed b) {zs : List String} (len : b.formal.params.length = zs.length)
    {a a' : ArrivalAt σ} (store : EntryStore a) (after : ReturnStore a a')
    (arrival : BindingArrival σ b.formal (seen (names b.formal) zs a)) {act : ActId} {root : Root} {held : Held}
    (run : Returned act zs a a' root held b)
    (value : ∃ w, held = .owned w ∧ σ.typed w b.declared.resultTy = true)
    (gave : Guarantees b.declared (returnOf b.declared act zs a a' root held)) :
    Guarantees b.given (returnOf b.given act zs a a' root held) := by
  have formed := arrival.1
  have len' : (names b.formal).length = zs.length := by
    unfold names
    rw [List.length_map]
    exact len
  have once := declared_once accepted.unread signed.names
  -- The call passes what the store holds, each at any root.
  obtain ⟨v, params, covers, quiet, args, each⟩ := arguments laws accepted.unread signed.names arrival
  have argsFormed : b.call.argumentsFormed b.called = true := by
    have call := (read_formed accepted.unread).2.2.2.1
    unfold CallInfo.formedIn at call
    exact (Bool.and_eq_true_iff.1 call).1
  have ctxNames : b.declared.ctx.params.map Prod.fst = b.declared.params := by
    have one : (params.map fun e => (e.name, e.ty)) = b.declared.ctx.params := args.1
    have two : params.map (·.name) = b.declared.contract.params := (EntryFrame.given argsFormed args).1
    have three : (params.map fun e => (e.name, e.ty)).map Prod.fst = params.map (·.name) := List.map_map
    rw [← one, three, two, signed.names]
  have ctxLen : b.declared.ctx.params.length = zs.length := by
    have one := congrArg List.length ctxNames
    rw [List.length_map] at one
    rw [one, ← (read_formed accepted.unread).1]
    exact len
  have args' : ReturnArgs σ b.called b.call v (heldParams act zs a b.declared.ctx.params) := by
    refine ⟨heldParams_named act a ctxLen, ?_, fun e he => ?_⟩
    · have same : (heldParams act zs a b.declared.ctx.params).map (·.name) = params.map (·.name) := by
        have one := congrArg (List.map Prod.fst) ((heldParams_named act a ctxLen).trans args.1.symm)
        rw [List.map_map, List.map_map] at one
        exact one
      rw [same]
      exact args.2.1
    · obtain ⟨i, z, at_, hz, _, is⟩ := heldParams_at he
      have listed : (e.name, e.ty) ∈ params.map (fun e => (e.name, e.ty)) := by
        rw [args.1]
        exact List.mem_of_getElem? at_
      obtain ⟨d, hd, eq⟩ := List.mem_map.1 listed
      have name : d.name = e.name := congrArg Prod.fst eq
      have type : d.ty = e.ty := congrArg Prod.snd eq
      obtain ⟨p, j, q, pair, place, stored, _⟩ := each d hd
      have listed : (b.formal.params.zip b.declared.params)[j]? = some (p, d.name) :=
        List.mk_mem_zipIdx_iff_getElem?.1 pair
      obtain ⟨hp, hy⟩ := List.getElem?_zip_eq_some.1 listed
      have hy' : b.declared.params[i]? = some d.name := by
        rw [← ctxNames, List.getElem?_map, at_, name]
        rfl
      obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.1 hy
      obtain rfl : j = i := (List.Nodup.getElem?_inj lt once).mp (hy.trans hy'.symm)
      rw [seen_place (names_once formed) len' (names_at hp) hz] at place
      have same : d.held = e.held := (is.trans (heldOf_eq place stored)).symm
      have kept := args.2.2 d hd
      rw [name, type, same] at kept
      exact kept
  -- The formal's own frame holds the same.
  have formals : ∀ e ∈ heldParams act zs a b.given.ctx.params, ∃ z q,
      ((names b.formal).zip zs).lookup e.name = some z ∧ (seen (names b.formal) zs a').place e.name = some q ∧
      e.root = .binding act (entryName z) ∧ a.store.get? q = some e.held ∧ typedHeld σ e.held e.ty = true ∧
      (σ.referent e.ty = none → ∃ w, e.held = .owned w) := by
    intro e he
    obtain ⟨i, z, at_, hz, rooted, is⟩ := heldParams_at he
    rw [signed.ctx, List.getElem?_map] at at_
    obtain ⟨⟨x, ty, isRef⟩, hp, eq⟩ := Option.map_eq_some_iff.1 at_
    have name : x = e.name := congrArg Prod.fst eq
    have type : ty = e.ty := congrArg Prod.snd eq
    have param := List.mem_of_getElem? hp
    have here : (names b.formal)[i]? = some x := names_at hp
    obtain ⟨q, h, place, stored, typed, owned, _⟩ := arrival.2.2.2.1 x ty isRef param
    rw [seen_place (names_once formed) len' here hz] at place
    have same : e.held = h := is.trans (heldOf_eq place stored)
    have keys : (((names b.formal).zip zs).map (·.1)).Nodup := by
      rw [List.map_fst_zip (Nat.le_of_eq len')]
      exact names_once formed
    refine ⟨z, q, ?_, ?_, rooted, ?_, ?_, fun none_ => ?_⟩
    · rw [← name]
      exact CallReads.lookup_of_mem keys (List.mem_of_getElem? (List.getElem?_zip_eq_some.2 ⟨here, hz⟩))
    · rw [← name, seen_place (names_once formed) len' here hz, after.place]
      exact place
    · rw [same]
      exact stored
    · rw [same, ← type]
      exact typed
    · have flag : (σ.referent ty).isSome = isRef := ((params_apart formed).2.2 _ param).2
      rw [type, none_] at flag
      rw [same]
      exact owned flag.symm
  have counts := run.counts
  unfold returnOf resultOf at counts
  rw [signed.contract, ← after.entry] at counts
  obtain ⟨w, is, typed⟩ := value
  have out : PostconditionsAtReturn σ b.returned (returnFrame σ (heldParams act zs a b.given.ctx.params)
        { name := b.formal.contract.result, root, held, ty := b.given.resultTy } a'.entry a'.store a'.history) ∧
      InvariantsAtReturn σ b.returned (returnFrame σ (heldParams act zs a b.given.ctx.params)
        { name := b.formal.contract.result, root, held, ty := b.given.resultTy } a'.entry a'.store a'.history) :=
    gives laws sound accepted.unread accepted.after signed.shape signed.ctx signed.result signed.apart plain covers
      (run.row v covers) args' ⟨rfl, rfl, w, is, typed⟩ gave.1 gave.2 after.folds
      (fun x hx => ⟨by
        show (a'.entry.get? _).isSome = true
        rw [after.entry]
        exact store.stand x hx, after.stand x hx⟩)
      (formals := heldParams act zs a b.given.ctx.params) (own := rootOf act (names b.formal) zs)
      ((heldParams_named act a (by rw [signed.ctx, List.length_map]; exact len)).trans signed.ctx)
      (fun e he => by
        obtain ⟨_, q, _, place, _, stored, _⟩ := formals e he
        refine ⟨q, place, ?_⟩
        show a'.entry.get? q = _
        rw [after.entry]
        exact stored)
      (fun e he => by
        obtain ⟨_, _, _, _, _, _, typed, _⟩ := formals e he
        exact typed)
      (fun e he _ => by
        obtain ⟨_, _, found, _, rooted, _⟩ := formals e he
        unfold rootOf
        rw [found]
        exact rooted)
      (fun e he => by
        obtain ⟨_, _, _, _, _, _, _, owned⟩ := formals e he
        exact owned)
      (fun e he through refers early => by
        show PassedThere σ a'.entry a'.store a'.history early e
        rw [after.entry]
        exact run.there e he through refers early)
      counts
  rw [after.entry] at out
  unfold Guarantees returnOf resultOf callOf
  rw [signed.contract]
  exact out

/-- **The return of the function that runs.** It gives what its own declaration
says, and each binding on the way gives that of its formal, so the formal the
call is judged by gives its postconditions and its type invariants. -/
theorem Leads.delivers (laws : StateLaws σ) {derives : State σ → Obligation → Bool}
    (sound : DerivesCountedSound σ derives)
    (plain : ∀ x ty k, σ.constant x = some (ty, k) → σ.referent ty = none)
    (accepted : ∀ b, ok b → Accepted derives b ∧ Signed b) (h : Leads ok bs sig given target runs)
    {a a' : ArrivalAt σ} (store : EntryStore a) (after : ReturnStore a a') {act : ActId} {root : Root} {held : Held} :
    (∃ w, held = .owned w ∧ σ.typed w runs.resultTy = true) →
    Guarantees runs (returnOf runs act (names target) a a' root held) →
    (∀ b ∈ bs, BindingArrival σ b.formal (seen (names b.formal) (names target) a)) →
    (∀ b ∈ bs, Returned act (names target) a a' root held b) →
    (∃ w, held = .owned w ∧ σ.typed w given.resultTy = true) ∧
      Guarantees given (returnOf given act (names target) a a' root held) := by
  induction h with
  | @last b target yes meets =>
    intro value gave arrivals run
    obtain ⟨one, signed⟩ := accepted _ yes
    refine ⟨signed.result ▸ value, BoundActual.delivers laws sound plain one signed ?_ store after
      (arrivals b List.mem_cons_self) (run b List.mem_cons_self) value gave⟩
    rw [(read_formed one.unread).1, meets.named signed.names]
  | @next b bs sig target runs yes meets rest ih =>
    intro value gave arrivals run
    obtain ⟨one, signed⟩ := accepted _ yes
    obtain ⟨value', gave'⟩ := ih value gave (fun c hc => arrivals c (List.mem_cons_of_mem _ hc))
      fun c hc => run c (List.mem_cons_of_mem _ hc)
    refine ⟨signed.result ▸ value', BoundActual.delivers laws sound plain one signed ?_ store after
      (arrivals b List.mem_cons_self) (run b List.mem_cons_self) value' gave'⟩
    rw [(read_formed one.unread).1, meets.named signed.names,
      ← rest.count (derives := derives) (fun b hb => ⟨(accepted b hb).1, (accepted b hb).2.names⟩)]
    unfold names
    rw [List.length_map]

/-! ## The chain of an accepted program -/

section Program

variable {R : Reader} {src : SourceProgram}

/-- Entering a binding needs only its argument names, even at a call
without a continuation. -/
def ListedAtEntry (R : Reader) (src : SourceProgram) (b : BoundActual (R.setting src)) : Prop :=
  (∃ site, (site, some b) ∈ R.bindings src) ∧ b.declared.params = b.declared.contract.params

/-- A binding the program lists, read from its signatures. -/
def Listed (R : Reader) (src : SourceProgram) (b : BoundActual (R.setting src)) : Prop :=
  (∃ site, (site, some b) ∈ R.bindings src) ∧ Signed b

/-- The return uses the arrivals proved at entry for this same list. -/
theorem Leads.atEntry {ys : List (BoundActual (R.setting src))} {first last : EntrySig (R.setting src)}
    {start finish : DeclaredFn (R.setting src)} (chain : Leads (Listed R src) ys first start last finish) :
    Leads (ListedAtEntry R src) ys first start last finish := by
  induction chain with
  | last yes meets => exact .last ⟨yes.1, yes.2.names⟩ meets
  | next yes meets _ ih => exact .next ⟨yes.1, yes.2.names⟩ meets ih

theorem listed_accepted {P : BoundActual (R.setting src) → Prop} (accepts : R.Accepts src) :
    ∀ b, (∃ site, (site, some b) ∈ R.bindings src) ∧ P b → Accepted (R.derives src) b ∧ P b := by
  rintro b ⟨⟨site, mem⟩, signed⟩
  obtain ⟨c, same, unread, before, after⟩ := bindingRejections_nil accepts.bindings mem
  cases same
  exact ⟨⟨unread, before, after⟩, signed⟩

/-- A binding's formal and its actual are read as the program reads the
functions with their names. -/
structure ReadAs (sign : String → EntrySig σ) (decl : String → DeclaredFn σ) (b : BoundActual σ) : Prop where
  formal : b.formal = sign b.formal.fn
  given : b.given = decl b.formal.fn
  declared : b.declared = decl b.actual
  meets : Meets b (sign b.actual)

/-- A chain of links between names is one of the bindings they stand for. -/
theorem Leads.of_chain {ok : BoundActual σ → Prop} {links : List (String × String)}
    (listed : ∀ f g, (f, g) ∈ links → ∃ b, ok b ∧ b.formal.fn = f ∧ b.actual = g)
    {sign : String → EntrySig σ} {decl : String → DeclaredFn σ} (same : ∀ b, ok b → ReadAs sign decl b)
    {f g : String} (chain : ReadProgram.Chain links f g) :
    ∃ bs, Leads ok bs (sign f) (decl f) (sign g) (decl g) := by
  have step : ∀ f g, (f, g) ∈ links → ∃ b, ok b ∧ b.formal = sign f ∧ b.given = decl f ∧ b.declared = decl g ∧
      Meets b (sign g) := by
    intro f g link
    obtain ⟨b, yes, rfl, rfl⟩ := listed f g link
    have reading := same b yes
    exact ⟨b, yes, reading.formal, reading.given, reading.declared, reading.meets⟩
  induction chain with
  | @last f g link =>
    obtain ⟨b, yes, formal, given, declared, meets⟩ := step f g link
    have one := Leads.last yes meets
    rw [formal, given, declared] at one
    exact ⟨_, one⟩
  | @next f g h link _ ih =>
    obtain ⟨b, yes, formal, given, declared, meets⟩ := step f g link
    obtain ⟨bs, rest⟩ := ih
    rw [← declared] at rest
    have one := Leads.next yes meets rest
    rw [formal, given] at one
    exact ⟨_, one⟩

/-- What the run gives at a call that the caller judges by the signature `sig`,
as it does at a direct call: the caller's state covers the arrival before the
call, and the callee's arrival holds what the call passes. -/
structure CallerPasses (st : State σ) (info : CallInfo σ) (v : SValuation) (before : ArrivalAt σ)
    (params : List (RootEntry σ.toRelSetting)) (sig : EntrySig σ) (a : ArrivalAt σ) : Prop where
  formed : st.WellFormed = true
  covers : CoversUnder σ st before v
  folds : StoresFold before
  stand : ∀ x, (σ.constant x).isSome = true → (before.store.get? ⟨.constant x, []⟩).isSome = true
  args : ReturnArgs σ st info v params
  arrived : EntryFrame.Arrived params sig a
  kept : ∀ e ∈ params, ∀ q ∈ heldPlaces e.held, before.store.get? q = a.store.get? q
  constants : ∀ x ty k, σ.constant x = some (ty, k) →
    before.store.get? ⟨.constant x, []⟩ = a.store.get? ⟨.constant x, []⟩
  source : ∀ e ∈ params, ∀ r rty, info.refs.lookup e.name = some r → σ.referent e.ty = some rty →
    st.readsTarget r = true → SelectedSource σ st v before.store r e.held rty
  counted : ∀ e ∈ params, e.held.counted

/-- **The entry at a call through a function parameter of an accepted program.**
The call is judged by the signature `sig` of the formal, and the function with
the signature `target` runs. Its parameters are as declared, its requirements are
met and its parameters' type invariants hold. -/
theorem through_entered (accepts : R.Accepts src) (laws : StateLaws (R.setting src))
    (read : EntryFrame.Read (R.setting src)) (sound : DerivesSound (R.setting src) (R.derives src)) {p : SPt}
    {before : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    (owed : (p, before, info) ∈ (R.symbolic src).owedCalls) {st : State (R.setting src)}
    (state : R.stateAt src p = some st) {bs : List (BoundActual (R.setting src))} {sig target : EntrySig (R.setting src)}
    {given runs : DeclaredFn (R.setting src)} (chain : Leads (ListedAtEntry R src) bs sig given target runs)
    (signature : EntryFrame.Entered sig info) {v : SValuation} {a1 a : ArrivalAt (R.setting src)}
    {params : List (RootEntry (R.setting src).toRelSetting)} (store : EntryStore a)
    (passes : CallerPasses (st.applyAll before) info v a1 params sig (seen (names sig) (names target) a))
    (observed : ∀ b ∈ bs, (∃ x ty, (x, ty, true) ∈ b.formal.params) →
      (comparisonParts (R.setting src) b.formal a.entry
      (entryFrame (R.setting src) b.formal (seen (names b.formal) (names target) a)).roots).any (fun _ => true) = true) :
    (ParametersGiven (R.setting src) target a ∧
      (∀ s ∈ target.contract.requires, Holds (R.setting src).toRelSetting (entryFrame (R.setting src) target a) s) ∧
      InvariantsAtEntry (R.setting src) target a) ∧
      ∀ b ∈ bs, BindingArrival (R.setting src) b.formal (seen (names b.formal) (names target) a) := by
  have formed := EntryRows.owed_formed accepts owed state
  have clauses := EntryFrame.clauses_split signature.formed
    (EntryFrame.arrival_clauses laws read sound passes.formed passes.covers passes.folds passes.stand
      (EntryRows.owed_apart accepts owed state) formed signature (EntryRows.owed_derived accepts owed state)
      passes.args passes.arrived passes.kept passes.constants passes.source passes.counted)
  obtain ⟨b, hb, formal⟩ := chain.head
  have allParts : ∀ c ∈ bs, (comparisonParts (R.setting src) c.formal a.entry
      (entryFrame (R.setting src) c.formal (seen (names c.formal) (names target) a)).roots).any
        (fun _ => true) = true := by
    intro c hc
    by_cases refs : ∃ x ty, (x, ty, true) ∈ c.formal.params
    · exact observed c hc refs
    rw [EntryArguments.values_only (sig := c.formal) (fun x ty h => refs ⟨x, ty, h⟩)]
    rfl
  have parts := allParts b hb
  rw [formal] at parts
  exact chain.enters laws read sound
    (listed_accepted (P := fun b => b.declared.params = b.declared.contract.params) accepts) store
    (arrival_of laws read signature.formed store.same store.folds store.stand store.counted
      (EntryFrame.parameters_given formed passes.args signature passes.arrived) parts clauses) allParts

/-- **The return at a call through a function parameter of an accepted program.**
The function that runs returned with what its declaration gives, and the caller
receives the postconditions and the type invariants of the formal it judged the
call by. -/
theorem through_delivered (accepts : R.Accepts src) (laws : StateLaws (R.setting src))
    (sound : DerivesCountedSound (R.setting src) (R.derives src))
    (plain : ∀ x ty k, (R.setting src).constant x = some (ty, k) → (R.setting src).referent ty = none)
    {info : CallInfo (R.setting src)} {bs : List (BoundActual (R.setting src))} {sig target : EntrySig (R.setting src)}
    {given runs : DeclaredFn (R.setting src)} (chain : Leads (Listed R src) bs sig given target runs)
    (contract : info.contract = given.contract) (ctx : info.ctx = given.ctx) {a a' : ArrivalAt (R.setting src)}
    (store : EntryStore a) (after : ReturnStore a a') {act : ActId} {root : Root} {held : Held}
    (value : ∃ w, held = .owned w ∧ (R.setting src).typed w runs.resultTy = true)
    (gave : Guarantees runs (returnOf runs act (names target) a a' root held))
    (arrivals : ∀ b ∈ bs, BindingArrival (R.setting src) b.formal (seen (names b.formal) (names target) a))
    (run : ∀ b ∈ bs, Returned act (names target) a a' root held b) :
    PostconditionsAtReturn (R.setting src) info (returnOf given act (names target) a a' root held) ∧
      InvariantsAtReturn (R.setting src) info (returnOf given act (names target) a a' root held) := by
  have out := (chain.delivers laws sound plain (listed_accepted (P := Signed) accepts) store after value gave arrivals run).2
  constructor
  · have posts := out.1
    unfold PostconditionsAtReturn at posts ⊢
    rw [contract]
    exact posts
  · have invariants := out.2
    unfold InvariantsAtReturn CallInfo.carriedPosts at invariants ⊢
    rw [contract, ctx]
    exact invariants

end Program

end Kernel.BoundActual
