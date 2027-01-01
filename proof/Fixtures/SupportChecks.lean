import Fixtures.EntryReturnChecks
import Fixtures.PinnedActs
import Whitefoot.DescribeProof.FormalsApart
import Whitefoot.DescribeProof.ReferentVersions.Settles
import Whitefoot.SafetyProof.PinnedEdges
import Whitefoot.SafetyProof.StatePath

/-!
# What an edge's writes and a change of store leave, checked at one valuation

`supportB` checks `ActsSupport` of a list of acts in which at most one writes and
every act before it leaves the arrival as it was. `othersB` checks that a store
the machine reads instead of the one the acts left has the same contents where
the state reads it. Each check reads one valuation, which pins the values of the
state, so each conclusion holds under every valuation the path admits.
-/

namespace PathInstances

open Kernel StateProof FollowsProof ReferentVersions DescribeProof.FormalsApart StatementInstances EntryReturnInstances

variable {σ : StateSetting}

/-! ## Acts that leave the arrival as it was -/

/-- An act that only reads: it leaves the store, the places and the history. -/
def still : Act σ → Bool
  | .write .. | .through .. | .declare .. | .atomic .. | .leave .. => false
  | _ => true

theorem still_same {st : State σ} {v : SValuation} {act : Act σ} {a b : ArrivalAt σ} (quiet : still act = true)
    (taken : ActTaken σ st v a b act) : b = a := by
  cases act with
  | write | through | declare | atomic | leave => cases quiet
  | branch => exact taken.2.2
  | _ => exact taken.1

/-- Acts that only read end where they began, and the valuation computed for
them pins the state after them on every run of them. -/
theorem still_pinned [DecidableEq σ.Ty] (constants : ∀ x, σ.constant x = none) (laws : StateLaws σ)
    {history : HistoryOf σ} {later : SValuation} {a : ArrivalAt σ} :
    ∀ {acts : List (Act σ)} {st : State σ} {b c : ArrivalAt σ} {prior out : SValuation → Prop} {v e : SValuation},
      st.WellFormed = true → st.actsFormed acts = true → acts.all still = true → Pinned st a prior v →
      pinActs history later st acts a v = some (b, e) → ActsTaken σ st acts a c prior out → (∃ w, out w) →
      c = a ∧ Pinned (st.applyAll acts) a out e
  | [], st, b, c, prior, out, v, e, _, _, _, pinned, h, taken, _ => by
    cases h
    cases taken
    exact ⟨rfl, pinned⟩
  | act :: acts, st, b, c, prior, out, v, e, wf, formed, quiet, pinned, h, taken, ⟨w, hw⟩ => by
    obtain ⟨⟨m, u⟩, one, rest⟩ := Option.bind_eq_some_iff.1 h
    rw [List.all_cons, Bool.and_eq_true] at quiet
    simp only [State.actsFormed, Bool.and_eq_true] at formed
    have wf' := (Identities.perform_ok laws wf formed.1).2
    obtain ⟨m', _, origin, tail⟩ := FormsProof.taken_cons taken
    obtain ⟨_, from_, _⟩ := Identities.acts_keep laws tail wf' formed.2 w hw
    obtain ⟨z, batch, holds, covers, _, real, _⟩ := origin _ from_
    have same := still_same quiet.1 real
    subst m'
    obtain ⟨each, next⟩ := pinAct_sound constants laws wf formed.1 pinned one
    obtain ⟨_, _, computed⟩ := each z holds covers
    have same := still_same quiet.1 computed
    subst m
    exact still_pinned (acts := acts) (st := st.perform act)
      constants laws wf' formed.2 quiet.2
      ⟨next.place, next.took, fun v h => next.every v (origin v h)⟩ rest tail ⟨w, hw⟩

/-! ## The one act that writes -/

/-- The acts before the first that writes, that act, and the acts after it. -/
def splitWrite : List (Act σ) → Option (List (Act σ) × Act σ × List (Act σ))
  | [] => none
  | act :: acts =>
    if act.writes then some ([], act, acts) else (splitWrite acts).map fun x => (act :: x.1, x.2.1, x.2.2)

theorem splitWrite_none : ∀ {acts : List (Act σ)}, splitWrite acts = none → ∀ act ∈ acts, act.writes = false
  | [], _, _, mem => by cases mem
  | x :: acts, h, act, mem => by
    unfold splitWrite at h
    split at h
    · cases h
    · rename_i no
      rcases List.mem_cons.1 mem with rfl | mem
      · exact Bool.eq_false_iff.2 no
      · exact splitWrite_none (Option.map_eq_none_iff.1 h) act mem

theorem splitWrite_first : ∀ {acts pre post : List (Act σ)} {act : Act σ}, splitWrite acts = some (pre, act, post) →
    ∀ {pre' post' : List (Act σ)} {act' : Act σ}, acts = pre' ++ act' :: post' → act'.writes = true →
      post.all (fun x => !x.writes) = true → pre' = pre ∧ act' = act
  | [], _, _, _, h, _, _, _, _, _, _ => by cases h
  | x :: acts, pre, post, act, h, pre', post', act', eq, writes, rest => by
    unfold splitWrite at h
    split at h
    · cases h
      cases pre' with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at eq
        exact ⟨rfl, eq.1.symm⟩
      | cons z zs =>
        simp only [List.cons_append, List.cons.injEq] at eq
        rw [eq.2] at rest
        have none_ := List.all_eq_true.1 rest act' (List.mem_append_right _ List.mem_cons_self)
        rw [writes] at none_
        cases none_
    · rename_i no
      obtain ⟨⟨p, y, q⟩, found, made⟩ := Option.map_eq_some_iff.1 h
      cases made
      cases pre' with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at eq
        rw [eq.1] at no
        exact absurd writes no
      | cons z zs =>
        simp only [List.cons_append, List.cons.injEq] at eq
        obtain ⟨before, same⟩ := splitWrite_first found eq.2 writes rest
        exact ⟨by rw [eq.1, before], same⟩

/-- The place a write through a reference is made at, which the reference's
content gives whichever target it is read by. -/
def chosenPlace (st : State σ) (v : SValuation) (s : Store) (ref : String) (path : SPath) : Option Place :=
  (contentIn (evalAll σ v st) (st.canon ref)).bind fun h =>
    ((st.tyOf (st.canon ref)).bind σ.referent).bind fun ty =>
      selectedPlace σ s (contentIndex (evalAll σ v st)) ty h (path.canonical st.canon)

theorem chosenPlace_of {st : State σ} {v : SValuation} {s : Store} {ref : String} {t : RefTarget} {path : SPath}
    {p : Place} (h : throughPlace σ st v s ref t path = some p) : chosenPlace st v s ref path = some p := by
  unfold throughPlace at h
  dsimp only at h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨x, content, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨ty, type, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨q, place, h⟩ := Option.bind_eq_some_iff.1 h
  have eq : q = p := by
    split at h <;>
      (obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
       obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
       obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
       exact Option.some.inj h)
  subst eq
  unfold chosenPlace
  rw [content, Option.bind_some, type, Option.bind_some, place]

/-- `WritesFilled`, of a direct write by its root and of a write through a
reference by the one place the valuation gives. -/
def filledB (st : State σ) (v : SValuation) (a : ArrivalAt σ) : Act σ → Bool
  | .write root _ wk _ => decide (wk ≠ .effect) && (st.formal? root).isNone
  | .through ref path (.value x) _ =>
    (contentIn (evalAll σ v st) (st.canon x)).any ownedB &&
      (chosenPlace st v a.store ref path).all fun p => (ownedAt a.store p).isSome
  | .through .. => false
  | _ => true

theorem filledB_sound {st : State σ} {v w : SValuation} {a : ArrivalAt σ} {act : Act σ}
    (h : filledB st v a act = true) (same : evalAll σ w st = evalAll σ v st) : WritesFilled st w a act := by
  cases act with
  | write root path wk ver =>
    obtain ⟨known, own⟩ := Bool.and_eq_true_iff.1 h
    exact ⟨of_decide_eq_true known, Option.isNone_iff_eq_none.1 own⟩
  | through ref path wk ver =>
    cases wk with
    | value x =>
      obtain ⟨owned, held⟩ := Bool.and_eq_true_iff.1 h
      refine ⟨fun e => (by cases e), fun t p c goes gives => ?_⟩
      have at_ := chosenPlace_of goes
      unfold chosenPlace at at_
      rw [same] at at_
      change (chosenPlace st v a.store ref path) = some p at at_
      rw [at_] at held
      obtain ⟨y, content, ok⟩ := any_some owned
      obtain ⟨z, rfl⟩ := ownedB_sound ok
      refine ⟨⟨z, ?_⟩, held⟩
      rw [gives.1, same, content]
    | effect | consumed => cases h
  | _ => trivial

/-- `CutRows` of the entry store itself, where the row names the whole of each
parameter the state may write through. -/
def cutRowsB {α : Type} (st : State σ) (a : ArrivalAt σ) (body : Body α) (id : ActId) : Bool :=
  st.known.all fun (_, d) =>
    sameHeld (a.entry.root? (.binding id (entryName d.parameter))) (a.capture d) &&
      ((a.capture d).any refersB && d.writes.all fun row => row.measured ||
        body.row.any fun e => decide (e.cat = .writes) && (decide (e.path.param = d.parameter) && e.path.steps.isEmpty))

theorem formal_known {st : State σ} {r : String} {d : FormalReads} (h : st.formal? r = some d) : (r, d) ∈ st.known := by
  unfold State.formal? at h
  split at h
  · cases h
  · exact StateProof.mem_of_lookup _ h

theorem cutRowsB_sound {α : Type} {st : State σ} {a : ArrivalAt σ} {body : Body α} {id : ActId}
    (h : cutRowsB st a body id = true) : CutRows st a a.entry body id := by
  have each (r : String) (d : FormalReads) (formal : st.formal? r = some d) :=
    List.all_eq_true.1 h (r, d) (formal_known formal)
  constructor
  · intro r d formal
    exact sameHeld_eq (Bool.and_eq_true_iff.1 (each r d formal)).1
  · intro r d ver ty x formal _ _ cap row mem plain
    have one := (Bool.and_eq_true_iff.1 (each r d formal)).2
    obtain ⟨refers, rows⟩ := Bool.and_eq_true_iff.1 one
    have here := List.all_eq_true.1 rows row mem
    rw [plain, Bool.false_or] at here
    obtain ⟨e, he, ok⟩ := List.any_eq_true.1 here
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at ok
    obtain ⟨cat, name, whole⟩ := ok
    refine ⟨e, he, cat, name, ?_⟩
    rw [cap] at refers
    rcases refersB_sound refers with ⟨p, ks, rfl⟩ | ⟨b, es, ks, rfl⟩
    · show CutAt σ ty _ e.path.steps
      rw [whole]
      exact .stop
    · exact .inl whole

section Support
variable [DecidableEq σ.Ty]

/-- The written entries are apart from the others, and none is in a frozen value. -/
def rowsSeparate {α : Type} (s : Store) (body : Body α) (id : ActId) : Bool :=
  rowsApartHeld s body id && (writeEntryPlaces s body id).all fun q => !q.root.isFrozen

theorem rowsSeparate_sound {α : Type} {s : Store} {body : Body α} {id : ActId}
    (h : rowsSeparate s body id = true) : ParameterWritesApart s body id := by
  obtain ⟨apart, plain⟩ := Bool.and_eq_true_iff.1 h
  exact parameterWritesApart apart fun q hq => by simpa using List.all_eq_true.1 plain q hq

/-- `ActsSupport`, beside the separation of the roots. -/
def supportB {α : Type} (history : HistoryOf σ) (later : SValuation) (body : Body α) (id : ActId) (st : State σ)
    (acts : List (Act σ)) (a : ArrivalAt σ) (v : SValuation) : Bool :=
  rowsSeparate a.entry body id &&
    match splitWrite acts with
    | none => true
    | some (pre, act, post) => pre.all still && (post.all (fun x => !x.writes) &&
        (pinActs history later st pre a v).any fun x =>
          cutRowsB (st.applyAll pre) a body id && filledB (st.applyAll pre) x.2 a act)

theorem supportB_sound {α : Type} (constants : ∀ x, σ.constant x = none) (laws : StateLaws σ) {history : HistoryOf σ}
    {later : SValuation} {body : Body α} {id : ActId} {st : State σ} {acts : List (Act σ)} {a : ArrivalAt σ}
    {v : SValuation} {prior : SValuation → Prop} (wf : st.WellFormed = true) (formed : st.actsFormed acts = true)
    (pinned : Pinned st a prior v) (separate : Separate st a) (h : supportB history later body id st acts a v = true) :
    ActsSupport body.row id st acts a prior := by
  unfold supportB at h
  obtain ⟨apart, h⟩ := Bool.and_eq_true_iff.1 h
  refine ⟨separate, α, body, a.entry, rfl, rowsSeparate_sound apart, ?_⟩
  intro pre act post eq writes c d inputs earlier x batch given fresh cover _ _ _ _
  cases found : splitWrite acts with
  | none =>
    have no := splitWrite_none found act (eq ▸ List.mem_append_right _ List.mem_cons_self)
    rw [writes] at no
    cases no
  | some parts =>
    obtain ⟨pre', act', post'⟩ := parts
    rw [found] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨quiet, rest, h⟩ := h
    obtain ⟨rfl, rfl⟩ := splitWrite_first found eq writes rest
    obtain ⟨⟨m, e⟩, computed, ok⟩ := any_some h
    obtain ⟨rows, filled⟩ := Bool.and_eq_true_iff.1 ok
    rw [eq, FormsProof.actsFormed_append, Bool.and_eq_true] at formed
    obtain ⟨rfl, pins⟩ := still_pinned constants laws wf formed.1 quiet pinned computed earlier ⟨x, given⟩
    have wf' := FormsProof.acts_wellFormed laws wf formed.1
    have here := coversUnder_same (evalAll_supply x (st.applyAll pre) batch fresh).symm rfl rfl cover
    have alike := (Alike.supply x fresh).trans (pins.alike wf' given here)
    exact ⟨cutRowsB_sound rows, filledB_sound filled alike.same⟩

theorem support_rows {α : Type} {history : HistoryOf σ} {later : SValuation} {body : Body α} {id : ActId} {st : State σ}
    {acts : List (Act σ)} {a : ArrivalAt σ} {v : SValuation} (h : supportB history later body id st acts a v = true) :
    rowsSeparate a.entry body id = true :=
  (Bool.and_eq_true_iff.1 h).1

end Support

/-- Acts of which none writes need the separation alone. -/
theorem quiet_support {α : Type} {body : Body α} {id : ActId} {st : State σ} {acts : List (Act σ)} {a : ArrivalAt σ}
    {prior : SValuation → Prop} (separate : Separate st a) (apart : rowsSeparate a.entry body id = true)
    (quiet : (splitWrite acts).isNone = true) : ActsSupport body.row id st acts a prior := by
  refine ⟨separate, α, body, a.entry, rfl, rowsSeparate_sound apart, ?_⟩
  intro pre act post eq writes
  have no := splitWrite_none (Option.isNone_iff_eq_none.1 quiet) act
    (eq ▸ List.mem_append_right _ List.mem_cons_self)
  rw [writes] at no
  cases no

/-! ## Another store at the same point -/

/-- The parameter a referent is read by is a root of the state and no referent. -/
def parametersB (st : State σ) : Bool :=
  st.known.all fun (_, d) => st.roots.any (·.1 == d.parameter) && (st.formal? d.parameter).isNone

theorem parametersB_sound {st : State σ} (h : parametersB st = true) :
    ∀ r d, st.formal? r = some d → ParameterRoot st d := by
  intro r d formal
  obtain ⟨here, plain⟩ := Bool.and_eq_true_iff.1 (List.all_eq_true.1 h (r, d) (formal_known formal))
  obtain ⟨⟨x, ver⟩, mem, eq⟩ := List.any_eq_true.1 here
  obtain rfl := eq_of_beq eq
  exact ⟨⟨ver, mem⟩, Option.isNone_iff_eq_none.1 plain⟩

def othersB (st : State σ) (v : SValuation) (a b : ArrivalAt σ) : Bool :=
  parametersB st && untouchedB σ st v a b

variable {c : SrcCode σ} {derive : State σ → Obligation → Bool} {row : List RowEntry} {id : ActId}
  {inside : List (Visit σ)} {p : SPt} {a b : ArrivalAt σ} {prior : SValuation → Prop} {st : State σ} {v : SValuation}

theorem othersB_sound (constants : ∀ x, σ.constant x = none) (rules : CodeRules c derive)
    (path : StatePath c derive row id (fun _ => False) inside p a prior) (state : stateAt c derive p = some st)
    (pinned : Pinned st a prior v) (separate : Separate st a) (entry : b.entry = a.entry) (place : b.place = a.place)
    (took : b.took = a.took) (h : othersB st v a b = true) :
    StatePath c derive row id (fun _ => False) inside p b prior ∧ Pinned st b prior v ∧ Separate st b := by
  obtain ⟨params, kept⟩ := Bool.and_eq_true_iff.1 h
  have wf := rules.wellFormed p st state
  have same : Untouched σ st v a b := ⟨kept, fun x _ _ known => by
    rw [show σ.toRelSetting.constant x = none from constants x] at known
    cases known⟩
  have every : ∀ u, prior u → CoversUnder σ st a u → Untouched σ st u a b := fun u given cover =>
    (pinned.alike wf given cover).untouched same
  refine ⟨.others inside p a b prior path entry place took fun s at_ u given cover => ?_, ⟨?_, ?_, ?_⟩,
    separate.along (DescribeProof.RootsMade.RootsFrom.refl st) place⟩
  · obtain rfl := Option.some.inj (state.symm.trans at_)
    exact every u given cover
  · exact pinned.place.trans place.symm
  · exact pinned.took.trans took.symm
  · intro u given cover
    obtain ⟨s, w, at_, first, covered, _⟩ := path.covered rules
    obtain rfl := Option.some.inj (state.symm.trans at_)
    exact pinned.every u given (covered_before rules.laws wf covered cover entry place took (parametersB_sound params)
      (every w first covered))

end PathInstances
