module

public import Whitefoot.DescribeProof.HeldReferences.Read
public import Whitefoot.DescribeProof.HeldReferences.Named

/-!
# The acts of an edge

Each act of an edge leaves every reference it does not end its target, and gives the
reference it makes one (`act_alive`). An act that binds a reference, or takes a part or a
run of one, takes it of a binding that is valid or of the references the acts before it made
(`State.temporariesKept`), so those are followed along the edge (`acts_alive`). A reference
that is live after some acts (`LiveReference`) is one a valid binding holds or one of those
(`live_tracked`).
-/

@[expose] public section


namespace Kernel
namespace DescribeProof
namespace HeldReferences

open StateProof StateProof.Growing StateProof.Extend ReferencesSelect

variable {σ : StateSetting}

/-! ## One act -/

/-- What the code of an edge says of an act beside what `Act.formedIn` asks: no act writes
an effect or reads a constant, one that consumes takes a whole binding that is no
parameter's referent, none has a parameter's root leave, none declares a root of a
referent's name, and none forms a map selection. The part rule is separate. -/
def CodedWith (part : State σ → String → SPath → Prop) (S : State σ) : Act σ → Prop
  | .write root path w _ => w ≠ .effect ∧ (w = .consumed → path = [] ∧ S.formal? root = none)
  | .through _ _ w _ => w ≠ .effect ∧ w ≠ .consumed
  | .constant .. | .entries .. => False
  | .leave root => S.formal? root = none
  | .declare _ root .. => referentBinding root = none
  | .refPart _ ref path _ => part S ref path
  | _ => True

abbrev Coded (S : State σ) := CodedWith PartOrdinary S

/-- What `State.temporariesKept` asks of an act, where `made` are the references the acts
before it made. Acceptance keeps apart the runs that an act may take a part of and no act
may bind; here one list has both (`madeNext`). -/
structure ActKept (S : State σ) (made : List String) (act : Act σ) : Prop where
  binds : ∀ x, act.binds? = some x → ((S.tyOf (S.canon x)).bind σ.referent).isSome = true → S.canon x ∈ made
  divides : ∀ x, x ∈ act.divides → ((S.tyOf (S.canon x)).bind σ.referent).isSome = true →
    S.holdersOf x ≠ [] ∨ S.canon x ∈ made
  whole : S.bindsWhole act = true

theorem sliceAt_valid {S : State σ} {a : ArrivalAt σ} {u : SValuation} {name ref lo hi : String} {mode : RangeMode}
    {t : σ.Ty} {e : Term} (h : sliceAt σ S u a name ref mode lo hi t e = true) : referenceValid S a u ref = true := by
  unfold sliceAt at h
  dsimp only at h
  split at h
  · simp only [Bool.and_eq_true] at h
    exact h.1.1.1
  · cases h

/-- What an act takes a part or a run of is settled. -/
theorem divided (laws : StateLaws σ) {S : State σ} (wS : S.WellFormed = true) {made : List String} {act : Act σ}
    (kept : ActKept S made act) {u : SValuation} {a : ArrivalAt σ} (cover : CoversUnder σ S a u)
    {A : Place → σ.Ty → Prop} (al : Alive σ S u a A) (tracked : ∀ x ∈ made, Tracked σ S u a.store A x) {ref : String}
    (divides : ref ∈ act.divides) (valid : S.holdersOf ref ≠ [] → heldReferenceValid S a u ref = true) :
    Tracked σ S u a.store A (S.canon ref) := by
  intro h t ty content typed refers known
  rcases kept.divides ref divides (by rw [typed, Option.bind_some, refers]; rfl) with held | mem
  · exact tracked_ref laws wS cover al (valid held) held h t ty content typed refers known
  · exact tracked _ mem h t ty content typed refers known

theorem ActKept.putsWith {S : State σ} {made : List String} {root x ver : String} {place : SPath}
    (kept : ActKept S made (.write root place (.value x) ver)) {tr : String → Prop} (tracked : ∀ y ∈ made, tr y)
    {t : σ.Ty} (typed : S.tyOf (S.canon x) = some t) (refers : (σ.referent t).isSome = true) :
    PutsWith S tr root place x := by
  have isRef : ((S.tyOf (S.canon x)).bind σ.referent).isSome = true := by rw [typed]; exact refers
  have whole : (((S.tyOf (S.canon x)).bind σ.referent).isNone ||
      place.isEmpty && ((S.formal? root).isNone && (referentBinding root).isNone) &&
        (S.targetsOf S.nodes.length x).all (·.root != root)) = true := kept.whole
  have whole := (Bool.or_eq_true_iff.1 whole).resolve_left fun no => by
    rw [Option.isNone_iff_eq_none.1 no] at isRef
    cases isRef
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at whole
  exact ⟨List.isEmpty_iff.1 whole.1.1, Option.isNone_iff_eq_none.1 whole.1.2.1,
    Option.isNone_iff_eq_none.1 whole.1.2.2,
    fun t mem => bne_iff_ne.1 (List.all_eq_true.1 whole.2 t mem), tracked _ (kept.binds x rfl isRef)⟩

theorem ActKept.puts {S : State σ} {made : List String} {root x ver : String} {place : SPath}
    (kept : ActKept S made (.write root place (.value x) ver)) {u : SValuation} {s : Store}
    {A : Place → σ.Ty → Prop} (tracked : ∀ y ∈ made, Tracked σ S u s A y)
    {t : σ.Ty} (typed : S.tyOf (S.canon x) = some t) (refers : (σ.referent t).isSome = true) :
    Puts σ S u s A root place x := kept.putsWith tracked typed refers

/-- An act leaves the references it does not end settled, and settles the one it makes. -/
theorem act_alive (laws : StateLaws σ) {S : State σ} (wS : S.WellFormed = true) {made : List String} {act : Act σ}
    (formed : act.formedIn S = true) (coded : Coded S act) (kept : ActKept S made act) {u w : SValuation}
    {a b : ArrivalAt σ} (cover : CoversUnder σ S a u) {A : Place → σ.Ty → Prop} (al : Alive σ S u a A)
    (tracked : ∀ x ∈ made, Tracked σ S u a.store A x) (there : ∀ x ∈ made, Present σ S u x)
    (taken : ActTaken σ S u a b act) (output : ActOutput S act u w)
    (coverT : CoversUnder σ (S.perform act) b w) : ∃ B, After σ S u a A act w b B ∧
      StaysBeside (Tracked σ) S u a A act w b B ∧ ∀ name, act.makesReference? = some name → Follows σ (S.perform act) w b.store B ((S.perform act).canon name) := by
  have wf := wellFormed_iff.1 wS
  have none_ : ∀ {act : Act σ} {b : ArrivalAt σ}, act.makesReference? = none → act.consumes? = none →
      (∃ B, After σ S u a A act w b B) → ∃ B, After σ S u a A act w b B ∧
        StaysBeside (Tracked σ) S u a A act w b B ∧ ∀ name, act.makesReference? = some name →
          Follows σ (S.perform act) w b.store B ((S.perform act).canon name) := by
    intro act b no keeps ⟨B, after⟩
    refine ⟨B, after, .of_none keeps, fun name some_ => ?_⟩
    rw [no] at some_
    cases some_
  have one : ∀ {act : Act σ} {name : String}, act.makesReference? = some name → act.formedIn S = true →
      act.quiet = true → act.consumes? = none → ActTaken σ S u a b act → ActOutput S act u w → CoversUnder σ (S.perform act) b w →
      Follows σ (S.perform act) w a.store (Reached σ a.store A) ((S.perform act).canon name) →
      ∃ B, After σ S u a A act w b B ∧ StaysBeside (Tracked σ) S u a A act w b B ∧
        ∀ name, act.makesReference? = some name →
          Follows σ (S.perform act) w b.store B ((S.perform act).canon name) := by
    intro act name makes formed quiet keeps taken output coverT follows
    refine ⟨_, alive_quiet laws wS formed quiet cover al taken output coverT, .of_none keeps, fun name' makes' => ?_⟩
    obtain rfl := Option.some.inj (makes.symm.trans makes')
    rw [quiet_same quiet taken]
    exact follows
  cases act with
  | write root place wk ver =>
    obtain ⟨B, after, stays⟩ := alive_write laws wS formed coded.1 (fun eq => (coded.2 eq).2) cover al taken output coverT
      fun x t eq typed refers => by
        subst eq
        exact kept.puts tracked typed refers
    exact ⟨B, after, stays, fun _ eq => nomatch eq⟩
  | through ref place wk ver => exact none_ rfl rfl (alive_through laws wS formed coded.1 cover al taken output coverT)
  | declare x root y ver =>
    exact none_ rfl rfl (alive_declare laws wS formed cover al taken output coverT
      (fun t typed refers => tracked _ (kept.binds y rfl (by rw [typed]; exact refers)))
      (fun t typed refers => there _ (kept.binds y rfl (by rw [typed]; exact refers)) t typed refers) coded).1
  | atomic root ver ty site => exact none_ rfl rfl (alive_atomic laws wS formed cover al taken output coverT).1
  | leave root =>
    exact none_ rfl rfl (alive_leave wS formed coded cover al taken output coverT
      (perform_addsWF laws wf _ formed).2.wellFormed)
  | constant name c => exact coded.elim
  | entries => exact coded.elim
  | read name root path =>
    exact one rfl formed rfl rfl taken output coverT (named_read laws wS formed cover al taken output coverT)
  | form name root path t extent =>
    exact one rfl formed rfl rfl taken output coverT (named_form laws wS formed cover al taken output coverT).1
  | refPart name ref path t =>
    exact one rfl formed rfl rfl taken output coverT (named_refPart laws wS formed coded cover taken output coverT
      (divided laws wS kept cover al tracked List.mem_cons_self fun held => referenceValid_held taken.2.2.1 held)).1
  | slice name len ref mode lo hi t e =>
    exact one rfl formed rfl rfl taken output coverT (named_slice laws wS formed cover taken output coverT
      (divided laws wS kept cover al tracked List.mem_cons_self fun held => referenceValid_held (sliceAt_valid taken.2.2.1) held))
  | formRange name len root path t sel e =>
    refine one rfl formed rfl rfl taken output coverT (named_formRange laws wS formed cover al taken output coverT
      fun mode lo hi ref eq => ?_)
    subst eq
    refine divided laws wS kept cover al tracked List.mem_cons_self fun held => ?_
    have same : S.canon (S.canon ref) = S.canon ref := by
      simp only [Act.formedIn, Bool.and_eq_true] at formed
      have has : S.readsVal ref = true := by
        have ops := formed.1.1.2
        exact List.all_eq_true.1 ops ref (List.mem_append_right _ List.mem_cons_self)
      exact canon_of_has wS (has_of_isVal has)
    exact rangeAt_parent taken.2.2.1 rfl same held
  | _ => exact none_ rfl rfl ⟨_, alive_quiet laws wS formed rfl cover al taken output coverT⟩

/-! ## The acts of an edge -/

/-- The references made that the next act of an edge finds: what it may bind and the runs
it may take a part of (`State.nextMade`, `State.nextRuns`), in one list. One that a
consumption leaves beside it keeps its target, whichever of the two lists it. -/
def madeNext (S : State σ) (made : List String) (act : Act σ) : List String :=
  match act.consumes? with
  | some root => made.filter (S.beside root)
  | none => S.nextMade made act

theorem mem_madeNext {S : State σ} {made : List String} {act : Act σ} {x : String} (mem : x ∈ madeNext S made act) :
    (x ∈ made ∧ BesideMoved S act x) ∨ act.mayEnd = false ∧
      ((∃ name, act.makesReference? = some name ∧ (S.perform act).canon name = x) ∨ x ∈ made) := by
  unfold madeNext at mem
  split at mem
  · next root is =>
    obtain ⟨ver, eq⟩ := Act.consumes_write is
    obtain ⟨old, beside⟩ := List.mem_filter.1 mem
    exact .inl ⟨old, root, ver, eq, beside⟩
  · unfold State.nextMade at mem
    split at mem
    · cases mem
    · next quiet =>
      refine .inr ⟨Bool.eq_false_iff.2 quiet, ?_⟩
      rcases List.mem_append.1 mem with new | old
      · obtain ⟨name, is, same⟩ := Option.map_eq_some_iff.1 (Option.mem_toList.1 new)
        exact .inl ⟨name, is, same⟩
      · exact .inr old

/-- What acceptance lists after an act is among what is followed, where that was so before it. -/
theorem listed_next {S : State σ} {act : Act σ} {made all : List String} {runs : List (String × String)}
    (bound : ∀ x ∈ made, x ∈ all) (formed : ∀ x ∈ runs, x.1 ∈ all) :
    (∀ x ∈ S.nextMade made act, x ∈ madeNext S all act) ∧ ∀ x ∈ S.nextRuns runs act, x.1 ∈ madeNext S all act := by
  cases is : act.consumes? with
  | some root =>
    obtain ⟨ver, rfl⟩ := Act.consumes_write is
    refine ⟨fun x mem => (List.not_mem_nil (show x ∈ ([] : List String) from mem)).elim, fun x mem => ?_⟩
    have mem : x ∈ runs.filter fun x => x.2 != root && S.beside root x.1 := mem
    obtain ⟨old, keep⟩ := List.mem_filter.1 mem
    exact List.mem_filter.2 ⟨formed x old, (Bool.and_eq_true_iff.1 keep).2⟩
  | none =>
    unfold madeNext State.nextRuns State.nextMade
    rw [is]
    dsimp only
    split
    · exact ⟨fun _ mem => (List.not_mem_nil mem).elim, fun _ mem => (List.not_mem_nil mem).elim⟩
    · refine ⟨fun x mem => List.mem_append.2 ((List.mem_append.1 mem).imp_right (bound x)), fun x mem => ?_⟩
      rcases List.mem_append.1 mem with new | old
      · obtain ⟨y, own, rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_toList.1 new)
        obtain ⟨_, _, _, _, _, rfl, _⟩ := State.ownRun_formed own
        exact List.mem_append.2 (.inl List.mem_cons_self)
      · exact List.mem_append.2 (.inr (formed x old))

/-- What acceptance asks of the first of some acts, with what it lists taken together. -/
theorem kept_first {S : State σ} {act : Act σ} {acts : List (Act σ)} {made all : List String}
    {runs : List (String × String)} (kept : S.temporariesKept made (act :: acts) runs = true)
    (bound : ∀ x ∈ made, x ∈ all) (formed : ∀ x ∈ runs, x.1 ∈ all) : ActKept S all act ∧ S.edgeAct act = true ∧
      (S.perform act).temporariesKept (S.nextMade made act) acts (S.nextRuns runs act) = true := by
  simp only [State.temporariesKept, Bool.and_eq_true] at kept
  obtain ⟨⟨⟨binds, divides⟩, whole, edge⟩, rest⟩ := kept
  refine ⟨⟨fun x eq refers => ?_, fun x eq refers => ?_, whole⟩, edge, rest⟩
  · rw [eq] at binds
    have one : (!((S.tyOf (S.canon x)).bind σ.referent).isSome || made.contains (S.canon x)) = true := binds
    rw [refers] at one
    exact bound _ (List.contains_iff_mem.1 one)
  · have parent := List.all_eq_true.1 divides x eq
    have one : (!((S.tyOf (S.canon x)).bind σ.referent).isSome || !(S.holdersOf x).isEmpty ||
        made.contains (S.canon x) || runs.any (·.1 == S.canon x)) = true := parent
    rw [refers] at one
    have one : (!(S.holdersOf x).isEmpty || made.contains (S.canon x) || runs.any (·.1 == S.canon x)) = true := one
    rcases Bool.or_eq_true_iff.1 one with one | run
    · rcases Bool.or_eq_true_iff.1 one with one | one
      · refine .inl fun nil => ?_
        rw [nil] at one
        exact Bool.false_ne_true one
      · exact .inr (bound _ (List.contains_iff_mem.1 one))
    · obtain ⟨y, mem, same⟩ := List.any_eq_true.1 run
      have same : y.1 = S.canon x := beq_iff_eq.1 same
      rw [← same]
      exact .inr (formed y mem)

def madeAfter : State σ → List String → List (Act σ) → List String
  | _, made, [] => made
  | S, made, act :: acts => madeAfter (S.perform act) (madeNext S made act) acts

/-- What the code says of each act of an edge. -/
def ActsKeptWith (part : State σ → String → SPath → Prop) : State σ → List String → List (Act σ) → Prop
  | _, _, [] => True
  | S, made, act :: acts => act.formedIn S = true ∧ CodedWith part S act ∧ ActKept S made act ∧
      ActsKeptWith part (S.perform act) (madeNext S made act) acts

abbrev ActsKept (S : State σ) := ActsKeptWith PartOrdinary S

theorem actsKept_append {part : State σ → String → SPath → Prop} : ∀ {xs ys : List (Act σ)} {S : State σ} {made : List String}, ActsKeptWith part S made (xs ++ ys) →
    ActsKeptWith part S made xs ∧ ActsKeptWith part (S.applyAll xs) (madeAfter S made xs) ys
  | [], _, _, _, h => ⟨trivial, h⟩
  | _ :: xs, _, _, _, ⟨formed, coded, kept, rest⟩ =>
    ⟨⟨formed, coded, kept, (actsKept_append (xs := xs) rest).1⟩, (actsKept_append (xs := xs) rest).2⟩

/-- The arrival is one whose references are settled, those of the names `made` too. -/
def LastsWith (tr : Tracking σ) (S : State σ) (v : SValuation) (a : ArrivalAt σ) (made : List String) : Prop :=
  ∃ A, AliveWith σ S v a A (tr S v a.store A) ∧
    ∀ x ∈ made, (S.has x = true ∧ Present σ S v x) ∧ tr S v a.store A x

abbrev Lasts (σ : StateSetting) := LastsWith (Tracked σ)

theorem ends_supply {S : State σ} {v : SValuation} {batch : List (String × Option Held)}
    (fresh : ∀ n ∈ S.nodes, batch.lookup n.name = none) (a : ArrivalAt σ) (act : Act σ) :
    act.ends S (v.supply batch) a = act.ends S v a := by
  have same := evalAll_supply v S batch fresh
  cases act with
  | write root place w ver =>
    simp only [Act.ends, placeUnder, placeAtPath, rangeAddress, same] <;> rfl
  | through ref place w ver =>
    have resolved := Writes.throughPlace_val (u := v.supply batch) (v := v) rfl rfl same
    simp only [Act.ends, resolved, same] <;> rfl
  | _ => rfl

/-- An act that may not end a reference ends none. -/
theorem ends_none {S : State σ} {v : SValuation} {a : ArrivalAt σ} {act : Act σ} (h : act.mayEnd = false) :
    act.ends S v a = none := by
  cases act <;> first | rfl | cases h

/-- What a step of an edge gives of each valuation the arrival after it admits. -/
theorem act_follows (laws : StateLaws σ) {S : State σ} (wS : S.WellFormed = true) {made : List String} {act : Act σ}
    (formed : act.formedIn S = true) (coded : Coded S act) (kept : ActKept S made act) {a b : ArrivalAt σ}
    {prior : SValuation → Prop} {w : SValuation} (from_ : FromAct S act a b prior w)
    (coverT : CoversUnder σ (S.perform act) b w) : ∃ v, prior v ∧ CoversUnder σ S a v ∧
      (∀ x, S.has x = true → contentIn (evalAll σ w (S.perform act)) x = contentIn (evalAll σ v S) x) ∧
      ∀ A, Alive σ S v a A → (∀ x ∈ made, Follows σ S v a.store A x) → ∃ B, Alive σ (S.perform act) w b B ∧
        (∀ x, ((∀ h, contentIn (evalAll σ v S) x = some h → ∀ ev, act.ends S v a = some ev →
          h.endedBy ev = false) ∨ BesideMoved S act x) → Follows σ S v a.store A x → Follows σ (S.perform act) w b.store B x) ∧
        (∀ name, act.makesReference? = some name → Follows σ (S.perform act) w b.store B ((S.perform act).canon name)) ∧
        (act.givesReference = true → ∀ x, S.has x = false → (S.perform act).has x = true →
          Tracked σ (S.perform act) w b.store B x) := by
  obtain ⟨v, batch, holds, cover, fresh, taken, output⟩ := from_
  have contents := evalAll_supply v S batch fresh
  have keeps : KeepsInputs S v (v.supply batch) := fun n _ => by rw [contents]
  have cover' := coversUnder_supply batch fresh cover
  obtain ⟨adds, wT⟩ := perform_addsWF laws (wellFormed_iff.1 wS) act formed
  refine ⟨v, holds, cover, fun x has => ?_, fun A al follows => ?_⟩
  · rw [content_kept wS wT.wellFormed adds.nodes output.1 has, contents]
  · have move := fun x has was => (carried_same wS wS (fun _ h => h) rfl (fun _ => rfl) keeps rfl rfl a A).tracked x has
      (fun _ _ => trivial) was
    have al' := alive_same wS wS (fun _ h => h) rfl (fun _ => rfl) keeps rfl rfl cover al
    have tracked : ∀ x ∈ made, Tracked σ S (v.supply batch) a.store A x := fun x mem =>
      move x (follows x mem).1.1 (follows x mem).2
    have there : ∀ x ∈ made, Present σ S (v.supply batch) x := fun x mem =>
      present_move wS wS (fun _ h => h) keeps (follows x mem).1.1 (follows x mem).1.2
    obtain ⟨B, after, stays, makes⟩ := act_alive laws wS formed coded kept cover' al' tracked there taken output coverT
    refine ⟨B, after.1, fun x how was => ⟨⟨adds.kept.has was.1.1,
        present_move wS wT.wellFormed adds.nodes (fun n mem => (keeps n mem).trans (output.1 n mem)) was.1.1 was.1.2⟩,
      how.elim (fun spared => after.2 x was.1.1 (fun h content ev ends => ?_) (move x was.1.1 was.2))
        fun beside => stays x was.1.1 beside (move x was.1.1 was.2)⟩, makes, fun gives x old new => ?_⟩
    · rw [contents] at content
      rw [ends_supply fresh] at ends
      exact spared h content ev ends
    · exact new_tracked laws wS formed gives cover' al' taken output (fun name eq => (makes name eq).2) old new

theorem next_follows {S : State σ} {made : List String} {act : Act σ} {v w : SValuation} {a b : ArrivalAt σ}
    {A B : Place → σ.Ty → Prop} (follows : ∀ x ∈ made, Follows σ S v a.store A x)
    (stay : ∀ x, ((∀ h, contentIn (evalAll σ v S) x = some h → ∀ ev, act.ends S v a = some ev →
      h.endedBy ev = false) ∨ BesideMoved S act x) → Follows σ S v a.store A x → Follows σ (S.perform act) w b.store B x)
    (makes : ∀ name, act.makesReference? = some name →
      Follows σ (S.perform act) w b.store B ((S.perform act).canon name)) :
    ∀ x ∈ madeNext S made act, Follows σ (S.perform act) w b.store B x := by
  intro x mem
  rcases mem_madeNext mem with ⟨old, beside⟩ | ⟨quiet, ⟨name, eq, rfl⟩ | old⟩
  · exact stay x (.inr beside) (follows x old)
  · exact makes name eq
  · refine stay x (.inl fun _ _ ev ends => ?_) (follows x old)
    rw [ends_none quiet] at ends
    cases ends

/-- One obligation for the act reached after a particular prefix. -/
def StepAt (P : State σ → SValuation → ArrivalAt σ → List String → Prop)
    (S : State σ) (act : Act σ) : Prop :=
  ∀ made, S.WellFormed = true → act.formedIn S = true → Coded S act → ActKept S made act →
    ∀ a b v w, CoversUnder σ S a v → Lasts σ S v a made → P S v a made →
      FromAct S act a b (fun u => u = v) w → CoversUnder σ (S.perform act) b w →
      P (S.perform act) w b (madeNext S made act)

/-- A name is new, or its value survives the event on every compatible
predecessor of this valuation. Unlike madeNext, this tests the event
of any act that may end some other reference. -/
def savedNext (S : State σ) (saved : SValuation → String → Held → Prop) (act : Act σ)
    (w : SValuation) (x : String) (h : Held) : Prop :=
  (act.givesReference = true ∧ S.has x = false ∧ (S.perform act).has x = true) ∨
  (S.has x = true ∧ ∀ v a b, FromAct S act a b (fun u => u = v) w →
    CoversUnder σ (S.perform act) b w → saved v x h ∧
      ∀ ev, act.ends S v a = some ev → h.endedBy ev = false)

def savedAfter : State σ → (SValuation → String → Held → Prop) → List (Act σ) →
    SValuation → String → Held → Prop
  | _, saved, [] => saved
  | S, saved, act :: acts => savedAfter (S.perform act) (savedNext S saved act) acts

def Carrying (S : State σ) (v : SValuation) (a : ArrivalAt σ) (made : List String)
    (saved : SValuation → String → Held → Prop) : Prop :=
  ∃ A, Alive σ S v a A ∧ (∀ x ∈ made, Follows σ S v a.store A x) ∧
    ∀ x h, saved v x h → contentIn (evalAll σ v S) x = some h → Follows σ S v a.store A x

/-- Carry a property of the bindings and temporaries alongside selection.
Both conclusions use the same incoming valuation, even at a join. -/
theorem acts_carry (laws : StateLaws σ) (P : State σ → SValuation → ArrivalAt σ → List String → Prop)
    {S : State σ} {acts : List (Act σ)} {a b : ArrivalAt σ}
    {prior out : SValuation → Prop} (taken : ActsTaken σ S acts a b prior out) {made : List String}
    (wS : S.WellFormed = true) (ok : ActsKept S made acts)
    (stepP : ∀ pre act post, acts = pre ++ act :: post → StepAt P (S.applyAll pre) act)
    (saved : SValuation → String → Held → Prop)
    (here : ∀ v, prior v → CoversUnder σ S a v → Carrying S v a made saved ∧ P S v a made) :
    ∀ w, out w → CoversUnder σ (S.applyAll acts) b w →
      Carrying (S.applyAll acts) w b (madeAfter S made acts) (savedAfter S saved acts) ∧
      P (S.applyAll acts) w b (madeAfter S made acts) := by
  induction acts generalizing S a prior made saved with
  | nil => cases taken; exact here
  | cons act acts ih =>
    obtain ⟨a', _, origin, rest⟩ := FormsProof.taken_cons taken
    obtain ⟨formed, coded, kept, ok⟩ := ok
    refine ih (saved := savedNext S saved act) rest
      (perform_addsWF laws (wellFormed_iff.1 wS) act formed).2.wellFormed ok ?_ fun w from_ coverT => ?_
    · intro pre x post eq
      exact stepP (act :: pre) x post (congrArg (List.cons act) eq)
    obtain ⟨v, batch, holds, cover, more⟩ := origin w from_
    have one : FromAct S act a a' (fun u => u = v) w := ⟨v, batch, rfl, cover, more⟩
    obtain ⟨⟨A, al, follows, extra⟩, prop⟩ := here v holds cover
    refine ⟨?_, stepP [] act acts rfl made wS formed coded kept a a' v w cover ⟨A, al, follows⟩ prop one coverT⟩
    obtain ⟨u, same, _, contents, step⟩ := act_follows laws wS formed coded kept one coverT
    change u = v at same
    subst u
    obtain ⟨B, alT, stay, makes, fresh⟩ := step A al follows
    refine ⟨B, alT, next_follows follows stay makes, ?_⟩
    intro x h savedHere content
    rcases savedHere with ⟨gives, old, new⟩ | ⟨has, before⟩
    · exact ⟨⟨new, fun _ _ _ _ => by rw [content]; rfl⟩, fresh gives x old new⟩
    obtain ⟨was, spared⟩ := before v a a' one coverT
    have earlier := (contents x has).symm.trans content
    refine stay x (.inl fun g eq ev ends => ?_) (extra x h was earlier)
    obtain rfl := Option.some.inj (earlier.symm.trans eq)
    exact spared ev ends

/-- Carry a property of the bindings and temporaries alongside selection.
Both conclusions use the same incoming valuation, even at a join. -/
theorem acts_with (laws : StateLaws σ) (P : State σ → SValuation → ArrivalAt σ → List String → Prop)
    {S : State σ} {acts : List (Act σ)} {a b : ArrivalAt σ}
    {prior out : SValuation → Prop} (taken : ActsTaken σ S acts a b prior out) {made : List String}
    (wS : S.WellFormed = true) (ok : ActsKept S made acts)
    (stepP : ∀ pre act post, acts = pre ++ act :: post → StepAt P (S.applyAll pre) act)
    (here : ∀ v, prior v → CoversUnder σ S a v → Lasts σ S v a made ∧ P S v a made) :
    ∀ w, out w → CoversUnder σ (S.applyAll acts) b w →
      Lasts σ (S.applyAll acts) w b (madeAfter S made acts) ∧ P (S.applyAll acts) w b (madeAfter S made acts) := by
  intro w hw cw
  obtain ⟨⟨A, al, follows, _⟩, prop⟩ := acts_carry laws P taken wS ok stepP
    (fun _ _ _ => False) (fun v hv cv => by
      obtain ⟨⟨A, al, follows⟩, prop⟩ := here v hv cv
      exact ⟨⟨A, al, follows, fun _ _ no => no.elim⟩, prop⟩) w hw cw
  exact ⟨⟨A, al, follows⟩, prop⟩

/-- Along the acts of an edge every reference that is not ended keeps its target, and those
the acts make have one. -/
theorem acts_alive (laws : StateLaws σ) {S : State σ} {acts : List (Act σ)} {a b : ArrivalAt σ}
    {prior out : SValuation → Prop} (taken : ActsTaken σ S acts a b prior out) {made : List String}
    (wS : S.WellFormed = true) (ok : ActsKept S made acts)
    (here : ∀ v, prior v → CoversUnder σ S a v → Lasts σ S v a made) :
    ∀ w, out w → CoversUnder σ (S.applyAll acts) b w → Lasts σ (S.applyAll acts) w b (madeAfter S made acts) := by
  intro w hw cov
  exact (acts_with laws (fun _ _ _ _ => True) taken wS ok (by intro _ _ _ _; unfold StepAt; intros; trivial)
    (fun v hv cv => ⟨here v hv cv, trivial⟩) w hw cov).1

/-- A reference keeps its target along acts that do not end it. -/
theorem spared_alive (laws : StateLaws σ) {h : Held} {S : State σ} {acts : List (Act σ)} {a b : ArrivalAt σ}
    {prior out : SValuation → Prop} (taken : TakenSparing h S acts a b prior out) {made : List String} {x : String}
    (wS : S.WellFormed = true) (ok : ActsKept S made acts) (has : S.has x = true)
    (here : ∀ v, prior v → CoversUnder σ S a v → contentIn (evalAll σ v S) x = some h →
      ∃ A, Alive σ S v a A ∧ (∀ y ∈ made, Follows σ S v a.store A y) ∧ Tracked σ S v a.store A x) :
    ∀ w, out w → CoversUnder σ (S.applyAll acts) b w → contentIn (evalAll σ w (S.applyAll acts)) x = some h →
      ∃ A, Alive σ (S.applyAll acts) w b A ∧ Tracked σ (S.applyAll acts) w b.store A x := by
  induction taken generalizing made with
  | nil =>
    intro w holds cover content
    obtain ⟨A, al, _, one⟩ := here w holds cover content
    exact ⟨A, al, one⟩
  | cons S act acts a a' b prior mid out spares step _ ih =>
    obtain ⟨formed, coded, kept, ok⟩ := ok
    obtain ⟨adds, wT⟩ := perform_addsWF laws (wellFormed_iff.1 wS) act formed
    refine ih wT.wellFormed ok (adds.kept.has has) fun w from_ coverT content => ?_
    have from_ : FromAct S act a a' prior w := FormsProof.from_one step w from_
    obtain ⟨v, holds, cover, contents, step⟩ := act_follows laws wS formed coded kept from_ coverT
    have contentS := (contents x has).symm.trans content
    obtain ⟨A, al, follows, one⟩ := here v holds cover contentS
    obtain ⟨B, alT, stay, makes, _⟩ := step A al follows
    refine ⟨B, alT, next_follows follows stay makes, (stay x (.inl fun g is ev ends => ?_)
      ⟨⟨has, fun _ _ _ _ => by rw [contentS]; rfl⟩, one⟩).2⟩
    obtain rfl := Option.some.inj (contentS.symm.trans is)
    exact spares v holds cover ev ends

theorem kept_wf (laws : StateLaws σ) {xs : List (Act σ)} {S : State σ} {made : List String}
    (wf : S.WellFormed = true) {part : State σ → String → SPath → Prop} (ok : ActsKeptWith part S made xs) : (S.applyAll xs).WellFormed = true := by
  induction xs generalizing S made with
  | nil => exact wf
  | cons act xs ih => exact ih (perform_addsWF laws (wellFormed_iff.1 wf) act ok.1).2.wellFormed ok.2.2.2

/-- A reference that is live after some acts of an edge selects one target there. -/
theorem live_tracked (laws : StateLaws σ) {S : State σ} (wS : S.WellFormed = true) {acts : List (Act σ)}
    {a0 a : ArrivalAt σ} {inputs out : SValuation → Prop} {made : List String} (ok : ActsKept S made acts)
    (start : ∀ v, inputs v → CoversUnder σ S a0 v → Lasts σ S v a0 made)
    (taken : ActsTaken σ S acts a0 a inputs out) {v : SValuation} (holds : out v)
    (cover : CoversUnder σ (S.applyAll acts) a v) {ref : String} (live : LiveReference S a0 inputs acts a out v ref) :
    ∃ A, Alive σ (S.applyAll acts) v a A ∧ Tracked σ (S.applyAll acts) v a.store A ((S.applyAll acts).canon ref) := by
  cases live with
  | held acts a out v ref valid held =>
    obtain ⟨A, al, _⟩ := acts_alive laws taken wS ok start v holds cover
    exact ⟨A, al, tracked_ref laws (kept_wf laws wS ok) cover al valid held⟩
  | made before since act b c a there after out v ref h first one gives old new _ content sparing =>
    obtain ⟨okBefore, formed, coded, kept, okSince⟩ := actsKept_append ok
    have wB := kept_wf laws wS okBefore
    have split : S.applyAll (before ++ act :: since) = ((S.applyAll before).perform act).applyAll since :=
      List.foldl_append
    rw [split] at cover content old new ⊢
    refine spared_alive laws sparing (perform_addsWF laws (wellFormed_iff.1 wB) act formed).2.wellFormed okSince new
      (fun w from_ coverT _ => ?_) v holds cover content
    have from_ : FromAct (S.applyAll before) act b c there w := FormsProof.from_one one w from_
    obtain ⟨u, holdsU, coverU, _, step⟩ := act_follows laws wB formed coded kept from_ coverT
    obtain ⟨A, al, follows⟩ := acts_alive laws first wS okBefore start u holdsU coverU
    obtain ⟨B, alT, stay, makes, others⟩ := step A al follows
    exact ⟨B, alT, next_follows follows stay makes, others gives _ old new⟩

/-- The live-reference clause of selection after any prefix of a formed edge. -/
theorem live_selected (laws : StateLaws σ) {S : State σ} (wS : S.WellFormed = true) {acts : List (Act σ)}
    {a0 a : ArrivalAt σ} {inputs out : SValuation → Prop} {made : List String} (ok : ActsKept S made acts)
    (start : ∀ v, inputs v → CoversUnder σ S a0 v → Lasts σ S v a0 made)
    (taken : ActsTaken σ S acts a0 a inputs out) {v : SValuation} (holds : out v)
    (cover : CoversUnder σ (S.applyAll acts) a v) {ref : String} {h : Held} {tr ty : σ.Ty}
    (content : contentIn (evalAll σ v (S.applyAll acts)) ((S.applyAll acts).canon ref) = some h)
    (typed : (S.applyAll acts).tyOf ((S.applyAll acts).canon ref) = some tr) (refers : σ.referent tr = some ty)
    (known : (S.applyAll acts).placesKnown ref = true) (live : LiveReference S a0 inputs acts a out v ref) :
    SelectedSource σ (S.applyAll acts) v a.store ref h ty := by
  obtain ⟨_, _, tracked⟩ := live_tracked laws wS ok start taken holds cover live
  have canon := canon_of_has (kept_wf laws wS ok) (has_of_tyOf typed)
  obtain ⟨tg, only, settled⟩ := tracked_name canon tracked content typed refers known
  exact ⟨tg, only, settled.at_⟩

/-- The second and third clauses of `SelectsReferences`. A passed run has no first index
from its projected root. Other targets carry that root's projection. -/
theorem Tracked.selected {st : State σ} {v : SValuation} {s : Store} {A : Place → σ.Ty → Prop}
    {ver : String} (tracked : Tracked σ st v s A ver) {h : Held} {t ty : σ.Ty}
    (content : contentIn (evalAll σ v st) ver = some h) (typed : st.tyOf ver = some t)
    (refers : σ.referent t = some ty) (known : st.placesKnown ver = true) :
    SelectedSource σ st v s ver h ty ∧ RunInSlots σ st v ver h := by
  obtain ⟨tg, only, settled⟩ := tracked h t ty content typed refers known
  refine ⟨⟨tg, only, settled.at_⟩, ?_⟩
  intro b es ks eq target mem q hq
  rw [only, List.mem_singleton] at mem
  subst target
  unfold RefTarget.inSlot
  split
  next el r past =>
    rcases settled.fixed.proj with ⟨_, empty, some_⟩ | proj
    · obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 some_
      unfold RefTarget.past RefTarget.start at past
      dsimp only at past
      rw [hc, empty] at past
      cases content' : (some c : Option String).bind (contentIn (evalAll σ v st)) with
      | none => rw [content'] at past; cases past
      | some g => rw [content'] at past; cases g <;> cases past
    · rw [← proj] at past
      rcases (settled.fixed.slots b es ks eq q hq el r past).2 with none_ | slot
      · rw [none_]; rfl
      · rw [slot, Bool.or_true]
  next => rfl

end HeldReferences
end DescribeProof
end Kernel
