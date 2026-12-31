module

public import Whitefoot.DescribeProof.Expressions.RunStops
public import Whitefoot.DescribeProof.Expressions.RunNames
public import Whitefoot.DescribeProof.Expressions.PlaceWalks

/-!
# Where a subscript is past a run (part L8, #2200)

The row stops at a subscript past the elements of a run before it evaluates the rest of
the place. The bound is judged after the last act that gives the run's reference or the
offset its value (`UndefinedBefore`): that is the act that names the offset. A `move`
that then takes the offset's binding changes no value a name has, so the offset holds
the value the row found at that act already (`content_before`).
-/

@[expose] public section


namespace Kernel
namespace DescribeProof

open FormsProof StateProof StateProof.Growing StateProof.ValueActs StateProof.Extend

variable {σ : StateSetting}

/-- The prepared inputs also give the content recorded by a known act.
Every output preserves that content at the recorded value node. -/
private theorem prepare_output {st : State σ} {act : Act σ} {a b : ArrivalAt σ} {prior out : SValuation → Prop}
    (taken : ActsTaken σ st [act] a b prior out) (v : SValuation) (holds : prior v) (covers : CoversUnder σ st a v) :
    ∃ batch : List (String × Option Held), (∀ n ∈ st.nodes, batch.lookup n.name = none) ∧
      ActTaken σ st (v.supply batch) a b act ∧ ∀ w, ActOutput st act (v.supply batch) w → out w := by
  cases taken with
  | cons _ _ _ _ _ _ _ _ here rest =>
    cases rest
    obtain ⟨batch, fresh, one⟩ := here v holds covers
    exact ⟨batch, fresh, one, fun _ output => ⟨v, batch, holds, covers, fresh, one, output⟩⟩
  | known _ _ _ _ _ _ _ y _ _ value here rest =>
    cases rest
    obtain ⟨batch, fresh, one, content⟩ := here v holds covers
    exact ⟨batch, fresh, one, fun _ output =>
      ⟨⟨v, batch, holds, covers, fresh, one, output⟩, (output.2 y value).symm.trans content⟩⟩

/-- What a value a state has holds after acts that place no root, it held before them. -/
theorem content_before (laws : StateLaws σ) {st : State σ} {acts : List (Act σ)} {a b : ArrivalAt σ}
    {prior out : SValuation → Prop} (taken : ActsTaken σ st acts a b prior out) (wf : st.WellFormed = true)
    (formed : st.actsFormed acts = true) (rootless : Formed.Rootless acts) {x : String} {t : σ.Ty}
    (typed : st.tyOf (st.canon x) = some t) {h : Held}
    (value : ∀ w, out w → CoversUnder σ (st.applyAll acts) b w →
      contentIn (evalAll σ w (st.applyAll acts)) ((st.applyAll acts).canon x) = some h) :
    ∀ v, prior v → CoversUnder σ st a v → contentIn (evalAll σ v st) (st.canon x) = some h := by
  induction acts generalizing st a prior with
  | nil => cases taken; exact value
  | cons act acts ih =>
    obtain ⟨a', mid, head, rest⟩ := taken_split [act] taken
    change ActsTaken σ (st.perform act) acts a' b mid out at rest
    intro v holds covers
    simp only [State.actsFormed, Bool.and_eq_true] at formed
    obtain ⟨extends_, wf'⟩ := (transfersExtend σ (fun _ _ => false) laws).2.1 st act wf formed.1
    have one : Formed.Rootless [act] := fun act' mem => by
      rw [List.mem_singleton.1 mem]
      exact rootless act List.mem_cons_self
    have formed1 : st.actsFormed [act] = true := by simp [State.actsFormed, formed.1]
    have typed' : (st.perform act).tyOf ((st.perform act).canon x) = some t := type_kept laws wf formed1 one typed
    have after := ih rest wf' formed.2 (fun act' mem => rootless act' (List.mem_cons_of_mem _ mem)) typed' value
    obtain ⟨batch, fresh, act_, admitted⟩ := prepare_output head v holds covers
    obtain ⟨w, covered, output⟩ := act_covered laws wf formed.1 (coversUnder_supply batch fresh covers) act_
    have final := after w (admitted w output) covered
    obtain ⟨n, found, _⟩ := Extend.node?_of_tyOf typed
    obtain ⟨mem, name⟩ := node?_mem found
    have known : Known st x := RootTypes.known_of_ty typed
    have names : naming act = true := by
      have rootless := rootless act List.mem_cons_self
      revert rootless
      cases act <;> simp [Formed.rooting, naming]
    have canon : (st.perform act).canon x = st.canon x := by
      unfold State.canon
      rw [act_names laws wf formed.1 names known]
    rw [canon, ← name, content_sub w wf wf' extends_.1.1 n mem, ← output.1 n mem,
      StateProof.evalAll_supply v st batch fresh, name] at final
    exact final

/-- The run a place starts in is one of `es` elements at every cut of the acts. -/
def RunsAt (st : State σ) (acts : List (Act σ)) (a : ArrivalAt σ) (held : SValuation → Prop) (es : List Place)
    (base : PathBase) : Prop :=
  ∀ pre rest c out, acts = pre ++ rest → ActsTaken σ st pre a c held out →
    ∀ v, out v → CoversUnder σ (st.applyAll pre) c v → (st.applyAll pre).startsInRun base = true ∧
      runElements (st.applyAll pre) (evalAll σ v (st.applyAll pre)) base = some es

/-- The reference a path goes through is one the state knows. -/
def BaseKnown (st : State σ) : PathBase → Prop
  | .root _ => True
  | .through ref => Known st ref

theorem namesTo_index {p : ActPath} {i : String} {tail : SPath} (path : p.path = .index i :: tail) {st T : State σ}
    (base : BaseKnown st p.base) (keeps : KeepsNames st T) (offset : Known T i) : ∀ n ∈ p.namesTo 1, Known T n := by
  obtain ⟨b, ps⟩ := p
  cases path
  intro n mem
  cases b with
  | root r =>
    have mem : n ∈ [i] := mem
    rw [List.mem_singleton.1 mem]
    exact offset
  | through ref =>
    have mem : n ∈ [ref, i] := mem
    rcases List.mem_cons.1 mem with rfl | mem
    · exact keeps.known base
    · rw [List.mem_singleton.1 mem]
      exact offset

theorem index_named {p : ActPath} {i : String} {tail : SPath} (path : p.path = .index i :: tail) : i ∈ p.namesTo 1 := by
  obtain ⟨b, ps⟩ := p
  cases path
  cases b with
  | root r => exact List.mem_cons_self
  | through ref => exact List.mem_cons_of_mem _ List.mem_cons_self

/-- Where the offset of a place's first subscript is past the elements of the run the
place starts in, the act that uses the place is undefined at the act that names the
offset. -/
theorem offset_past {α : Type} (laws : StateLaws σ)
    {rd : ActReads σ} {name i : String} {fuel : Nat} {o : Tree} {as bs : List (Act σ)}
    (gives : atomActs rd name fuel o = some (as, i)) {st : State σ}
    (wf : st.WellFormed = true) (formed : st.actsFormed (as ++ bs) = true) {a c : ArrivalAt σ}
    {held out : SValuation → Prop} (taken : ActsTaken σ st as a c held out) {t : σ.Ty}
    (type : (st.applyAll as).tyOf ((st.applyAll as).canon i) = some t) {z : Int}
    (value : ∀ v, out v → CoversUnder σ (st.applyAll as) c v →
      contentIn (evalAll σ v (st.applyAll as)) ((st.applyAll as).canon i) = some (.owned (.int 64 false z)) ∧
        typedHeld σ (.owned (.int 64 false z)) t = true) {es : List Place} (past : es.length ≤ z.toNat)
    {target : List ActPath} (some_ : target ≠ []) (paths : ∀ p ∈ target, ∃ tail, p.path = .index i :: tail)
    (bases : ∀ p ∈ target, BaseKnown st p.base) (runs : ∀ p ∈ target, RunsAt st as a held es p.base)
    {leaves : List RowEvent → ArrivalAt σ → Prop} {says : ArrivalAt σ → SValuation → α → Prop} (why : String) :
    WalkTaken st (as ++ bs) a held leaves says target (.stops why) := by
  intro _
  right
  have rootless : Formed.Rootless as := (Formed.walks_rootless rd fuel).atom _ _ _ gives
  obtain ⟨init, last, rest, rfl, main, _⟩ := atom_last gives
  obtain ⟨c1, mid, first, second⟩ := taken_split (init ++ [last]) taken
  rw [FormsProof.actsFormed_append, FormsProof.actsFormed_append, Bool.and_eq_true, Bool.and_eq_true] at formed
  obtain ⟨⟨formed1, formed2⟩, formed3⟩ := formed
  have wf1 := acts_wellFormed laws wf formed1
  have formed0 := formed1
  rw [FormsProof.actsFormed_append, Bool.and_eq_true] at formed0
  have formedLast : last.formedIn (st.applyAll init) = true := by
    simpa [State.actsFormed] using formed0.2
  obtain ⟨t1, typed1⟩ := main_typed laws (acts_wellFormed laws wf formed0.1) main formedLast
  have typed1 : (st.applyAll (init ++ [last])).tyOf ((st.applyAll (init ++ [last])).canon i) = some t1 := by
    rw [State.applyAll_append]
    exact typed1
  have rootless2 : Formed.Rootless rest := fun act mem => rootless act (List.mem_append_right _ mem)
  have same := type_kept laws wf1 formed2 rootless2 typed1
  rw [← State.applyAll_append] at same
  have eq : t1 = t := Option.some.inj (same.symm.trans type)
  rw [eq] at typed1
  rw [State.applyAll_append] at value
  have content := content_before laws second wf1 formed2 rootless2 typed1 fun w o cov => (value w o cov).1
  have offset : Known (st.applyAll (init ++ [last])) i := RootTypes.known_of_ty typed1
  have formedAfter : (st.applyAll (init ++ [last])).actsFormed (rest ++ bs) = true := by
    rw [FormsProof.actsFormed_append, Bool.and_eq_true]
    rw [State.applyAll_append] at formed3
    exact ⟨formed2, formed3⟩
  refine ⟨init ++ [last], rest ++ bs, c1, mid, by simp only [List.append_assoc], first, some_, fun v holds covers act p hp place => ?_⟩
  obtain ⟨tail, path⟩ := paths p hp
  obtain ⟨starts, elements⟩ := runs p hp (init ++ [last]) rest c1 mid rfl first v holds covers
  -- The offset's type is that of the value the row found after the whole atom.
  have typedZ : typedHeld σ (.owned (.int 64 false z)) t = true := by
    obtain ⟨_, w, o, cov⟩ := acts_covered laws second wf1 formed2 ⟨v, holds, covers⟩
    exact (value w o cov).2
  have least := laws.count_words.counts z t (typed_of_typedHeld typedZ)
  refine .inr ⟨p.namesTo 1, ⟨p, i, tail, es, z, place, path, rfl, starts, elements,
    ⟨content v holds covers, t, typed1, typedZ⟩, by omega⟩, ⟨init, last, rfl, ?_⟩, ?_⟩
  · exact List.any_eq_true.2 ⟨i, index_named path, main_gives main⟩
  · intro b hb n hn
    exact not_given laws wf1 formedAfter
      (namesTo_index path (bases p hp) (keepsNames_acts laws _ wf formed1) offset n hn) b hb

/-- Where no value is one the cut allows, all is said of where the walk stops. -/
theorem stops_nowhere {α : Type} {st : State σ} {acts : List (Act σ)} {a : ArrivalAt σ} {held : SValuation → Prop}
    (no : ∀ v, held v → ¬ CoversUnder σ st a v) {target : List ActPath} (some_ : target ≠ [])
    {leaves : List RowEvent → ArrivalAt σ → Prop} {says : ArrivalAt σ → SValuation → α → Prop} (why : String) :
    WalkTaken st acts a held leaves says target (.stops why) :=
  fun _ => .inr ⟨[], acts, a, held, rfl, .nil _ _ _, some_, fun v holds covers => absurd covers (no v holds)⟩

section Walk

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {m : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt} {Q : Type} {E : Prop}
  {K : Walking (R.setting src) Q f.readAct E} {fn : SourceFn} {rd : ActReads (R.setting src)} {q : SPos}
  {written : Tree → Tree}

/-- So a walk that stops at an offset past a run's elements has its acts say so
(`ElementPast`), where the places a later act uses start in that run at each cut of the
offset's acts. -/
theorem element_past (given : OperandPremises env start received m prior s f K fn rd q written)
    {es : List Place} {before acts later : List (Act (R.setting src))} {path : SPath} {st : State (R.setting src)}
    {b0 b : ArrivalAt (R.setting src)} {held0 held : SValuation → Prop} {target : List ActPath}
    (edge : K.Edge (before ++ (acts ++ later)) st b0 held0)
    (some_ : target ≠ []) (paths : ∀ p ∈ target, ∃ more, p.path = path ++ more)
    (bases : ∀ p ∈ target, BaseKnown (st.applyAll before) p.base)
    (runs : ∀ p ∈ target, RunsAt (st.applyAll before) acts b held es p.base) :
    ElementPast rd (TypedAt fn q written) es acts path (st.applyAll before) b held target := by
  intro ak name' fuel'' as bs i tail z c out gives typed split_ is taken value past
  obtain ⟨w, permits, h⟩ := given.premises
  obtain ⟨tree, top, listed⟩ := given.reads
  subst split_
  have edge1 := given.edge edge
  obtain ⟨wf, formed⟩ := edge1.formed h.accepts h.reads h.laws
  rw [FormsProof.actsFormed_append, FormsProof.actsFormed_append _ (as ++ bs), Bool.and_eq_true, Bool.and_eq_true] at formed
  obtain ⟨t, expr, type⟩ := OnEdge.given_after (pre := before) (acts := as) (later := bs ++ later) h.accepts h.reads h.laws
    given.fn_ (by simpa only [List.append_assoc] using edge1) listed typed (exprActs_atom.trans gives)
  refine offset_past h.laws gives
    (acts_wellFormed h.laws wf formed.1) formed.2.1 taken type (fun v holds covers => ?_) past some_ (fun p hp => ?_) bases
    (fun p hp pre rest c out same => runs p hp pre (rest ++ bs) c out (by rw [same, List.append_assoc])) _
  · obtain ⟨content, types⟩ := value v holds covers
    exact ⟨content, types _ expr⟩
  · obtain ⟨more, same⟩ := paths p hp
    exact ⟨tail ++ more, by rw [same, is] <;> rfl⟩

end Walk

end DescribeProof
end Kernel
