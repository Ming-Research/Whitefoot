module

public import Whitefoot.DescribeProof.Expressions.AtomForms
public import Whitefoot.DescribeProof.Expressions.LaterUses

/-!
# The keys of a borrow through a known binding (part L8, #2182)

A reborrow first reads the reference, then walks any offsets and finally forms
a reference. The version and the validity of the binding belong at the read.
The key sets of the parameter come from its entry capture. This lets us
compare them across the offsets even when an offset consumes a value.
-/

@[expose] public section


namespace Kernel
namespace DescribeProof

open FormsProof StateProof StateProof.Growing StateProof.ValueActs StateProof.Extend

namespace BindingKeys

variable {σ : StateSetting}

/-! ## The entry capture across the offsets -/

private theorem rooted_fold {α : Type} {g : State σ → α → State σ} (each : ∀ s x, Rooted s (g s x)) :
    ∀ (xs : List α) (s : State σ), Rooted s (xs.foldl g s)
  | [], s => .refl s
  | x :: xs, s => (each s x).trans (rooted_fold each xs (g s x))

private theorem write_rooted (st : State σ) {act : Act σ} (changes : act.quiet = false)
    (kept : Formed.rooting act = false) : Rooted st (st.perform act) := by
  cases act with
  | write =>
    rw [State.perform, State.write]
    split
    · split
      · exact (addNode_rooted _ _ _ _).trans (setRoot_rooted _ _ _)
      · exact .refl _
    · exact .refl _
  | through =>
    rw [State.perform, State.writeThrough]
    refine rooted_fold (fun s x => ?_) _ _
    obtain ⟨t, i⟩ := x
    dsimp only
    split
    · split
      · exact ((addNode_rooted _ _ _ _).trans (addNode_rooted _ _ _ _)).trans (setRoot_rooted _ _ _)
      · exact .refl _
    · exact .refl _
  | _ => simp [Act.quiet, Formed.rooting] at changes kept

theorem formal_after (laws : StateLaws σ) (r : String) : ∀ {acts : List (Act σ)} {st : State σ},
    st.WellFormed = true → st.actsFormed acts = true → Formed.Rootless acts →
    (st.applyAll acts).formal? r = st.formal? r
  | [], _, _, _, _ => rfl
  | act :: acts, st, wf, formed, roots => by
    simp only [State.actsFormed, Bool.and_eq_true] at formed
    have tail : Formed.Rootless acts := fun x mem => roots x (List.mem_cons_of_mem _ mem)
    have next := (perform_wf transfersExtend laws wf formed.1).2
    refine (formal_after laws r next formed.2 tail).trans ?_
    cases quiet : act.quiet with
    | true => exact (perform_quiet laws (wellFormed_iff.1 wf) act formed.1 quiet).1.formal? r
    | false =>
      have kept := write_rooted st quiet (roots act List.mem_cons_self)
      unfold State.formal?
      rw [kept.known, kept.names]

/-- Where the binding of the parameter is valid, its referent is reached from
what the parameter was passed. -/
theorem source_at {st : State σ} {a : ArrivalAt σ} {r : String} {d : FormalReads}
    (formal : st.formal? r = some d) (valid : formalValid st a r = true) : rootSource st a r = a.capture d := by
  unfold formalValid at valid
  rw [formal] at valid
  cases here : a.place d.parameter with
  | none => simp [here] at valid
  | some p =>
    have live : σ.refValid a.history p.root = true := by simpa [here] using valid
    simp [rootSource, formal, here, live]
    rfl

theorem keys_after (laws : StateLaws σ) {st : State σ} {acts : List (Act σ)} {a b : ArrivalAt σ}
    {held out : SValuation → Prop} (wf : st.WellFormed = true) (formed : st.actsFormed acts = true)
    (roots : Formed.Rootless acts) (taken : ActsTaken σ st acts a b held out)
    (admits : ∃ v, out v ∧ CoversUnder σ (st.applyAll acts) b v) {r : String}
    (before : formalValid st a r = true) (after_ : formalValid (st.applyAll acts) b r = true) :
    rootKeys (st.applyAll acts) b r = rootKeys st a r := by
  have place := places_stay taken roots admits
  have same := formal_after laws r wf formed roots
  unfold rootKeys
  cases formal : st.formal? r with
  | none => simp only [rootSource, same, formal, place]
  | some d =>
    rw [source_at (same.trans formal) after_, source_at formal before]
    unfold ArrivalAt.capture
    rw [place, (acts_back taken admits).2.1]

/-! ## Recovering the stored reference from a taken read -/

/-- A whole read cannot give a content if the binding is empty. This also
covers a read that takes its name from the value the version was given. -/
private theorem stored {st : State σ} (laws : StateLaws σ) (wf : st.WellFormed = true)
    {r name ver : String} (formed : (Act.read name r [] : Act σ).formedIn st = true)
    (own : st.formal? r = none) (version : st.rootVer r = some ver)
    {a b : ArrivalAt σ} {v : SValuation} (covers : CoversUnder σ st a v)
    {p : Place} (place : a.place r = some p) (taken : ActTaken σ st v a b (.read name r [])) :
    ∃ h, a.store.get? p = some h := by
  obtain ⟨q, atq, agrees⟩ := covers.2.2.2.1 (r, ver) (StateProof.mem_of_lookup _ version)
  rw [place] at atq
  cases atq
  unfold RootAgreement at agrees
  rw [own] at agrees
  rw [agrees.1]
  have fresh : st.fresh name = true := by
    simp only [Act.formedIn, Bool.and_eq_true] at formed
    exact formed.1.1
  have eq : st.perform (.read name r []) = st.readVer name ver [] := by
    show st.readPlace name r [] = _
    unfold State.readPlace State.readInto State.projectionOf
    rw [ite_eq_left (versionRead_none [] own), version, own]
    rfl
  obtain ⟨ext, wf'⟩ := perform_wf transfersExtend laws wf formed
  obtain ⟨_, _, _, _, _, value, _⟩ := taken
  rw [eq] at ext wf' value
  obtain ⟨new, free, _⟩ := fresh_parts fresh
  obtain ⟨ty, type⟩ := FormsProof.version_typed wf version
  obtain ⟨n, mem, called, _, _, read⟩ :=
    readVer_found (path := []) (ver := ver) (ty := ty) laws (readable_of_wf wf) new
      (Option.isNone_iff_eq_none.mp free) (by rw [type]; rfl)
  obtain ⟨k, mk, is⟩ := node_of_has (has_of_isVer (root_isVer (wellFormed_iff.1 wf) version))
  have same := content_sub v wf wf' ext.1.1 k mk
  rw [is] at same
  rw [← same]
  rw [← called] at value
  apply Option.isSome_iff_exists.1
  rcases read.whole_cases rfl with direct | ⟨m, hm, named, kind⟩
  · rw [node_content wf' v mem, evalNode_val direct] at value
    unfold nodeContent at value
    rw [direct] at value
    change (Option.filter (fun h => inTypeRange σ h n.ty)
      (contentIn (evalAll σ v (st.readVer name ver [])) ver)).isSome = true at value
    cases h : contentIn (evalAll σ v (st.readVer name ver [])) ver with
    | none => rw [h] at value; cases value
    | some => rfl
  · have alias_ := node_content wf' v hm
    rw [named] at alias_
    rw [alias_]
    unfold evalNode nodeContent
    rw [kind]
    exact value

/-- The first read gives the stored value, still named after the offsets.
The holder is valid if that value is a reference. -/
theorem read_before {st : State σ} (laws : StateLaws σ) (wf : st.WellFormed = true)
    {r name ver : String} {rest : List (Act σ)} (formed : st.actsFormed (.read name r [] :: rest) = true)
    (own : st.formal? r = none) (version : st.rootVer r = some ver) (roots : Formed.Rootless rest)
    {a c : ArrivalAt σ} {held out : SValuation → Prop} {p : Place} (place : a.place r = some p)
    (taken : ActsTaken σ st (.read name r [] :: rest) a c held out)
    {v : SValuation} (holds : out v) (covers : CoversUnder σ (st.applyAll (.read name r [] :: rest)) c v) :
    ∃ h, a.store.get? p = some h ∧ holderValid a r = true ∧
      let t := st.applyAll (.read name r [] :: rest)
      contentIn (evalAll σ v t) (t.canon name) = some h := by
  simp only [State.actsFormed, Bool.and_eq_true] at formed
  cases taken with
  | cons _ _ _ _ b _ _ _ _ tail =>
    obtain ⟨⟨_, ⟨u, batch, _, first, fresh, one, _⟩, _⟩, _⟩ := acts_back tail ⟨v, holds, covers⟩
    obtain ⟨h, here⟩ := stored laws wf formed.1 own version (coversUnder_supply batch fresh first) place one
    obtain ⟨eq, _, _, valid, _⟩ := one
    subst b
    obtain ⟨_, named⟩ := named_after (prior := held) fun w _ covered =>
      whole_named laws wf formed.1 own version covered place here valid
    exact ⟨h, here, valid, rootless_kept laws tail (perform_wf transfersExtend laws wf formed.1).2 formed.2 roots
      (x := name) (h := h) (fun w from_ _ => (named w from_).1) v holds covers⟩
  | known _ _ _ _ b _ _ _ _ _ _ _ tail =>
    obtain ⟨⟨_, ⟨⟨u, batch, _, first, fresh, one, _⟩, _⟩, _⟩, _⟩ := acts_back tail ⟨v, holds, covers⟩
    obtain ⟨h, here⟩ := stored laws wf formed.1 own version (coversUnder_supply batch fresh first) place one
    obtain ⟨eq, _, _, valid, _⟩ := one
    subst b
    obtain ⟨_, named⟩ := named_after (prior := held) fun w _ covered =>
      whole_named laws wf formed.1 own version covered place here valid
    exact ⟨h, here, valid, rootless_kept laws tail (perform_wf transfersExtend laws wf formed.1).2 formed.2 roots
      (x := name) (h := h) (fun w from_ _ => (named w from_.1).1) v holds covers⟩

private theorem reference {st : State σ} {v : SValuation} {ref : String} {h : Held} {a : ArrivalAt σ}
    {t : RefTarget} {path : SPath} {p : Place} (found : throughPlace σ st v a.store ref t path = some p)
    (read : contentIn (evalAll σ v st) (st.canon ref) = some h) : h.targets.isNone = false := by
  unfold throughPlace at found
  obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.1 found
  obtain ⟨x, content, found⟩ := Option.bind_eq_some_iff.1 found
  have eq : h = x := Option.some.inj (read.symm.trans content)
  subst h
  obtain ⟨ty, _, found⟩ := Option.bind_eq_some_iff.1 found
  obtain ⟨_, got, _⟩ := Option.bind_eq_some_iff.1 found
  cases x with
  | owned => cases got
  | ref | range => rfl

/-- A known root reached through a reference can only have come from the
initial binding read. A reference formed at a range has no known root. -/
private theorem shape {rd : ActReads σ} {name : String} {fuel : Nat} {p : Tree} {acts : List (Act σ)}
    {at_ : PlaceAt} (found : placeActs rd name fuel p = some (acts, at_))
    {root : String} (known : at_.root = some root) :
    ∃ x r, List.lookup x rd.names = some r ∧
      ((at_.through = none ∧ r = root) ∨
       ∃ ref rest, at_.through = some ref ∧ rd.referent r = some root ∧ acts = .read ref r [] :: rest) := by
  cases fuel with
  | zero => unfold placeActs at found; cases found
  | succ fuel =>
    unfold placeActs at found
    split at found
    · next x steps _ =>
      obtain ⟨r, scope, found⟩ := Option.bind_eq_some_iff.1 found
      refine ⟨x.text, r, scope, ?_⟩
      dsimp only at found
      split at found
      · obtain ⟨⟨_, _⟩, _, found⟩ := Option.bind_eq_some_iff.1 found
        obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.1 found
        obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.1 found
        obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.1 found
        cases found
        cases known
      · split at found
        · split at found
          · obtain ⟨⟨as, path⟩, _, found⟩ := Option.map_eq_some_iff.1 found
            cases found
            exact .inr ⟨_, as, rfl, known, rfl⟩
          · obtain ⟨_, _, found⟩ := Option.map_eq_some_iff.1 found
            cases found
            exact .inl ⟨rfl, Option.some.inj known⟩
        · cases found
          exact .inl ⟨rfl, Option.some.inj known⟩
    · cases found

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {m : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt} {Q : Type} {E : Prop}
  {K : Walking (R.setting src) Q f.readAct E} {fn : SourceFn} {rd : ActReads (R.setting src)} {q : SPos}
  {written : Tree → Tree}

/-- Use #2201 at the actual cut of this transfer. A continuation retains
its own inputs and history, including the records of the intervening call. -/
theorem of_binding (given : OperandPremises env start received m prior s f K fn rd q written)
    {name : String} {fuel : Nat} {p : Tree} {acts : List (Act (R.setting src))} {at_ : PlaceAt}
    (found : placeActs rd name fuel p = some (acts, at_)) {st a c held out}
    (edge : OnEdge R src m prior s f acts st a held) (placed : NamesPlaced rd.names f.readAct st a held)
    (taken : ActsTaken (R.setting src) st acts a c held out) {v : SValuation}
    (holds : out v) (covers : CoversUnder (R.setting src) (st.applyAll acts) c v)
    {keys} (isRef : ∀ ref, at_.through = some ref → ∀ value,
      contentIn (evalAll _ v (st.applyAll acts)) ((st.applyAll acts).canon ref) = some value →
      value.targets.isNone = false) (has : at_.Keys (st.applyAll acts) v keys)
    {root : String} (known : at_.root = some root)
    (before : formalValid st a root = true) (after_ : formalValid (st.applyAll acts) c root = true) :
    rootKeys (st.applyAll acts) c root = keys := by
  obtain ⟨_, _, h⟩ := given.premises
  obtain ⟨tree, n, listed⟩ := given.reads
  obtain ⟨wf, formed⟩ := edge.formed h.accepts h.reads h.laws
  obtain ⟨x, r, scope, how⟩ := shape found known
  have own := (edge.named h.accepts h.reads h.laws given.fn_ listed scope).1
  have roots := Formed.place_rootless found
  rw [keys_after h.laws wf formed roots taken ⟨v, holds, covers⟩ before after_]
  unfold PlaceAt.Keys at has
  rcases how with ⟨plain, same⟩ | ⟨ref, rest, through, refers, rfl⟩
  · subst root
    rw [plain] at has
    rw [show keys = [] from has]
    unfold rootKeys rootSource
    rw [own]
    cases a.place r <;> rfl
  · obtain ⟨u, admit, first⟩ := (acts_back taken ⟨v, holds, covers⟩).1
    have here := placed u admit first x r scope
    have capture : st.capturePath r [] = true := by
      simp only [State.actsFormed, Act.formedIn, Bool.and_eq_true] at formed
      exact formed.1.1.2
    obtain ⟨ver, version⟩ := version_of_captured capture
    obtain ⟨value, stored_, valid, read⟩ := read_before h.laws wf formed own version
      (fun act mem => roots act (List.mem_cons_of_mem _ mem)) here taken holds covers
    have target := isRef ref through value read
    have live : (R.setting src).refValid a.history (Place.binding f.readAct r).root = true := by
      simpa [holderValid, here, stored_, target] using valid
    rw [through] at has
    have says : (contentIn (evalAll _ v (st.applyAll (.read ref r [] :: rest)))
        ((st.applyAll (.read ref r [] :: rest)).canon ref)).map Held.selectors = some keys := has
    rw [read, Option.map_some] at says
    obtain ⟨st0, a0, pre, post, inputs, transfer, rfl, origin, ran⟩ := edge
    rw [List.append_assoc] at transfer
    have same := given.keys s f st0 a0 inputs origin _ pre _ transfer rfl a held ran u admit first fn given.fn_
      tree rd n q written listed r root _ value refers here live stored_ (by rw [version]; rfl) before
    exact same.symm.trans (Option.some.inj says)

/-- An ordinary address already witnesses that the binding holds a reference. -/
theorem at_formation (given : OperandPremises env start received m prior s f K fn rd q written)
    {name : String} {fuel : Nat} {p : Tree} {acts : List (Act (R.setting src))} {at_ : PlaceAt}
    (found : placeActs rd name fuel p = some (acts, at_)) {st a c held out}
    (edge : OnEdge R src m prior s f acts st a held) (placed : NamesPlaced rd.names f.readAct st a held)
    (taken : ActsTaken (R.setting src) st acts a c held out) {v : SValuation}
    (holds : out v) (covers : CoversUnder (R.setting src) (st.applyAll acts) c v)
    {place keys} (is_ : at_.Is (st.applyAll acts) c v place) (has : at_.Keys (st.applyAll acts) v keys)
    {root : String} (known : at_.root = some root)
    (before : formalValid st a root = true) (after_ : formalValid (st.applyAll acts) c root = true) :
    rootKeys (st.applyAll acts) c root = keys := by
  refine of_binding given found edge placed taken holds covers ?_ has known before after_
  intro ref through value read
  obtain ⟨⟨_, _, found_⟩, _⟩ := is_.2 ref through
  exact reference (a := c) found_ read

end BindingKeys
end DescribeProof
end Kernel
