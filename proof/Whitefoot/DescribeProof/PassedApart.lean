module

public import Whitefoot.DescribeProof.PassedLive
public import Whitefoot.DescribeProof.HeldReferences.Given
public import Whitefoot.StateProof.EntriesWord
public import Whitefoot.StateProof.Writes.Contents

/-!
# What ends a reference ends each one taken of it [REF-2]

`State.temporariesKept` lets an act take a part of a reference formed before a move, where
that reference names no place of the moved binding (`State.nextFormed`). That the move ended
nothing of it is read off what was taken of it. A run of a reference has that reference's
base and key sets, a part of one lies in the store root of what it is a part of and has its
key sets, and selected entries have the map for a base and the key set that selected them.
So each store root the older reference selects from, or depends on, is one of the newer's
(`part_inherits`), and a move of a whole binding that spares the newer spares the older
(`Inherits.spared`).

For this the elements of a run have to lie in the root of its base (`Uniform`), which the
act that forms the run asks (`captureTyped`).
-/

@[expose] public section


namespace Kernel.DescribeProof.PassedLive

open StateProof StateProof.Growing StateProof.Extend _root_.Kernel.DescribeProof.Formed
  _root_.Kernel.DescribeProof.RootTypes HeldReferences

variable {σ : StateSetting}

/-- The acts of an evaluation leave every root its place. -/
theorem operands_place : ∀ {acts : List (Act σ)} {st : State σ} {a b : ArrivalAt σ} {prior out : SValuation → Prop},
    ArgumentActs acts → st.actsFormed acts = true → ActsTaken σ st acts a b prior out → (∃ v, out v) →
      b.place = a.place
  | [], _, _, _, _, _, _, _, taken, _ => by
    cases taken
    rfl
  | act :: acts, st, a, b, prior, out, evals, formed, taken, some_ => by
    obtain ⟨one, rest⟩ := formed_cons formed
    obtain ⟨a', mid, head, later⟩ := FormsProof.taken_split [act] (ys := acts) taken
    obtain ⟨v, batch, _, covers, _, took⟩ := one_covered head (taken_from later some_)
    exact (operands_place (fun x mem => evals x (List.mem_cons_of_mem _ mem)) rest later some_).trans
      (operand_act_place (evals act List.mem_cons_self) one took (show v.place = a.place from covers.2.1))

/-! ## The store roots a reference selects from and depends on -/

/-- A place the reference selects, or the base of its run, is in the store root `r`. -/
def SelectsIn (h : Held) (r : Root) : Prop :=
  (∃ q ∈ h.targets.getD [], q.root = r) ∨ ∃ b, h.base = some b ∧ b.toPlace.root = r

/-- The same, or a key set it depends on is there. -/
def Touches (h : Held) (r : Root) : Prop := SelectsIn h r ∨ ∃ q ∈ h.selectors, q.root = r

theorem ended_touches {h : Held} {p : Place} (ends : h.endedBy (.consume p) = true) : Touches h p.root := by
  have within : ∀ q : Place, p.covers q = true → q.root = p.root := fun q over => (StateProof.covers_iff.1 over).1
  unfold Held.endedBy at ends
  rcases Bool.or_eq_true_iff.1 ends with ends | ends
  · obtain ⟨q, hq, over⟩ := List.any_eq_true.1 ends
    exact .inl (.inl ⟨q, hq, within q over⟩)
  · have ends : (h.base.toList.map (·.toPlace) ++ h.selectors).any (fun q => p.covers q) = true := ends
    obtain ⟨q, hq, over⟩ := List.any_eq_true.1 ends
    rcases List.mem_append.1 hq with hq | hq
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hq
      exact .inl (.inr ⟨b, Option.mem_toList.1 hb, within _ over⟩)
    · exact .inr ⟨q, hq, within q over⟩

theorem touches_ended {h : Held} {p : Place} (whole : p.path = []) (touches : Touches h p.root) :
    h.endedBy (.consume p) = true := by
  have over : ∀ q : Place, q.root = p.root → p.covers q = true := fun q root =>
    StateProof.covers_iff.2 ⟨root, by rw [whole]; exact List.nil_prefix⟩
  have support : (∃ q ∈ h.base.toList.map (·.toPlace) ++ h.selectors, q.root = p.root) →
      h.endedBy (.consume p) = true := by
    rintro ⟨q, hq, root⟩
    have ends : (h.base.toList.map (·.toPlace) ++ h.selectors).any (fun q => p.covers q) = true :=
      List.any_eq_true.2 ⟨q, hq, over q root⟩
    exact Bool.or_eq_true_iff.2 (.inr ends)
  rcases touches with (⟨q, hq, root⟩ | ⟨b, hb, root⟩) | ⟨q, hq, root⟩
  · exact Bool.or_eq_true_iff.2 (.inl (List.any_eq_true.2 ⟨q, hq, over q root⟩))
  · exact support ⟨b.toPlace, List.mem_append_left _ (List.mem_map.2 ⟨b, Option.mem_toList.2 hb, rfl⟩), root⟩
  · exact support ⟨q, List.mem_append_right _ hq, root⟩

/-- Each store root `g` selects from or depends on is one of `h`'s. -/
def Inherits (g h : Held) : Prop := ∀ r, Touches g r → Touches h r

theorem Inherits.spared {g h : Held} (inherits : Inherits g h) {a : ArrivalAt σ} {acts : List (Act σ)}
    (whole : ∀ root ver p, Act.write root [] .consumed ver ∈ acts → a.place root = some p → p.path = [])
    (spare : Spared h a acts) : Spared g a acts := by
  intro root ver p mem at_
  refine Bool.eq_false_iff.2 fun ends => ?_
  have ended := touches_ended (whole root ver p mem at_) (inherits _ (ended_touches ends))
  rw [spare root ver p mem at_] at ended
  cases ended

/-- The elements of a run lie in the store root of its base. -/
def Uniform (h : Held) : Prop := ∀ b es ks, h = .range b es ks → ∀ e ∈ es, e.root = b.toPlace.root

theorem uniform_ref (p : Place) (ks : List Place) : Uniform (.ref p ks) := fun _ _ _ eq => nomatch eq

theorem captured_uniform {ty : σ.Ty} {mode : Option RangeMode} {s : Store} {p : Place} {h : Held}
    (captured : captureTyped σ ty mode s p h = true) : Uniform h := by
  rintro b es ks rfl e mem
  simp only [captureTyped, Bool.and_eq_true] at captured
  obtain ⟨el, _, within⟩ := (Option.any_eq_true ..).1 captured.2
  have one := List.all_eq_true.1 within e mem
  rw [Bool.and_eq_true] at one
  exact (StateProof.covers_iff.1 one.1).1

/-! ## Where a path below a captured reference leads -/

/-- The store root of what a path below the reference `c` names: that of the one place it
has, of the element at the path's offset, or, for the number of selected entries, of their
map. -/
inductive LeadsIn (idx : String → Option Int) (c : Held) (path : SPath) (r : Root) : Prop
  | place (p : Place) (ks : List Place) : c = .ref p ks → p.root = r → LeadsIn idx c path r
  | element (b : RunBase) (es ks : List Place) (x : String) (rest : SPath) (z : Int) (e : Place) :
      c = .range b es ks → path = .index x :: rest → idx x = some z → es[z.toNat]? = some e → e.root = r →
        LeadsIn idx c path r
  | number (b : RunBase) (es ks : List Place) : c = .range b es ks → path = [.field "len"] → b.toPlace.root = r →
      LeadsIn idx c path r

/-- A longer path leads to the same store root. -/
theorem LeadsIn.longer {idx : String → Option Int} {c : Held} {path more : SPath} {r r' : Root}
    (one : LeadsIn idx c path r) (two : LeadsIn idx c (path ++ more) r') : r = r' := by
  cases one with
  | place p ks is root =>
    subst is
    cases two with
    | place p' ks' is' root' =>
      cases is'
      exact root.symm.trans root'
    | element _ _ _ _ _ _ _ is' => cases is'
    | number _ _ _ is' => cases is'
  | element b es ks x rest z e is starts at_ there root =>
    subst is starts
    cases two with
    | place _ _ is' => cases is'
    | element b' es' ks' x' rest' z' e' is' starts' at' there' root' =>
      cases is'
      rw [List.cons_append] at starts'
      cases starts'
      obtain rfl := Option.some.inj (at_.symm.trans at')
      obtain rfl := Option.some.inj (there.symm.trans there')
      exact root.symm.trans root'
    | number _ _ _ _ starts' =>
      rw [List.cons_append] at starts'
      cases starts'
  | number b es ks is ends root =>
    subst is ends
    cases two with
    | place _ _ is' => cases is'
    | element _ _ _ _ _ _ _ _ starts' =>
      rw [List.cons_append] at starts'
      cases starts'
    | number _ _ _ is' _ root' =>
      cases is'
      exact root.symm.trans root'

/-- What a path below a reference leads to is in the one store root it selects from. -/
theorem LeadsIn.selected {idx : String → Option Int} {c : Held} (uniform : Uniform c) {path : SPath} {r r' : Root}
    (leads : LeadsIn idx c path r) (selects : SelectsIn c r') : r' = r := by
  have run : ∀ b es ks, c = .range b es ks → r' = b.toPlace.root := by
    rintro b es ks rfl
    rcases selects with ⟨q, hq, root⟩ | ⟨b', hb, root⟩
    · exact root.symm.trans (uniform b es ks rfl q hq)
    · cases Option.some.inj hb
      exact root.symm
  cases leads with
  | place p ks is root =>
    subst is
    rcases selects with ⟨q, hq, root'⟩ | ⟨_, hb, _⟩
    · obtain rfl := List.mem_singleton.1 hq
      exact root'.symm.trans root
    · cases hb
  | element b es ks x rest z e is _ _ there root =>
    rw [run b es ks is, ← uniform b es ks is e (List.mem_of_getElem? there)]
    exact root
  | number b es ks is _ root => exact (run b es ks is).trans root

theorem address_leads {src : RangeSource} {idx : String → Option Int} {base : Option Place} {parent cap : Option Held}
    {ty : Option σ.Ty} {version : Option Owned} {path : SPath} {p : Place} {q : Path}
    (h : src.address σ idx base parent cap ty version path = some (p, q)) :
    ∃ c, cap = some c ∧ LeadsIn idx c path p.root := by
  have element : src.elementAddress σ idx base parent cap ty version path = some (p, q) →
      ∃ c, cap = some c ∧ LeadsIn idx c path p.root := by
    clear h
    intro h
    cases path with
    | nil => simp [RangeSource.elementAddress] at h
    | cons s rest =>
      cases s with
      | field _ => simp [RangeSource.elementAddress] at h
      | payload _ _ => simp [RangeSource.elementAddress] at h
      | index x =>
        cases hz : idx x with
        | none => simp [RangeSource.elementAddress, hz] at h
        | some z =>
          by_cases h0 : 0 ≤ z
          · cases cap with
            | none => simp [RangeSource.elementAddress, hz, guard] at h
            | some c =>
              cases hd : derefStep c (.index z.toNat) with
              | none => simp [RangeSource.elementAddress, hz, h0, guard, hd] at h
              | some o =>
                cases o with
                | inr _ => simp [RangeSource.elementAddress, hz, h0, guard, hd] at h
                | inl p0 =>
                  have leads : p.root = p0.root → ∃ c', some c = some c' ∧ LeadsIn idx c' (.index x :: rest) p.root := by
                    intro root
                    refine ⟨c, rfl, ?_⟩
                    cases c with
                    | owned _ => exact nomatch (show (none : Option (Place ⊕ Nat)) = some (.inl p0) from hd)
                    | ref _ _ => exact nomatch (show (none : Option (Place ⊕ Nat)) = some (.inl p0) from hd)
                    | range b es ks =>
                      obtain ⟨e, there, same⟩ := Option.map_eq_some_iff.1
                        (show (es[z.toNat]?).map Sum.inl = some (.inl p0) from hd)
                      exact .element b es ks x rest z e rfl rfl hz there
                        ((congrArg Place.root (Sum.inl.inj same)).trans root.symm)
                  cases hr : src.versionPath base parent p0 with
                  | none => simp [RangeSource.elementAddress, hz, h0, guard, hd, hr] at h
                  | some q0 =>
                    cases he : (ty.bind σ.referent).bind σ.element with
                    | none => simp [RangeSource.elementAddress, hz, h0, guard, hd, he] at h
                    | some el =>
                      cases version with
                      | none => simp [RangeSource.elementAddress, hz, h0, guard, hd, he] at h
                      | some w =>
                        cases rest with
                        | nil =>
                          cases hg : (w.setAt q0 none).isSome with
                          | false =>
                            simp [RangeSource.elementAddress, hz, h0, guard, hd, hr, he, hg, option_failure] at h
                          | true =>
                            have h' : some (p0, q0) = some (p, q) := by
                              simpa [RangeSource.elementAddress, hz, h0, guard, hd, hr, he, hg] using h
                            cases h'
                            exact leads rfl
                        | cons s' rest =>
                          cases hc : w.at? q0 with
                          | none => simp [RangeSource.elementAddress, hz, h0, guard, hd, hr, he, hc] at h
                          | some child =>
                            cases hw : walkPath σ idx child el (s' :: rest) with
                            | none => simp [RangeSource.elementAddress, hz, h0, guard, hd, hr, he, hc, hw] at h
                            | some r =>
                              obtain ⟨tail, t⟩ := r
                              have h' : some ((⟨p0.root, p0.path ++ tail⟩ : Place), q0 ++ tail) = some (p, q) := by
                                simpa [RangeSource.elementAddress, hz, h0, guard, hd, hr, he, hc, hw] using h
                              cases h'
                              exact leads rfl
          · simp [RangeSource.elementAddress, hz, h0, guard, option_failure] at h
  unfold RangeSource.address at h
  split at h
  · next p1 ks =>
    refine ⟨_, rfl, .place p1 ks rfl ?_⟩
    unfold RangeSource.placeAddress at h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
    split at h
    · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
      cases h
      rfl
    · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨⟨_, _⟩, _, h⟩ := Option.bind_eq_some_iff.1 h
      cases h
      rfl
  · exact element h

theorem number_leads {src : RangeSource} {idx : String → Option Int} {base : Option Place} {parent capture : Option Held}
    {ty rootTy : Option σ.Ty} {version : Option Owned} {path mapPath : SPath} {w : EntriesWord}
    (found : src.number σ base parent capture ty rootTy version path mapPath = some w) :
    ∃ c, capture = some c ∧ LeadsIn idx c path w.place.root := by
  rcases number_capture found with ⟨_, is⟩ | ⟨ends, es, is⟩
  · exact ⟨_, is, .place w.place w.keys rfl rfl⟩
  · exact ⟨_, is, .number ⟨w.map, none⟩ es w.keys rfl ends rfl⟩

/-! ## What a target gives -/

/-- Where the place a target names is: below the reference it goes through, or in its
root's place. -/
inductive GivenIn (t : RefTarget) (v : SValuation) (memo : List (String × Option Held)) (name : String) (r : Root) :
    Prop
  | below (c : Held) : t.capture ≠ .plain → contentIn memo (t.capture.source name) = some c →
      LeadsIn (contentIndex memo) c t.capture.below r → GivenIn t v memo name r
  | projected (ref : String) (c : Held) : t.capture = .plain → t.projection = some ref → contentIn memo ref = some c →
      LeadsIn (contentIndex memo) c t.path r → GivenIn t v memo name r
  | placed (p : Place) : t.capture = .plain → t.projection = none → v.place t.root = some p → p.root = r →
      GivenIn t v memo name r

theorem given_in {t : RefTarget} {v : SValuation} {memo : List (String × Option Held)} {tyOf : String → Option σ.Ty}
    {name : String} {h : Held} (run : t.capture.isRun = false) (saved : t.capture.isSaved = false)
    (given : t.given σ v memo tyOf name = some h) : ∃ q ks, h = .ref q ks ∧ GivenIn t v memo name q.root := by
  unfold RefTarget.given at given
  rw [ite_eq_right (Bool.eq_false_iff.1 run), ite_eq_right (Bool.eq_false_iff.1 saved)] at given
  split at given
  · next other =>
    have other : t.capture ≠ .plain := bne_iff_ne.1 other
    dsimp only at given
    split at given
    · next x addr =>
      obtain ⟨p, q⟩ := x
      obtain ⟨c, is, leads⟩ := address_leads addr
      exact ⟨p, _, (Option.some.inj given).symm, .below c other is leads⟩
    · obtain ⟨w, found, eq⟩ := Option.map_eq_some_iff.1 given
      obtain ⟨c, is, leads⟩ := number_leads (idx := contentIndex memo) found
      exact ⟨w.place, w.keys, eq.symm, .below c other is leads⟩
  · next plain =>
    have plain : t.capture = .plain := by simpa using plain
    cases proj : t.projection with
    | some ref =>
      simp only [proj] at given
      obtain ⟨⟨p, q⟩, addr, eq⟩ := Option.map_eq_some_iff.1 given
      obtain ⟨c, is, leads⟩ := address_leads addr
      exact ⟨p, _, eq.symm, .projected ref c plain proj is leads⟩
    | none =>
      simp only [proj] at given
      split at given
      · next p _ _ at_ _ _ =>
        obtain ⟨⟨q, _⟩, _, eq⟩ := Option.map_eq_some_iff.1 given
        exact ⟨⟨p.root, p.path ++ q⟩, _, eq.symm, .placed p plain proj at_ rfl⟩
      · cases given

/-- The state has `x` as a reference value made of targets of its own. -/
def MadeOf (st : State σ) (x : String) (ts : List RefTarget) : Prop :=
  ∃ t, (⟨x, .val (.ref ts), t⟩ : SNode σ) ∈ st.nodes

theorem MadeOf.given {st : State σ} (wf : st.WellFormed = true) {x : String} {ts : List RefTarget} (made : MadeOf st x ts)
    {v : SValuation} {h : Held} (content : contentIn (evalAll σ v st) x = some h) :
    ∃ t ∈ ts, ts.find? (RefTarget.selected v (evalAll σ v st)) = some t ∧
      t.given σ v (evalAll σ v st) st.tyOf x = some h := by
  obtain ⟨ty, node⟩ := made
  have is := val_content wf node rfl content
  unfold nodeContent at is
  dsimp only at is
  split at is
  · next t found => exact ⟨t, List.mem_of_find?_eq_some found, found, is⟩
  · cases is

/-! ## What an act forms, and what it takes it of -/

/-- What an act that forms a reference gives it: the state has it as one made of targets,
and the elements of a run lie in its base's store root. -/
theorem formed_value (laws : StateLaws σ) {st : State σ} (w : WF st) {act : Act σ} {name : String}
    (is : argumentAct act = true) (forms : act.forms? = some name) (formed : act.formedIn st = true)
    {a b : ArrivalAt σ} {u z : SValuation} (taken : ActTaken σ st u a b act) (output : ActOutput st act u z) :
    (∃ ts, MadeOf (st.perform act) name ts) ∧
      ∀ h, contentIn (evalAll σ z (st.perform act)) name = some h → Uniform h := by
  have wT := (perform_addsWF laws w act formed).2
  -- a run is its own value, which the act has in its base's store root
  have run : ∀ {ts : List RefTarget} {t : σ.Ty} {g : Held},
      (st.perform act).node? name = some ⟨name, .val (.ref ts), t⟩ → (∀ x ∈ ts, x.capture.isRun = true) →
      u.own name = some g → Uniform g → (∃ ts, MadeOf (st.perform act) name ts) ∧
        ∀ h, contentIn (evalAll σ z (st.perform act)) name = some h → Uniform h := by
    intro ts t g node runs own uniform
    have mem := (node?_mem node).1
    refine ⟨⟨ts, t, mem⟩, fun h content => ?_⟩
    have isVal : (st.perform act).isVal name = true := isVal_of_node (wf_parts wT.wellFormed).1 mem rfl
    rw [← output.2 name isVal] at content
    obtain rfl := Option.some.inj (own.symm.trans (ValueActs.ranged_content wT.wellFormed mem runs content))
    exact uniform
  -- any other names one place
  have place : ∀ {ts : List RefTarget} {t : σ.Ty}, (⟨name, .val (.ref ts), t⟩ : SNode σ) ∈ (st.perform act).nodes →
      (∀ x ∈ ts, x.capture.isRun = false ∧ x.capture.isSaved = false) → (∃ ts, MadeOf (st.perform act) name ts) ∧
        ∀ h, contentIn (evalAll σ z (st.perform act)) name = some h → Uniform h := by
    intro ts t mem plain
    refine ⟨⟨ts, t, mem⟩, fun h content => ?_⟩
    obtain ⟨x, among, _, given⟩ := MadeOf.given wT.wellFormed ⟨t, mem⟩ content
    obtain ⟨q, ks, rfl, _⟩ := given_in (plain x among).1 (plain x among).2 given
    exact uniform_ref q ks
  cases act with
  | form n root path ty extent =>
    cases forms
    cases extent with
    | some _ => simp [argumentAct] at is
    | none =>
      have parts := formed
      simp only [Act.formedIn, Bool.and_eq_true] at parts
      obtain ⟨⟨fresh, pathOk⟩, _⟩ := parts
      obtain ⟨_, ver, _, _, _, _, _, hr, _⟩ := ValueActs.referencePath_spec pathOk
      have added := formRef_added laws w (fresh_name fresh) pathOk (extent := none) (fun _ eq => nomatch eq) hr
      refine place (added.2.1.adds.nodes _ (by
        rw [addValue_new_nodes _ _ _ _ (fresh_name fresh).new]
        exact List.mem_cons_self)) fun x mem => ?_
      rw [List.mem_singleton.1 mem]
      exact ⟨rfl, rfl⟩
  | refPart n ref path ty =>
    cases forms
    have parts := formed
    simp only [Act.formedIn, Bool.and_eq_true] at parts
    obtain ⟨⟨⟨⟨⟨fresh, _⟩, _⟩, _⟩, _⟩, _⟩ := parts
    refine place (ts := (st.targetsOf st.nodes.length ref).filterMap
      (st.partTarget (st.canon ref) (path.canonical st.canon))) (t := ty) ?_ fun x mem => ?_
    · change _ ∈ (st.addValue name (.ref _) ty).nodes
      rw [addValue_new_nodes _ _ _ _ (fresh_name fresh).new]
      exact List.mem_cons_self
    · obtain ⟨t, _, part⟩ := List.mem_filterMap.1 mem
      unfold State.partTarget at part
      obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 part
      cases cap : t.capture <;> first
        | exact ⟨rfl, rfl⟩
        | (rw [cap]; exact ⟨rfl, rfl⟩)
  | formRange n len root path t sel e =>
    cases forms
    have parts := formed
    simp only [Act.formedIn, Bool.and_eq_true] at parts
    obtain ⟨⟨⟨⟨⟨⟨fresh, _⟩, ne⟩, _⟩, _⟩, _⟩, _, selOk⟩ := parts
    obtain ⟨_, ver, _, _, _, _, _, _, hr, _, _, _, _, _, own, _, _, _, _, captured⟩ := rangeAt_parts taken.2.2.1
    have node : (st.perform (.formRange name len root path t sel e)).node? name = some ⟨name, .val (.ref
        [⟨[], root, ver, path.canonical st.canon, sel.canonical st.canon, st.projectionOf root, none, false, false⟩]), t⟩ := by
      show (st.formRange name len root path t sel (st.canonTerm e)).node? name = _
      unfold State.formRange
      rw [hr]
      exact RootTypes.node_formed (fresh_name fresh) (bne_iff_ne.1 ne) _ _ _ _ _ _ _ _
    refine run node (fun x mem => ?_) own (captured_uniform captured)
    rw [List.mem_singleton.1 mem]
    cases sel <;> first | (cases selOk; done) | rfl
  | slice n len ref mode lo hi t e =>
    cases forms
    have parts := formed
    simp only [Act.formedIn, Bool.and_eq_true] at parts
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨fresh, _⟩, ne⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := parts
    have sliced := taken.2.2.1
    unfold sliceAt at sliced
    dsimp only at sliced
    split at sliced
    · simp only [Bool.and_eq_true] at sliced
      refine run (ts := (st.targetsOf st.nodes.length ref).filterMap
        (st.sliceTarget (st.canon ref) mode (st.canon lo) (st.canon hi)))
        (RootTypes.node_formed (fresh_name fresh) (bne_iff_ne.1 ne) _ _ _ _ _ _ _ _) (fun x mem => ?_)
        (sameHeld_eq sliced.1.2) (captured_uniform sliced.1.1.2)
      obtain ⟨_, _, eq⟩ := List.mem_filterMap.1 mem
      unfold State.sliceTarget at eq
      obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 eq
      rfl
    · cases sliced
  | entries n len map set t e =>
    cases forms
    have parts := formed
    simp only [Act.formedIn, Bool.and_eq_true] at parts
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨fresh, _⟩, ne⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := parts
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, captured, own, _⟩ := mapEntriesAt_parts taken.2.2
    refine run (ts := (st.targetsOf st.nodes.length map).filterMap
      (st.entriesTarget (st.canon map) (st.canon set)))
      (RootTypes.node_formed (fresh_name fresh) (bne_iff_ne.1 ne) _ _ _ _ _ _ _ _) (fun x mem => ?_)
      own (captured_uniform captured)
    obtain ⟨_, _, eq⟩ := List.mem_filterMap.1 mem
    unfold State.entriesTarget at eq
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 eq
    rfl
  | _ => cases forms

/-- A reference to a part is in the store root of what it is a part of, and has its key
sets. -/
theorem refPart_inherits (laws : StateLaws σ) {st : State σ} (w : WF st) {name ref : String} {path : SPath} {ty : σ.Ty}
    (formed : (Act.refPart name ref path ty : Act σ).formedIn st = true) {a b : ArrivalAt σ} {u z : SValuation}
    (taken : ActTaken σ st u a b (.refPart name ref path ty)) (output : ActOutput st (.refPart name ref path ty) u z)
    {g h : Held} (held : contentIn (evalAll σ u st) (st.canon ref) = some g) (uniform : Uniform g)
    {ts : List RefTarget} (made : MadeOf st (st.canon ref) ts)
    (content : contentIn (evalAll σ z (st.perform (.refPart name ref path ty))) name = some h) : Inherits g h := by
  have wf := w.wellFormed
  obtain ⟨adds, wT⟩ := perform_addsWF laws w _ formed
  have parts := formed
  simp only [Act.formedIn, Bool.and_eq_true] at parts
  obtain ⟨⟨⟨⟨⟨fresh, isRef⟩, sub⟩, _⟩, _⟩, each⟩ := parts
  obtain ⟨_, _, _, tg, _, one, _, selects, _⟩ := id taken
  have canon : st.canon (st.canon ref) = st.canon ref := canon_of_has wf (has_of_isVal isRef)
  -- the target the older reference has
  have targets : st.targetsOf st.nodes.length ref = ts := by
    rw [← HeldReferences.targetsOf_canon _ canon]
    obtain ⟨_, node⟩ := made
    exact ReadKey.targetsOf_node wf node
  obtain ⟨tg', _, first, given⟩ := made.given wf held
  obtain rfl : tg' = tg := by
    rw [targets] at one
    rw [← List.head?_filter, one] at first
    exact (Option.some.inj first).symm
  have mem : tg' ∈ st.targetsOf st.nodes.length ref :=
    (List.mem_filter.1 (by rw [one]; exact List.mem_cons_self :
      tg' ∈ (st.targetsOf st.nodes.length ref).filter (RefTarget.selected u (evalAll σ u st)))).1
  -- the target the part has
  obtain ⟨_, isRaw, _⟩ := (Option.any_eq_true _ _).1 (Bool.and_eq_true_iff.1 (List.all_eq_true.1 each tg' mem)).2
  unfold State.partTarget at isRaw
  obtain ⟨ver, hr, _⟩ := Option.map_eq_some_iff.1 isRaw
  obtain ⟨part, isPart⟩ : ∃ part, st.partTarget (st.canon ref) (path.canonical st.canon) tg' = some part := by
    unfold State.partTarget
    rw [hr]
    exact ⟨_, rfl⟩
  have changed : ∀ x ∈ st.targetsOf st.nodes.length ref, ∀ y,
      st.partTarget (st.canon ref) (path.canonical st.canon) x = some y →
        y.selected u (evalAll σ u st) = x.selected u (evalAll σ u st) := by
    intro x _ y e
    unfold State.partTarget at e
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 e
    split <;> rfl
  have node : (⟨name, .val (.ref ((st.targetsOf st.nodes.length ref).filterMap
      (st.partTarget (st.canon ref) (path.canonical st.canon)))), ty⟩ : SNode σ) ∈
        (st.perform (.refPart name ref path ty)).nodes := by
    change _ ∈ (st.addValue name (.ref _) ty).nodes
    rw [addValue_new_nodes _ _ _ _ (fresh_name fresh).new]
    exact List.mem_cons_self
  have isVal : (st.perform (.refPart name ref path ty)).isVal name = true :=
    isVal_of_node (wf_parts wT.wellFormed).1 node rfl
  have givenPart := given_of_node wf wT.wellFormed adds.nodes node (output.2 name isVal).symm
    (partTarget_ok w isRef sub) (tg := part) (by
      rw [filter_changed changed, one, List.filterMap_cons_some isPart]
      rfl) content
  have sets : h.selectors = g.selectors := by
    rw [output.2 name isVal, content, held] at selects
    exact Option.some.inj selects
  suffices within : ∀ r, SelectsIn g r → SelectsIn h r by
    intro r touches
    rcases touches with selected | ⟨q, hq, root⟩
    · exact .inl (within r selected)
    · exact .inr ⟨q, by rw [sets]; exact hq, root⟩
  -- it is enough that the two places are in one store root
  have enough : ∀ q ks, h = .ref q ks → (∀ r, SelectsIn g r → r = q.root) → ∀ r, SelectsIn g r → SelectsIn h r := by
    rintro q ks rfl same r selected
    exact .inl ⟨q, List.mem_cons_self, (same r selected).symm⟩
  have single : ∀ p ks, g = .ref p ks → ∀ r, SelectsIn g r → r = p.root := by
    rintro p ks rfl r (⟨q, hq, root⟩ | ⟨_, hb, _⟩)
    · obtain rfl := List.mem_singleton.1 hq
      exact root.symm
    · cases hb
  unfold State.partTarget at isPart
  obtain ⟨_, _, eq⟩ := Option.map_eq_some_iff.1 isPart
  cases cap : tg'.capture with
  | plain =>
    rw [cap] at eq
    dsimp only at eq
    subst eq
    have notRun := congrArg Capture.isRun cap
    have notSaved := congrArg Capture.isSaved cap
    obtain ⟨p, ks, isG, from_⟩ := given_in (by exact notRun) (by exact notSaved) given
    obtain ⟨q, ks', isH, to⟩ := given_in (by rfl) (by rfl) givenPart
    refine enough q ks' isH fun r selected => (single p ks isG r selected).trans ?_
    cases from_ with
    | below _ other => exact (other cap).elim
    | projected c g' _ proj there leads =>
      cases to with
      | below _ other => exact (other rfl).elim
      | projected c' g'' _ proj' there' leads' =>
        obtain rfl := Option.some.inj (proj.symm.trans proj')
        obtain rfl := Option.some.inj (there.symm.trans there')
        exact leads.longer leads'
      | placed _ _ proj' => cases proj.symm.trans proj'
    | placed p0 _ proj at_ root =>
      cases to with
      | below _ other => exact (other rfl).elim
      | projected _ _ _ proj' => cases proj.symm.trans proj'
      | placed p1 _ _ at' root' =>
        obtain rfl := Option.some.inj (at_.symm.trans at')
        exact root.symm.trans root'
  | element par below =>
    rw [cap] at eq
    dsimp only at eq
    subst eq
    have notRun := congrArg Capture.isRun cap
    have notSaved := congrArg Capture.isSaved cap
    obtain ⟨p, ks, isG, from_⟩ := given_in (by exact notRun) (by exact notSaved) given
    obtain ⟨q, ks', isH, to⟩ := given_in (by rfl) (by rfl) givenPart
    refine enough q ks' isH fun r selected => (single p ks isG r selected).trans ?_
    cases from_ with
    | below g' _ there leads =>
      rw [cap] at there leads
      cases to with
      | below g'' _ there' leads' =>
        obtain rfl := Option.some.inj (there.symm.trans there')
        exact leads.longer leads'
      | projected _ _ plain => cases plain
      | placed _ plain => cases plain
    | projected _ _ plain => cases cap.symm.trans plain
    | placed _ plain => cases cap.symm.trans plain
  | _ =>
    rw [cap] at eq
    dsimp only at eq
    subst eq
    obtain ⟨q, ks', isH, to⟩ := given_in (by rfl) (by rfl) givenPart
    refine enough q ks' isH fun r selected => ?_
    cases to with
    | below g' _ there leads =>
      obtain rfl := Option.some.inj (held.symm.trans there)
      exact leads.selected uniform selected
    | projected _ _ plain => cases plain
    | placed _ plain => cases plain

/-- A run of a reference has the key sets that reference has. -/
theorem selection_sets {tc : TypeCells σ.Ty} {s : Store} {b : Place} {ty : σ.Ty} {get : String → Option Held}
    {mode : RangeMode} {lo hi ref : String} {keys es ks : List Place} {base : RunBase}
    (is : selectionAt tc s b ty get (.interval mode lo hi (some ref)) keys = some (.range base es ks)) :
    ((get ref).map Held.selectors).getD [] = ks := by
  unfold selectionAt at is
  cases chosen : selectorPlaces tc s b ty get (.interval mode lo hi (some ref)) with
  | none => rw [chosen] at is; cases is
  | some places =>
    rw [chosen] at is
    cases places with
    | elems _ _ => exact (Held.range.inj (Option.some.inj is)).2.2
    | _ => cases is

/-- **What ends a reference ends each one an act takes of it.** -/
theorem part_inherits (laws : StateLaws σ) {st : State σ} (w : WF st) {act : Act σ} {name ref : String}
    (forms : act.forms? = some name) (parent : ref ∈ act.divides) (formed : act.formedIn st = true)
    {a b : ArrivalAt σ} {u z : SValuation} (taken : ActTaken σ st u a b act) (output : ActOutput st act u z)
    {g h : Held} (held : contentIn (evalAll σ u st) (st.canon ref) = some g) (uniform : Uniform g)
    {ts : List RefTarget} (made : MadeOf st (st.canon ref) ts)
    (content : contentIn (evalAll σ z (st.perform act)) name = some h) : Inherits g h := by
  have wT := (perform_addsWF laws w act formed).2
  have own : ∀ {ts : List RefTarget} {t : σ.Ty}, (st.perform act).node? name = some ⟨name, .val (.ref ts), t⟩ →
      (∀ x ∈ ts, x.capture.isRun = true) → u.own name = some h := by
    intro ts t node runs
    have mem := (node?_mem node).1
    have isVal : (st.perform act).isVal name = true := isVal_of_node (wf_parts wT.wellFormed).1 mem rfl
    rw [← output.2 name isVal] at content
    exact ValueActs.ranged_content wT.wellFormed mem runs content
  -- Re-slicing advances the start but keeps the underlying place and keys.
  have based : ∀ b es ks, h = .range b es ks → ((∃ b0 es', g = .range b0 es' ks ∧ b.toPlace = b0.toPlace) ∨ g = .ref b.toPlace ks) → Inherits g h := by
    rintro b es ks rfl from_ r touches
    have base : b.toPlace.root = r → Touches (.range b es ks) r := fun root => .inl (.inr ⟨b, rfl, root⟩)
    rcases from_ with ⟨b0, es', rfl, same⟩ | rfl
    · rcases touches with (⟨q, hq, root⟩ | ⟨b', hb, root⟩) | sets
      · apply base
        rw [same, ← uniform b0 es' ks rfl q hq]
        exact root
      · cases Option.some.inj hb
        apply base
        rw [same]
        exact root
      · exact .inr sets
    · rcases touches with (⟨q, hq, root⟩ | ⟨_, hb, _⟩) | sets
      · obtain rfl := List.mem_singleton.1 hq
        exact base root
      · cases hb
      · exact .inr sets
  cases act with
  | refPart n ref' path ty =>
    cases forms
    obtain rfl := List.mem_singleton.1 parent
    exact refPart_inherits laws w formed taken output held uniform made content
  | slice n len ref' mode lo hi t e =>
    cases forms
    obtain rfl := List.mem_singleton.1 parent
    have parts := formed
    simp only [Act.formedIn, Bool.and_eq_true] at parts
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨fresh, _⟩, ne⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := parts
    have mine := own (ts := (st.targetsOf st.nodes.length ref).filterMap
      (st.sliceTarget (st.canon ref) mode (st.canon lo) (st.canon hi)))
      (RootTypes.node_formed (fresh_name fresh) (bne_iff_ne.1 ne) _ _ _ _ _ _ _ _) (fun x mem => by
        obtain ⟨_, _, eq⟩ := List.mem_filterMap.1 mem
        unfold State.sliceTarget at eq
        obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 eq
        rfl)
    have sliced := taken.2.2.1
    unfold sliceAt at sliced
    dsimp only at sliced
    split at sliced
    · next target b es ks _ part =>
      simp only [Bool.and_eq_true] at sliced
      obtain rfl := Option.some.inj (mine.symm.trans (sameHeld_eq sliced.1.2))
      obtain ⟨tc, hcells, part⟩ := Option.bind_eq_some_iff.1 part
      obtain ⟨b', es', ks', _, _, eq, _, _, _, _, from_⟩ := runPartOf_parts laws hcells part
      refine based b' es' ks' eq ?_
      rcases from_ with ⟨b0, es0, old, advance, _⟩ | ⟨old, _⟩
      · exact .inl ⟨b0, es0, Option.some.inj (held.symm.trans old), by rw [advance]; rfl⟩
      · exact .inr (Option.some.inj (held.symm.trans old))
    · cases sliced
  | entries n len map set t e =>
    cases forms
    have parts := formed
    simp only [Act.formedIn, Bool.and_eq_true] at parts
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨fresh, _⟩, ne⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := parts
    have mine := own (ts := (st.targetsOf st.nodes.length map).filterMap
      (st.entriesTarget (st.canon map) (st.canon set)))
      (RootTypes.node_formed (fresh_name fresh) (bne_iff_ne.1 ne) _ _ _ _ _ _ _ _) (fun x mem => by
        obtain ⟨_, _, eq⟩ := List.mem_filterMap.1 mem
        unfold State.entriesTarget at eq
        obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 eq
        rfl)
    obtain ⟨_, p, ms, q, ss, _, _, ofMap, ofSet, _, _, _, _, given, _⟩ := mapEntriesAt_parts taken.2.2
    obtain rfl := Option.some.inj (mine.symm.trans given)
    intro r touches
    rcases List.mem_cons.1 parent with eq | eq
    · rw [eq, ofMap] at held
      obtain rfl := Option.some.inj held
      rcases touches with (⟨x, hx, root⟩ | ⟨_, hb, _⟩) | ⟨x, hx, root⟩
      · obtain rfl := List.mem_singleton.1 hx
        exact .inl (.inr ⟨x.keyedBase, rfl, root⟩)
      · cases hb
      · exact .inr ⟨x, List.mem_append_left _ (List.mem_append_left _ hx), root⟩
    · rw [List.mem_singleton.1 eq, ofSet] at held
      obtain rfl := Option.some.inj held
      rcases touches with (⟨x, hx, root⟩ | ⟨_, hb, _⟩) | ⟨x, hx, root⟩
      · obtain rfl := List.mem_singleton.1 hx
        exact .inr ⟨x, List.mem_append_right _ List.mem_cons_self, root⟩
      · cases hb
      · exact .inr ⟨x, List.mem_append_left _ (List.mem_append_right _ hx), root⟩
  | formRange n len root path t sel e =>
    cases forms
    cases sel with
    | interval mode lo hi p =>
      obtain rfl : p = some ref := Option.mem_toList.1 parent
      have parts := formed
      simp only [Act.formedIn, Bool.and_eq_true] at parts
      obtain ⟨⟨⟨⟨⟨⟨fresh, _⟩, ne⟩, _⟩, _⟩, _⟩, _⟩ := parts
      obtain ⟨tc, ver, _, _, _, _, g', hcells, hr, _, _, _, _, selection, given, _⟩ := rangeAt_parts taken.2.2.1
      have node : (st.perform (.formRange name len root path t (.interval mode lo hi (some ref)) e)).node? name =
          some ⟨name, .val (.ref [⟨[], root, ver, path.canonical st.canon,
            (Capture.interval mode lo hi (some ref)).canonical st.canon, st.projectionOf root, none, false, false⟩]), t⟩ := by
        show (st.formRange name len root path t _ (st.canonTerm e)).node? name = _
        unfold State.formRange
        rw [hr]
        exact RootTypes.node_formed (fresh_name fresh) (bne_iff_ne.1 ne) _ _ _ _ _ _ _ _
      obtain rfl := Option.some.inj ((own node (fun x mem => by rw [List.mem_singleton.1 mem]; rfl)).symm.trans given)
      have selection : selectionAt tc a.store _ _ (contentIn (evalAll σ u st))
        (.interval mode (st.canon lo) (st.canon hi) (some (st.canon ref))) _ = some h := selection
      obtain ⟨b', es, ks, eq, run⟩ := selectionAt_run laws hcells
        (fun none_ => by exact absurd none_ (Option.some_ne_none _)) selection
      obtain ⟨b0, es0, ks0, _, _, old, advance, _⟩ := run
      obtain rfl := Option.some.inj (held.symm.trans old)
      have same : ks = ks0 := by
        rw [eq] at selection
        have sets := selection_sets selection
        rw [held] at sets
        exact sets.symm
      subst same
      exact based b' es ks eq (.inl ⟨b0, es0, rfl, by rw [advance]; rfl⟩)
    | _ => exact absurd parent (by first | exact List.not_mem_nil | simp [Act.divides])
  | form => exact absurd parent List.not_mem_nil
  | _ => cases forms

/-! ## What a value holds along the acts -/

/-- The act that takes a part of a reference forms one. -/
theorem divides_forms {act : Act σ} {ref : String} (parent : ref ∈ act.divides) : ∃ name, act.forms? = some name := by
  cases act <;> first | exact ⟨_, rfl⟩ | exact absurd parent List.not_mem_nil

/-- An act that forms a reference gives its name a value. -/
theorem forms_has {st : State σ} {act : Act σ} {name : String} (formed : act.formedIn st = true)
    (is : argumentAct act = true) (forms : act.forms? = some name) :
    act.givesReference = true ∧ st.has name = false ∧ (st.perform act).has name = true := by
  cases act with
  | form n root path ty extent =>
    cases forms
    cases extent with
    | some _ => simp [argumentAct] at is
    | none => exact form_names formed (.inl ⟨root, path, ty, rfl⟩)
  | formRange n len root path ty sel e =>
    cases forms
    exact form_names formed (.inr (.inl ⟨len, root, path, ty, sel, e, rfl⟩))
  | refPart n ref path ty =>
    cases forms
    exact form_names formed (.inr (.inr (.inl ⟨ref, path, ty, rfl⟩)))
  | slice n len ref mode lo hi ty e =>
    cases forms
    exact form_names formed (.inr (.inr (.inr (.inl ⟨len, ref, mode, lo, hi, ty, e, rfl⟩))))
  | entries n len map set ty e =>
    cases forms
    exact form_names formed (.inr (.inr (.inr (.inr ⟨len, map, set, ty, e, rfl⟩))))
  | _ => cases forms

/-- After the act that forms it, a reference holds something. -/
theorem formed_content (laws : StateLaws σ) {st : State σ} (w : WF st) {act : Act σ} {name : String}
    (new : st.has name = false) (formed : act.formedIn st = true) {u z : SValuation}
    (given : NewNodesTaken σ st u act) (output : ActOutput st act u z) {ts : List RefTarget}
    (made : MadeOf (st.perform act) name ts) : ∃ h, contentIn (evalAll σ z (st.perform act)) name = some h := by
  obtain ⟨_, node⟩ := made
  have isVal : (st.perform act).isVal name = true :=
    isVal_of_node (wf_parts (perform_addsWF laws w act formed).2.wellFormed).1 node rfl
  obtain ⟨h, content⟩ := Option.isSome_iff_exists.1 (given _ node new).1
  exact ⟨h, (output.2 name isVal).symm.trans content⟩

theorem output_keeps (laws : StateLaws σ) {st : State σ} (w : WF st) {act : Act σ} (formed : act.formedIn st = true)
    {v z : SValuation} {batch : List (String × Option Held)} (fresh : ∀ n ∈ st.nodes, batch.lookup n.name = none)
    (output : ActOutput st act (v.supply batch) z) {x : String} (has : st.has x = true) :
    contentIn (evalAll σ z (st.perform act)) x = contentIn (evalAll σ v st) x := by
  obtain ⟨adds, after⟩ := perform_addsWF laws w act formed
  rw [HeldReferences.content_kept w.wellFormed after.wellFormed adds.nodes output.1 has, evalAll_supply v st batch fresh]

/-- What is admitted before an act leads to something admitted after it. -/
theorem forward_one (laws : StateLaws σ) {st : State σ} (w : WF st) {act : Act σ} (formed : act.formedIn st = true)
    {a b : ArrivalAt σ} {prior out : SValuation → Prop} (taken : ActsTaken σ st [act] a b prior out) {v : SValuation}
    (holds : prior v) (covers : CoversUnder σ st a v) :
    ∃ batch : List (String × Option Held), ∃ z, (∀ n ∈ st.nodes, batch.lookup n.name = none) ∧
      ActTaken σ st (v.supply batch) a b act ∧ ActOutput st act (v.supply batch) z ∧ out z ∧
        CoversUnder σ (st.perform act) b z := by
  cases taken with
  | cons _ _ _ _ _ _ _ _ here rest =>
    cases rest
    obtain ⟨batch, fresh, one⟩ := here v holds covers
    obtain ⟨z, cover, output⟩ :=
      FormsProof.act_covered laws w.wellFormed formed (coversUnder_supply batch fresh covers) one
    exact ⟨batch, z, fresh, one, output, ⟨v, batch, holds, covers, fresh, one, output⟩, cover⟩
  | known _ _ _ _ _ _ _ y _ _ value here rest =>
    cases rest
    obtain ⟨batch, fresh, one, content⟩ := here v holds covers
    obtain ⟨z, cover, output⟩ :=
      FormsProof.act_covered laws w.wellFormed formed (coversUnder_supply batch fresh covers) one
    exact ⟨batch, z, fresh, one, output,
      ⟨⟨v, batch, holds, covers, fresh, one, output⟩, (output.2 y value).symm.trans content⟩, cover⟩

/-- So do several acts, and each value there was before them holds the same after. -/
theorem acts_forward (laws : StateLaws σ) : ∀ {acts : List (Act σ)} {st : State σ} {a b : ArrivalAt σ}
    {prior out : SValuation → Prop} {v : SValuation}, WF st → st.actsFormed acts = true →
      ActsTaken σ st acts a b prior out → prior v → CoversUnder σ st a v →
        ∃ z, out z ∧ CoversUnder σ (st.applyAll acts) b z ∧ ∀ x, st.has x = true →
          contentIn (evalAll σ z (st.applyAll acts)) x = contentIn (evalAll σ v st) x
  | [], _, _, _, _, _, v, _, _, taken, holds, covers => by
    cases taken
    exact ⟨v, holds, covers, fun _ _ => rfl⟩
  | act :: acts, st, a, b, prior, out, v, w, formed, taken, holds, covers => by
    obtain ⟨one, rest⟩ := formed_cons formed
    obtain ⟨a', mid, head, later⟩ := FormsProof.taken_split [act] (ys := acts) taken
    obtain ⟨_, u, fresh, _, output, admitted, cover⟩ := forward_one laws w one head holds covers
    obtain ⟨z, last, final, same⟩ := acts_forward laws (RootTypes.perform_wf laws w one) rest later admitted cover
    refine ⟨z, last, final, fun x has => (same x ?_).trans (output_keeps laws w one fresh output has)⟩
    exact has_of_sub (perform_addsWF laws w act one).1.nodes has

/-- What is admitted after the acts comes of something admitted before them, where each
value there was holds the same. -/
theorem acts_backward (laws : StateLaws σ) : ∀ {acts : List (Act σ)} {st : State σ} {a b : ArrivalAt σ}
    {prior out : SValuation → Prop} {z : SValuation}, WF st → st.actsFormed acts = true →
      ActsTaken σ st acts a b prior out → out z → CoversUnder σ (st.applyAll acts) b z →
        ∃ v, prior v ∧ CoversUnder σ st a v ∧ ∀ x, st.has x = true →
          contentIn (evalAll σ z (st.applyAll acts)) x = contentIn (evalAll σ v st) x
  | [], _, _, _, _, _, z, _, _, taken, holds, covers => by
    cases taken
    exact ⟨z, holds, covers, fun _ _ => rfl⟩
  | act :: acts, st, a, b, prior, out, z, w, formed, taken, holds, covers => by
    obtain ⟨one, rest⟩ := formed_cons formed
    obtain ⟨a', mid, head, later⟩ := FormsProof.taken_split [act] (ys := acts) taken
    obtain ⟨u, admitted, _, same⟩ := acts_backward laws (RootTypes.perform_wf laws w one) rest later holds covers
    obtain ⟨v, batch, before, cover, fresh, _, output⟩ := FormsProof.from_one head u admitted
    refine ⟨v, before, cover, fun x has => (same x ?_).trans (output_keeps laws w one fresh output has)⟩
    exact has_of_sub (perform_addsWF laws w act one).1.nodes has

/-! ## The references `State.temporariesKept` lists as formed -/

/-- Those it lists after some acts. -/
def formedAfter : State σ → List String → List (Act σ) → List String
  | _, formed, [] => formed
  | st, formed, act :: acts => formedAfter (st.perform act) (st.nextFormed formed act) acts

/-- Each is one listed before the acts, or one of the acts formed it. -/
theorem formed_split {first : List (Act σ)} {st : State σ} {formed : List String} {x : String}
    (mem : x ∈ formedAfter st formed first) : x ∈ formed ∨ ∃ before act since name,
      first = before ++ act :: since ∧ act.forms? = some name ∧ ((st.applyAll before).perform act).canon name = x := by
  induction first generalizing st formed with
  | nil => exact .inl mem
  | cons act first ih =>
    rcases ih (st := st.perform act) (formed := st.nextFormed formed act) mem with
      old | ⟨before, act', since, name, rfl, forms, is⟩
    · unfold State.nextFormed at old
      split at old
      · exact .inl (List.mem_filter.1 old).1
      · split at old
        · cases old
        · rcases List.mem_append.1 old with new | old
          · obtain ⟨name, forms, is⟩ := Option.map_eq_some_iff.1 (Option.mem_toList.1 new)
            exact .inr ⟨[], act, first, name, rfl, forms, is⟩
          · exact .inl old
    · exact .inr ⟨act :: before, act', since, name, rfl, forms, is⟩

end Kernel.DescribeProof.PassedLive
