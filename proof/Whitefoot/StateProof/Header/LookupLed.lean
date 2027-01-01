module

public import Whitefoot.StateProof.Header.LookupBackedge

/-! # From a resolved incoming path to the selected summary [STATE-5]

The caller can establish resolution on the actual header version directly.
Only this last step mentions the holder's new summary or its opaque indices.
-/

@[expose] public section


namespace Kernel.StateProof.HeaderLookup

open Growing HeaderSummary HeaderArrived SavedPaths ReadKey Iterations SavedInput
open DescribeProof.SavedPlaces

variable {σ : StateSetting} {E I : State σ} {h : HeaderInfo} {nexts : List (State σ)}
  {a : ArrivalAt σ} {v : SValuation}

theorem Resolves.rename {i j : String → Option Int} {p q : SPath} {base : Place} {ty : σ.Ty}
    {proj : Option (Projection σ)} {g : Held} {z : Owned}
    (same : SamePath i j p q) (res : Resolves σ j q base ty proj g z) :
    Resolves σ i p base ty proj g z := by
  cases proj with
  | none =>
    obtain ⟨path, t, ks, walk, eq⟩ := res
    exact ⟨path, t, ks, (same_walk (σ := σ) same z ty).trans walk, eq⟩
  | some cap =>
    obtain ⟨b, es, ks, key, rest, n, loc, at_, el, hc, rfl, hn, lo, step, found, elem, tail⟩ := res
    cases same with
    | index he ss =>
      refine ⟨b, es, ks, _, _, n, loc, at_, el, hc, rfl, he.trans hn, lo, step, found, elem, ?_⟩
      simpa only [same_empty ss, same_walk (σ := σ) ss] using tail

def ProjectionAt (memo : List (String × Option Held)) (types : String → Option σ.Ty) :
    Option String → Option (Projection σ) → Prop
  | none, none => True
  | some key, some cap => contentIn memo key = some cap.capture ∧ types key = some cap.refTy
  | _, _ => False

theorem Resolves.given {t : RefTarget} {w : SValuation} {memo : List (String × Option Held)}
    {types : String → Option σ.Ty} {name : String} {g : Held} {base : Place} {ty : σ.Ty}
    {proj : Option (Projection σ)} {z : Owned} (plain : t.capture = .plain)
    (place : w.place t.root = some base) (value : contentValue memo t.ver = some z)
    (typed : types t.ver = some ty) (parent : ProjectionAt memo types t.projection proj)
    (own : w.own name = some g) (res : Resolves σ (contentIndex memo) t.path base ty proj g z) :
    t.given σ w memo types name = some g := by
  cases hp : t.projection with
  | none =>
    rw [hp] at parent
    cases proj with
    | some _ => exact False.elim parent
    | none =>
      obtain ⟨_, _, _, walk, rfl⟩ := res
      exact given_plain plain hp place value typed walk own
  | some key =>
    rw [hp] at parent
    cases proj with
    | none => exact False.elim parent
    | some cap =>
      obtain ⟨hc, ht⟩ := parent
      have eq := ProjectedWalk.address res ⟨t.root, key, some key, []⟩ rfl (w.place t.root)
      unfold RefTarget.given
      rw [plain, hp]
      simpa [Capture.isRun, Capture.mode?, Capture.isSaved, hc, ht, value] using eq

/-- A property of the input's live plain references below formals. -/
def LivePlain (I : State σ) (v : SValuation) (a : ArrivalAt σ) (P : RefTarget → Held → Prop) : Prop :=
  ∀ r x, (r, x) ∈ I.roots → I.placesKnown x = true → ((I.tyOf x).bind σ.referent).isSome = true →
    ∀ p, a.place r = some p → σ.refValid a.history p.root = true →
    ∀ t, (I.targetsOf I.nodes.length x).filter (RefTarget.selected v (evalAll σ v I)) = [t] →
    t.capture = .plain → (I.formal? t.root).isSome = true → ∀ g, a.store.get? p = some g → P t g

def Counted (I : State σ) (v : SValuation) (a : ArrivalAt σ) : Prop :=
  LivePlain I v a fun t _ => ∀ k ∈ t.path.subscripts, ∃ z,
    contentIn (evalAll σ v I) k = some (.owned (.int 64 false z)) ∧
    typedHeld σ (.owned (.int 64 false z)) (σ.int 64 false) = true

theorem counted_of_selects {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart}
    {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    (select : SelectsReferences R src env start m prior)
    {s : StrandId} {act : ActId} {p : SPt} {st : State (R.setting src)} {acts : List (Act (R.setting src))}
    {a a' : ArrivalAt (R.setting src)} {inputs out : SValuation → Prop}
    (transfer : (p, some st, acts) ∈ (R.symbolic src).transfers (R.derives src))
    (state : R.stateAt src p = some st) (standing : R.Standing src m prior s act p a inputs)
    (taken : ActsTaken (R.setting src) st acts a a' inputs out) (hv : out v)
    (covers : CoversUnder (R.setting src) (st.applyAll acts) a' v) : Counted (st.applyAll acts) v a' := by
  obtain ⟨_, source, _, counted, held⟩ := select s act p a inputs standing st acts acts [] transfer
    state (List.append_nil _).symm a' out taken v hv covers
  intro r x mem known ref q hq valid t one _ _ _ _
  obtain ⟨ty, ht⟩ := Option.isSome_iff_exists.1 ref
  obtain ⟨rt, hr, he⟩ := Option.bind_eq_some_iff.1 ht
  obtain ⟨g, hg⟩ := held r x rt mem hr (Option.isSome_iff_exists.2 ⟨ty, he⟩) known
  obtain ⟨u, hu, at_⟩ := (source r x q g rt ty mem hq valid hg hr he known).1
  rw [one] at hu
  obtain rfl : t = u := List.cons.inj hu |>.1
  exact counted r x q g rt ty mem hq valid hg hr he known t (by rw [one]; simp) at_

def ResolvedAt (E I : State σ) (h : HeaderInfo) (v : SValuation) (a : ArrivalAt σ)
    (t : RefTarget) (g : Held) : Prop :=
  let B := headerBases E h
  let S := headerSummaries E h
  let w := h.atArrival E I a v (h.indexValues I v)
  let memo := evalAll σ w S
  let bv := (B.rootVer t.root).getD ""
  ∃ base ty proj z, w.place t.root = some base ∧ S.tyOf bv = some ty ∧ contentValue memo bv = some z ∧
    ProjectionAt memo S.tyOf (B.projectionOf t.root) proj ∧
    Resolves σ (contentIndex (evalAll σ v I)) t.path base ty proj g z

theorem led_of_resolves (laws : StateLaws σ) (wf : E.WellFormed = true) (wi : I.WellFormed = true)
    (formed : h.formedIn E nexts = true) (describes : h.describesInput I = true) (known : I.known = E.known)
    (roots : ∀ r ev ty, E.rootVer r = some ev → E.tyOf ev = some ty →
      ∃ ver, I.rootVer r = some ver ∧ I.tyOf ver = some ty)
    (counted : Counted I v a)
    (resolve : LivePlain I v a fun t g => (∃ old, E.rootVer t.root = some old) → ResolvedAt E I h v a t g) :
    HeaderLed σ E I h v a := by
  unfold HeaderLed
  intro w S memo r ls hr l hl plain formal target sel g hg
  have ok := headerFormed_of formed
  have wfS := (headerExtends σ (fun _ _ => false) laws E h nexts wf formed).2.1
  have knownS := (Extend.headerSummaries_made laws (Extend.wellFormed_iff.1 wf)
    (Extend.headerOk_of formed)).rooted.known
  obtain ⟨p, t, hp, valid, one, root, number⟩ := selected_input (I := I) (a := a) (v := v) laws wf formed hr hl sel
  obtain ⟨rt, hrt⟩ := (ok.typed r ls hr).1
  obtain ⟨ev, first, typed⟩ := version_of_type hrt
  obtain ⟨x, hx, ht⟩ := roots r ev rt first typed
  have ref := ok.referent r ls hr
  rw [← ht.trans hrt.symm] at ref
  have check := List.all_eq_true.1 describes (r, ls) hr
  dsimp only at check
  rw [hx, Option.any_some] at check
  simp only [Bool.and_eq_true] at check
  have single := one
  rw [incoming_eq hx] at single
  have mem := mem_of_lookup _ hx
  have selected : t ∈ (I.targetsOf I.nodes.length x).filter (RefTarget.selected v (evalAll σ v I)) := by
    rw [single]
    exact List.mem_singleton_self _
  have inside := (List.mem_filter.1 selected).1
  obtain ⟨l', hl', hd⟩ := List.any_eq_true.1 (List.all_eq_true.1 check.1.2 t inside)
  obtain ⟨hd, allowed⟩ := Bool.and_eq_true_iff.1 hd
  have same := beq_iff_eq.1 (Bool.and_eq_true_iff.1 allowed).2
  have eq := (described_path (i := fun _ => none) (j := fun _ => none) hd "" fun _ _ _ => rfl).1
  obtain rfl : l = l' := one_location ok hr hl hl' (root.symm.trans eq.symm) (number.symm.trans same.symm)
  have cap := (described_path (i := fun _ => none) (j := fun _ => none) hd "" fun _ _ _ => rfl)
  obtain ⟨_, _, _, _, _, pc, _⟩ := cap
  have fi : (I.formal? t.root).isSome = true := by
    rw [root, formal_known wf wi known, ← formal_known wf wfS knownS]
    exact formal
  have stored : a.store.get? p = some g := by simpa only [hp, Option.bind_some] using hg
  have counts := counted r x mem check.1.1.1 ref p hp valid t single (pc plain).1 fi g stored
  obtain ⟨_, p1, p2, path, same, plainCase, _⟩ := described_path
    (i := contentIndex memo) (j := contentIndex (evalAll σ v I)) hd (nameBase h r l.root) fun x y hm => by
      rw [← indexPath_named] at hm
      obtain ⟨z, h1, _, h3⟩ := Arrived.supplied_subscripts (a := a) (w := w) ok wfS rfl hr hl one root.symm counts hm
      unfold contentIndex contentValue
      rw [h1, show contentIn memo x = _ from h3]
  rw [← indexPath_named] at same
  rw [(plainCase plain).2, List.append_nil] at path
  rw [← path] at same
  obtain ⟨base, ty, proj, z, place, type, value, parent, res⟩ :=
    resolve r x mem check.1.1.1 ref p hp valid t single (pc plain).1 fi g stored (by rw [root]; exact ok.located r ls hr l hl)
  rw [root] at place type value parent
  have own : w.own (h.summaryName r) = some g := by
    unfold w
    rw [atArrival_kept ok (List.mem_append_right _ (summary_mem hr)), withSummaries_summary ok.apart hr, hg]
  exact Resolves.given (t := target) (by simp [target, HeaderInfo.target, plain]) place value type parent own
    (Resolves.rename same res)

end Kernel.StateProof.HeaderLookup
