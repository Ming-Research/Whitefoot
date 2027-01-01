module

public import Whitefoot.HeaderStatements
public import Whitefoot.StateProof.Header.Binder
public import Whitefoot.StateProof.Header.Invariants
public import Whitefoot.StateProof.Header.SavedNames

/-!
# A header's summaries describe the references an arrival brings (part L8, #2020)

`summaryInputs_of` gives `SummaryInputs` of an arrival at a loop's header, on
entering the loop and in a further iteration alike, from what the incoming state
says of each reference it brings (`InputSelects`).

- The state has one selected target of the reference, and the header has a
  location for it (`HeaderInfo.describesInput`), so one of the header's choices
  has a value and it is the reference (`one_chosen`).
- That location's path is a prefix of the target's, and its subscripts have the
  values of the target's (`SavedNames.lean`), so the header's own target leads
  to where the reference refers (`SavedPaths.lean`).
- The header's versions follow the store where the loop changes nothing
  (`Iterations.kept_from`), so its target gives the reference itself: a path by
  the walk of the version, below a parameter by `HeaderLed`, and where only a
  prefix is kept by `HeaderPlaced` and the slots of a run (`RunInSlots`).
-/

@[expose] public section


namespace Kernel
namespace StateProof
namespace HeaderArrived

open Growing HeaderSummary SavedPaths ReadKey
open Extend (WF wellFormed_iff headerOk_of headerSummaries_made headerBases_made captureNames summaryNames
  versionNames tyOf_of_node?)
open Iterations (FromFirst SharesRoots formal?_known formalParts_of headerParts_of entry_held has_of_content
  capture_of_places range_of_mode)
open HeaderBinder (plain_agrees summaries_typed)
open HeaderInvariants (root_typed)

variable {σ : StateSetting}

/-! ## Lists -/

theorem kept_some {α : Type} {p : α → Bool} {g : α} (hp : p g = true) : (some g).filter p = some g := by
  simp [hp]

theorem nodup_of_map {α β : Type} {f : α → β} : ∀ {l : List α}, (l.map f).Nodup → l.Nodup
  | [], _ => List.nodup_nil
  | a :: l, h => by
    rw [List.map_cons, List.nodup_cons] at h
    exact List.nodup_cons.2 ⟨fun hm => h.1 (List.mem_map.2 ⟨a, hm, rfl⟩), nodup_of_map h.2⟩

/-- A filter that takes one element of a list gives it alone. -/
theorem filter_one {α β : Type} {f : α → β} {p : β → Bool} {c : α} : ∀ {l : List α}, l.Nodup → c ∈ l →
    p (f c) = true → (∀ a ∈ l, p (f a) = true → a = c) → (l.map f).filter p = [f c]
  | [], _, h, _, _ => absurd h List.not_mem_nil
  | a :: l, hd, h, hp, hone => by
    obtain ⟨hn, hd⟩ := List.nodup_cons.1 hd
    rw [List.map_cons, List.filter_cons]
    by_cases ha : p (f a) = true
    · have e := hone a List.mem_cons_self ha
      subst e
      have none_ : (l.map f).filter p = [] := by
        refine List.filter_eq_nil_iff.2 fun y hy hp' => ?_
        obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hy
        have e := hone b (List.mem_cons_of_mem _ hb) hp'
        rw [e] at hb
        exact hn hb
      rw [ite_eq_left ha, none_]
    · rw [ite_eq_right ha]
      exact filter_one hd ((List.mem_cons.1 h).resolve_left fun e => ha (e ▸ hp)) hp
        fun b hb => hone b (List.mem_cons_of_mem _ hb)

/-- Each subscript of a path has a partner in a path of its shape. -/
theorem same_partner {i j : String → Option Int} {H P : SPath} (same : SamePath i j H P) (P2 : SPath) :
    ∀ x ∈ H.subscripts, ∃ y, (x, y) ∈ H.subscripts.zip (P ++ P2).subscripts := by
  induction same with
  | nil =>
    intro x hx
    cases hx
  | field f _ ih => exact ih
  | payload v f _ ih => exact ih
  | @index a b p q _ _ ih =>
    intro x hx
    have hx' : x ∈ a :: p.subscripts := hx
    show ∃ y, (x, y) ∈ (a :: p.subscripts).zip (b :: (q ++ P2).subscripts)
    rw [List.zip_cons_cons]
    rcases List.mem_cons.1 hx' with e | hx'
    · exact ⟨b, by rw [e]; exact List.mem_cons_self⟩
    · obtain ⟨y, hy⟩ := ih x hx'
      exact ⟨y, List.mem_cons_of_mem _ hy⟩

/-! ## The targets selected -/

theorem holds_append (v : SValuation) (c d : Cond) : v.holds (c ++ d) = (v.holds c && v.holds d) := by
  unfold SValuation.holds
  exact List.all_append

/-- A target under conditions the arrival does not meet is not selected, so to
leave it out changes nothing. -/
theorem follow_selected {v : SValuation} {memo : List (String × Option Held)} {c : Cond} {ts us : List RefTarget}
    (ih : ts.filter (RefTarget.selected v memo) = us.filter (RefTarget.selected v memo)) :
    (if (!v.holds c) = true then [] else if c.isEmpty = true then ts
      else ts.map fun t : RefTarget => { t with cond := c ++ t.cond }).filter (RefTarget.selected v memo) =
    (if (!true) = true then [] else if c.isEmpty = true then us
      else us.map fun t : RefTarget => { t with cond := c ++ t.cond }).filter (RefTarget.selected v memo) := by
  have no : ¬ (!true) = true := Bool.false_ne_true
  rw [ite_eq_right no]
  cases hc : v.holds c with
  | true =>
    rw [ite_eq_right no]
    by_cases he : c.isEmpty = true
    · rw [ite_eq_left he, ite_eq_left he]
      exact ih
    · rw [ite_eq_right he, ite_eq_right he, List.filter_map, List.filter_map]
      have same : (RefTarget.selected v memo ∘ fun t : RefTarget => { t with cond := c ++ t.cond }) =
          RefTarget.selected v memo := by
        funext t
        show (v.holds (c ++ t.cond) && choiceHolds memo t.choice) = (v.holds t.cond && choiceHolds memo t.choice)
        rw [holds_append, hc, Bool.true_and]
      rw [same, ih]
  | false =>
    have yes : (!false) = true := rfl
    rw [ite_eq_left yes]
    have he : ¬ c.isEmpty = true := by
      intro he
      rw [List.isEmpty_iff.1 he] at hc
      simp [SValuation.holds] at hc
    rw [ite_eq_right he]
    refine (List.filter_eq_nil_iff.2 fun t ht => ?_).symm
    obtain ⟨u, _, rfl⟩ := List.mem_map.1 ht
    show ¬ (v.holds (c ++ u.cond) && choiceHolds memo u.choice) = true
    rw [holds_append, hc]
    simp

theorem inputs_filtered {α : Type} {p : α → Bool} (kind : NodeKind) (stored : List RefTarget → List α)
    (f g : Cond → String → List α) (h : ∀ c y, (f c y).filter p = (g c y).filter p) :
    (State.targetInputs kind stored f).filter p = (State.targetInputs kind stored g).filter p := by
  unfold State.targetInputs
  split
  · rfl
  · rfl
  · exact h _ _
  · exact h _ _
  · exact h _ _
  · rw [List.filter_flatMap, List.filter_flatMap]
    refine flatMap_same _ fun x _ => ?_
    obtain ⟨y, i⟩ := x
    exact h _ _
  · rfl

/-- The targets selected are the same whether the way to each follows only the
join inputs the arrival took or every one. -/
theorem via_selected (st : State σ) (v : SValuation) (memo : List (String × Option Held)) :
    ∀ (n : Nat) (x : String), (st.targetsVia v.holds n x).filter (RefTarget.selected v memo) =
      (st.targetsVia (fun _ => true) n x).filter (RefTarget.selected v memo)
  | 0, _ => rfl
  | n + 1, x => by
    unfold State.targetsVia
    cases st.node? (st.canon x) with
    | none => rfl
    | some node => exact inputs_filtered _ _ _ _ fun c y => follow_selected (via_selected st v memo n y)

theorem incoming_one {I : State σ} {v : SValuation} {r ver : String} {t : RefTarget} (hv : I.rootVer r = some ver)
    (sel : (I.targetsOf I.nodes.length ver).filter (RefTarget.selected v (evalAll σ v I)) = [t]) :
    incomingTargets I v r = [t] := by
  unfold incomingTargets
  rw [hv, show (some ver).toList.flatMap (I.targetsVia v.holds I.nodes.length) =
    I.targetsVia v.holds I.nodes.length ver from List.append_nil _, via_selected]
  exact sel

/-! ## The values an arrival gives a header's inputs -/

theorem choiceName_inj {h : HeaderInfo} {r r' root root' : String} {n n' : Bool}
    (e : h.choiceName r root n = h.choiceName r' root' n') : r = r' ∧ root = root' ∧ n = n' := by
  have base : ∀ (a b : String) (n : Bool), (h.choiceName a b n).toList =
      (h.name ++ (if n then " number " else " choice ")).toList ++
        (a.toList.flatMap esc ++ '@' :: (b.toList.flatMap esc ++ [])) := by
    intro a b n
    unfold HeaderInfo.choiceName
    rw [String.toList_append, String.toList_append, String.toList_append, readComponent_toList, readComponent_toList,
      show "@".toList = ['@'] by decide]
    simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil]
  have e1 := congrArg String.toList e
  rw [base, base] at e1
  have kind : n = n' := by
    rw [String.toList_append, String.toList_append, List.append_assoc, List.append_assoc] at e1
    have after := List.append_cancel_left e1
    have number : " number ".toList = [' ', 'n', 'u', 'm', 'b', 'e', 'r', ' '] := by decide
    have choice : " choice ".toList = [' ', 'c', 'h', 'o', 'i', 'c', 'e', ' '] := by decide
    cases n <;> cases n' <;> simp [number, choice] at after ⊢
  subst kind
  have at_ : Delim '@' := Or.inr (Or.inl rfl)
  obtain ⟨h3, h4⟩ := component_split _ _ (stops_cons at_ _) (stops_cons at_ _) (List.append_cancel_left e1)
  obtain ⟨h5, _⟩ := component_split _ _ stops_nil stops_nil (List.cons.inj h4).2
  exact ⟨String.toList_injective h3, String.toList_injective h5, rfl⟩

section Values

variable {h : HeaderInfo} {r : String} {ls : List HeaderLoc}

theorem withSummaries_summary (ap : HeaderSummary.Apart h) (hr : (r, ls) ∈ h.summaries) (input : State σ) (a : ArrivalAt σ)
    (v : SValuation) : (h.withSummaries input a v).own (h.summaryName r) = (a.place r).bind a.store.get? := by
  unfold HeaderInfo.withSummaries
  refine supply_own _ (lookup_agreed (List.mem_flatMap.2 ⟨(r, ls), hr, List.mem_cons_self⟩) ?_)
  intro y hy he
  obtain ⟨q, hr', hy⟩ := List.mem_flatMap.1 hy
  obtain ⟨r', ls'⟩ := q
  dsimp only at hy
  rcases List.mem_cons.1 hy with hy | hy
  · rw [hy] at he ⊢
    obtain rfl : r' = r := summaryName_inj h he
    rfl
  · obtain ⟨l, hl, hy⟩ := List.mem_map.1 hy
    rw [← hy] at he
    have he' : h.choiceName r' l.root l.numbered = h.summaryName r := he
    have off := (ap.capture _ (capture_mem hr' (List.mem_map.2 ⟨l, hl, rfl⟩))).2
    rw [he'] at off
    exact absurd (summary_mem hr) off

theorem withSummaries_choice (ap : HeaderSummary.Apart h) (hr : (r, ls) ∈ h.summaries) {l : HeaderLoc} (hl : l ∈ ls)
    (input : State σ) (a : ArrivalAt σ) (v : SValuation) :
    (h.withSummaries input a v).own (h.choiceName r l.root l.numbered) =
      if ((if ((a.place r).any fun p => σ.refValid a.history p.root) = true then
          (incomingTargets input v r).map (fun t => (t.root, t.numbered)) else []) == [(l.root, l.numbered)]) = true then
        (input.rootVer r).bind (contentIn (evalAll σ v input)) else none := by
  unfold HeaderInfo.withSummaries
  refine supply_own _ (lookup_agreed (List.mem_flatMap.2 ⟨(r, ls), hr,
    List.mem_cons_of_mem _ (List.mem_map.2 ⟨l, hl, rfl⟩)⟩) ?_)
  intro y hy he
  obtain ⟨q, hr', hy⟩ := List.mem_flatMap.1 hy
  obtain ⟨r', ls'⟩ := q
  dsimp only at hy
  rcases List.mem_cons.1 hy with hy | hy
  · rw [hy] at he
    have he' : h.summaryName r' = h.choiceName r l.root l.numbered := he
    have off := (ap.capture _ (capture_mem hr (List.mem_map.2 ⟨l, hl, rfl⟩))).2
    rw [← he'] at off
    exact absurd (summary_mem hr') off
  · obtain ⟨l', _, hy⟩ := List.mem_map.1 hy
    rw [← hy] at he ⊢
    obtain ⟨e1, e2, e3⟩ := choiceName_inj (h := h)
      (show h.choiceName r' l'.root l'.numbered = h.choiceName r l.root l.numbered from he)
    dsimp only
    rw [e1, e2, e3]

variable {st : State σ} {nexts : List (State σ)}

/-- The two batches of an arrival's values have no name in common. -/
theorem atArrival_kept (ok : HeaderFormed h st nexts) {key : String} (hk : key ∈ captureNames h ++ summaryNames h)
    (input : State σ) (a : ArrivalAt σ) (v : SValuation) (indices : String → Option Held) :
    (h.atArrival st input a v indices).own key = (h.withSummaries input a v).own key := by
  have ap := ok.apart
  have off : key ∉ versionNames h ∧ key ∉ h.indices := by
    rcases List.mem_append.1 hk with hk | hk
    · exact ⟨(ap.capture _ hk).1, fun hi => (ap.index _ hi).2.1 hk⟩
    · exact ⟨fun hv => ap.version _ hv hk, fun hi => (ap.index _ hi).2.2 hk⟩
  have hnone : (h.rootValues st a ++ h.indices.map fun key => (key, indices key)).lookup key = none := by
    refine Bounds.lookup_none_of _ fun y hy he => ?_
    rcases List.mem_append.1 hy with hy | hy
    · obtain ⟨r', hr', hy⟩ := rootValues_mem hy
      rw [hy] at he
      have e : versionName h r' = key := he
      have m : versionName h r' ∈ versionNames h := List.mem_map.2 ⟨r', List.mem_append_left _ hr', rfl⟩
      rw [e] at m
      exact off.1 m
    · obtain ⟨k, hk', hy⟩ := List.mem_map.1 hy
      rw [← hy] at he
      have e : k = key := he
      rw [e] at hk'
      exact off.2 hk'
  unfold HeaderInfo.atArrival
  simp only [SValuation.supply, hnone, Option.getD_none]

theorem atArrival_index (ok : HeaderFormed h st nexts) {key : String} (hk : key ∈ h.indices) (input : State σ)
    (a : ArrivalAt σ) (v : SValuation) (indices : String → Option Held) :
    (h.atArrival st input a v indices).own key = indices key := by
  unfold HeaderInfo.atArrival
  refine supply_own _ (lookup_agreed (List.mem_append_right _ (List.mem_map.2 ⟨key, hk, rfl⟩)) fun y hy he => ?_)
  rcases List.mem_append.1 hy with hy | hy
  · obtain ⟨r', hr', hy⟩ := rootValues_mem hy
    rw [hy] at he
    have e : versionName h r' = key := he
    have m : versionName h r' ∈ versionNames h := List.mem_map.2 ⟨r', List.mem_append_left _ hr', rfl⟩
    rw [e] at m
    exact absurd m (ok.apart.index key hk).1
  · obtain ⟨k, _, hy⟩ := List.mem_map.1 hy
    rw [← hy] at he ⊢
    have e : k = key := he
    rw [e]

end Values

/-- An input holds its own value, where that is in the range of its type. -/
theorem own_content {S : State σ} (hw : S.WellFormed = true) (w : SValuation) {x : String} {ty : σ.Ty}
    (hn : S.node? x = some ⟨x, .val .own, ty⟩) :
    contentIn (evalAll σ w S) x = (w.own x).filter fun g => inTypeRange σ g ty :=
  (node_content hw w (node?_mem hn).1).trans (evalNode_val (n := (⟨x, .val .own, ty⟩ : SNode σ)) rfl)

theorem formal_known {st T : State σ} (hw : st.WellFormed = true) (hw' : T.WellFormed = true)
    (hk : T.known = st.known) (r : String) : T.formal? r = st.formal? r := by
  rw [formal?_known hw', formal?_known hw, hk]

theorem projection_known {st T : State σ} (hw : st.WellFormed = true) (hw' : T.WellFormed = true)
    (hk : T.known = st.known) (r : String) : T.projectionOf r = st.projectionOf r := by
  unfold State.projectionOf
  rw [formal_known hw hw' hk]

theorem reference_not_owned (hl : StateLaws σ) {rt u : σ.Ty} {W : Owned} (href : σ.referent rt = some u)
    (h : typedHeld σ (.owned W) rt = true) : False := by
  unfold typedHeld at h
  rw [Bool.and_eq_true] at h
  have h2 : σ.typed W rt = true := h.2
  rw [hl.referent_no_value rt u W href] at h2
  cases h2

/-! ## What a header's target gives -/

/-- A saved reference is the holder's own, where the target fits it. -/
theorem given_saved {t : RefTarget} {l : HeaderLoc} (hc : t.capture = .saved l) {w : SValuation}
    {memo : List (String × Option Held)} {tyOf : String → Option σ.Ty} {name : String} {g : Held}
    (own : w.own name = some g) (fits : t.fits σ w memo tyOf g = true)
    (kind : ((∃ q ks, g = .ref q ks) ∧ t.capture.isRun = false) ∨
      ((∃ b es ks, g = .range b es ks) ∧ t.capture.isRun = true)) :
    t.given σ w memo tyOf name = some g := by
  have saved : t.capture.isSaved = true := by
    rw [hc]
    rfl
  unfold RefTarget.given
  rcases kind with ⟨⟨q, ks, rfl⟩, run⟩ | ⟨⟨b, es, ks, rfl⟩, run⟩
  · simp [run, saved, own, fits]
  · simp [run, own, fits]

/-- A path below a root of its own gives the place the walk of the root's
version leads to. -/
theorem given_plain {t : RefTarget} (hc : t.capture = .plain) (hproj : t.projection = none) {w : SValuation}
    {memo : List (String × Option Held)} {tyOf : String → Option σ.Ty} {name : String} {p : Place} {W : Owned}
    {bty ty' : σ.Ty} {r : Path} {ks : List Place} (hp : w.place t.root = some p)
    (hW : contentValue memo t.ver = some W) (hty : tyOf t.ver = some bty)
    (walk : walkPath σ (contentIndex memo) W bty t.path = some (r, ty'))
    (own : w.own name = some (.ref ⟨p.root, p.path ++ r⟩ ks)) :
    t.given σ w memo tyOf name = some (.ref ⟨p.root, p.path ++ r⟩ ks) := by
  unfold RefTarget.given
  rw [hc, hproj, hp, hW, hty]
  simp [Capture.isRun, Capture.mode?, Capture.isSaved, walk, own, Held.selectors]

/-! ## An arrival at a header -/

/-- What an incoming state says of a reference a live root holds at an arrival:
the clauses of `SelectsReferences` and `TypesReferents` for the root. -/
structure Selects (I : State σ) (a : ArrivalAt σ) (v : SValuation) (ver : String) (g : Held) (ty : σ.Ty) :
    Prop where
  source : SelectedSource σ I v a.store ver g ty
  slots : RunInSlots σ I v ver g
  counted : SubscriptsCounted σ I v a.store ver g ty
  there : ReferentThere σ a.store ty g

structure InputSelects (I : State σ) (a : ArrivalAt σ) (v : SValuation) : Prop where
  held : ∀ r ver t, I.rootVer r = some ver → I.tyOf ver = some t → (σ.referent t).isSome = true →
    I.placesKnown ver = true → ∃ g, contentIn (evalAll σ v I) ver = some g
  live : ∀ r ver p g t ty, I.rootVer r = some ver → a.place r = some p → σ.refValid a.history p.root = true →
    contentIn (evalAll σ v I) ver = some g → I.tyOf ver = some t → σ.referent t = some ty →
    I.placesKnown ver = true → I.readsTarget ver = true → Selects I a v ver g ty

/-- An arrival at a loop's header that the incoming state `I` covers, `E` being
the state on entering the loop and `w` the valuation the arrival gives the
header. -/
structure Arrived (E I : State σ) (h : HeaderInfo) (nexts : List (State σ)) (a0 a : ArrivalAt σ)
    (v0 v w : SValuation) : Prop where
  laws : StateLaws σ
  wf : E.WellFormed = true
  formed : h.formedIn E nexts = true
  listed : h.keptByNexts E nexts = true
  source : I = E ∨ I ∈ nexts
  shares : SharesRoots E I
  roots : ∀ r ev ty, E.rootVer r = some ev → E.tyOf ev = some ty →
    ∃ ver, I.rootVer r = some ver ∧ I.tyOf ver = some ty
  covers : CoversUnder σ I a v
  first : FromFirst E h a0 v0 a v
  describes : h.describesInput I = true
  values : w = h.atArrival E I a v (h.indexValues I v)

namespace Arrived

variable {E I : State σ} {h : HeaderInfo} {nexts : List (State σ)} {a0 a : ArrivalAt σ} {v0 v w : SValuation}

theorem ok (A : Arrived E I h nexts a0 a v0 v w) : HeaderFormed h E nexts := headerFormed_of A.formed

theorem wfS (A : Arrived E I h nexts a0 a v0 v w) : (headerSummaries E h).WellFormed = true :=
  (headerExtends σ (fun _ _ => false) A.laws E h nexts A.wf A.formed).2.1

theorem sub (A : Arrived E I h nexts a0 a v0 v w) : ∀ n ∈ E.nodes, n ∈ (headerSummaries E h).nodes :=
  (headerExtends σ (fun _ _ => false) A.laws E h nexts A.wf A.formed).1.1.1

theorem inputs (A : Arrived E I h nexts a0 a v0 v w) : Kernel.HeaderInputs σ E h a v w := by
  rw [A.values]
  exact (atArrival_inputs A.ok _ A.covers.1 A.covers.2.1).1

theorem knownS (A : Arrived E I h nexts a0 a v0 v w) : (headerSummaries E h).known = E.known :=
  (headerSummaries_made A.laws (wellFormed_iff.1 A.wf) (headerOk_of A.formed)).rooted.known

/-- What the header's values keep of the state on entering the loop. -/
theorem kept (A : Arrived E I h nexts a0 a v0 v w) {y : String} (hy : E.has y = true) :
    contentIn (evalAll σ w (headerSummaries E h)) y = contentIn (evalAll σ v0 E) y := by
  rw [content_cases w A.wf A.wfS A.sub (Or.inl hy)]
  obtain ⟨n, hn, rfl⟩ := node_of_has hy
  exact ((A.first.inputs n hn).trans (A.inputs.1 n hn)).symm

/-- The incoming state and the header reach a root's place the same way: at the
place itself, or, of a range parameter's referent, through the run it was
given. -/
theorem parent_at (A : Arrived E I h nexts a0 a v0 v w) {root ev : String} {p : Place}
    (hr : E.rootVer root = some ev) (hp : a.place root = some p) :
    ∃ parent, ParentAt (E.projectionOf root) p parent ∧
      parentIn (evalAll σ v I) (E.projectionOf root) p = some parent ∧
      parentIn (evalAll σ w (headerSummaries E h)) (E.projectionOf root) p = some parent := by
  cases hc : E.projectionOf root with
  | none => exact ⟨.ref p, Or.inl ⟨rfl, rfl⟩, rfl, rfl⟩
  | some c =>
    obtain ⟨d, hf, hm, rfl⟩ := projection_formal hc
    have mem : (root, ev) ∈ E.roots := mem_of_lookup _ hr
    obtain ⟨p1, _, agree1⟩ := A.first.covers.2.2.2.1 (root, ev) mem
    unfold RootAgreement at agree1
    dsimp only at agree1
    rw [hf] at agree1
    obtain ⟨c1, ty1, F1⟩ := formalParts_of A.laws agree1
    obtain ⟨⟨pv, pmem⟩, plain, _⟩ :=
      (headerParts_of A.laws A.formed).params _ (known_of_formal hf) d.parameter List.mem_cons_self
    have first : a0.capture d = some c1 :=
      (entry_held A.first.covers pmem plain (has_of_content F1.parameter)).symm.trans F1.parameter
    obtain ⟨ver, hver, _⟩ := A.roots root ev ty1 hr F1.verTy
    obtain ⟨p2, hp2, agree2⟩ := A.covers.2.2.2.1 (root, ver) (mem_of_lookup _ hver)
    obtain rfl : p2 = p := Option.some.inj ((show a.place root = some p2 from hp2).symm.trans hp)
    have formalI := formal_known A.wf A.shares.wf A.shares.known
    unfold RootAgreement at agree2
    dsimp only at agree2
    rw [formalI, hf] at agree2
    obtain ⟨c2, ty2, F2⟩ := formalParts_of A.laws agree2
    obtain ⟨pv', pmem', _⟩ := A.shares.roots _ pmem
    have second : a.capture d = some c2 :=
      (entry_held A.covers pmem' ((formalI _).trans plain) (has_of_content F2.parameter)).symm.trans F2.parameter
    have same : a.capture d = a0.capture d := capture_of_places (A.first.place _ ⟨pv, pmem⟩) A.first.entry
    obtain rfl : c1 = c2 := Option.some.inj (first.symm.trans (same.symm.trans second))
    obtain ⟨b, es, ks, rfl, _⟩ := range_of_mode F2.held hm
    have held := F2.held
    simp only [captureTyped, Bool.and_eq_true] at held
    obtain ⟨⟨⟨⟨_, hb⟩, _⟩, _⟩, hall⟩ := held
    refine ⟨.range b es ks, Or.inr ⟨d.capture, b, es, ks, rfl, rfl, fun e he => ?_⟩, F2.capture,
      (A.kept (has_of_content F1.capture)).trans F1.capture⟩
    cases hel : σ.element ty2 with
    | none =>
      rw [hel] at hall
      cases hall
    | some el =>
      rw [hel] at hall
      have h1 : ((b : Place).covers e && _) = true := List.all_eq_true.1 hall e he
      rw [Bool.and_eq_true] at h1
      rw [beq_iff_eq.1 hb]
      exact h1.1

/-- The version a target of the header names. -/
theorem base_version (A : Arrived E I h nexts a0 a v0 v w) {root ev : String} {ty : σ.Ty}
    (hr : E.rootVer root = some ev) (ht : E.tyOf ev = some ty) :
    ∃ bv, (headerBases E h).rootVer root = some bv ∧ (headerSummaries E h).tyOf bv = some ty ∧
      (h.summaries.any (·.1 == root) = false → (headerSummaries E h).rootVer root = some bv) := by
  have sh := summariesShape A.ok
  cases hs : h.summaries.any (·.1 == root) with
  | true =>
    have hm : root ∈ h.summaries.map (·.1) := by
      obtain ⟨x, hx, he⟩ := List.any_eq_true.1 hs
      exact List.mem_map.2 ⟨x, hx, beq_iff_eq.1 he⟩
    exact ⟨ev, (sh.summarized root hm).trans hr,
      (headerSummaries_made A.laws (wellFormed_iff.1 A.wf) (headerOk_of A.formed)).rooted.adds.kept.tyOf _ ht,
      fun h => by cases h⟩
  | false =>
    obtain ⟨sv, h1, h2⟩ := summaries_typed A.laws A.wf A.formed hr ht
    have hm : root ∉ h.summaries.map (·.1) := by
      intro hm
      obtain ⟨x, hx, he⟩ := List.mem_map.1 hm
      exact List.any_eq_false.1 hs x hx (beq_iff_eq.2 he)
    exact ⟨sv, (sh.others root hm).symm.trans h1, h2, fun _ => h1⟩

/-- A version of the header's of a root no parameter refers to and that it does
not summarize holds what the store does. -/
theorem follows (A : Arrived E I h nexts a0 a v0 v w) {root sv : String}
    (hv : (headerSummaries E h).rootVer root = some sv) (plain : E.formal? root = none)
    (hs : h.summaries.any (·.1 == root) = false) :
    ∃ p, a.place root = some p ∧
      a.store.get? p = contentIn (evalAll σ w (headerSummaries E h)) sv := by
  obtain ⟨p, hp, agree⟩ := Iterations.kept_from A.laws A.wf A.formed A.listed A.source A.shares A.covers A.first
    A.inputs.1 A.inputs.2.2.2 (r := (root, sv)) (mem_of_lookup _ hv) hs
  unfold RootAgreement at agree
  dsimp only at agree
  rw [formal_known A.wf A.wfS A.knownS, plain] at agree
  exact ⟨p, hp, agree.1⟩

variable {r : String} {ls : List HeaderLoc}

theorem own_summary (A : Arrived E I h nexts a0 a v0 v w) (hr : (r, ls) ∈ h.summaries) :
    w.own (h.summaryName r) = (a.place r).bind a.store.get? := by
  rw [A.values, atArrival_kept A.ok (List.mem_append_right _ (summary_mem hr)), withSummaries_summary A.ok.apart hr]

theorem choice_content (A : Arrived E I h nexts a0 a v0 v w) (hr : (r, ls) ∈ h.summaries) {l : HeaderLoc}
    (hl : l ∈ ls) {rty : σ.Ty} (hty : E.versionType r [] = some rty) :
    contentIn (evalAll σ w (headerSummaries E h)) (h.choiceName r l.root l.numbered) =
      (if ((if ((a.place r).any fun p => σ.refValid a.history p.root) = true then
          (incomingTargets I v r).map (fun t => (t.root, t.numbered)) else []) == [(l.root, l.numbered)]) = true then
        (I.rootVer r).bind (contentIn (evalAll σ v I)) else none).filter fun g => inTypeRange σ g rty := by
  have hx : h.choiceName r l.root l.numbered ∈ h.choiceNames r ls := List.mem_map.2 ⟨l, hl, rfl⟩
  rw [own_content A.wfS w ((summariesShape A.ok).choices r ls hr _ hx rty hty)]
  congr 1
  rw [A.values, atArrival_kept A.ok (List.mem_append_left _ (capture_mem hr hx)),
    withSummaries_choice A.ok.apart hr hl]

theorem summary_targets (A : Arrived E I h nexts a0 a v0 v w) (hr : (r, ls) ∈ h.summaries) :
    (headerSummaries E h).targetsOf (headerSummaries E h).nodes.length (h.summaryName r) =
      ls.map (h.target (headerBases E h) r) := by
  obtain ⟨ty, _, D⟩ := (summariesShape A.ok).done r ls hr
  exact targetsOf_node A.wfS (node?_mem D.value).1

theorem target_selected (bases : State σ) (w : SValuation) (memo : List (String × Option Held)) (r : String)
    (l : HeaderLoc) :
    (h.target bases r l).selected w memo = (contentIn memo (h.choiceName r l.root l.numbered)).isSome := rfl

/-- What the header's cover check says of a holder. -/
theorem described (A : Arrived E I h nexts a0 a v0 v w) (hr : (r, ls) ∈ h.summaries) {ver : String}
    (hv : I.rootVer r = some ver) : I.placesKnown ver = true ∧ I.readsTarget ver = true ∧
      ∀ t ∈ I.targetsOf I.nodes.length ver, ∃ l ∈ ls, l.describes t = true ∧
        (!l.cover || !t.entriesLength || (I.projectionOf t.root).isNone || !t.path.isEmpty) = true ∧
        l.numbered = t.numbered := by
  have D := List.all_eq_true.1 A.describes (r, ls) hr
  dsimp only at D
  rw [hv] at D
  simp only [Option.any_some, Bool.and_eq_true] at D
  refine ⟨D.1.1.1, D.1.1.2, fun t ht => ?_⟩
  obtain ⟨l, hl, hd⟩ := List.any_eq_true.1 (List.all_eq_true.1 D.1.2 t ht)
  obtain ⟨fits, allowed⟩ := Bool.and_eq_true_iff.1 hd
  obtain ⟨apart, number⟩ := Bool.and_eq_true_iff.1 allowed
  exact ⟨l, hl, fits, apart, beq_iff_eq.1 number⟩

/-- The value a location's choice gets where the incoming state selects one
target of the holder: the reference, for the location of the target's root of
the target's kind. -/
theorem choice_taken {ts : List RefTarget} {t : RefTarget} {l : HeaderLoc} {b : Bool} {x : Option Held}
    (one : ts = [t]) (live : b = true) :
    (if ((if b = true then ts.map (fun t => (t.root, t.numbered)) else []) == [(l.root, l.numbered)]) = true then x
      else none) = if t.root = l.root ∧ t.numbered = l.numbered then x else none := by
  subst one
  subst live
  by_cases e : t.root = l.root <;> by_cases n : t.numbered = l.numbered <;> simp [e, n]

/-- Where the holder is live, the choice of the location of the selected
target's root has the reference, and no other choice has a value. -/
theorem choice_live (A : Arrived E I h nexts a0 a v0 v w) (hr : (r, ls) ∈ h.summaries) {ver : String} {p : Place}
    {g : Held} {rty : σ.Ty} {t : RefTarget} {l : HeaderLoc} (hl : l ∈ ls) (hty : E.versionType r [] = some rty)
    (hv : I.rootVer r = some ver) (hp : a.place r = some p) (valid : σ.refValid a.history p.root = true)
    (hcon : contentIn (evalAll σ v I) ver = some g) (range : inTypeRange σ g rty = true)
    (one : incomingTargets I v r = [t]) :
    contentIn (evalAll σ w (headerSummaries E h)) (h.choiceName r l.root l.numbered) =
      if t.root = l.root ∧ t.numbered = l.numbered then some g else none := by
  have live : ((a.place r).any fun p => σ.refValid a.history p.root) = true := by
    rw [hp]
    exact valid
  have saved : (I.rootVer r).bind (contentIn (evalAll σ v I)) = some g := by
    rw [hv]
    exact hcon
  rw [A.choice_content hr hl hty, choice_taken one live, saved]
  by_cases e : t.root = l.root ∧ t.numbered = l.numbered
  · rw [ite_eq_left e]
    exact kept_some range
  · rw [ite_eq_right e]
    rfl

/-- A location is listed once for a holder. -/
theorem locations_nodup (A : Arrived E I h nexts a0 a v0 v w) (hr : (r, ls) ∈ h.summaries) : ls.Nodup := by
  have captures : (captureNames h).Nodup := (List.nodup_append.1 (List.nodup_append.1 A.ok.nodup).1).2.1
  have choices : (h.choiceNames r ls).Nodup := flatMap_nodup captures (r, ls) hr
  exact nodup_of_map (f := fun l : HeaderLoc => h.choiceName r l.root l.numbered) choices

/-- Where one location's choice alone has a value, its target alone is
selected. -/
theorem filter_choice {bases : State σ} {w : SValuation} {memo : List (String × Option Held)} {l : HeaderLoc} {g : Held}
    (nodup : ls.Nodup) (hl : l ∈ ls) (chosen : contentIn memo (h.choiceName r l.root l.numbered) = some g)
    (others : ∀ l' ∈ ls, l' ≠ l → contentIn memo (h.choiceName r l'.root l'.numbered) = none) :
    (ls.map (h.target bases r)).filter (RefTarget.selected w memo) = [h.target bases r l] := by
  refine filter_one nodup hl ?_ fun l' hl' hs => ?_
  · rw [target_selected, chosen]
    rfl
  · by_cases e : l' = l
    · exact e
    · rw [target_selected, others l' hl' e] at hs
      exact absurd hs Bool.false_ne_true

/-- Where the holder is live, one location's choice has a value, the reference
the holder has: the one of the root of the target the incoming state selects. -/
theorem choice_chosen (A : Arrived E I h nexts a0 a v0 v w) (hr : (r, ls) ∈ h.summaries) {ver : String} {p : Place}
    {g : Held} {rty : σ.Ty} {t : RefTarget} {l : HeaderLoc} (hl : l ∈ ls) (hty : E.versionType r [] = some rty)
    (hv : I.rootVer r = some ver) (hp : a.place r = some p) (valid : σ.refValid a.history p.root = true)
    (hcon : contentIn (evalAll σ v I) ver = some g) (range : inTypeRange σ g rty = true)
    (one : incomingTargets I v r = [t]) (root : l.root = t.root) (number : l.numbered = t.numbered) :
    contentIn (evalAll σ w (headerSummaries E h)) (h.choiceName r l.root l.numbered) = some g := by
  rw [A.choice_live hr hl hty hv hp valid hcon range one]
  exact ite_eq_left ⟨root.symm, number.symm⟩

theorem choice_others (A : Arrived E I h nexts a0 a v0 v w) (hr : (r, ls) ∈ h.summaries) {ver : String} {p : Place}
    {g : Held} {rty : σ.Ty} {t : RefTarget} {l : HeaderLoc} (hl : l ∈ ls) (hty : E.versionType r [] = some rty)
    (hv : I.rootVer r = some ver) (hp : a.place r = some p) (valid : σ.refValid a.history p.root = true)
    (hcon : contentIn (evalAll σ v I) ver = some g) (range : inTypeRange σ g rty = true)
    (one : incomingTargets I v r = [t]) (root : l.root = t.root) (number : l.numbered = t.numbered) :
    ∀ l' ∈ ls, l' ≠ l → contentIn (evalAll σ w (headerSummaries E h)) (h.choiceName r l'.root l'.numbered) = none := by
  intro l' hl' ne
  rw [A.choice_live hr hl' hty hv hp valid hcon range one]
  exact ite_eq_right fun e => ne (one_location A.ok hr hl' hl (e.1.symm.trans root.symm)
    (e.2.symm.trans number.symm))

/-- So the header selects one target of the holder. -/
theorem one_chosen (A : Arrived E I h nexts a0 a v0 v w) (hr : (r, ls) ∈ h.summaries) {ver : String} {p : Place}
    {g : Held} {rty : σ.Ty} {t : RefTarget} {l : HeaderLoc} (hl : l ∈ ls) (hty : E.versionType r [] = some rty)
    (hv : I.rootVer r = some ver) (hp : a.place r = some p) (valid : σ.refValid a.history p.root = true)
    (hcon : contentIn (evalAll σ v I) ver = some g) (range : inTypeRange σ g rty = true)
    (one : incomingTargets I v r = [t]) (root : l.root = t.root) (number : l.numbered = t.numbered) :
    contentIn (evalAll σ w (headerSummaries E h)) (h.choiceName r l.root l.numbered) = some g ∧
      ((headerSummaries E h).targetsOf (headerSummaries E h).nodes.length (h.summaryName r)).filter
        (RefTarget.selected w (evalAll σ w (headerSummaries E h))) = [h.target (headerBases E h) r l] := by
  have chosen := A.choice_chosen hr hl hty hv hp valid hcon range one root number
  have others := A.choice_others hr hl hty hv hp valid hcon range one root number
  have alone := filter_choice (bases := headerBases E h) (w := w) (A.locations_nodup hr) hl chosen others
  rw [← A.summary_targets hr] at alone
  exact ⟨chosen, alone⟩

/-- Each subscript of the header's path has the value of its partner in the
incoming target's path, a value of `u64`. -/
theorem supplied_subscripts (ok : HeaderFormed h E nexts)
    (wfS : (headerSummaries E h).WellFormed = true) (values : w = h.atArrival E I a v (h.indexValues I v))
    (hr : (r, ls) ∈ h.summaries)
    {t : RefTarget} {l : HeaderLoc} (hl : l ∈ ls) (one : incomingTargets I v r = [t])
    (root : l.root = t.root) (counted : ∀ x ∈ t.path.subscripts, ∃ z,
      contentIn (evalAll σ v I) x = some (.owned (.int 64 false z)) ∧
      typedHeld σ (.owned (.int 64 false z)) (σ.int 64 false) = true) {x y : String}
    (hm : (x, y) ∈ (h.indexPath r l.root l.path).subscripts.zip t.path.subscripts) :
    ∃ z, contentIn (evalAll σ v I) y = some (.owned (.int 64 false z)) ∧
      typedHeld σ (.owned (.int 64 false z)) (σ.int 64 false) = true ∧
      contentIn (evalAll σ w (headerSummaries E h)) x = some (.owned (.int 64 false z)) := by
  obtain ⟨hx, hy⟩ := List.of_mem_zip hm
  obtain ⟨z, h1, h2⟩ := counted y hy
  have listed : x ∈ h.indices :=
    List.mem_eraseDups.2 (List.mem_flatMap.2 ⟨(r, ls), hr, List.mem_flatMap.2 ⟨l, hl, hx⟩⟩)
  refine ⟨z, h1, h2, ?_⟩
  rw [own_content wfS w ((summariesShape ok).indices x listed), values, atArrival_index ok listed,
    indexValues_at ok hr hl one root hm h1]
  exact kept_some (inTypeRange_of_typedHeld h2)

theorem subscript_values (A : Arrived E I h nexts a0 a v0 v w) (hr : (r, ls) ∈ h.summaries)
    {t : RefTarget} {l : HeaderLoc} (hl : l ∈ ls) (one : incomingTargets I v r = [t])
    (root : l.root = t.root) (counted : ∀ x ∈ t.path.subscripts, ∃ z,
      contentIn (evalAll σ v I) x = some (.owned (.int 64 false z)) ∧
      typedHeld σ (.owned (.int 64 false z)) (σ.int 64 false) = true) {x y : String}
    (hm : (x, y) ∈ (h.indexPath r l.root l.path).subscripts.zip t.path.subscripts) :
    ∃ z, contentIn (evalAll σ v I) y = some (.owned (.int 64 false z)) ∧
      typedHeld σ (.owned (.int 64 false z)) (σ.int 64 false) = true ∧
      contentIn (evalAll σ w (headerSummaries E h)) x = some (.owned (.int 64 false z)) :=
  supplied_subscripts A.ok A.wfS A.values hr hl one root counted hm

/-! ### A live holder -/

/-- What `summaryAgreement` asks of the target a live holder selects. -/
structure Agrees (w : SValuation) (S : State σ) (s : Store) (name : String) (t : RefTarget) (g : Held) (ty : σ.Ty) :
    Prop where
  choice : ∃ key, t.choice = some key ∧ contentIn (evalAll σ w S) key = some g
  counted : ∀ x ∈ t.path.subscripts, ∃ z, contentIn (evalAll σ w S) x = some (.owned (.int 64 false z)) ∧
    typedHeld σ (.owned (.int 64 false z)) (σ.int 64 false) = true
  leads : targetAt σ S w s t g ty = true
  gives : t.given σ w (evalAll σ w S) S.tyOf name = some g

theorem live_agrees (A : Arrived E I h nexts a0 a v0 v w) (led : HeaderLed σ E I h v a)
    (named : HeaderPlaced σ E I h v a) (hr : (r, ls) ∈ h.summaries) {ver : String} {p : Place} {g : Held}
    {rty ty : σ.Ty} (hty : E.versionType r [] = some rty) (hv : I.rootVer r = some ver) (hp : a.place r = some p)
    (hg : a.store.get? p = some g) (valid : σ.refValid a.history p.root = true)
    (hcon : contentIn (evalAll σ v I) ver = some g) (range : inTypeRange σ g rty = true)
    (K : Selects I a v ver g ty) :
    ∃ t, ((headerSummaries E h).targetsOf (headerSummaries E h).nodes.length (h.summaryName r)).filter
        (RefTarget.selected w (evalAll σ w (headerSummaries E h))) = [t] ∧
      Agrees w (headerSummaries E h) a.store (h.summaryName r) t g ty := by
  obtain ⟨t0, hsel, hat⟩ := K.source
  have mem0 : t0 ∈ (I.targetsOf I.nodes.length ver).filter (RefTarget.selected v (evalAll σ v I)) := by
    rw [hsel]
    exact List.mem_singleton_self _
  have one := incoming_one hv hsel
  obtain ⟨l, hl, hd, apart, number⟩ := (A.described hr hv).2.2 t0 (List.mem_filter.1 mem0).1
  -- The location's path, and the values of its subscripts.
  obtain ⟨root, _⟩ := described_path (i := fun _ => none) (j := fun _ => none) hd
    (nameBase h r l.root) fun _ _ _ => rfl
  have values : ∀ x y, (x, y) ∈ (h.indexPath r l.root l.path).subscripts.zip t0.path.subscripts →
      ∃ z, contentIn (evalAll σ v I) y = some (.owned (.int 64 false z)) ∧
        typedHeld σ (.owned (.int 64 false z)) (σ.int 64 false) = true ∧
        contentIn (evalAll σ w (headerSummaries E h)) x = some (.owned (.int 64 false z)) :=
    fun x y hm => A.subscript_values hr hl one root (K.counted t0 mem0 hat) hm
  obtain ⟨_, p1, p2, path, same, plainCase, savedCase⟩ := described_path
    (i := contentIndex (evalAll σ w (headerSummaries E h))) (j := contentIndex (evalAll σ v I)) hd (nameBase h r l.root) fun x y hm => by
      rw [← indexPath_named] at hm
      obtain ⟨z, h1, _, h3⟩ := values x y hm
      unfold contentIndex contentValue
      rw [h1, h3]
  rw [← indexPath_named] at same
  obtain ⟨chosen, selected⟩ := A.one_chosen hr hl hty hv hp valid hcon range one root number
  -- Where the incoming state's target leads.
  obtain ⟨p0, ver0, baseTy, hp0, hver0, _, hbase, hs⟩ := sourceAt_of_targetAt (v' := v) (memo := evalAll σ v I)
    (tyOf := I.tyOf) hat (fun _ _ => rfl) (fun _ _ => ⟨rfl, rfl⟩) (fun _ _ => rfl) rfl
  have base0 : v.place t0.root = some p0 ∧ I.rootVer t0.root = some ver0 := ⟨hp0, hver0⟩
  rw [← root] at hp0 hver0 hs
  have wfE := wellFormed_iff.1 A.wf
  obtain ⟨ev, hev⟩ := A.ok.located r ls hr l hl
  obtain ⟨ety, hety⟩ := root_typed wfE hev
  obtain ⟨ver1, h1, h2⟩ := A.roots l.root ev ety hev hety
  obtain rfl : ver0 = ver1 := Option.some.inj (hver0.symm.trans h1)
  obtain rfl : baseTy = ety := Option.some.inj (hbase.symm.trans h2)
  have placed0 : a.place l.root = some p0 := by
    rw [← A.covers.2.1]
    exact hp0
  have placedW : w.place l.root = some p0 := by
    rw [A.inputs.2.2.1]
    exact placed0
  have projI : I.projectionOf l.root = E.projectionOf l.root :=
    projection_known A.wf A.shares.wf A.shares.known l.root
  have projS : (headerSummaries E h).projectionOf l.root = E.projectionOf l.root :=
    projection_known A.wf A.wfS A.knownS l.root
  have madeB := headerBases_made wfE (headerOk_of A.formed)
  have projB : (headerBases E h).projectionOf l.root = E.projectionOf l.root :=
    projection_known A.wf madeB.wf.wellFormed madeB.rooted.known l.root
  rw [projI] at hs
  obtain ⟨sv, hsv, hsty⟩ := summaries_typed A.laws A.wf A.formed hev hety
  have isVer := (wellFormed_iff.1 A.wfS).rootsVer (l.root, sv) (mem_of_lookup _ hsv)
  obtain ⟨bv, hbv, hbty, unsummarized⟩ := A.base_version hev hety
  obtain ⟨parent, hpar, hpI, hpS⟩ := A.parent_at hev placed0
  have own : w.own (h.summaryName r) = some g := by
    rw [A.own_summary hr, hp]
    exact hg
  have ledAt : l.plain = true → ((headerSummaries E h).formal? l.root).isSome = true →
      (h.target (headerBases E h) r l).given σ w (evalAll σ w (headerSummaries E h)) (headerSummaries E h).tyOf
        (h.summaryName r) = some g := by
    intro hplain hformal
    have hsel' : (h.target (headerBases E h) r l).selected w (evalAll σ w (headerSummaries E h)) = true := by
      rw [target_selected, chosen]
      rfl
    have e := A.values
    subst e
    exact led r ls hr l hl hplain hformal hsel' g (by rw [hp]; exact hg)
  have namedAt : l.plain = false → ∀ q ∈ heldPlaces g,
      (h.target (headerBases E h) r l).placed σ l (w.place l.root)
        ((h.target (headerBases E h) r l).projection.bind (contentIn (evalAll σ w (headerSummaries E h))))
        ((headerSummaries E h).tyOf (h.target (headerBases E h) r l).ver)
        (contentValue (evalAll σ w (headerSummaries E h)) (h.target (headerBases E h) r l).ver)
        (savedType σ (((h.target (headerBases E h) r l).choice.bind (headerSummaries E h).tyOf).bind σ.referent) g)
        q = true := by
    intro hplain q hq
    have hsel' : (h.target (headerBases E h) r l).selected w (evalAll σ w (headerSummaries E h)) = true := by
      rw [target_selected, chosen]
      rfl
    have e := A.values
    subst e
    have := named r ls hr l hl hplain hsel' g (by rw [hp]; exact hg) q hq
    cases g <;> exact this
  refine ⟨_, selected, ?_⟩
  have tcap : (h.target (headerBases E h) r l).capture = if l.plain then .plain else .saved l := rfl
  have tver : (h.target (headerBases E h) r l).ver = bv := by
    show ((headerBases E h).rootVer l.root).getD "" = bv
    rw [hbv]
    rfl
  have tproj : (h.target (headerBases E h) r l).projection = E.projectionOf l.root := projB
  have tpath : (h.target (headerBases E h) r l).path = h.indexPath r l.root l.path := rfl
  have troot : (h.target (headerBases E h) r l).root = l.root := rfl
  have tchoice : (h.target (headerBases E h) r l).choice = some (h.choiceName r l.root l.numbered) := rfl
  have tnum : (h.target (headerBases E h) r l).entriesLength = l.entriesLength := rfl
  generalize h.target (headerBases E h) r l = t at tcap tver tproj tpath troot tchoice tnum ledAt namedAt ⊢
  rw [← tpath] at same
  have counted : ∀ x ∈ t.path.subscripts, ∃ z,
      contentIn (evalAll σ w (headerSummaries E h)) x = some (.owned (.int 64 false z)) ∧
      typedHeld σ (.owned (.int 64 false z)) (σ.int 64 false) = true := by
    intro x hx
    obtain ⟨y, hy⟩ := same_partner same p2 x hx
    rw [← path, tpath] at hy
    obtain ⟨z, _, h2, h3⟩ := values x y hy
    exact ⟨z, h3, h2⟩
  cases hplain : l.plain with
  | true =>
    rw [hplain] at tcap
    have tcap : t.capture = .plain := tcap
    obtain ⟨cap0, e2⟩ := plainCase hplain
    rw [e2, List.append_nil] at path
    rw [← path] at same
    have hs' : SourceAt (evalAll σ w (headerSummaries E h)) (headerSummaries E h).tyOf a.store (E.projectionOf l.root)
        p0 baseTy ty t g := sourceAt_plain (hpS.trans hpI.symm) same cap0 tcap hs
    refine ⟨⟨_, tchoice, chosen⟩, counted, ?_, ?_⟩
    · exact targetAt_of (p := p0) (baseTy := baseTy) (ver := sv) (Or.inl tcap) (by rw [troot]; exact placedW)
        (by rw [troot]; exact hsv) isVer hsty (by rw [troot, projS]; exact hs')
    · cases hf : E.formal? l.root with
      | some d => exact ledAt hplain (by rw [formal_known A.wf A.wfS A.knownS, hf]; rfl)
      | none =>
        have noProj : E.projectionOf l.root = none := by
          unfold State.projectionOf
          rw [hf]
          rfl
        rw [noProj] at hs' tproj
        cases g with
        | owned _ => exact hs'.elim
        | range b es ks =>
          have run := hs'.1
          rw [tcap] at run
          cases run
        | ref q ks =>
          rcases hs' with ⟨_, _, x, hx, hq⟩ | ⟨h1, _⟩ | ⟨_, hn, _⟩ | ⟨_, _, _, _, h1, _⟩
          · obtain rfl : (Held.ref p0) = x := Option.some.inj hx
            obtain ⟨u, hu, _⟩ := K.there
            obtain ⟨W, steps, ty', hW, e, walk, _⟩ := selected_ref hq (show ownedAt a.store q = some u from hu)
            subst e
            -- A root the header summarizes holds a reference.
            have alone : h.summaries.any (·.1 == l.root) = false := by
              cases hany : h.summaries.any (·.1 == l.root) with
              | false => rfl
              | true =>
                exfalso
                obtain ⟨⟨r', ls'⟩, hr', he⟩ := List.any_eq_true.1 hany
                have he : r' = l.root := beq_iff_eq.1 he
                have href := A.ok.referent r' ls' hr'
                obtain ⟨rt, hrt⟩ := (A.ok.typed r' ls' hr').1
                rw [hrt] at href
                obtain ⟨u', hu'⟩ := Option.isSome_iff_exists.1 href
                obtain ⟨ev', hev', hrt'⟩ := version_of_type hrt
                rw [he, hev] at hev'
                obtain rfl := Option.some.inj hev'
                obtain rfl := Option.some.inj (hety.symm.trans hrt')
                obtain ⟨p3, hp3, _, typed⟩ := plain_agrees A.covers
                  ((formal_known A.wf A.shares.wf A.shares.known _).trans hf) hver0
                obtain rfl := Option.some.inj (hp3.symm.trans placed0)
                refine reference_not_owned A.laws hu' (typed (.owned W) _ ?_ h2)
                unfold ownedAt at hW
                split at hW
                · next w' hw' =>
                  rw [hw', Option.some.inj hW]
                · cases hW
            obtain ⟨p3, hp3, hstore⟩ := A.follows (unsummarized alone) hf alone
            obtain rfl := Option.some.inj (hp3.symm.trans placed0)
            refine given_plain tcap tproj (by rw [troot]; exact placedW) ?_ (by rw [tver]; exact hbty) walk own
            rw [tver]
            unfold contentValue
            rw [← hstore]
            exact hW
          · rw [tcap] at h1
            cases h1
          · exact absurd tcap hn
          · rw [tcap] at h1
            cases h1
  | false =>
    rw [hplain] at tcap
    have tcap : t.capture = .saved l := tcap
    have mode := savedCase hplain
    have checked := (Bool.and_eq_true_iff.1 hd).2
    rw [ite_eq_right (by simp [hplain] : ¬ l.plain = true)] at checked
    have cases_ : l.cover = true ∨ (l.entriesLength == t0.entriesLength &&
        (!t0.entriesLength || (t0.capture != .plain && l.path.length == t0.path.length))) = true := by
      have last := (Bool.and_eq_true_iff.1 checked).2
      by_cases cover : l.cover = true
      · exact Or.inl cover
      · rw [ite_eq_right cover] at last
        exact Or.inr last
    have unmarked : t0.entriesLength = false → t.entriesLength = false := by
      intro num
      rcases cases_ with cover | exact_
      · exact tnum.trans (by simp [HeaderLoc.entriesLength, cover])
      · exact (tnum.trans (beq_iff_eq.1 (Bool.and_eq_true_iff.1 exact_).1)).trans num
    have marked : t0.entriesLength = true → (t.entriesLength = true ∧ t0.capture ≠ .plain ∧ p2 = []) ∨
        (t.entriesLength = false ∧ (E.projectionOf l.root = none ∨ t0.path ≠ [])) := by
      intro num
      rcases cases_ with cover | exact_
      · refine Or.inr ⟨tnum.trans (by simp [HeaderLoc.entriesLength, cover]), ?_⟩
        have apart : I.projectionOf t0.root = none ∨ t0.path ≠ [] := by simpa [cover, num] using apart
        rw [← projI, root]
        exact apart
      obtain ⟨marker, precise⟩ := Bool.and_eq_true_iff.1 exact_
      simp [num] at precise
      refine Or.inl ⟨(tnum.trans (beq_iff_eq.1 marker)).trans num, precise.1, ?_⟩
      have len := same_length same
      rw [tpath, indexPath_named, named_length] at len
      have total := precise.2
      rw [path, List.length_append] at total
      exact List.eq_nil_of_length_eq_zero (by omega)
    have hs' : SourceAt (evalAll σ w (headerSummaries E h)) (headerSummaries E h).tyOf a.store (E.projectionOf l.root)
        p0 baseTy ty t g :=
      sourceAt_saved A.laws hpar hpI hpS path same tcap mode.symm (troot.trans root)
        marked unmarked hs
    have leads : targetAt σ (headerSummaries E h) w a.store t g ty = true :=
      targetAt_of (p := p0) (baseTy := baseTy) (ver := sv) (Or.inr (by rw [tcap]; rfl)) (by rw [troot]; exact placedW)
        (by rw [troot]; exact hsv) isVer hsty (by rw [troot, projS]; exact hs')
    refine ⟨⟨_, tchoice, chosen⟩, counted, leads, given_saved tcap own ?_ ?_⟩
    · refine targetAt_fits A.laws (by rw [tcap]; rfl) (by rw [tproj, troot, projS]) (fun ver' hver' => ?_)
        (fun b es ks hge q hq => ?_) (fun l' hl' q hq => ?_) leads
      · rw [troot, hsv] at hver'
        rw [← Option.some.inj hver', tver, hbty, hsty]
      · subst hge
        have slots := K.slots b es ks rfl t0 mem0 q hq
        have projI0 : I.projectionOf t0.root = E.projectionOf l.root := by
          rw [← root]
          exact projI
        have ty0 : (some ver0).bind I.tyOf = some baseTy := h2
        rw [projI0, base0.1, base0.2, ty0] at slots
        obtain ⟨_, _, _, x, hx, ⟨q0, hk, hcov⟩, _, hall⟩ := hs
        obtain rfl := Option.some.inj (hx.symm.trans hpI)
        rw [troot, placedW, tver, hbty]
        exact inSlot_saved (t := { t0 with projection := E.projectionOf l.root }) A.laws hpar hpI hpS path same rfl
          tproj hk (covers_trans hcov (hall q hq).1) slots
      · rw [tcap] at hl'
        cases hl'
        rw [troot]
        exact namedAt hplain q hq
    · cases g with
      | owned _ => exact hs'.elim
      | ref q ks => exact Or.inl ⟨⟨q, ks, rfl⟩, hs'.ref_kind⟩
      | range b es ks => exact Or.inr ⟨⟨b, es, ks, rfl⟩, hs'.1⟩

end Arrived

/-! ## The summaries -/

theorem find_one {α : Type} {p : α → Bool} {l : List α} {t : α} (h : l.filter p = [t]) : l.find? p = some t := by
  rw [← List.head?_filter, h]
  rfl

/-- At each arrival at a header the summaries describe what each summarized
root holds: the reference itself, and of a live one the one target that leads
to where it refers. -/
theorem summaryHolds_atArrival {E I : State σ} {h : HeaderInfo} {nexts : List (State σ)} {a0 a : ArrivalAt σ}
    {v0 v w : SValuation} (A : Arrived E I h nexts a0 a v0 v w) (K : InputSelects I a v)
    (led : HeaderLed σ E I h v a) (named : HeaderPlaced σ E I h v a) :
    SummaryHolds σ E h (h.atArrival E I a v (h.indexValues I v)) a := by
  rw [← A.values]
  unfold SummaryHolds summaryAgreement
  refine List.all_eq_true.2 fun x hx => ?_
  obtain ⟨r, ls⟩ := x
  obtain ⟨rty, hty, D⟩ := (summariesShape A.ok).done r ls hx
  have href := A.ok.referent r ls hx
  rw [hty] at href
  obtain ⟨ty, href⟩ := Option.isSome_iff_exists.1 href
  have href : σ.referent rty = some ty := href
  obtain ⟨ev, hev, hevty⟩ := version_of_type hty
  obtain ⟨ver, hv, hverty⟩ := A.roots r ev rty hev hevty
  have formalI : I.formal? r = none :=
    (formal_known A.wf A.shares.wf A.shares.known r).trans (A.ok.typed r ls hx).2
  obtain ⟨p, hp, hstore, typed⟩ := plain_agrees A.covers formalI hv
  obtain ⟨known, reads, _⟩ := A.described hx hv
  obtain ⟨g, hcon⟩ := K.held r ver rty hv hverty (by rw [href]; rfl) known
  have hg : a.store.get? p = some g := hstore.trans hcon
  have hgt := typed g rty hg hverty
  have range := inTypeRange_of_typedHeld hgt
  have own : w.own (h.summaryName r) = some g := by
    rw [A.own_summary hx, hp]
    exact hg
  have named_ : (headerSummaries E h).tyOf (h.summaryName r) = some rty := tyOf_of_node? D.value
  have value : contentIn (evalAll σ w (headerSummaries E h)) (h.summaryName r) =
      Option.filter (fun g => inTypeRange σ g rty)
        (nodeContent σ w (evalAll σ w (headerSummaries E h)) (headerSummaries E h).tyOf
          ⟨h.summaryName r, .val (.summary (ls.map (h.target (headerBases E h) r))), rty⟩) :=
    (node_content A.wfS w (node?_mem D.value).1).trans (evalNode_val
      (n := (⟨h.summaryName r, .val (.summary (h.targets (headerBases E h) r ls)), rty⟩ : SNode σ)) rfl)
  have same : sameHeld (some g) (some g) = true := held_same_refl g
  cases valid : σ.refValid a.history p.root with
  | false =>
    have none_ : (ls.map (h.target (headerBases E h) r)).filter
        (RefTarget.selected w (evalAll σ w (headerSummaries E h))) = [] := by
      refine List.filter_eq_nil_iff.2 fun t ht => ?_
      obtain ⟨l, hl, rfl⟩ := List.mem_map.1 ht
      rw [Arrived.target_selected, A.choice_content hx hl hty, hp]
      simp [valid]
    have content : contentIn (evalAll σ w (headerSummaries E h)) (h.summaryName r) = some g := by
      rw [value]
      have none' : (ls.map (h.target (headerBases E h) r)).find?
          (RefTarget.selected w (evalAll σ w (headerSummaries E h))) = none :=
        List.find?_eq_none.2 (List.filter_eq_nil_iff.1 none_)
      unfold nodeContent
      dsimp only
      rw [none']
      dsimp only
      rw [own]
      exact kept_some range
    dsimp only [Id.run, pure, bind]
    simp only [hp, hg, named_, href, content, same, A.summary_targets hx, none_, valid, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, ite_false, ite_true]
    cases g with
    | owned W => exact (reference_not_owned A.laws href hgt).elim
    | ref _ _ => rfl
    | range _ _ _ => rfl
  | true =>
    obtain ⟨t, hsel, T⟩ := A.live_agrees led named hx hty hv hp hg valid hcon range
      (K.live r ver p g rty ty hv hp valid hcon hverty href known reads)
    obtain ⟨key, hkey, hsaved⟩ := T.choice
    have hsel' := hsel
    rw [A.summary_targets hx] at hsel'
    have found := find_one hsel'
    have active : activeChoice w (evalAll σ w (headerSummaries E h)) (ls.map (h.target (headerBases E h) r)) =
        true := by
      unfold activeChoice
      rw [hsel']
      rfl
    have content : contentIn (evalAll σ w (headerSummaries E h)) (h.summaryName r) = some g := by
      rw [value]
      unfold nodeContent
      dsimp only
      rw [found]
      dsimp only
      rw [active, own, T.gives, same]
      exact kept_some range
    have counted : (t.path.subscripts.all fun x =>
        match contentIn (evalAll σ w (headerSummaries E h)) x with
        | some (.owned (.int 64 false z)) => typedHeld σ (.owned (.int 64 false z)) (σ.int 64 false)
        | _ => false) = true := by
      refine List.all_eq_true.2 fun x hx => ?_
      obtain ⟨z, h1, h2⟩ := T.counted x hx
      rw [h1]
      exact h2
    have alone : t.selected w (evalAll σ w (headerSummaries E h)) = true := by
      have m : t ∈ [t] := List.mem_singleton_self t
      rw [← hsel] at m
      exact (List.mem_filter.1 m).2
    have again : nodeContent σ w (evalAll σ w (headerSummaries E h)) (headerSummaries E h).tyOf
        ⟨h.summaryName r, .val (.ref [t]), rty⟩ = some g := by
      unfold nodeContent
      dsimp only
      rw [show [t].find? (RefTarget.selected w (evalAll σ w (headerSummaries E h))) = some t from by
        rw [List.find?_cons, alone]]
      exact T.gives
    dsimp only [Id.run, pure, bind]
    simp only [hp, hg, named_, href, content, same, hsel, valid, hkey, hsaved, held_same_refl g, T.leads, again,
      Bool.not_true, Bool.false_eq_true, ite_false, ite_self]
    split
    · next uncounted => exact absurd (counted.symm.trans (Bool.not_eq_true' _ |>.mp uncounted)) (by decide)
    · rfl

theorem summaryInputs_of {E I : State σ} {h : HeaderInfo} {nexts : List (State σ)} {a0 a : ArrivalAt σ}
    {v0 v w : SValuation} (A : Arrived E I h nexts a0 a v0 v w) (K : InputSelects I a v)
    (led : HeaderLed σ E I h v a) (named : HeaderPlaced σ E I h v a) : SummaryInputs σ E I h v a := by
  exact ⟨h.indexValues I v, summaryHolds_atArrival A K led named⟩

end HeaderArrived
end StateProof
end Kernel
