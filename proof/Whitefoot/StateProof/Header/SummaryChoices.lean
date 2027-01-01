module

public import Whitefoot.StateProof.Header.SavedNames

/-! # Which incoming reference a header choice retains [STATE-5] -/

@[expose] public section

namespace Kernel.StateProof.HeaderArrived

open Growing HeaderSummary SavedPaths ReadKey
open Extend (captureNames summaryNames)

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

end Values

/-- An input holds its own value, where that is in the range of its type. -/
theorem own_content {S : State σ} (hw : S.WellFormed = true) (w : SValuation) {x : String} {ty : σ.Ty}
    (hn : S.node? x = some ⟨x, .val .own, ty⟩) :
    contentIn (evalAll σ w S) x = (w.own x).filter fun g => inTypeRange σ g ty :=
  (node_content hw w (node?_mem hn).1).trans (evalNode_val (n := (⟨x, .val .own, ty⟩ : SNode σ)) rfl)

namespace Arrived

variable {h : HeaderInfo} {r : String} {ls : List HeaderLoc}

theorem target_selected (bases : State σ) (w : SValuation) (memo : List (String × Option Held)) (r : String)
    (l : HeaderLoc) :
    (h.target bases r l).selected w memo = (contentIn memo (h.choiceName r l.root l.numbered)).isSome := rfl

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

end Arrived

end Kernel.StateProof.HeaderArrived
