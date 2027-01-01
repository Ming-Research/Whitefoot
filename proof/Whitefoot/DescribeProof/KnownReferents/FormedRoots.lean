module

public import Whitefoot.DescribeProof.KnownReferents.Holds
public import Whitefoot.DescribeProof.RootTypes.Placed

/-!
# The roots of a code's references, from those its acts form

Where each act of a function's code forms references only to roots `A` allows
(`Froms`), so does each state of the code (`statesOf_clear`). The rounds that
settle the headers of the function's loops take the places a header summarizes
from such states, so each place they settle is of such a root too
(`settle_targets`). None of this asks that the acts are formed, which the states
of a round before the last need not meet.

The headers the rounds settle are all that the code of a function takes from
them (`table_settled`, `nexts_settled`). So what holds of the acts of its final
code holds of the acts each round uses.
-/

@[expose] public section


namespace Kernel.DescribeProof.KnownReferents

open StateProof StateProof.Growing StateProof.ValueActs
open StateProof.Extend hiding Plain
open _root_.Kernel.DescribeProof.Formed

variable {σ : StateSetting} {A : String → Prop}

/-! ## The roots a code names -/

/-- Each place a header summarizes is of a root `A` allows. -/
def SumsIn (A : String → Prop) (h : HeaderInfo) : Prop := ∀ x ∈ h.summaries, ∀ l ∈ x.2, A l.root

/-- Of every header in a list. -/
def AllSums (A : String → Prop) (hs : List (SPt × HeaderInfo)) : Prop := ∀ x ∈ hs, SumsIn A x.2

/-- The acts of an entry of the code form references to roots `A` allows, and so do
its header's summaries and the parameters of its function. -/
def Froms (A : String → Prop) : Into σ SPt → Prop
  | .entry sig => ∀ p ∈ sig.params, p.2.2 = true → A (referentName p.1)
  | .step _ acts => ∀ a ∈ acts, FormsIn A a
  | .join _ _ ins => ∀ x ∈ ins, ∀ a ∈ x.2, FormsIn A a
  | .header _ acts h => (∀ a ∈ acts, FormsIn A a) ∧ SumsIn A h
  | .continuation _ before _ after => (∀ a ∈ before, FormsIn A a) ∧ ∀ a ∈ after, FormsIn A a
  | .invariant _ acts _ _ => ∀ a ∈ acts, FormsIn A a

/-- What the rounds that settle a function's headers take their places from names
only roots `A` allows. The acts back to a header count where their point is one of
the table's, for no other point has a state. -/
structure CodeForms (A : String → Prop) (c : FnCode σ) : Prop where
  table : ∀ t ∈ c.table, Froms A t.2
  nexts : ∀ n ∈ c.nexts, ∀ x ∈ n.2, (∃ i, (x.1, i) ∈ c.table) → ∀ a ∈ x.2, FormsIn A a

/-! ## The states that settle the headers -/

variable {c : SrcCode σ} {derives : State σ → Obligation → Bool}

/-- Each reference of a state of a code is to a root `A` allows, where its acts form
references to no other. -/
theorem statesOf_clear (each : ∀ p ∈ SymCode.order c, Froms A (SymCode.into c p)) :
    ∀ x ∈ statesOf c derives, Clear A x.2 := by
  unfold statesOf
  refine fold_keeps (P := fun acc : List (SPt × State σ) => ∀ x ∈ acc, Clear A x.2) _ _
    (fun _ h => by cases h) fun acc old p hp => ?_
  have look : ∀ q st, acc.lookup q = some st → Clear A st := fun q st h =>
    old _ (RootTypes.lookup_mem h)
  split
  · next st made =>
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · unfold transfer at made
      obtain ⟨s, rule, rfl⟩ := Option.map_eq_some_iff.1 made
      refine (stores_readMeasures s).clear ?_
      have W := each p hp
      cases into : SymCode.into c p with
      | entry sig =>
        rw [into] at rule W
        cases rule
        exact clear_entry sig W
      | step q as =>
        rw [into] at rule W
        obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 rule
        exact clear_acts (look q t ht) W
      | join j fk ins =>
        rw [into] at rule W
        dsimp only [transferRule] at rule
        split at rule
        · next fs sts hf hs =>
          cases rule
          refine clear_join j (look fk fs hf) fun s hs' => ?_
          obtain ⟨y, hy, made⟩ := StateProof.Extend.mapM_mem _ hs s hs'
          obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 made
          exact clear_acts (look y.1 t ht) (W y hy)
        · cases rule
      | header q as h =>
        rw [into] at rule W
        obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 rule
        exact (stores_header derives _ h W.2).clear (clear_acts (look q t ht) W.1)
      | continuation q before info after =>
        rw [into] at rule W
        obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 rule
        exact clear_acts ((stores_call _ info).clear (clear_acts (look q t ht) W.1)) W.2
      | invariant q as inv site =>
        rw [into] at rule W
        obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 rule
        exact (stores_invariant derives _ inv site).clear (clear_acts (look q t ht) W)
    · exact old x hx
  · exact old

/-- Locations and those of the values read on the way, each below a root `A` has. -/
def LocsIn (A : String → Prop) (r : List HeaderLoc × List (String × List HeaderLoc)) : Prop :=
  (∀ l ∈ r.1, A l.root) ∧ ∀ e ∈ r.2, ∀ l ∈ e.2, A l.root

/-- The locations of a reference lie below roots `A` allows, where
the references of its state are to such roots, and the headers so far summarize such. -/
theorem locations_clear {A : String → Prop} {st : State σ} (c : Clear A st) {known : String → Option HeaderLoc}
    (saved : ∀ choice l, known choice = some l → A l.root) : ∀ (n : Nat) (x : String)
      (seen : List (String × List HeaderLoc)), (∀ e ∈ seen, ∀ l ∈ e.2, A l.root) →
      LocsIn A (st.locationsIn (fun _ => true) (fun t _ => t.choice.bind known) n x seen) := by
  intro n
  induction n with
  | zero => exact fun _ _ h => ⟨fun _ h => (by cases h), h⟩
  | succ n ih =>
    intro x seen old
    unfold State.locationsIn
    split
    · next ls found => exact ⟨old _ (lookup_some_mem found), old⟩
    · split
      next ls' seen' made =>
      have all : LocsIn A (ls', seen') := by
        rw [← made]
        refine fold_keeps (P := LocsIn A) _ _ ⟨fun _ h => (by cases h), old⟩ fun acc held t ht => ?_
        obtain ⟨ls, seen'⟩ := acc
        obtain ⟨h1, h2⟩ := held
        have here : A t.root := targetsOf_clear c _ (List.mem_filter.1 ht).1
        have more : ∀ (ms : List HeaderLoc), (∀ l ∈ ms, A l.root) → ∀ l ∈ ls ++ ms, A l.root :=
          fun ms hm l hl => (List.mem_append.1 hl).elim (h1 l) (hm l)
        have mapped : ∀ (g : HeaderLoc → HeaderLoc) (ps : List HeaderLoc), (∀ l, (g l).root = l.root) →
            ∀ l ∈ (ps.filter (·.root == t.root)).map g, A l.root := by
          intro g ps same l hl
          obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hl
          rw [same, eq_of_beq (List.mem_filter.1 hm).2]
          exact here
        dsimp only
        split
        · refine ⟨more _ fun l hl => ?_, h2⟩
          obtain ⟨choice, _, hk⟩ := Option.bind_eq_some_iff.1 (Option.mem_toList.1 hl)
          exact saved choice l hk
        · refine ⟨more _ (mapped _ _ ?_), (ih _ seen' h2).2⟩
          intro l
          split <;> rfl
        · refine ⟨more _ (mapped _ _ ?_), (ih _ seen' h2).2⟩
          intro l
          split <;> rfl
        · refine ⟨more _ fun l hl => ?_, h2⟩
          rw [List.mem_singleton.1 hl]
          split <;> exact here
      refine ⟨fun l hl => all.1 l (List.mem_eraseDups.1 hl), fun e he => ?_⟩
      rcases List.mem_cons.1 he with rfl | he
      · exact fun l hl => all.1 l (List.mem_eraseDups.1 hl)
      · exact all.2 e he

theorem joinLoc_clear {A : String → Prop} {ls : List HeaderLoc} {l : HeaderLoc} (h : ∀ d ∈ ls, A d.root)
    (hl : A l.root) : ∀ d ∈ joinLoc ls l, A d.root := by
  intro d hd
  unfold joinLoc at hd
  split at hd
  · obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hd
    split <;> exact h m hm
  · rcases List.mem_append.1 hd with hd | hd
    · exact h d hd
    · rw [List.mem_singleton.1 hd]
      exact hl

theorem statesWith_clear {c : FnCode σ} (W : CodeForms A c) {hs : List (SPt × HeaderInfo)} (all : AllSums A hs) :
    ∀ x ∈ c.statesWith hs, Clear A x.2 := by
  unfold FnCode.statesWith
  dsimp only
  refine statesOf_clear fun p _ => ?_
  let table := c.table.map fun (q, i) => (q, match i with
    | .header e acts h => Into.header e acts ((hs.lookup q).getD h)
    | i => i)
  show Froms A (((table.find? (·.1 == p)).map (·.2)).getD (.step p []))
  cases found : table.find? (·.1 == p) with
  | none => exact fun _ h => by cases h
  | some t =>
    have mem := List.mem_of_find?_eq_some found
    unfold table at mem
    obtain ⟨⟨q, i⟩, hy, rfl⟩ := List.mem_map.1 mem
    have named := W.table _ hy
    cases i with
    | header e acts h =>
      refine ⟨named.1, ?_⟩
      show SumsIn A ((hs.lookup q).getD h)
      cases at_ : hs.lookup q with
      | none => exact named.2
      | some h' => exact all _ (RootTypes.lookup_mem at_)
    | _ => exact named

/-- A table's order lists only its points. -/
theorem topo_keys (table : List (SPt × Into σ SPt)) : ∀ p ∈ topo table, p ∈ table.map (·.1) := by
  obtain ⟨final, left, eq, _, perm, _⟩ :=
    go_spec (table.map (·.1)) table (table.map (·.1)) (table.length + 1) [] table (by omega)
      (fun _ h => h) trivial (by simp)
  intro p hp
  have eq' : topo table = final.reverse := eq
  rw [eq', List.mem_reverse] at hp
  exact perm.mem_iff.1 (List.mem_append_left _ hp)

/-- Only a point of the table has a state in a round. -/
theorem stated_key {c : FnCode σ} {hs : List (SPt × HeaderInfo)} {p : SPt} {st : State σ}
    (h : (c.statesWith hs).lookup p = some st) : ∃ i, (p, i) ∈ c.table := by
  unfold FnCode.statesWith at h
  dsimp only at h
  have mem := topo_keys _ p (states_fed _ _ p st h).1
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 mem
  obtain ⟨⟨q, i⟩, hz, rfl⟩ := List.mem_map.1 hy
  exact ⟨i, hz⟩

theorem inputs_clear {c : FnCode σ} (W : CodeForms A c) {hs : List (SPt × HeaderInfo)} (all : AllSums A hs)
    (H : SPt) : ∀ st ∈ c.headerInputs (c.statesWith hs) H, Clear A st := by
  have input : ∀ (x : SPt × List (Act σ)) st,
      ((∃ i, (x.1, i) ∈ c.table) → ∀ a ∈ x.2, FormsIn A a) →
      ((c.statesWith hs).lookup x.1).map (·.applyAll x.2) = some st → Clear A st := by
    intro x st w h
    obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.1 h
    exact clear_acts (statesWith_clear W all _ (RootTypes.lookup_mem hs)) (w (stated_key hs))
  intro st hst
  unfold FnCode.headerInputs at hst
  dsimp only at hst
  rcases List.mem_append.1 hst with h | h
  · split at h
    · next e acts h0 found =>
      exact input (e, acts) st (fun _ => (W.table _ (RootTypes.lookup_mem found)).1) (Option.mem_toList.1 h)
    · cases h
  · obtain ⟨x, hx, made⟩ := List.mem_filterMap.1 h
    cases found : c.nexts.lookup H with
    | none => rw [found] at hx; cases hx
    | some l =>
      rw [found] at hx
      exact input x st (W.nexts _ (RootTypes.lookup_mem found) x hx) made

/-- One round settles places of roots `A` allows. -/
theorem round_targets {c : FnCode σ} (W : CodeForms A c) (gone : List (SPt × String)) {hs : List (SPt × HeaderInfo)}
    (all : AllSums A hs) : AllSums A (c.joinRound gone hs) := by
  intro x hx
  unfold FnCode.joinRound at hx
  dsimp only at hx
  obtain ⟨⟨H, h⟩, mem, rfl⟩ := List.mem_map.1 hx
  have saved : ∀ choice l, (hs.findSome? fun (_, h) => h.locOf choice) = some l → A l.root := by
    intro choice l found
    obtain ⟨y, hy, found⟩ := List.exists_of_findSome?_eq_some found
    unfold HeaderInfo.locOf at found
    obtain ⟨z, hz, found⟩ := List.exists_of_findSome?_eq_some found
    exact all y hy z hz l (List.mem_of_find?_eq_some found)
  intro y hy
  obtain ⟨r, _, made⟩ := List.mem_filterMap.1 hy
  dsimp only at made
  split at made
  · cases made
  · cases made
    refine fold_keeps (P := fun ls : List HeaderLoc => ∀ l ∈ ls, A l.root) _ _ ?_ fun ls old st hst => ?_
    · cases found : h.summaries.lookup r with
      | none => exact fun _ h => by cases h
      | some ls => exact all _ mem _ (lookup_some_mem found)
    · refine fold_keeps (P := fun ls : List HeaderLoc => ∀ l ∈ ls, A l.root) _ _ old fun ls old l hl => ?_
      obtain ⟨v, _, hl⟩ := List.mem_flatMap.1 hl
      have clear := locations_clear (inputs_clear W all H st hst) saved (st.nodes.length + 1) v []
        fun _ h => by cases h
      exact joinLoc_clear (l := l) old (clear.1 l hl)

theorem rounds_targets {c : FnCode σ} (W : CodeForms A c) (gone : List (SPt × String)) :
    ∀ (n : Nat) (hs hs' : List (SPt × HeaderInfo)), AllSums A hs → c.rounds gone n hs = some hs' → AllSums A hs'
  | 0, _, _, _, h => by cases h
  | n + 1, hs, hs', all, h => by
    unfold FnCode.rounds at h
    dsimp only at h
    split at h
    · cases h
      exact all
    · exact rounds_targets W gone n _ hs' (round_targets W gone all) h

theorem settle_go_targets {c : FnCode σ} (W : CodeForms A c) (start : List (SPt × HeaderInfo)) (enough : Nat)
    (all : AllSums A start) : ∀ (n : Nat) (gone : List (SPt × String)) (hs : List (SPt × HeaderInfo)),
      FnCode.settle.go c start enough n gone = some hs → AllSums A hs
  | 0, _, _, h => by cases h
  | n + 1, gone, hs, h => by
    unfold FnCode.settle.go at h
    obtain ⟨hs1, h1, h⟩ := Option.bind_eq_some_iff.1 h
    split at h
    · cases h
      exact rounds_targets W gone _ _ _ all h1
    · exact settle_go_targets W start enough all n _ hs h

/-- The places the rounds settle for the headers are of roots `A` allows, where the
source gives no header a place. -/
theorem settle_targets {c : FnCode σ} (W : CodeForms A c) (opened : ∀ x ∈ c.headers, x.2.info.summaries = [])
    {s : Nat} {hs : List (SPt × HeaderInfo)} (h : c.settle s = some hs) : AllSums A hs := by
  have start : AllSums A (c.headers.map fun (H, o) => (H, o.header fun _ _ _ => none)) := by
    intro x hx
    obtain ⟨⟨H, o⟩, hy, rfl⟩ := List.mem_map.1 hx
    intro y hy'
    have none_ : (o.header fun _ _ _ => none).summaries = [] := opened _ hy
    have hy' : y ∈ (o.header fun _ _ _ => none).summaries := hy'
    rw [none_] at hy'
    cases hy'
  unfold FnCode.settle at h
  dsimp only at h
  split at h
  · cases h
    exact start
  · obtain ⟨hs1, h1, rfl⟩ := Option.map_eq_some_iff.1 h
    have all := settle_go_targets W _ _ start _ _ _ h1
    intro x hx
    obtain ⟨⟨H, info⟩, hy, rfl⟩ := List.mem_map.1 hx
    dsimp only
    split
    · exact fun y hy' => all _ hy y hy'
    · exact all _ hy

/-! ## The code under other headers -/

variable {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {f : SourceFn} {sig : EntrySig σ}

/-- Two entries of a code with the same acts from the same points. Only what a
header summarizes may differ. -/
inductive SameActs : Into σ SPt → Into σ SPt → Prop
  | refl (i : Into σ SPt) : SameActs i i
  | header (q : SPt) (acts : List (Act σ)) (h h' : HeaderInfo) : SameActs (.header q acts h) (.header q acts h')

/-- The part of the code for a loop's header is the same under other settled headers,
but for the header itself. -/
theorem headerPart_settled (settled settled' : List (SPt × HeaderInfo)) {q : SPos} {part : HeaderPart σ}
    (h : fnHeaderPart prm sp src f settled q = some part) :
    ∃ part', fnHeaderPart prm sp src f settled' q = some part' ∧ part'.2.1 = part.2.1 ∧
      ∀ t ∈ part.1, ∃ i, (t.1, i) ∈ part'.1 ∧ SameActs t.2 i := by
  unfold fnHeaderPart headerPartOf at h ⊢
  dsimp only at h ⊢
  split at h
  · rename_i e0 vs0 entering header0 rest found
    try rw [found]
    try dsimp only
    cases o : Kernel.headerOf prm sp src f q e0.dst (liveEdges prm sp src f) with
    | none => rw [o] at h; cases h
    | some opened =>
      rw [o] at h
      simp only [Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at h ⊢
      subst h
      refine ⟨_, rfl, rfl, fun t ht => ?_⟩
      rcases List.mem_append.1 ht with ht | ht
      · rcases List.mem_cons.1 ht with rfl | ht
        · exact ⟨_, List.mem_append_left _ List.mem_cons_self, .header _ _ _ _⟩
        · exact ⟨t.2, List.mem_append_left _ (List.mem_cons_of_mem _ ht), .refl _⟩
      · exact ⟨t.2, List.mem_append_right _ ht, .refl _⟩
  · cases h

/-- Each entry of a function's code stands at the same point, with the same acts, under
other settled headers. -/
theorem table_settled (entry : sp.entry f = some sig) (settled settled' : List (SPt × HeaderInfo)) :
    ∀ t ∈ (buildFn prm sp src f settled).table,
      ∃ i, (t.1, i) ∈ (buildFn prm sp src f settled').table ∧ SameActs t.2 i := by
  intro t ht
  rw [buildFn_table prm sp src f settled entry] at ht
  rw [buildFn_table prm sp src f settled' entry]
  rcases List.mem_append.1 ht with ht | ht
  · rcases List.mem_append.1 ht with ht | ht
    · rcases List.mem_append.1 ht with ht | ht
      · exact ⟨t.2, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ ht)), .refl _⟩
      · obtain ⟨part, hp, ht⟩ := List.mem_flatMap.1 ht
        obtain ⟨q, hq, found⟩ := List.mem_filterMap.1 hp
        obtain ⟨part', found', _, same⟩ := headerPart_settled settled settled' found
        obtain ⟨i, hi, acts⟩ := same t ht
        exact ⟨i, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
          (List.mem_flatMap.2 ⟨part', List.mem_filterMap.2 ⟨q, hq, found'⟩, hi⟩))), acts⟩
    · exact ⟨t.2, List.mem_append_left _ (List.mem_append_right _ ht), .refl _⟩
  · exact ⟨t.2, List.mem_append_right _ ht, .refl _⟩

/-- The edges back to a header are the same under other settled headers. -/
theorem nexts_settled (entry : sp.entry f = some sig) (settled settled' : List (SPt × HeaderInfo)) :
    ∀ n ∈ (buildFn prm sp src f settled).nexts, n ∈ (buildFn prm sp src f settled').nexts := by
  intro n hn
  rw [buildFn_nexts prm sp src f settled entry] at hn
  rw [buildFn_nexts prm sp src f settled' entry]
  obtain ⟨part, hp, rfl⟩ := List.mem_map.1 hn
  obtain ⟨q, hq, found⟩ := List.mem_filterMap.1 hp
  obtain ⟨part', found', same, _⟩ := headerPart_settled settled settled' found
  exact List.mem_map.2 ⟨part', List.mem_filterMap.2 ⟨q, hq, found'⟩, congrArg (EdgeLayout.nexts _) same⟩

end Kernel.DescribeProof.KnownReferents
