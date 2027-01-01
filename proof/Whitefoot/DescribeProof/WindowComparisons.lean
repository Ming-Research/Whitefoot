module

public import Whitefoot.EntryReturnStatements
public import Whitefoot.SafetyProof.Ownership
public import Whitefoot.CallProof.PresentLocations
public import Whitefoot.OwnProofs.Common
public import Whitefoot.OwnProofs.NodeAcceptance
public import Whitefoot.OwnProofs.Cover
public import Whitefoot.OwnProofs.RowComparison
public import Whitefoot.ViewsProof.Overlap

/-!
# Window growth beside another parameter [EFF-5, WIN-2]

The ownership comparison cuts both paths before their slots. Its ground
therefore excludes even a live index beside an append to the same window, and
every position beside a removal.
This argument depends on the restriction on ownership entries (#2018).
-/

@[expose] public section


namespace Kernel

variable {T : Type} [DecidableEq T] {tc : TypeCells T} {pr : Query T → Bool}
  {val : Valuation} {st : Store} {act : ActId} {w : Place}

omit [DecidableEq T] in
/-- Steps that select no slot select during a call what they select within their shape. -/
private theorem steps_of_walk {ts : List (StepR T)} {more : Bool} (plain : ∀ a ∈ ts, a.isSlot = false) :
    ∀ {x y : Sel}, WalkNow tc val st more x ts y → stepsFrom tc val st x ts = some y := by
  induction ts with
  | nil =>
    intro x y walk
    have eq : y = x := walk
    rw [eq]
    rfl
  | cons a ts ih =>
    intro x y ⟨z, here, rest⟩
    have slot := plain a List.mem_cons_self
    refine CallProof.cons_from ((now_plain ?_ ?_).mp here) (ih (fun b hb => plain b (List.mem_cons_of_mem _ hb)) rest)
    · rintro t lo hi rfl
      cases slot
    · rintro t p rfl
      cases slot

private theorem entry_encloses_window {x : String} {xs rest : List (StepR T)} {a : StepR T} {e : RowEntry}
    (slot : a.isSlot = true) (walks : (⟨.refParam x, xs⟩ : RPlace T).WalksTo tc val st act true (.one w))
    (cover : entryCovers tc pr x false ⟨.refParam x, xs ++ a :: rest⟩ e = true) :
    ∃ u, concretize tc val st act e.path.place = some u ∧
      Joins.Encloses (some u) (Sel.one w).places (Sel.one w).base? := by
  simp only [entryCovers, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at cover
  obtain ⟨_, cut⟩ := rowPath_before_slot (p := ⟨.refParam x, xs⟩) (rest := rest) slot
    (ov_judge_same cover.2) cover.1.2
  obtain ⟨m, u, ⟨nd, q, root, walk⟩, around⟩ := CallProof.walks_take walks (e.path.place (Ty := T)).steps.length
  have plain : ∀ b ∈ (e.path.place (Ty := T)).steps, b.isSlot = false := by
    intro b hb
    obtain ⟨step, _, rfl⟩ := List.mem_map.mp hb
    cases step <;> rfl
  rw [cut] at plain
  exact ⟨u, by rw [cut]; exact (CallProof.stands_of_steps nd root (steps_of_walk plain walk)).2, around⟩

theorem windowSlotsNotGrounded {b : Body T} {x y : String} {xs ys rest : List (StepR T)}
    {a : StepR T} {t : T} {part : WinPart} (slot : a.isSlot = true)
    (left : (⟨.refParam x, xs⟩ : RPlace T).WalksTo tc val st act true (.one w))
    (right : (⟨.refParam y, ys⟩ : RPlace T).WalksTo tc val st act true (.one w)) :
    apartGround tc pr b val st act ⟨.refParam x, xs ++ a :: rest⟩
      ⟨.refParam y, ys ++ [.part t part]⟩ ≠ true := by
  intro ground
  simp only [apartGround, Bool.and_eq_true, List.any_eq_true] at ground
  obtain ⟨_, _, e, _, he, f, _, ⟨hf, _⟩, apart⟩ := ground
  obtain ⟨u, hu, hx⟩ := entry_encloses_window slot left he
  obtain ⟨v, hv, hy⟩ := entry_encloses_window (a := .part t part) (rest := []) rfl right hf
  obtain ⟨_, _, _, _, query, _⟩ := RowComparison.compared_places apart
  have sep : (Sel.one w).Apart (.one w) :=
    RowComparison.apart_under (RowComparison.query_apart query hu hv) hx hy
  have miss := (ov_no_prefix_of_apart (sep.1 w (by simp [Sel.reach]) w (by simp [Sel.reach]))).2
  rw [ov_covers_refl] at miss
  cases miss

private theorem cover_answer {K : Type} [TypeSys T] [ContractReads K] {self : Boundary T K}
    {o : OverlapAt T} {v : Bool} {x y : String} {xs ys : List (StepR T)}
    (resolved : ∀ c l, o.resolve c = some l → l.known.hasDeref = false)
    (left : o.CoverAt self v x xs) (right : o.CoverAt self true y ys) (ne : x ≠ y) :
    rowApart self o ⟨.refParam x, xs⟩ ⟨.refParam y, ys⟩ = true := by
  obtain ⟨c, hc, _, rc⟩ := left
  obtain ⟨d, hd, _, rd⟩ := right
  have covers (code : CodePath) (p : RPlace T) (h : o.resolve code = some (.path p)) :
      o.covers code p = true := by
    simp [OverlapAt.covers, h, ViewsProof.take_whole, judge_self]
  have dx : (⟨.refParam x, xs⟩ : RPlace T).hasDeref = false := resolved _ _ rc
  have dy : (⟨.refParam y, ys⟩ : RPlace T).hasDeref = false := resolved _ _ rd
  simp only [rowApart, coversApart, Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true]
  exact ⟨⟨by rw [dx]; rfl, by rw [dy]; rfl⟩, by simp [ne], .inr
    ⟨⟨(v, c), hc, .inl rfl, covers _ _ rc⟩, ⟨(true, d), hd, .inr rfl, covers _ _ rd⟩⟩⟩

theorem windowComparisonsAtCalls : WindowComparisonsAtCalls := by
  intro R w permits src env start received h free m prior so
  letI := R.bodyTypes src
  intro s st fr fn i f running site hf v x y xs ys step rest t part window n head cap left right ne hx hy _
  have ordered : OrderedFrame (R.started src start received) env m s st fr := ⟨running, so.inOrder⟩
  obtain ⟨k, j, node⟩ := h.runs.placed _ _ _ site
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (site.symm.trans (h.runs.site _ _ _ node)))
  have real := codeRealizes h.accepts h.ownership free
  obtain ⟨⟨_, _, _⟩, _, at_, _⟩ := real.running ordered node
  obtain ⟨_, body, _⟩ := nodeAt?_some at_
  have views := h.ownership.views.agree
  let p : RPlace R.BodyTy := ⟨.refParam x, xs ++ step :: rest⟩
  let q : RPlace R.BodyTy := ⟨.refParam y, ys ++ [.part t part]⟩
  have answer : R.answers src k j (.apart p q) = true := by
    rw [views.answers k f (List.getElem?_eq_some_iff.mp body).1 hf j]
    exact cover_answer (h.paths.resolved _ _) left right ne
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, rows, _⟩ := real
  obtain ⟨b, _, ground⟩ := (rows m trivial).2 s st fr k j ordered node p q answer
  rw [← views.cells k j, ← h.runs.values m fr] at ground
  have no (slot : step.isSlot = true) : False :=
    windowSlotsNotGrounded (rest := rest) (t := t) (part := part) slot hx hy ground
  exact ⟨fun _ => by cases step <;> first | rfl | exact (no rfl).elim,
    fun _ => by cases step <;> first | rfl | exact (no rfl).elim⟩

end Kernel
