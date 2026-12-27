import Whitefoot.DescribeProof.Forms.Returning.Group
import Whitefoot.DescribeProof.Forms.Returning.Later
import Whitefoot.DescribeProof.Forms.Carrying

/-!
# A return that goes on to a join or leaves a completed atomic block (#2124)

A jump can end bindings. Its edge has only leaves, which keep the
valuation of the packed result. Emptying whole bindings can remove a
slot but cannot put a different value into it.
-/

namespace Kernel.FormsProof

open DescribeProof DescribeProof.Formed

theorem saved_before {r : Root} {h : Held} : ∀ (ps : List Place) {t : Store},
    (∀ p ∈ ps, p.path = []) → (t.emptied ps).root? r = some h → t.root? r = some h
  | [], _, _, got => got
  | p :: ps, t, whole, got => by
    have was := saved_before ps (t := (t.put p none).getD t)
      (fun q mem => whole q (List.mem_cons_of_mem _ mem)) got
    obtain ⟨x, path⟩ := p
    have empty : path = [] := whole _ List.mem_cons_self
    subst path
    change (t.setRoot x none).root? r = some h at was
    by_cases same : r = x
    · rw [same, Store.root?_setRoot_self] at was
      cases was
    · rwa [Store.root?_setRoot_other _ _ same] at was

theorem saved_content {before after : List (String × Option Held)} {x y : String} {part : Option (Nat × Nat)}
    {h : Held} (keep : ∀ w, contentIn before x = some w → contentIn after y = some w)
    (got : slotContent before x part = some h) : slotContent after y part = some h := by
  cases part with
  | none => exact keep _ got
  | some p =>
    unfold slotContent contentValue at got ⊢
    cases value : contentIn before x with
    | none => simp [value] at got
    | some w => rwa [keep w value, ← value]

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {w : Witness R} {permits : HostPermits} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt} {fn : SourceFn} {s0 : Tree}
  {st0 : State (R.setting src)} {inputs : SValuation → Prop}

theorem Here.quiet_slots (h : Here R src m prior s f strand fn s0 st0 inputs)
    (reads : R.Reads src) (late : [4, 9, 12, 13, 14].contains f.point.phase = true)
    {es : List (SymEdge (R.setting src))} {t : Store} {events : List RowEvent} {c : Control SourcePt}
    (shape : ∀ e ∈ es, e.dst.caller = none ∧ e.dst.fn = f.point.fn ∧ e.dst.pos = f.point.pos ∧
      ReturnTarget e.dst.phase ∧ AllLeave e.acts)
    (store : ∀ r v, (storeAfterReleases t c).root? r = some v → m.store.root? r = some v)
    (went : Went R src m prior s f st0 inputs strand.reach es t events c) :
    WentWithSlots R src m prior s f st0 inputs strand.reach es t events c := by
  obtain ⟨e, mem, call, exit, opens, made, own, extra, roots, aside, a, out, going⟩ := went
  obtain ⟨plain, name, pos, to_, all⟩ := shape e mem
  refine ⟨e, mem, call, exit, opens, plain, made, own, extra, roots, aside, a, out, going, ?_⟩
  intro v hold covers
  have part : AllLeave made := fun x inside => all x (by rw [going.acts]; exact List.mem_append_left _ inside)
  obtain ⟨u, prior_, keeps, covered⟩ := leaves_back going.along.taken part v hold
  have before : CoversUnder (R.setting src) st0 (R.reading src m prior s f) u := by
    rcases covered with ok | ⟨rfl, rfl⟩
    · exact ok
    · rw [going.along.begins] at covers
      exact covers
  have found : (R.source src).fn? e.dst.fn = some fn := by rw [name]; exact h.fn_
  apply returned_agree found (ReturnTarget.late to_)
  · rw [h.own]
    exact return_begins reads plain found h.mem (s0 := s0) (by rw [pos]; exact h.stands) to_ f.act
  intro y there named at_ i lt value got
  rw [pos] at got
  have old : (R.reading src m prior s f).store.get? (returnedSlot f.readAct f.point.pos i) = some value :=
    store _ value got
  refine saved_content (before := evalAll (R.setting src) u st0) (x := st0.canon y.value)
    (fun w eq => ?_) (h.slot_content (slot_listed h.fn_ late there (named.trans name) (at_.trans pos) lt)
      old u prior_ before)
  rw [leaves_content all]
  exact content_keeps keeps eq

private theorem after_jump {prm : RowParams} {act : ActId} {pos : SPos} {phase dst : Nat}
    {r : StrandReach} {t t' : Store} {events : List RowEvent} {c : Control SourcePt}
    (stands : stmtAt fn.body pos = some s0) (release : ReleasesLeaving prm act)
    (ran : execRow r (edge (fun q _ => q) prm posInfo fn act pos phase [] (some ((pos, dst), []))) t [] =
      .ok t' events c) :
    ∀ root v, (storeAfterReleases t' c).root? root = some v → t.root? root = some v := by
  unfold edge at ran
  rw [Option.map_some, stays_here stands] at ran
  dsimp only [List.nil_append] at ran
  split at ran
  · cases ran
    exact fun _ _ got => got
  · cases ran
    intro root v
    refine saved_before _ ?_
    intro p mem
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 mem
    obtain ⟨_, _, eq⟩ := release _ _ x hx
    rw [eq]
    rfl

theorem Here.past_step (h : Here R src m prior s f strand fn s0 st0 inputs)
    (premises : DescribePremises w permits src env start received)
    {pi : PosInfo} {rd : ActReads (R.setting src)} {fuel : Nat} {written : Tree → Tree}
    (read : ReadAt (R.params src) (R.stateParams src) (R.source src) fn f.point s0 pi rd fuel written)
    (phase : f.point.phase = 13) (kind : pi.stmt.prod = "return_stmt" ∨ pi.stmt.prod = "let_stmt")
    (jumps : PlainJump R src m f strand) : ReturningStep R src m prior s f strand fn st0 inputs := by
  refine ⟨fun _ => by rw [phase]; decide, ?_⟩
  rcases h.row (by rw [phase]; decide) jumps with source | blocked
  case inr => exact blocked _ _
  have row := h.atPoint premises read
  have begun := h.begun premises.validity source read
  have point : f.point = ⟨fn.name, f.point.pos, 13, none⟩ :=
    RootTypes.source_same h.named rfl phase h.caller
  rw [point] at row begun
  rw [source, read.row, read.edges, ← h.own, point]
  have takes := past_takes row kind begun
  refine ⟨?_, takes.2⟩
  intro t events c ran _
  refine .inl (h.quiet_slots premises.reads (by rw [phase]; rfl) ?_ ?_ (takes.1 _ _ _ ran))
  · intro e mem
    cases test : testKind? pi.stmt with
    | some k =>
      rcases testKind_cases test with rfl | rfl <;>
        simp only [stmtEdges, early13, test, Option.getD_some, ↓reduceIte] at mem <;> cases mem
    | none =>
      rw [past_edges (by rw [test]; exact kind), mkEdge, Option.map_some, stays_here h.stands] at mem
      obtain rfl := List.mem_singleton.1 mem
      refine ⟨rfl, h.named.symm, rfl, ?_, ?_⟩
      · change ReturnTarget (if startsWhole fn.body then 14 else 9)
        split
        · exact .inr (.inr (.inr rfl))
        · exact .inr (.inl rfl)
      · intro a ha
        obtain ⟨x, _, rfl⟩ := List.mem_map.1 ha
        exact ⟨x, rfl⟩
  · have jump : stmtRow (fun q _ => q) (R.params src) (R.source src) posInfo
        ⟨fn.name, f.point.pos, 13, none⟩ f.readAct fn pi =
        edge (fun q _ => q) (R.params src) posInfo fn f.readAct f.point.pos 13 []
          (some ((f.point.pos, if startsWhole fn.body then 14 else 9), [])) := by
      rcases kind with k | k <;> simp only [stmtRow, early13, k, ↓reduceIte]
    rw [jump] at ran
    exact after_jump h.stands row.released ran

theorem Here.join_step (h : Here R src m prior s f strand fn s0 st0 inputs)
    (premises : DescribePremises w permits src env start received)
    {pi : PosInfo} {rd : ActReads (R.setting src)} {fuel : Nat} {written : Tree → Tree}
    (read : ReadAt (R.params src) (R.stateParams src) (R.source src) fn f.point s0 pi rd fuel written)
    (phase : f.point.phase = 14) (kind : s0.stmt.prod ≠ "give_stmt")
    (jumps : PlainJump R src m f strand) : ReturningStep R src m prior s f strand fn st0 inputs := by
  refine ⟨fun _ => by rw [phase]; decide, ?_⟩
  rcases h.row (by rw [phase]; decide) jumps with source | blocked
  case inr => exact blocked _ _
  have begun := h.begun premises.validity source read
  have point : f.point = ⟨fn.name, f.point.pos, 14, none⟩ :=
    RootTypes.source_same h.named rfl phase h.caller
  rw [point] at begun
  rw [source, read.row, read.edges, ← h.own, point]
  have takes := joining_takes (rd := rd) (fuel := fuel) h.stands kind begun
  refine ⟨?_, takes.2⟩
  intro t events c ran _
  refine .inl (h.quiet_slots premises.reads (by rw [phase]; rfl) ?_ ?_ (takes.1 _ _ _ ran))
  · intro e mem
    rw [joining_edges, mkEdge_here h.stands (later_quiet h.stands kind (.inl rfl) (.inl rfl))] at mem
    obtain rfl := List.mem_singleton.1 mem
    exact ⟨rfl, h.named.symm, rfl, .inr (.inl rfl), fun _ h => by cases h⟩
  · simp only [stmtRow, early14, ↓reduceIte] at ran
    split at ran
    · cases ran
      exact fun _ _ got => got
    · cases ran

end Kernel.FormsProof
