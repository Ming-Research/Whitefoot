module

public import Whitefoot.DescribeProof.Returns.CopiedWay
public import Whitefoot.DescribeProof.Returns.CopiedWrites
public import Whitefoot.DescribeProof.Returns.MovedKept

/-!
# The way to a target that kept its value

An in-place update that copies its first argument leaves the value at its destination, and
the call then keeps what lies around it but the lengths of the windows there
(`CopiedStore`). A parameter that selected the destination at the call still leads to it
at the return (`copied_kept`), as it does where the call took the value (`moved_kept`).
-/

@[expose] public section


namespace Kernel.DescribeProof.Returns

open StateProof StateProof.Writes StateProof.CallWrites CallWriteApart OwnWriteApart _root_.Kernel.WaysKept

section Ways

variable {σ : StateSetting} {T : Type} {tc : TypeCells T} {rt : Root → Option T} {before after : Store} {dest : Place}
  {placeTy : σ.Ty → Option T} {ty : σ.Ty} {a b : Owned} {r : Path}

/-- It is enough to know the two stores in the root of the place. -/
theorem CopiedStore.of_same (C : CopiedStore tc rt before after dest) {s t : Store}
    (left : ∀ q : Place, q.root = dest.root → s.get? q = before.get? q)
    (right : ∀ q : Place, q.root = dest.root → t.get? q = after.get? q) : CopiedStore tc rt s t dest := by
  refine ⟨fun q over => ?_, fun z over ne => ?_, fun p u c d storage over ne here there => ?_⟩
  · have root := (ov_covers_iff.1 over).1
    rw [left q root, right q root]
    exact C.value q over
  · have root : z.root = dest.root := (ov_covers_iff.1 over).1.symm
    rw [left z root, right z root]
    exact C.heads z over ne
  · have root : p.root = dest.root := (ov_covers_iff.1 over).1.symm
    have whole : before.root? p.root = s.root? p.root := (left ⟨p.root, []⟩ root).symm
    exact C.words p u c d ((RowOperands.storageAt_congr (q := p) whole rfl).trans storage) over ne
      ((left p root).symm.trans here) ((right p root).symm.trans there)

/-- Nothing around the place changed. -/
theorem CopiedStore.refl (tc : TypeCells T) (rt : Root → Option T) (s : Store) (dest : Place) :
    CopiedStore tc rt s s dest := by
  refine ⟨fun _ _ => rfl, fun _ _ _ => .same _, fun p u c d _ _ _ here there => ?_⟩
  obtain rfl : c = d := Held.owned.inj (Option.some.inj (here.symm.trans there))
  exact ⟨fun _ _ _ => rfl, .inl rfl⟩

/-- Such stores differ only at places that do not meet `dest`. -/
theorem CopiedStore.kept (C : CopiedStore tc rt before after dest) :
    KeptBeside (fun _ => True) (fun d => dest.overlaps d = false) before after := by
  refine ⟨fun {q} _ free => ?_, fun {q} _ free => ?_⟩
  · have hit : dest.overlaps q = true := by
      cases hit : dest.overlaps q with
      | true => rfl
      | false =>
        have self := (Bool.or_eq_false_iff.1 (free q hit)).1
        rw [ov_covers_refl] at self
        cases self
    rcases Bool.or_eq_true_iff.1 hit with over | over
    · exact C.value q over
    · obtain ⟨root, l, path⟩ := ov_covers_iff.1 over
      cases l with
      | nil =>
        refine C.value q (ov_covers_iff.2 ⟨root.symm, ?_⟩)
        rw [← path, List.append_nil]
        exact List.prefix_refl _
      | cons i l =>
        -- Another part of `q` is apart from `dest`, and lies under `q`.
        have off : dest.overlaps (q.below [i + 1]) = false := by
          refine Bool.or_eq_false_iff.2 ⟨Bool.eq_false_iff.2 fun hit => ?_, Bool.eq_false_iff.2 fun hit => ?_⟩
          · have pre : dest.path <+: q.path ++ [i + 1] := (ov_covers_iff.1 hit).2
            rw [← path] at pre
            have eq := (List.cons_prefix_cons.1 ((List.prefix_append_right_inj q.path).1 pre)).1
            omega
          · have pre : q.path ++ [i + 1] <+: dest.path := (ov_covers_iff.1 hit).2
            rw [← path] at pre
            have eq := (List.cons_prefix_cons.1 ((List.prefix_append_right_inj q.path).1 pre)).1
            omega
        have no := (Bool.or_eq_false_iff.1 (free _ off)).2
        rw [ov_covers_below] at no
        cases no
  · by_cases over : dest.covers q = true
    · rw [C.value q over]
      exact .same _
    · have above : q.covers dest = true := by
        cases up : q.covers dest with
        | true => rfl
        | false =>
          have no := free q (Bool.or_eq_false_iff.2 ⟨Bool.eq_false_iff.2 over, up⟩)
          rw [ov_covers_refl] at no
          cases no
      exact C.heads q above fun eq => over (by rw [eq]; exact ov_covers_refl _)

/-- The windows on the way from a typed place to `dest`. -/
theorem CopiedStore.way (C : CopiedStore tc rt before after dest) (law : LawfulCells tc)
    (within : StepsWithin σ tc placeTy) (steps : WindowSteps σ tc placeTy) (held : after.holds dest = true) {p : Place}
    (typed : TypedAt tc rt placeTy before dest p ty) (eq : p.below r = dest) (here : ownedAt before p = some a)
    (there : ownedAt after p = some b) (heads : HeadsAbove a b r) : WayStands σ tc placeTy ty a b r := by
  refine ⟨steps, heads, fun u el c d k leads left right element selected pre => ?_⟩
  have over := above_target eq pre
  obtain ⟨v, known, address⟩ := typed.led within here leads left over
  have slot : σ.toRelSetting.slotPath el k = [Layout.slots, k] := by
    rcases selected with ⟨z, hit⟩ | slot
    · exact (steps.physical el v c z k known hit).1
    · exact slot
  obtain ⟨v', storage⟩ := Option.isSome_iff_exists.1 (typed.storage within here leads left element slot over)
  obtain ⟨address', open_, e, elem⟩ := RowEdit.storage_facts storage
  obtain rfl : v = v' := Option.some.inj (address.symm.trans address')
  have strict : p.below u ≠ dest := by
    intro same
    rw [← eq] at same
    have same : u = r := List.append_cancel_left (congrArg Place.path same)
    have le := pre.length_le
    rw [slot, same, List.length_append] at le
    simp only [List.length_cons, List.length_nil] at le
    omega
  have get : ∀ {s : Store} {x y : Owned}, ownedAt s p = some x → x.at? u = some y →
      s.get? (p.below u) = some (.owned y) := fun {s} {x} {y} at_ found => ownedAt_get (by
    unfold Place.below
    rw [ownedAt_suffix, at_, Option.bind_some, found])
  obtain ⟨words, len⟩ := C.words _ v c d storage over strict (get here left) (get there right)
  rcases len with same | ⟨fit, fit'⟩
  · refine .inl fun i slots => ?_
    by_cases last : i = Layout.len
    · rw [last]
      exact same.symm
    · exact (words i slots last).symm
  · refine .inr ⟨v, known, {
      law
      before := fit
      after := fit'
      elem := by rw [elem]; rfl
      open_
      plain := steps.plain el v known element
      cap := (words _ (by decide) (by decide)).symm
      head := (words _ (by decide) (by decide)).symm
      bounds := (words _ (by decide) (by decide)).symm
      held := ?_ }, fun i slots last => (words i slots last).symm⟩
    obtain ⟨rest, path⟩ := pre
    unfold Store.holds at held
    rw [← eq, ← path, slot] at held
    cases at_ : d.at? [Layout.slots, k] with
    | some => rfl
    | none =>
      have gone : after.get? (p.below (u ++ [Layout.slots, k] ++ rest)) = none := by
        rw [show p.below (u ++ [Layout.slots, k] ++ rest) = (p.below u).below ([Layout.slots, k] ++ rest) by
          simp [Place.below]]
        rw [ov_get_path (get there right), rel_at?_append, at_]
        rfl
      rw [gone] at held
      cases held

/-- The way a parameter leads to `dest` is kept. -/
theorem way_copied {h : Held} {A : Prop} {idx : String → Option Int} {o : ObservationPath} (laws : StateLaws σ)
    (law : LawfulCells tc) (within : StepsWithin σ tc placeTy) (steps : WindowSteps σ tc placeTy)
    (C : CopiedStore tc rt before after dest) (held : after.holds dest = true) (at_ : placeOf h r = some dest)
    (old : captureContents before h = some a)
    (typed : ∀ x ∈ h.typedPlaces ty, x.1.covers dest = true → TypedAt tc rt placeTy before dest x.1 x.2 ∧ A)
    (whole : ∀ w, ObservationStep.group (.window w) ∉ o) :
    r = [] ∨ ∃ b, captureContents after h = some b ∧ WayKept σ (Grouped A tc placeTy idx) idx o ty h a b r := by
  refine way_from C.kept trivial (fun d off q over _ => Bool.eq_false_iff.2 fun hit => ?_) at_ old
    (fun p ks b eq there heads => ?_) fun base es ks i t e el c d eq split slot element left right heads => ?_
  · exact Bool.false_ne_true ((Bool.or_eq_false_iff.1 off).2.symm.trans (ov_covers_trans hit over))
  · subst eq
    have here : p.below r = dest := Option.some.inj at_
    obtain ⟨typed, known⟩ := typed (p, ty) List.mem_cons_self (by rw [← here]; exact ov_covers_below p r)
    have W := C.way law within steps held typed here old there heads
    exact ⟨W.slots laws, W.groups laws known whole⟩
  · subst eq
    subst split
    have here : e.below t = dest := by
      have at_ : es[i]?.map (fun p => (⟨p.root, p.path ++ t⟩ : Place)) = some dest := at_
      rw [slot] at at_
      exact Option.some.inj at_
    obtain ⟨typed, known⟩ := typed (e, el) (List.mem_flatMap.2 ⟨el, Option.mem_toList.2 element,
      List.mem_map.2 ⟨e, List.mem_of_getElem? slot, rfl⟩⟩) (by rw [← here]; exact ov_covers_below e t)
    have W := C.way law within steps held typed here left right heads
    exact ⟨W.slots laws, fun s rest eq => W.groups laws known fun w mem => whole w (by
      rw [eq]
      exact List.mem_cons_of_mem _ mem)⟩

end Ways

variable {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram} {env : Env} {start : EntryStart}
  {received : start.Formed} {i j : Nat} {body : Body R.BodyTy} {fn : Fn R.BodyTy R.Clause} {view : BodyView R.BodyTy}
  {n : Nat} {o : OverlapAt R.BodyTy} {rt : Root → Option R.BodyTy}

/-- What `formal_at_return` asks of the returned store, where the row left the value at the
destination. The caller's row names no slots there by a window's current length. -/
theorem copied_kept (c : ArgumentsMade R src) (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (K : RowFacts R w permits src env start received c.made c.earlier c.s c.g i j body fn view n o rt)
    (on : OnEdge R src c.made c.earlier c.s c.g [] c.state c.a1 c.args) {v : SValuation}
    (cover : CoversUnder (R.setting src) c.state c.a1 v)
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) c.made)
    {prior : List (Machine SourcePt)} {act : ActId} {strand : Strand SourcePt} {store : Store} {events : List RowEvent}
    {ctl : Control SourcePt} (outside : ctl.suppliedRow = false)
    (row : CallRow R src prior c.s act c.made c.earlier c.g strand store events ctl)
    {dest : Place} (pending : dest ∈ ctl.pendingDest)
    (agree : ∀ z : Place, dest.covers z = false →
      (c.a1.store.get? z).map Held.shape = (store.get? z).map Held.shape)
    {after : Store}
    (copied : CopiedStore (R.cells src) ((w.realized src env start received).run.rootTy strand.frames store) c.a1.store
      after dest) (held : after.holds dest = true)
    (around : AroundHeld c.a1.store dest) {root : String} {d : FormalReads}
    (formal : c.state.formal? root = some d) (path : WritePath R w src c.made c.g view n o c.a1.store d.parameter dest)
    (whole : ∀ row ∈ d.writes, row.measured = false → ∀ x, ObservationStep.group (.window x) ∉
      row.region (frozenIndex c.state c.a1.entry (c.a1.inputs d) d)) :
    ∃ placeTy, PlaceTypes (R.setting src) (R.cells src) (R.ownType src) placeTy (R.bodies src) w.nodeOf ∧
    ∀ old ty h' t, (d.parameter, t, BindMode.ref) ∈ body.params →
      c.state.rootVer root = some old → c.state.tyOf old = some ty → c.a1.capture d = some h' →
      ∀ row ∈ d.writes, row.measured = false → ∀ r, placeOf h' r = some dest →
        r = [] ∨ ∃ x y, captureContents c.a1.store h' = some x ∧ captureContents after h' = some y ∧
          WayKept (R.setting src) (Grouped (Rooted (R.cells src) placeTy d.mode.isSome ty t) (R.cells src) placeTy
              fun x => frozenIndex c.state c.a1.entry (c.a1.inputs d) d (.name x))
            (fun x => frozenIndex c.state c.a1.entry (c.a1.inputs d) d (.name x))
            (row.region (frozenIndex c.state c.a1.entry (c.a1.inputs d) d)) ty h' x y r := by
  letI := R.bodyTypes src
  obtain ⟨placeTy, places⟩ := h.places
  refine ⟨placeTy, places, fun old ty h' t param version type cap region listed unmeasured r at_ => ?_⟩
  have called := call_formed h.accepts h.reads c.at_.into c.at_.state
  have entry := K.reach.entered _ _ _ _ on root d h' formal cap
  have law : LawfulCells (R.cells src) := CountRows.cells_lawful ((h.runsAt free reach).owned).1
  have mode : heldRange h' = d.mode.isSome := by
    obtain ⟨_, _, _, c', _, _, F, _⟩ := formal_at K on cover (formed_roots called.1)
      (StateProof.mem_of_lookup _ version) formal (t := c.a1.store) fun _ _ => rfl
    obtain rfl : h' = c' := Option.some.inj (cap.symm.trans F.held)
    exact F.mode
  obtain ⟨y, contributes, write, is, _⟩ := path
  have typed := destination_typed h free K.node outside reach row pending agree places (pre := c.before) (post := [])
    c.at_.state (by rw [List.append_nil]; exact called.2) formal version
    type param contributes write is entry
  rw [mode] at typed
  have content : r = [] ∨ ∃ x, captureContents c.a1.store h' = some x := by
    cases h' with
    | owned => cases at_
    | range base es ks => exact .inr ⟨_, rfl⟩
    | ref q ks =>
      by_cases nil : r = []
      · exact .inl nil
      · have eq : q.below r = dest := Option.some.inj at_
        exact .inr (Option.isSome_iff_exists.1 (around.above q r nil (by rw [eq]; exact ov_covers_refl dest)))
  rcases content with nil | ⟨x, before⟩
  · exact .inl nil
  · rcases way_copied h.laws law places.within places.windows copied held at_ before typed
      (whole region listed unmeasured) with nil | ⟨y, later, way⟩
    · exact .inl nil
    · exact .inr ⟨x, y, before, later, way⟩

end Kernel.DescribeProof.Returns
