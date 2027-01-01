module

public import Whitefoot.DescribeProof.SavedPlaces.Returns
public import Whitefoot.StateProof.CallWrites
public import Whitefoot.StateProof.Header.WindowPlaces
public import Whitefoot.StateProof.Follows

/-!
# The versions a call leaves [STATE-6]

Use the valuation actually chosen by FromCall. CallInputs supplies
the contents of all fresh region nodes under this valuation, including
when several entries write through the same root. A table row then gives the
windows it was passed values of their own, one after another.
-/

@[expose] public section


namespace Kernel.DescribeProof.SavedPlaces

open StateProof StateProof.Growing StateProof.Extend StateProof.CallWrites StateProof.SavedInput
  StateProof.NamedPlaces HeldReferences

variable {σ : StateSetting} {S : State σ} {info : CallInfo σ} {a b : ArrivalAt σ}
  {v w : SValuation} {params : List (RootEntry σ.toRelSetting)} {result : RootEntry σ.toRelSetting}

theorem reached_row (laws : StateLaws σ) (wf : S.WellFormed = true) (formed : info.formedIn S = true)
    (cover : CoversUnder σ S a v) {view : σ.History}
    (back : CallReturned σ S info v a { b with history := view } params result)
    (after : CoversUnder σ (callContinuation σ S info) b w) (keeps : KeepsInputs S v w)
    (inputs : CallInputs S info b w) :
    StateProof.CallWrites.Reached S w (rootContent S b) (PathAt S info w a.store) (PathAt S info w a.store)
      (callWritten σ S info) := by
  have ok := wellFormed_iff.1 wf
  have memo := FollowsProof.evalAll_kept ok keeps
  have place := after.2.1.trans (back.1.2.1.trans cover.2.1.symm)
  have took := after.1.trans (back.1.2.2.1.trans cover.1.symm)
  exact (call_storing laws wf formed (FollowsProof.coversUnder_same memo took place cover) back memo place took inputs).1

/-- What holds of one reference in the state the call's writes and its row's windows make,
given that it names its places in the store after the call. Each window is taken with the
version before the call and that store, which the row's comparison of its operands speaks
of (`leadsBelow`). -/
theorem valued_named (laws : StateLaws σ) (wf : S.WellFormed = true) (formed : info.formedIn S = true)
    (cover : CoversUnder σ S a v) {view : σ.History}
    (back : CallReturned σ S info v a { b with history := view } params result)
    (views : ∀ op, σ.rowOp info.callee = some op → view = b.history)
    (after : CoversUnder σ (callContinuation σ S info) b w) (keeps : KeepsInputs S v w)
    (inputs : CallInputs S info b w) {root ev : String} (hroot : S.rootVer root = some ev) {refTy : Option σ.Ty}
    {g : Held} {locs : List HeaderLoc}
    (leads : ∀ z q wk w',
      LandsFrom (S.projectionOf root) (w.place root) ((S.projectionOf root).bind (contentIn (evalAll σ w S))) z q →
      (ownedOf (rootContent S b root)).bind (·.at? q) = some wk →
      leadsBelow σ S w b root z ((contentValue (evalAll σ w S) ev).bind (·.at? q)) (some wk) (some w') = true →
      ∀ p ∈ heldPlaces g, ∀ s, RangeSource.versionPath ⟨root, "", S.projectionOf root, []⟩ (w.place root)
        ((S.projectionOf root).bind (contentIn (evalAll σ w S))) p = some (q ++ s) →
          LeadsOn ((contentValue (evalAll σ w S) ev).bind (·.at? q)) (some wk) (some w') s)
    (n : NamesHeld σ locs root (S.projectionOf root) (w.place root)
      ((S.projectionOf root).bind (contentIn (evalAll σ w S))) (S.tyOf ev) refTy g
      [ownedOf (rootContent S b root), contentValue (evalAll σ w S) ev]) :
    NamedAfter S (callValued σ S info) w root ev refTy g locs
      [ownedOf (rootContent S b root), contentValue (evalAll σ w S) ev] := by
  have ok := wellFormed_iff.1 wf
  have cf := callFormed_of formed
  have memo := FollowsProof.evalAll_kept ok keeps
  have place := after.2.1.trans (back.1.2.1.trans cover.2.1.symm)
  have took := after.1.trans (back.1.2.2.1.trans cover.1.symm)
  have cw : CoversUnder σ S a w := FollowsProof.coversUnder_same memo took place cover
  have rooted := call_rooted formed
  obtain ⟨c, K', _⟩ := root_capture laws cw rooted back.1 (mem_of_lookup _ hroot)
  have K : StateProof.CallWrites.Captured S w a b root c := ⟨K'.apart, K'.path, K'.stored, K'.after⟩
  have reached := reached_row laws wf formed cover back after keeps inputs
  have hev : S.has ev = true := has_of_isVer (wf_rootVer wf (root, ev) (mem_of_lookup _ hroot))
  have wt : (callWritten σ S info).WellFormed = true := reached.inv.wf.wellFormed
  have sub : ∀ k ∈ S.nodes, k ∈ (callWritten σ S info).nodes := reached.inv.rooted.adds.nodes
  have start : NamedAfter S (callWritten σ S info) w root ev refTy g locs
      [ownedOf (rootContent S b root), contentValue (evalAll σ w S) ev] := by
    obtain ⟨y, now⟩ := Option.isSome_iff_exists.1 (reached.rooted root (by rw [hroot]; rfl))
    obtain ⟨o, prior, type, wrote⟩ := reached.ver root y now
    have eq : o = ev := Option.some.inj (prior.symm.trans hroot)
    rw [eq] at type wrote
    rw [tyOf_cases wf wt sub (.inl hev)] at type
    rw [content_cases w wf wt sub (.inl hev)] at wrote
    rw [Writes.contentValue_eq (evalAll σ w S) ev] at n ⊢
    refine ⟨y, now, type, ?_⟩
    rw [Writes.contentValue_eq]
    exact n.written (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self wrote
  unfold callValued
  cases hop : σ.rowOp info.callee with
  | none => exact start
  | some op =>
    have hran : rowExecuted σ info.callee params result a.store b.store = true := back.2.2.2.2.2.2.2.2.2.1
    have hrow : rowAgrees σ S info w a b params = true := by
      rw [rowAgrees_same memo place took]
      have agrees := back.2.2.2.2.2.2.2.2.2.2
      rw [views op hop] at agrees
      exact agrees
    have both := Extend.foldl_inv (fun X => ThroughInv S X ∧ NamedAfter S X w root ev refTy g locs
        [ownedOf (rootContent S b root), contentValue (evalAll σ w S) ev])
      (g := storedStep info.site (tableCall S info op)) (tableCall S info op).windows
      (fun X x hx hX => ⟨storedStep_inv laws cf (tableCall_has ok cf op) hX.1 hx,
        hX.2.window laws ok cf hX.1 hop hran hrow (k := x.1) (t := x.2) hx hroot K
          (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self leads⟩)
      (callWritten σ S info) ⟨reached.inv, start⟩
    exact both.2

/-- A call and its continuation keep the places named, whether or not its row gives values
to the windows it was passed. -/
theorem PlacesNamed.call {A : Place → σ.Ty → Prop} {P : Prop}
    (laws : StateLaws σ) (wf : S.WellFormed = true) (formed : info.formedIn S = true)
    (cover : CoversUnder σ S a v) {view : σ.History}
    (back : CallReturned σ S info v a { b with history := view } params result)
    (views : ∀ op, σ.rowOp info.callee = some op → view = b.history)
    (after : CoversUnder σ (callContinuation σ S info) b w) (keeps : KeepsInputs S v w)
    (inputs : CallInputs S info b w)
    (al : AliveNumbers S v a A) (valid : ValidBefore S a b) (kept : NumberSurvives P S v a b) (hp : P)
    (above : ReturnedHeads S v a b)
    (n : PlacesNamed S v a) : PlacesNamed (callContinuation σ S info) w b := by
  let V := callValued σ S info
  let U := callContinuation σ S info
  have ok := wellFormed_iff.1 wf
  have cf := callFormed_of formed
  have rooted := call_rooted formed
  have quiet := callContinuation_quiet laws ok formed
  have q : Quiet V U := quiet.1
  have inv : ThroughInv S V := callValued_inv laws ok cf
  have wv : V.WellFormed = true := inv.wf.wellFormed
  have wu : U.WellFormed = true := quiet.2.wellFormed
  have versions := CallReads.callValued_versions wf info cf.formed.nodes
  have subV : ∀ k ∈ S.nodes, k ∈ V.nodes := inv.rooted.adds.nodes
  have sub : ∀ k ∈ S.nodes, k ∈ U.nodes := fun k hk => q.adds.nodes k (subV k hk)
  have same : ∀ r, U.formal? r = S.formal? r :=
    JoinCovered.formal_same wf wu (q.known.trans versions.known)
  have still_ : ∀ r, (S.rootVer r).isSome = true → (U.rootVer r).isSome = true := by
    intro r has
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 has
    obtain ⟨t, ht⟩ := HeaderInvariants.root_typed ok hk
    have eq := versions.types r
    rw [hk, Option.bind_some, ht] at eq
    obtain ⟨y, hy, _⟩ := Option.bind_eq_some_iff.1 eq
    rw [q.rootVer]
    exact Option.isSome_iff_exists.2 ⟨y, hy⟩
  have ready : U.formalsRooted = true := by
    simp only [State.formalsRooted, List.all_eq_true, Option.all_eq_true, Bool.and_eq_true] at rooted ⊢
    rintro ⟨r, x⟩ mem d hd z hz
    obtain ⟨old, before⟩ : ∃ old, (r, old) ∈ S.roots := by
      rcases call_root_version laws wf formed mem with old | ⟨_, _, y, root, _⟩
      · exact ⟨x, old⟩
      · exact ⟨y, mem_of_lookup _ root⟩
    obtain ⟨⟨has, plain⟩, entry⟩ := rooted (r, old) before d ((same r).symm.trans hd) z hz
    rw [same z]
    exact ⟨⟨still_ z has, plain⟩, has_of_sub sub entry⟩
  have memo := FollowsProof.evalAll_kept ok keeps
  have place := after.2.1.trans (back.1.2.1.trans cover.2.1.symm)
  have took := after.1.trans (back.1.2.2.1.trans cover.1.symm)
  refine n.returned laws wf formed cover after keeps back.1.2.1 back.1.2.2.1 al valid kept hp above ?_
  intro r x p t g ty ev mem known at_ still one content there heads hroot names y h under some_ namesY
  have store : rootContent U b t.root = rootContent S b t.root := by
    unfold rootContent
    rw [same]
  have post : ownedOf (rootContent S b t.root) = storeView (S.projectionOf t.root) (w.place t.root)
      ((S.projectionOf t.root).bind (contentIn (evalAll σ w S))) b.store := by
    obtain ⟨y, now⟩ := Option.isSome_iff_exists.1 (still_ t.root (by rw [hroot]; rfl))
    have proj : U.projectionOf t.root = S.projectionOf t.root := by
      unfold State.projectionOf
      rw [same]
    have parent : (S.projectionOf t.root).bind (contentIn (evalAll σ w U)) =
        (S.projectionOf t.root).bind (contentIn (evalAll σ w S)) := by
      cases hc : S.projectionOf t.root with
      | none => rfl
      | some c =>
        obtain ⟨d, found, _, rfl⟩ := projection_formal hc
        exact content_cases w wf wu sub (.inl (has_of_isVal (wf_known wf (t.root, d) (known_of_formal found)).2))
    have view := root_storeView after (captured_rooted after ready) now
    change ownedOf (rootContent U b t.root) = storeView (U.projectionOf t.root) (w.place t.root)
      ((U.projectionOf t.root).bind (contentIn (evalAll σ w U))) b.store at view
    rw [store, proj, parent] at view
    exact view
  obtain ⟨listed, sel⟩ := List.mem_filter.1 (show t ∈ (S.targetsOf S.nodes.length x).filter
    (RefTarget.selected v (evalAll σ v S)) by rw [one]; exact List.mem_cons_self)
  have sel : RefTarget.selected w (evalAll σ w S) t = true := by
    rw [memo, ← sel]
    unfold RefTarget.selected SValuation.holds
    rw [took]
  have cw : CoversUnder σ S a w := FollowsProof.coversUnder_same memo took place cover
  have apart := capture_apart laws cw hroot
  have underW : SourceUnder S w t.root h g := by
    unfold SourceUnder
    rw [memo, place]
    exact under
  rw [← memo] at content names namesY
  rw [← place] at names namesY
  rw [Writes.contentValue_eq, root_storeView cw (captured_rooted cw rooted) hroot] at names namesY
  have own := names.kept (List.mem_cons_of_mem _ List.mem_cons_self) (present_of_there there)
    fun c hc d over ne => (heads c hc d over ne).tag
  have all : NamesHeld σ (S.locationsOf t y) t.root (S.projectionOf t.root) (w.place t.root)
      ((S.projectionOf t.root).bind (contentIn (evalAll σ w S))) (S.tyOf ev) (S.tyOf y) h
      (storeView (S.projectionOf t.root) (w.place t.root)
        ((S.projectionOf t.root).bind (contentIn (evalAll σ w S))) b.store ::
        [ownedOf (contentIn (evalAll σ w S) ev),
          storeView (S.projectionOf t.root) (w.place t.root)
            ((S.projectionOf t.root).bind (contentIn (evalAll σ w S))) a.store]) := by
    intro q hq
    obtain ⟨c, hc⟩ := some_ q hq
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, each⟩ := own c hc
    obtain ⟨u, whole, _⟩ := each _ List.mem_cons_self
    exact namesY.kept_above (List.mem_cons_of_mem _ List.mem_cons_self) (by rw [whole]; rfl)
      (Under.heads underW hc (heads c hc)) q hq
  have two : ∀ d ∈ [ownedOf (rootContent S b t.root), contentValue (evalAll σ w S) ev],
      d ∈ (storeView (S.projectionOf t.root) (w.place t.root)
        ((S.projectionOf t.root).bind (contentIn (evalAll σ w S))) b.store ::
        [ownedOf (contentIn (evalAll σ w S) ev),
          storeView (S.projectionOf t.root) (w.place t.root)
            ((S.projectionOf t.root).bind (contentIn (evalAll σ w S))) a.store]) := by
    intro d hd
    rcases List.mem_cons.1 hd with eq | hd
    · rw [eq, post]
      exact List.mem_cons_self
    · rw [List.mem_singleton.1 hd, Writes.contentValue_eq]
      exact List.mem_cons_of_mem _ List.mem_cons_self
  have own := own.weaken (fun _ h => h) two
  have leads : ∀ z q wk w',
      LandsFrom (S.projectionOf t.root) (w.place t.root)
        ((S.projectionOf t.root).bind (contentIn (evalAll σ w S))) z q →
      (ownedOf (rootContent S b t.root)).bind (·.at? q) = some wk →
      leadsBelow σ S w b t.root z ((contentValue (evalAll σ w S) ev).bind (·.at? q)) (some wk) (some w') = true →
      ∀ p ∈ heldPlaces h, ∀ s, RangeSource.versionPath ⟨t.root, "", S.projectionOf t.root, []⟩ (w.place t.root)
        ((S.projectionOf t.root).bind (contentIn (evalAll σ w S))) p = some (q ++ s) →
          LeadsOn ((contentValue (evalAll σ w S) ev).bind (·.at? q)) (some wk) (some w') s := by
    intro z q wk w' lands stored below e he s path
    obtain ⟨c, hc⟩ := some_ e he
    rw [← stored]
    refine Under.leads underW apart hc own (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self lands ?_ he path
    intro s' pathC
    have eq : c = ⟨z.root, z.path ++ s'⟩ := lands_unique (versionPath_lands pathC) (lands.append s')
    rw [stored]
    exact Kernel.StateProof.NamedPlaces.leads_on below mem known at_ still listed sel content (eq ▸ hc)
  obtain ⟨z, now, type, held⟩ :=
    valued_named laws wf formed cover back views after keeps inputs hroot leads (all.weaken (fun _ h => h) two)
  have hz : V.has z = true := has_of_isVer (wf_rootVer wv (t.root, z) (mem_of_lookup _ now))
  refine ⟨z, (q.rootVer t.root).trans now, (tyOf_cases wv wu q.adds.nodes (.inl hz)).trans type, ?_⟩
  have value : contentValue (evalAll σ w U) z = contentValue (evalAll σ w V) z := by
    rw [Writes.contentValue_eq, Writes.contentValue_eq, content_cases w wv wu q.adds.nodes (.inl hz)]
  rw [store, value, ← memo, ← place]
  refine held.weaken (fun _ h => h) fun d hd => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd ⊢
  rcases hd with h | h
  · exact .inl h
  · exact .inr (.inl h)

end Kernel.DescribeProof.SavedPlaces
