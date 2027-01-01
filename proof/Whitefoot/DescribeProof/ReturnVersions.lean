module

public import Whitefoot.DescribeProof.VersionsKept
public import Whitefoot.StateProof.Follows
public import Whitefoot.StateProof.CallWrites
public import Whitefoot.DescribeProof.MeasureCalls
public import Whitefoot.EntryReturnStatements

/-!
# The parts a version takes from a returning call (part L8, #2187)

A call can write several places at once. At or below a written path the
version takes the returned value. Above it both the version and the store
keep the aggregate's node. Beside it even a leaf keeps its value. The only
further differences allowed are those under another writable referent.

A row of the operation table then gives each window it is passed again, from
the operands the versions have (`callValued`). Where those are the store's
before the call (`WindowsHeld`), it gives what the store holds after it.
-/

@[expose] public section


namespace Kernel.DescribeProof.ReturnVersions

open StateProof StateProof.CallWrites StateProof.FollowsProof

private theorem node_of_shape {a b : Option Owned} (same : a.map Owned.shape = b.map Owned.shape)
    (agg : (b.map Owned.shape).join.isSome = true) : a.map Owned.node = b.map Owned.node := by
  cases b with
  | none => cases agg
  | some b =>
    cases b <;> try cases agg
    cases a with
    | none => cases same
    | some a =>
      cases a <;> simp_all [Owned.shape, Owned.node]

private theorem store_node {W : Place → Prop} {s t : Store} (changed : Changed W s t)
    {z : Place} (off : ∀ p, W p → p.covers z = false) :
    (ownedAt t z).map Owned.node = (ownedAt s z).map Owned.node := by
  by_cases above : ∃ p, W p ∧ z.covers p = true
  · obtain ⟨p, mem, cov⟩ := above
    have ne : z ≠ p := by
      rintro rfl
      have bad := off z mem
      rw [StateProof.covers_self] at bad
      cases bad
    rcases changed.above p mem z cov ne off with
      ⟨_, _, _, _, before, after, len⟩ | ⟨_, _, before, after, len⟩ <;>
      simp only [before, after, Option.map_some, Owned.node, len]
  · rw [changed.value fun p mem => ?_]
    unfold Place.overlaps
    rw [off p mem, Bool.false_or]
    exact Bool.eq_false_iff.mpr fun h => above ⟨p, mem, h⟩

variable {W F : Place → Prop} {Q : Path → Prop} {s t : Store} {c : Held} {free : Path → Bool}

/-- The node outside this root's written parts still agrees unless another
root wrote through a place that admits a difference here. -/
theorem outside (paths : OwnPaths W Q F c) (changed : Changed W s t)
    (other : ∀ x z, placeOf c x = some z → ∀ p, F p → p.covers z = true → free x = true)
    {old : Option Owned} (before : contentsFollow free old (captureContents s c) = true)
    (x : Path) (off : ∀ q, Q q → ¬ q <+: x) :
    (∃ r, r <+: x ∧ free r = true) ∨ nodeAt old x = nodeAt (captureContents t c) x := by
  by_cases allowed : free x = true
  · exact .inl ⟨x, List.prefix_refl _, allowed⟩
  have same : nodeAt (captureContents t c) x = nodeAt (captureContents s c) x := by
    refine node_of_place fun z below => store_node changed fun p mem => Bool.eq_false_iff.mpr fun cov => ?_
    have place : placeOf c x = some z := by cases c <;> cases x <;> exact below
    rcases paths.split p mem with ⟨q, hq, at_⟩ | h
    · exact off q hq (placeOf_order paths.apart at_ place cov)
    · exact allowed (other x z place p h cov)
  rw [same]
  exact follow_iff.mp before x

/-- Take the outermost written part even if a nested write names a
descendant the call has removed. -/
theorem mixed (paths : OwnPaths W Q F c) (changed : Changed W s t)
    (other : ∀ x z, placeOf c x = some z → ∀ p, F p → p.covers z = true → free x = true)
    {w p m : Owned} (before : contentsFollow free (some w) (captureContents s c) = true)
    (after : captureContents t c = some p) (parts : Mixed Q w p m) (due : ∀ q, Q q → Due Q w p q) :
    contentsFollow free (some m) (captureContents t c) = true := by
  refine follow_iff.mpr fun x => ?_
  by_cases inside : ∃ q, Q q ∧ q <+: x
  · obtain ⟨q, mem, le⟩ := inside
    obtain ⟨r, hr, pref, first⟩ := outermost q.length q (Nat.le_refl _) mem
    right
    rw [after]
    exact congrArg (Option.map Owned.node) (parts.under r x hr (due r hr first) (pref.trans le))
  have off : ∀ q, Q q → ¬ q <+: x := fun q mem le => inside ⟨q, mem, le⟩
  have old : nodeAt (some m) x = nodeAt (some w) x := by
    by_cases above : ∃ q, Q q ∧ x <+: q
    · obtain ⟨q, mem, le⟩ := above
      obtain ⟨r, hr, pref, first⟩ := outermost q.length q (Nat.le_refl _) mem
      have xr := (List.prefix_or_prefix_of_prefix le pref).resolve_right (off r hr)
      exact node_of_shape (parts.above x off)
        (((due r hr first).above x xr (fun eq => off r hr (by rw [eq]; exact List.prefix_refl _))).2)
    · exact congrArg (Option.map Owned.node) (parts.beside x fun q mem =>
        ⟨off q mem, fun le => above ⟨q, mem, le⟩⟩)
  rw [old]
  exact outside paths changed other before x off

open StateProof.Growing StateProof.Extend StateProof.Writes
open StateProof.Iterations (formalParts_of)

variable {σ : StateSetting} {st : State σ} {info : CallInfo σ} {a b : ArrivalAt σ} {u : SValuation}

private theorem below_of_place {x : Path} {z : Place} (place : placeOf c x = some z) :
    c.placeBelow x = some z := by cases c <;> cases x <;> exact place

/-- If another root wrote here it was a writable reference parameter.
A local binding cannot cover any part of the captured referent. -/
theorem other_admitted (laws : StateLaws σ) (formed : info.formedIn st = true) (hc : CoversUnder σ st a u)
    (hr : st.formalsRooted = true) (ret : Returned st info u a b) (beside : Beside st a)
    {r o : String} (mem : (r, o) ∈ st.roots) {d : FormalReads} (formal : st.formal? r = some d)
    (cap : a.capture d = some c) (x : Path) (z : Place) (place : placeOf c x = some z)
    (p : Place) (other : OtherAt st info u a.store r p) (cov : p.covers z = true) :
    admits (capturesOf st (evalAll σ u st)) r c x = true := by
  obtain ⟨e, he, target, ps, chosen, places, ne, hp⟩ := other
  obtain ⟨_, _, _, _, _, _, _, value, _, _, _, paths⟩ := rowPlaces_spec places
  obtain ⟨old, ver, _⟩ := Option.bind_eq_some_iff.mp value
  have root := mem_of_lookup _ ver
  obtain ⟨q, path, _⟩ := paths p hp
  obtain ⟨base, at_, agree⟩ := hc.2.2.2.1 (target.root, old) root
  have at_ : a.place target.root = some base := at_
  cases kind : st.formal? target.root with
  | none =>
    have localCap : Captured st u a b target.root (.ref base) :=
      captured_ordinary kind (by rw [hc.2.1]; exact at_) (by rw [ret.same.2.1]; exact at_)
    have under := localCap.path e.1 p q path
    have covers := placeOf_mono (c := .ref base) (y := []) (z' := base)
      (by simp [placeOf]) under List.nil_prefix
    obtain ⟨y, hy, above⟩ := placeBelow_held (below_of_place place)
    have apart := beside _ _ root kind
      (CallWrites.chosen_plain formed he (by rw [chosen]; exact List.mem_singleton_self target)) base at_ _ mem d formal c cap y hy
    rw [overlaps_of_common (covers_trans covers cov) above] at apart
    cases apart
  | some written =>
    unfold RootAgreement at agree
    rw [kind] at agree
    dsimp only at agree
    obtain ⟨held, _, parts⟩ := formalParts_of laws agree
    obtain ⟨held', captured, actual⟩ := root_capture laws hc hr ret.same root
    obtain rfl : held' = held := Option.some.inj ((actual written kind).symm.trans
      (formal_frame hc hr root kind parts).1)
    obtain ⟨y, hy, above⟩ := placeBelow_held (below_of_place (captured.path e.1 p q path))
    have writes : written.writes.isEmpty = false := by
      cases ws : written.writes with
      | cons => rfl
      | nil =>
        have auth := attributed_row (ret.attributed e he target ps chosen places p hp)
        unfold attributedRow at auth
        simp [kind, actual written kind, ver, parts.verTy, ws] at auth
    refine admits_iff.mpr ⟨z, below_of_place place, (target.root, written, held'), ?_, ne, writes, y, hy,
      covers_trans above cov⟩
    exact List.mem_filterMap.mpr ⟨(target.root, old), root, by
      simp only [kind, Option.bind_some, parts.capture, Option.map_some]⟩

/-- Compare one formal's version, including a version left unchanged by
the row and one whose entire value disappeared. -/
theorem formal_written (laws : StateLaws σ) (formed : info.formedIn st = true) (hc : CoversUnder σ st a u)
    (hr : st.formalsRooted = true) (ret : Returned st info u a b) (beside : Beside st a)
    {r o : String} (mem : (r, o) ∈ st.roots) {d : FormalReads} (formal : st.formal? r = some d)
    (cap : a.capture d = some c) {new : Option Held}
    (version : Became (PathAt st info u a.store r) (PathAt st info u a.store r) (rootContent st b r)
      new (contentIn (evalAll σ u st) o))
    (before : contentsFollow (admits (capturesOf st (evalAll σ u st)) r c)
      (contentValue (evalAll σ u st) o) (captureContents a.store c) = true) :
    contentsFollow (admits (capturesOf st (evalAll σ u st)) r c)
      (ownedOf new) (captureContents b.store c) = true := by
  obtain ⟨c', captured, actual⟩ := root_capture laws hc hr ret.same mem
  obtain rfl : c' = c := Option.some.inj ((actual d formal).symm.trans cap)
  have other := other_admitted laws formed hc hr ret beside mem formal cap
  have paths := ownPaths_of (info := info) captured
  rw [contentValue_eq] at before
  rcases version with ⟨none_, rfl⟩ | ⟨empty, rfl⟩ | ⟨w, p, m, old, store, rfl, parts, due⟩
  · exact follow_iff.mpr fun x => outside paths ret.changed other before x fun q mem => absurd mem (none_ q)
  · rw [← captured.after, empty]
    rfl
  · rw [old] at before
    exact mixed paths ret.changed other before (captured.after.symm.trans store) parts due

/-- A state on the way from the call's writes to the continuation: each root
is one the state before the call has, and the version of each reference
parameter follows the store after the call where the parameter's version before
the call was compared. -/
structure FollowsAfter (st : State σ) (a b : ArrivalAt σ) (u : SValuation) (T : State σ) : Prop where
  inv : ThroughInv st T
  rooted : ∀ r, (st.rootVer r).isSome = true → (T.rootVer r).isSome = true
  roots : ∀ r n, (r, n) ∈ T.roots → ∃ o, (r, o) ∈ st.roots ∧
    ∀ d h, st.formal? r = some d → a.capture d = some h →
      contentsFollow (admits (capturesOf st (evalAll σ u st)) r h) (contentValue (evalAll σ u T) n)
        (captureContents b.store h) = true

/-- What a formal's version held before the call, in the capture the state
gives it. -/
private theorem formal_before (laws : StateLaws σ) (hc : CoversUnder σ st a u) (hr : st.formalsRooted = true)
    {r o : String} (mem : (r, o) ∈ st.roots) {d : FormalReads} (formal : st.formal? r = some d) :
    ∃ h, contentIn (evalAll σ u st) d.capture = some h ∧ a.capture d = some h := by
  obtain ⟨_, _, agree⟩ := hc.2.2.2.1 (r, o) mem
  unfold RootAgreement at agree
  rw [formal] at agree
  dsimp only at agree
  obtain ⟨h, _, parts⟩ := formalParts_of laws agree
  exact ⟨h, parts.capture, (formal_frame hc hr mem formal parts).1⟩

/-- The writes leave each version so. -/
private theorem written_after (laws : StateLaws σ) (wf : st.WellFormed = true) (formed : info.formedIn st = true)
    (hc : CoversUnder σ st a u) (hr : st.formalsRooted = true) (ret : Returned st info u a b)
    (beside : Beside st a) (before : versionsFollow σ st u a = true)
    {T : State σ} (reached : Reached st u (rootContent st b) (PathAt st info u a.store)
      (PathAt st info u a.store) T) : FollowsAfter st a b u T := by
  have inv := reached.inv
  refine ⟨inv, reached.rooted, fun r n mem => ?_⟩
  obtain ⟨o, old, _, version⟩ := reached.mem (r, n) mem
  dsimp only at old version
  refine ⟨o, old, fun d h formal cap => ?_⟩
  obtain ⟨h', content, cap'⟩ := formal_before laws hc hr old formal
  obtain rfl : h' = h := Option.some.inj (cap'.symm.trans cap)
  have was := FormsProof.follows_root before old
  rw [rootFollows_formal formal content] at was
  have first := Same.of_kept wf inv.wf.wellFormed inv.rooted.adds.nodes u
  rw [first.content o (has_of_isVer ((wellFormed_iff.mp wf).rootsVer _ old))] at version
  rw [contentValue_eq]
  exact formal_written laws formed hc hr ret beside old formal cap version was

/-- A window put where the store holds it keeps the rest of the version. -/
private theorem put_follows {free : Path → Bool} {old new w : Owned} {h : Held} {p : Place} {q : Path} {s : Store}
    (place : placeOf h q = some p) (put : w.putPart q old = some new) (held : new.at? q = ownedAt s p)
    (before : contentsFollow free (some old) (captureContents s h) = true) :
    contentsFollow free (some new) (captureContents s h) = true := by
  refine follow_iff.mpr fun x => ?_
  by_cases inside : q <+: x
  · obtain ⟨tail, rfl⟩ := inside
    right
    have there := content_placeOf s (placeOf_append place tail)
    unfold nodeAt
    refine congrArg (Option.map Owned.node) (Eq.trans ?_ there.symm)
    rw [ownedAt_suffix, ← held]
    exact rel_at?_append new q tail
  · refine (follow_iff.mp before x).imp id fun same => Eq.trans ?_ same
    unfold Owned.putPart at put
    split at put
    · cases put
      rfl
    · split at put
      · next empty =>
        rw [List.isEmpty_iff.1 empty] at inside
        exact absurd List.nil_prefix inside
      · exact AlikeProof.setAt_node_beside put inside

/-- The content of the version one window's step makes. -/
private theorem stored_content (wf : st.WellFormed = true) (formed : info.formedIn st = true) {op : String}
    {params : List (RootEntry σ.toRelSetting)} (table : σ.rowOp info.callee = some op)
    (agree : rowAgrees σ st info u a b params = true) {k : Nat} {t : TableTarget}
    (member : (k, t) ∈ (tableCall st info op).windows) {S : State σ} (inv : ThroughInv st S) {old name : String}
    {ty : σ.Ty} (node : S.node? name = some ⟨name, .ver (.stored old (tableCall st info op) k t), ty⟩) :
    contentIn (evalAll σ u S) name = match (contentValue (evalAll σ u S) old).bind
        ((tableCall st info op).puts σ u (evalAll σ u st) st.tyOf k t) with
      | some x => some (.owned x)
      | none => contentIn (evalAll σ u S) old := by
  have C : Same st S u u := Same.of_kept wf inv.wf.wellFormed inv.rooted.adds.nodes u
  have reads := tableCall_has (wellFormed_iff.mp wf) (callFormed_of formed) op
  have sub := table_target_reads (windows_targets member)
  have puts : (tableCall st info op).puts σ u (evalAll σ u S) S.tyOf k t =
      (tableCall st info op).puts σ u (evalAll σ u st) st.tyOf k t :=
    tablePuts_congr _ k t (fun y hy => C.content y (reads y hy)) (fun y hy => C.types y (reads y hy))
      (fun _ _ => rfl) (fun _ _ => rfl) (fun y hy => C.content y (reads y (sub y hy))) rfl rfl
  have lacks : (tableCall st info op).lacks σ u (evalAll σ u S) S.tyOf k t = false := by
    rw [tableLacks_congr _ k t (fun y hy => C.content y (reads y hy)) (fun y hy => C.types y (reads y hy))
      (fun _ _ => rfl) (fun _ _ => rfl) (fun y hy => C.content y (reads y (sub y hy)))
      (fun y hy => C.types y (reads y (sub y hy))) rfl rfl]
    unfold rowAgrees at agree
    rw [table, Option.all_some] at agree
    simpa using List.all_eq_true.1 (Bool.and_eq_true_iff.1 agree).1 (k, t) member
  rw [content_node inv.wf u node rfl]
  change (if (tableCall st info op).lacks σ u (evalAll σ u S) S.tyOf k t = true then none
    else match (contentValue (evalAll σ u S) old).bind
        ((tableCall st info op).puts σ u (evalAll σ u S) S.tyOf k t) with
      | some x => some (Held.owned x)
      | none => contentIn (evalAll σ u S) old) = _
  rw [puts, lacks]
  rfl

/-- One window the row gives leaves each version so. The row's operands in the
versions are the store's (`windows`), so what it gives there is what the store
holds after the call. -/
private theorem window_after (laws : StateLaws σ) (wf : st.WellFormed = true) (formed : info.formedIn st = true)
    (hc : CoversUnder σ st a u) (same : a.sameBut b) {op : String} {params : List (RootEntry σ.toRelSetting)}
    (table : σ.rowOp info.callee = some op) (agree : rowAgrees σ st info u a b params = true)
    (stored : ∀ k t, (k, t) ∈ (tableCall st info op).windows → ∀ old new : Owned,
      (tableCall st info op).puts σ u (evalAll σ u st) st.tyOf k t old = some new →
      ∃ p q, t.place u (evalAll σ u st) = some (p, q) ∧ new.at? q = ownedAt b.store p)
    {S : State σ} (now : FollowsAfter st a b u S) {k : Nat} {t : TableTarget}
    (member : (k, t) ∈ (tableCall st info op).windows) :
    FollowsAfter st a b u (storedStep info.site (tableCall st info op) S (k, t)) := by
  have hr := CallWrites.call_rooted formed
  have inv := storedStep_inv laws (callFormed_of formed)
    (tableCall_has (wellFormed_iff.mp wf) (callFormed_of formed) op) now.inv member
  revert inv
  unfold storedStep
  dsimp only
  cases root : S.rootVer t.src.root with
  | none => exact fun _ => now
  | some old =>
    dsimp only
    cases type : S.tyOf old with
    | none => exact fun _ => now
    | some ty =>
      dsimp only
      obtain ⟨_, fresh, _⟩ := unused_apart S s!"{info.site} row {k}" []
      generalize S.unused s!"{info.site} row {k}" = ver at fresh ⊢
      intro inv
      have nodes := addNode_nodes S ver (.ver (.stored old (tableCall st info op) k t)) ty fresh
      have self := addNode_node?_self S ver (.ver (.stored old (tableCall st info op) k t)) ty fresh
      have listed : ((S.addNode ver (.ver (.stored old (tableCall st info op) k t)) ty).setRoot t.src.root ver).roots =
          (t.src.root, ver) :: S.roots.filter (·.1 != t.src.root) := by
        show (t.src.root, ver) :: (S.addNode ver _ ty).roots.filter _ = _
        rw [addNode_roots]
      have here : ((S.addNode ver (.ver (.stored old (tableCall st info op) k t)) ty).setRoot t.src.root ver).rootVer
          t.src.root = some ver := setRoot_rootVer_self _ _ _
      have others : ∀ r, r ≠ t.src.root →
          ((S.addNode ver (.ver (.stored old (tableCall st info op) k t)) ty).setRoot t.src.root ver).rootVer r =
            S.rootVer r := by
        intro r ne
        rw [setRoot_rootVer_ne _ _ ne]
        unfold State.rootVer
        rw [addNode_roots]
      have nodes : ((S.addNode ver (.ver (.stored old (tableCall st info op) k t)) ty).setRoot t.src.root ver).nodes =
          ⟨ver, .ver (.stored old (tableCall st info op) k t), ty⟩ :: S.nodes := nodes
      have self : ((S.addNode ver (.ver (.stored old (tableCall st info op) k t)) ty).setRoot t.src.root ver).node? ver =
          some ⟨ver, .ver (.stored old (tableCall st info op) k t), ty⟩ := self
      generalize (S.addNode ver (.ver (.stored old (tableCall st info op) k t)) ty).setRoot t.src.root ver = T
        at inv nodes self listed here others ⊢
      have C : Same S T u u := Same.of_kept now.inv.wf.wellFormed inv.wf.wellFormed
        (fun n mem => by rw [nodes]; exact List.mem_cons_of_mem _ mem) u
      refine ⟨inv, fun r some_ => ?_, fun r n mem => ?_⟩
      · by_cases eq : r = t.src.root
        · rw [eq, here]
          rfl
        · rw [others r eq]
          exact now.rooted r some_
      rw [listed] at mem
      rcases List.mem_cons.1 mem with eq | mem
      · cases eq
        have prev := mem_of_lookup _ root
        obtain ⟨o, first, follows⟩ := now.roots _ _ prev
        refine ⟨o, first, fun d h formal cap => ?_⟩
        have before := follows d h formal cap
        have content := stored_content wf formed table agree member inv self
        rw [contentValue_eq, C.content old (has_of_isVer (now.inv.wf.rootsVer _ prev)), ← contentValue_eq] at content
        cases put : (contentValue (evalAll σ u S) old).bind
            ((tableCall st info op).puts σ u (evalAll σ u st) st.tyOf k t) with
        | none =>
          rw [put] at content
          have content : contentIn (evalAll σ u T) ver = contentIn (evalAll σ u S) old := content
          rw [contentValue_eq, content, ← contentValue_eq]
          exact before
        | some new =>
          rw [put] at content
          have content : contentIn (evalAll σ u T) ver = some (.owned new) := content
          obtain ⟨w, held, wrote⟩ := Option.bind_eq_some_iff.1 put
          rw [held] at before
          obtain ⟨p, q, place, after⟩ := stored k t member w new wrote
          obtain ⟨c, K, actual⟩ := root_capture laws hc hr same first
          obtain rfl : c = h := Option.some.inj ((actual d formal).symm.trans cap)
          obtain ⟨_, ref, was, _, _, _, shape⟩ := tableTarget_spec (windows_targets member)
          have lands : placeOf c q = some p := by
            refine K.path (st.canon ref) p q ?_
            unfold TableTarget.place at place
            split at place
            · split at place
              · obtain ⟨q', path, eq⟩ := Option.map_eq_some_iff.1 place
                cases eq
                rw [shape] at path ⊢
                exact path
              · cases place
            · cases place
          have part : ∃ x : Owned, x.putPart q w = some new := by
            unfold TableCall.puts at wrote
            cases gives : (tableCall st info op).gives σ u (evalAll σ u st) st.tyOf with
            | none =>
              rw [gives] at wrote
              cases wrote
            | some pair =>
              rw [gives, place] at wrote
              obtain ⟨x, _, wrote⟩ := Option.bind_eq_some_iff.1 wrote
              exact ⟨x, wrote⟩
          obtain ⟨x, wrote⟩ := part
          rw [contentValue_eq, content]
          exact put_follows lands wrote after before
      · obtain ⟨mem, _⟩ := List.mem_filter.1 mem
        obtain ⟨o, first, follows⟩ := now.roots r n mem
        refine ⟨o, first, fun d h formal cap => ?_⟩
        rw [contentValue_eq, C.content n (has_of_isVer (now.inv.wf.rootsVer _ mem)), ← contentValue_eq]
        exact follows d h formal cap

/-- The facts and result names added after the writes preserve the
capture of each formal and the content of its new version. -/
private theorem quiet_follows (laws : StateLaws σ) (wf : st.WellFormed = true)
    (hc : CoversUnder σ st a u) (hr : st.formalsRooted = true) {T S : State σ} (now : FollowsAfter st a b u T)
    (quiet : QuietWF T S) (after : CoversUnder σ S b u) : versionsFollow σ S u b = true := by
  have inv := now.inv
  have same := Same.of_kept wf quiet.2.wellFormed (inv.rooted.adds.trans quiet.1.adds).nodes u
  have last := Same.of_kept inv.wf.wellFormed quiet.2.wellFormed quiet.1.adds.nodes u
  have formals := formal?_of_eq (quiet.1.known.trans inv.rooted.known) (quiet.1.names.trans inv.rooted.names)
  have kept := captures_kept wf same (fun r _ => formals r) (fun r hr => by
    unfold State.rootVer
    rw [quiet.1.roots]
    exact now.rooted r hr)
  refine FormsProof.follows_core after fun r d n mem formal => ?_
  rw [quiet.1.roots] at mem
  obtain ⟨o, old, follows⟩ := now.roots r n mem
  have hf := (formals r).symm.trans formal
  obtain ⟨h, content, cap⟩ := formal_before laws hc hr old hf
  have has := has_of_isVal (wf_known wf (r, d) (known_of_formal hf)).2
  rw [rootFollows_formal formal ((same.content _ has).trans content)]
  refine follow_mono (free := admits (capturesOf st (evalAll σ u st)) r h) ?_ ?_
  · intro q hq
    obtain ⟨z, at_, x, there, rest⟩ := admits_iff.mp hq
    exact admits_iff.mpr ⟨z, at_, x, kept x there, rest⟩
  · rw [contentValue_eq, last.content n (has_of_isVer (inv.wf.rootsVer _ mem)), ← contentValue_eq]
    exact follows d h hf cap

/-- Each valuation at the continuation supplies the inputs of the written
versions. A table row then gives each window it is passed a second time, from
the operands the versions have, and `windows` says that the store had the
same. -/
theorem body_follows (laws : StateLaws σ) (wf : st.WellFormed = true) (formed : info.formedIn st = true)
    (beside : Beside st a)
    {args : SValuation → Prop} {params : List (RootEntry σ.toRelSetting)} {result : RootEntry σ.toRelSetting}
    {view : σ.History}
    (given : ∀ v, args v → CoversUnder σ st a v → ReturnArgs σ st info v params)
    (windows : ∀ v, args v → CoversUnder σ st a v → WindowsHeld σ st info v a.store)
    (returned : ∀ v, args v → CoversUnder σ st a v → CallReturned σ st info v a { b with history := view } params result)
    (before : ∀ v, args v → CoversUnder σ st a v → versionsFollow σ st v a = true)
    (input : FromCall st info a b result.held args u) (after : CoversUnder σ (callContinuation σ st info) b u) :
    versionsFollow σ (callContinuation σ st info) u b = true := by
  obtain ⟨⟨v, arg, cover, keeps⟩, _, inputs⟩ := input
  have w := wellFormed_iff.mp wf
  have call := returned v arg cover
  have he := evalAll_kept w keeps
  have hp := after.2.1.trans (call.1.2.1.trans cover.2.1.symm)
  have ht := after.1.trans (call.1.2.2.1.trans cover.1.symm)
  have ret := returned_of he hp ht call
  have hc := coversUnder_same he ht hp cover
  have hr := CallWrites.call_rooted formed
  have inputs : CallInputs st info { b with history := view } u := inputs
  have written := written_after laws wf formed hc hr ret beside (versionsFollow_val he (before v arg cover))
    (reached_written laws w (callFormed_of formed) hc hr ret inputs)
  suffices now : FollowsAfter st a { b with history := view } u (callValued σ st info) from
    quiet_follows (b := b) laws wf hc hr ⟨now.inv, now.rooted, now.roots⟩ (callContinuation_quiet laws w formed) after
  unfold callValued
  split
  · next op table =>
    have agree : rowAgrees σ st info u a { b with history := view } params = true := by
      rw [rowAgrees_same he hp ht]
      exact call.2.2.2.2.2.2.2.2.2.2
    have place : ∀ t : TableTarget, t.place u (evalAll σ u st) = t.place v (evalAll σ v st) := fun t =>
      tablePlace_congr t (fun _ _ => by rw [he]) (by unfold SValuation.holds; rw [ht]) (by rw [hp])
    show FollowsAfter st a { b with history := view } u ((tableCall st info op).windows.foldl (storedStep info.site (tableCall st info op))
      (callWritten σ st info))
    refine foldl_inv (FollowsAfter st a { b with history := view } u) _ (fun S ⟨_, _⟩ mem now => window_after laws wf formed hc call.1 table agree
      (fun k t member old new put => ?_) now mem) _ written
    have puts : (tableCall st info op).puts σ u (evalAll σ u st) st.tyOf k t =
        (tableCall st info op).puts σ v (evalAll σ v st) st.tyOf k t :=
      tablePuts_congr _ k t (fun _ _ => by rw [he]) (fun _ _ => rfl)
        (fun _ _ => by unfold SValuation.holds; rw [ht]) (fun _ _ => by rw [hp]) (fun _ _ => by rw [he])
        (by unfold SValuation.holds; rw [ht]) (by rw [hp])
    rw [puts] at put
    obtain ⟨p, q, at_, _, held, _⟩ := stored_window_at wf formed (given v arg cover) call table
      (windows v arg cover op table) member put
    exact ⟨p, q, (place t).trans at_, held⟩
  · exact written

end Kernel.DescribeProof.ReturnVersions
