module

public import Whitefoot.StateProof.CallWrites.Roots

/-!
# A window a table row gives leaves a written root as the store has it

After a call the version of a root it wrote holds what the store holds of the
root, as far as the state observes it (`HoldsAfter`): `holds_agrees` gives
STATE-1's agreement from it. A table row then gives each window it is passed
a value of its own version (`TableCall.puts`). The store holds the window the
row gives at the store's operands (`rowExecuted`), and the two windows are
alike where the state observes them (`windowAlike`), so the version still
holds what the store holds (`holds_put`).
-/

@[expose] public section


namespace Kernel
namespace StateProof
namespace CallWrites

open Growing Extend Writes CallReads
open Iterations (FormalParts formalParts_of)

variable {σ : StateSetting}

/-! ## A version and the store after the call -/

/-- What the store holds of a formal's referent after the call, `p`, and what
a version of its root holds, `m`, where `c` is the formal's capture and `ty`
its referent's type: a range has the range's length in both, any other
observed referent lies in its type's range, and the two are alike at each
observed part that lies at a place. -/
structure AlikeAfter (st : State σ) (a : ArrivalAt σ) (u : SValuation) (d : FormalReads) (c : Held) (ty : σ.Ty)
    (p m : Owned) : Prop where
  range : ∀ b es ks, c = .range b es ks → p.shape = m.shape ∧ p.shape.isSome = true ∧ p.partCount = es.length
  plain : (∀ b es ks, c ≠ .range b es ks) →
    d.regions σ (frozenIndex st a.entry (evalAll σ u st) d) false ≠ [] →
      inTypeRange σ (.owned m) ty = true ∧ inTypeRange σ (.owned p) ty = true
  parents : ordinaryParents (some m) (observedEach st d (a.inputs d) a.entry ty (some p)) = true
  parts : ∀ part ∈ observed st d (a.inputs d) a.entry ty (some p), ∀ z, placeOf c part.path = some z →
    Alike (some p) (some m) part

/-- Whether `N` is what a version of the root `r`, whose version before the
call is `o`, may hold after the call. -/
def HoldsAfter (st : State σ) (a a' : ArrivalAt σ) (u : SValuation) (r o : String) (N : Option Held) : Prop :=
  (ownedOf (rootContent st a' r) = none ∧ N = rootContent st a' r) ∨
    ∃ p m, ownedOf (rootContent st a' r) = some p ∧ N = some (.owned m) ∧
      match st.formal? r with
      | none => m = p
      | some d => ∀ c ty, a.capture d = some c → st.tyOf o = some ty → AlikeAfter st a u d c ty p m

/-- A root's captured value, which is its formal's capture where it has one. -/
theorem root_capture (laws : StateLaws σ) {st : State σ} {a a' : ArrivalAt σ} {u : SValuation}
    (hc : CoversUnder σ st a u) (hr : st.formalsRooted = true) (hs : a.sameBut a') {r o : String}
    (hm : (r, o) ∈ st.roots) :
    ∃ c, Captured st u a a' r c ∧ ∀ d, st.formal? r = some d → a.capture d = some c := by
  obtain ⟨p0, hp0, hag⟩ := hc.2.2.2.1 (r, o) hm
  have hu : u.place r = some p0 := by
    rw [hc.2.1]
    exact hp0
  unfold RootAgreement at hag
  cases hf : st.formal? r with
  | none => exact ⟨_, captured_ordinary hf hu (by rw [hs.2.1]; exact hp0), fun d h => (nomatch h)⟩
  | some d =>
    rw [hf] at hag
    dsimp only at hag
    obtain ⟨c, ty, F⟩ := formalParts_of laws hag
    obtain ⟨hcap, _⟩ := formal_frame hc hr hm hf F
    refine ⟨c, captured_formal hf hu F ?_, fun d' h => ?_⟩
    · unfold ArrivalAt.capture at hcap ⊢
      rw [hs.1, hs.2.1]
      exact hcap
    · cases h
      exact hcap

/-- A version that holds what the store holds agrees with it [STATE-1]. -/
theorem holds_agrees (laws : StateLaws σ) {st S : State σ} {a a' : ArrivalAt σ} {u : SValuation}
    (hw : st.WellFormed = true) (hc : CoversUnder σ st a u) (hr : st.formalsRooted = true) (C : Same st S u u)
    (hent : ∀ x, S.has (entryVerName x) = true → st.has (entryVerName x) = true)
    (hformal : ∀ r, S.formal? r = st.formal? r) (hs : a.sameBut a') (htyped : StoreTyped σ st a') {r o n : String}
    (hm : (r, o) ∈ st.roots) (hnv : S.isVer n = true) (ht : S.tyOf n = S.tyOf o)
    (hcon : HoldsAfter st a a' u r o (contentIn (evalAll σ u S) n)) :
    ∃ p0, a'.place r = some p0 ∧ RootAgreement S (evalAll σ u S) a'.entry a'.store r n p0 := by
  obtain ⟨p0, hp0, hag⟩ := hc.2.2.2.1 (r, o) hm
  have hp0' : a.place r = some p0 := hp0
  have hp0'' : a'.place r = some p0 := by
    rw [hs.2.1]
    exact hp0'
  have hoh : st.has o = true := has_of_isVer (wf_rootVer hw (r, o) hm)
  refine ⟨p0, hp0'', ?_⟩
  unfold RootAgreement at hag
  unfold HoldsAfter at hcon
  cases hf : st.formal? r with
  | none =>
    rw [hf] at hag hcon
    dsimp only at hag hcon
    have hroot : rootContent st a' r = a'.store.get? p0 := by
      unfold rootContent
      rw [hf, hp0'']
      rfl
    refine ordinary_after hs hc C hent hm hf ((hformal r).trans hf) hp0' htyped hoh ht ?_
    rcases hcon with ⟨_, h⟩ | ⟨p, m, h1, h2, h3⟩
    · rw [h, hroot]
    · rw [hroot] at h1
      rw [h2, h3]
      exact owned_of_some h1
  | some d =>
    rw [hf] at hag hcon
    dsimp only at hag hcon
    obtain ⟨c, ty, F⟩ := formalParts_of laws hag
    obtain ⟨hcap, hidx⟩ := formal_frame hc hr hm hf F
    obtain ⟨c', K, hc'⟩ := root_capture laws hc hr hs hm
    have hcc : c' = c := by
      have h := hc' d hf
      rw [hcap] at h
      exact (Option.some.inj h).symm
    subst hcc
    have hnt : S.tyOf n = some ty := by rw [ht, C.types o hoh, F.verTy]
    have hafter := K.after
    rcases hcon with ⟨h1, h2⟩ | ⟨p, m, h1, h2, h3⟩
    · rw [h1] at hafter
      have hn : contentValue (evalAll σ u S) n = none := by rw [contentValue_eq, h2, h1]
      refine formal_after laws hw hs hc hr C hm hf ((hformal r).trans hf) F hnv hnt htyped (fun b es ks he => ?_)
        (fun _ _ => by rw [hn, ← hafter]; exact ⟨rfl, rfl, rfl⟩) (by rw [hn]; rfl) fun reg _ => by rw [hn, ← hafter]
      rw [he] at hafter
      cases hafter
    · rw [h1] at hafter
      have hn : contentValue (evalAll σ u S) n = some m := contentValue_of h2
      have A := h3 c' ty hcap F.verTy
      refine formal_after laws hw hs hc hr C hm hf ((hformal r).trans hf) F hnv hnt htyped (fun b es ks he => ?_)
        (fun hnr hreg => ?_) (by rw [hn, ← hafter]; exact A.parents) fun reg hreg => ?_
      · obtain ⟨h4, _, h5⟩ := A.range b es ks he
        exact ⟨m, hn, by rw [← (shape_parts h4).2]; exact h5⟩
      · rw [hn, ← hafter]
        obtain ⟨g1, g2⟩ := A.plain hnr hreg
        exact ⟨rfl, g1, g2⟩
      · rw [hn, ← hafter]
        refine (region_alike laws F.held _ reg (fun b es ks he => ?_) fun part hpart z hz => ?_).symm
        · obtain ⟨h4, h6, h5⟩ := A.range b es ks he
          exact ⟨p, m, rfl, rfl, h4, h6, h5⟩
        · exact A.parts part (mem_observed hidx hreg hpart) z hz

/-! ## One window more -/

/-- What `Owned.putPart` leaves where it changes the value: the part at its
path is the value put there, above the path only the parts change, and beside
it nothing does. -/
theorem putPart_reads {w m m' : Owned} {q : Path} (h : w.putPart q m = some m') (hne : m.at? q ≠ some w) :
    (∀ r, m'.at? (q ++ r) = w.at? r) ∧
      (∀ y : Path, y <+: q → y ≠ q → shapeAt (some m') y = shapeAt (some m) y) ∧
      (∀ y : Path, ¬ q <+: y → ¬ y <+: q → m'.at? y = m.at? y) ∧
      (q = [] → m' = w) ∧ (q ≠ [] → m.shape = m'.shape ∧ SameVariant m m') := by
  unfold Owned.putPart at h
  rw [ite_eq_right hne] at h
  cases q with
  | nil =>
    have he : m' = w := (Option.some.inj h).symm
    subst he
    exact ⟨fun _ => rfl, fun y hy hn => absurd (List.prefix_nil.1 hy) hn,
      fun y hy _ => absurd List.nil_prefix hy, fun _ => rfl, fun hn => absurd rfl hn⟩
  | cons k rest =>
    have h' : m.setAt (k :: rest) (some w) = some m' := h
    obtain ⟨h1, h2⟩ := setAt_reads rest k m m' _ h'
    refine ⟨fun r => ?_, fun y hy hn => setAt_shape_above h' hy hn, h2, fun hn => (nomatch hn),
      fun _ => ⟨setAt_shape_eq h', setAt_tag h'⟩⟩
    rw [rel_at?_append, h1]
    rfl

/-- Above or beside the replacement, an ordinary path keeps its parents.
Inside the window the comparison transfers clearance from the actual window. -/
theorem putPart_clear {m m' w w' p : Owned} {q path : Path}
    (put : w'.putPart q m = some m') (ne : m.at? q ≠ some w') (at_ : p.at? q = some w)
    (old : m.unmapped path = true) (actual : p.unmapped path = true)
    (under : ∀ t, q ++ t = path → w'.unmapped t = w.unmapped t) :
    m'.unmapped path = true := by
  obtain ⟨below, _, beside, _, _⟩ := putPart_reads put ne
  refine unmapped_iff.mpr fun x r eq nr k found => ?_
  by_cases inside : q <+: x
  · obtain ⟨t, rfl⟩ := inside
    rw [below] at found
    have sub : q ++ (t ++ r) = path := by rw [← List.append_assoc, ← eq]
    have clear : w'.unmapped (t ++ r) = true := by
      rw [under _ sub]
      refine unmapped_iff.mpr fun y s e ns l hit => ?_
      refine unmapped_iff.mp actual (q ++ y) s (by rw [← sub, e, List.append_assoc]) ns l ?_
      rw [rel_at?_append, at_, Option.bind_some, hit]
    exact unmapped_iff.mp clear t r rfl nr k found
  by_cases above : x <+: q
  · obtain ⟨tail, rfl⟩ := above
    cases tail with
    | nil => exact inside (by rw [List.append_nil]; exact List.prefix_refl _)
    | cons j tail =>
      unfold Owned.putPart at put
      rw [ite_eq_right ne] at put
      have set : m.setAt (x ++ j :: tail) (some w') = some m' := by
        cases x <;> exact put
      obtain ⟨a, b, ha, hb, update⟩ := setAt_above x j tail m m' _ set
      rw [found] at hb
      cases hb
      rcases setAt_tag update with ⟨_, _, tag⟩ | ⟨_, _, rfl, _⟩
      · cases tag
      · exact unmapped_iff.mp old x r eq nr _ ha
  rw [beside x inside above] at found
  exact unmapped_iff.mp old x r eq nr k found

/-- A shape gives the range of a type, whichever value has it. -/
theorem range_of_shape {x y : Owned} (hs : x.shape = y.shape) (h : x.shape.isSome = true) (ty : σ.Ty) :
    inTypeRange σ (.owned x) ty = inTypeRange σ (.owned y) ty := by
  obtain ⟨t, ht⟩ := shape_tag h
  exact inRange_tag ty (.inl ⟨t, ht, (shape_parts hs).1.symm.trans ht⟩)

/-- **A window the row gives leaves the root as the store has it.** The path
`q` of the version leads to the place `z`, where the store after the call
holds `w`, what the row gives at the store's operands. The row gives `w'` at
the versions', which is alike as far as the state observes it. -/
theorem holds_put {st : State σ} {a a' : ArrivalAt σ} {u : SValuation} {r o : String} {c : Held}
    (hs : a.sameBut a') (hm : (r, o) ∈ st.roots) (typed : StoreTyped σ st a')
    (K : Captured st u a a' r c) (hcap : ∀ d, st.formal? r = some d → a.capture d = some c)
    (hroot : st.rootVer r = some o) {q : Path} {z : Place} (hz : placeOf c q = some z) {w w' : Owned}
    (hafter : ownedAt a'.store z = some w) {written : List (String × Place)}
    (hal : windowAlike σ st a a' written r z w' w = true) {m m' : Owned}
    (H : HoldsAfter st a a' u r o (some (.owned m))) (hput : w'.putPart q m = some m') :
    HoldsAfter st a a' u r o (some (.owned m')) := by
  by_cases hsame : m.at? q = some w'
  · unfold Owned.putPart at hput
    rw [ite_eq_left hsame] at hput
    rw [← Option.some.inj hput]
    exact H
  obtain ⟨r1, r2, r3, r4, r5⟩ := putPart_reads hput hsame
  unfold HoldsAfter at H
  rcases H with ⟨h1, h2⟩ | ⟨p, m1, h1, h2, h3⟩
  · rw [← h2] at h1
    cases h1
  cases h2
  have hpa : some p = captureContents a'.store c := h1.symm.trans K.after
  have hpq : p.at? q = some w := by
    have h := content_placeOf a'.store hz
    rw [← hpa] at h
    exact h.trans hafter
  refine Or.inr ⟨p, m', h1, rfl, ?_⟩
  unfold windowAlike at hal
  simp only [Bool.and_eq_true] at hal
  obtain ⟨⟨⟨_, hsome⟩, hshape⟩, hal⟩ := hal
  have hshape' : w'.shape = w.shape := beq_iff_eq.1 hshape
  cases hf : st.formal? r with
  | none =>
    rw [hf] at h3 hal
    dsimp only at h3 hal
    have hww : w' = w := of_decide_eq_true hal
    subst h3
    rw [hww] at hsame
    exact absurd hpq hsame
  | some d =>
    rw [hf] at h3 hal
    dsimp only at h3 hal ⊢
    intro c1 ty hc1 hty
    have hcc : c1 = c := Option.some.inj (hc1.symm.trans (hcap d hf))
    subst hcc
    have A := h3 c1 ty hc1 hty
    rw [hc1, hroot, Option.bind_some, hty] at hal
    dsimp only at hal
    rw [← hpa] at hal
    have hq0 : q = [] → p = w := by
      intro hq
      rw [hq, Writes.at_nil] at hpq
      exact Option.some.inj hpq
    refine ⟨fun b es ks he => ?_, fun hnr hreg => ?_, ?_, fun part hpart y hy => ?_⟩
    · obtain ⟨g1, g2, g3⟩ := A.range b es ks he
      have hq : q ≠ [] := by
        intro hq
        rw [he, hq] at hz
        cases hz
      exact ⟨g1.trans (r5 hq).1, g2, g3⟩
    · obtain ⟨g1, g2⟩ := A.plain hnr hreg
      refine ⟨?_, g2⟩
      by_cases hq : q = []
      · rw [r4 hq, range_of_shape hshape' hsome ty, ← hq0 hq]
        exact g2
      · rw [← inRange_tag ty (r5 hq).2]
        exact g1
    · have actual := parents_after hs hm hf hc1 hty typed
      rw [← hpa] at actual
      refine ordinaryParents_iff.mpr fun ps mem part hp =>
        putPart_clear (path := part.path) hput hsame hpq (ordinaryParents_iff.mp A.parents ps mem part hp)
          (ordinaryParents_iff.mp actual ps mem part hp) ?_
      intro t ht
      have hw := List.all_eq_true.mp hal part (List.mem_flatten.mpr ⟨ps, mem, hp⟩)
      rw [physical_placeOf, ← ht, placeOf_append hz t, Option.all_some, ite_eq_left (covers_append z t)] at hw
      have eq := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hw).2
      simpa only [List.drop_left] using eq
    · obtain ⟨a1, a2, a3⟩ := A.parts part hpart y hy
      have hw := List.all_eq_true.1 hal part hpart
      rw [physical_placeOf, hy, Option.all_some] at hw
      have hstrict : ∀ x : Path, x <+: q → x ≠ q → shapeAt (some p) x = shapeAt (some m) x →
          shapeAt (some p) x = shapeAt (some m') x := fun x hx hn h => h.trans (r2 x hx hn).symm
      by_cases h4 : q <+: part.path
      · obtain ⟨t, ht⟩ := h4
        have hyt : y = ⟨z.root, z.path ++ t⟩ := by
          have h := placeOf_append hz t
          rw [ht, hy] at h
          exact Option.some.inj h
        have hcov : z.covers y = true := by
          rw [hyt]
          exact covers_append z t
        have hdrop : y.path.drop z.path.length = t := by
          rw [hyt]
          exact List.drop_left
        rw [ite_eq_left hcov, hdrop] at hw
        obtain ⟨b1, b2, b3⟩ := alike_of_partAlike (Bool.and_eq_true_iff.mp hw).1
        have hat : ∀ x : Path, p.at? (q ++ x) = w.at? x := by
          intro x
          rw [rel_at?_append, hpq]
          rfl
        have hpt : p.at? part.path = w.at? t := by rw [← ht, hat]
        have hmt : m'.at? part.path = w'.at? t := by rw [← ht, r1]
        refine ⟨fun x hx hn => ?_, fun hl hp => ?_, fun k b hl => ?_⟩
        · by_cases h5 : q <+: x
          · obtain ⟨x', hx'⟩ := h5
            have hx2 : x' <+: t := by
              rw [← hx', ← ht] at hx
              exact (List.prefix_append_right_inj q).1 hx
            have h6 := b1 x' hx2 fun hl he => hn hl (by rw [← hx', ← ht]; exact congrArg (q ++ ·) he)
            rw [shapeAt_some, shapeAt_some] at h6
            rw [← hx', shapeAt_some, shapeAt_some, hat, r1, h6]
          · have h6 : x <+: q := by
              rcases List.prefix_or_prefix_of_prefix hx (⟨t, ht⟩ : q <+: part.path) with h | h
              · exact h
              · exact absurd h h5
            exact hstrict x h6 (fun he => h5 (he ▸ List.prefix_refl _)) (a1 x hx hn)
        · show p.at? part.path = m'.at? part.path
          rw [hpt, hmt]
          exact (b2 hl hp).symm
        · show lengthAdmits (p.at? part.path) k = lengthAdmits (m'.at? part.path) k
          rw [hpt, hmt]
          exact (b3 k b hl).symm
      · have hncov : z.covers y = false := by
          cases h : z.covers y with
          | false => rfl
          | true => exact absurd (placeOf_order K.apart hz hy h) h4
        rw [hncov] at hw
        have hw' : (!y.covers z || part.prefixOnly || decide (w' = w)) = true := hw
        by_cases h5 : part.path <+: q
        · have hcov : y.covers z = true := placeOf_mono hy hz h5
          have hne : ∀ x : Path, x <+: part.path → x ≠ q := fun x hx he => h4 (he ▸ hx)
          refine ⟨fun x hx hn => hstrict x (hx.trans h5) (hne x hx) (a1 x hx hn), fun hl hp => ?_, fun k _ _ => ?_⟩
          case refine_2 =>
            obtain ⟨t, ht⟩ := h5
            have ht0 : t ≠ [] := by
              intro he
              rw [he, List.append_nil] at ht
              exact h4 (ht ▸ List.prefix_refl _)
            have h6 : m'.at? q = some w' := by
              have h := r1 []
              rw [List.append_nil, Writes.at_nil] at h
              exact h
            rw [← ht] at hpq h6
            show lengthAdmits (p.at? part.path) k = lengthAdmits (m'.at? part.path) k
            rw [admits_above hpq ht0, admits_above h6 ht0]
          rw [hcov, hp] at hw'
          have hww : w' = w := by simpa using hw'
          obtain ⟨t, ht⟩ := h5
          have h6 : p.at? part.path = m.at? part.path := a2 hl hp
          have h7 : m.at? q = some w' := by
            rw [hww, ← hpq, ← ht, rel_at?_append, rel_at?_append, h6]
          exact absurd h7 hsame
        · refine ⟨fun x hx hn => ?_, fun hl hp => ?_, fun k b hl => ?_⟩
          · by_cases h6 : x <+: q
            · exact hstrict x h6 (fun he => h4 (he ▸ hx)) (a1 x hx hn)
            · have h7 : ¬ q <+: x := fun h => h4 (h.trans hx)
              rw [a1 x hx hn, shapeAt_some, shapeAt_some, r3 x h7 h6]
          · show p.at? part.path = m'.at? part.path
            rw [r3 _ h4 h5]
            exact a2 hl hp
          · show lengthAdmits (p.at? part.path) k = lengthAdmits (m'.at? part.path) k
            rw [r3 _ h4 h5]
            exact a3 k b hl

end CallWrites
end StateProof
end Kernel
