import Whitefoot.StateProof.Header.ReturnedPlaces
import Whitefoot.StateProof.CallWrites

/-!
# Places kept by the windows a table row gives [STATE-6, REF-4]

After its writes a table row's call puts into each version it wrote the window the row
gives at the versions' operands (`storedStep`). A reference that is still valid leads to a
place above the window, beside it or below it. Above and beside it the shapes are those
before. Below it the row's window has the place, with the tags of the version before the
call or of the store after it (`leadsBelow`), and those two are alike by the invariant.
-/

namespace Kernel.StateProof.NamedPlaces

open HeaderPlaces CallWrites

variable {σ : StateSetting}

theorem TagsKept.below {a b : Option Owned} {p q : Path} (h : TagsKept a b (p ++ q)) :
    TagsKept (a.bind (·.at? p)) (b.bind (·.at? p)) q := by
  intro r i s eq
  have at_ := h (p ++ r) i s (by rw [eq, List.append_assoc])
  rwa [bind_at_append b, bind_at_append a] at at_

theorem aggregates_stand {w : Option Owned} {s : Path} : aggregatesAbove w s = true ↔ Stands w s := by
  constructor
  · intro h r i t eq
    subst eq
    unfold aggregatesAbove at h
    have at_ := List.all_eq_true.1 h r.length (List.mem_range.2 (by simp))
    have idx : (r ++ i :: t)[r.length]? = some i := by simp
    rw [List.take_left, idx] at at_
    obtain ⟨x, hx, both⟩ := (Option.any_eq_true _ _).1 at_
    have both := Bool.and_eq_true_iff.1 both
    cases x with
    | agg hp tag ps => exact ⟨hp, tag, ps, hx, of_decide_eq_true (p := i < ps.length) both.2⟩
    | _ => exact absurd both.1 (by simp [Owned.tag?])
  · intro h
    unfold aggregatesAbove
    refine List.all_eq_true.2 fun i hi => ?_
    have lt := List.mem_range.1 hi
    have split : s = s.take i ++ s[i] :: s.drop (i + 1) :=
      (List.take_append_drop i s).symm.trans (congrArg (s.take i ++ ·) (List.drop_eq_getElem_cons lt))
    obtain ⟨hp, t, ps, at_, lt'⟩ := h _ _ _ split
    have at_ : (w.bind (·.at? (s.take i))) = some (.agg hp t ps) := at_
    show ((w.bind (·.at? (s.take i))).any fun x => x.tag?.isSome && s[i]?.any fun k => decide (k < x.partCount)) = true
    rw [at_, List.getElem?_eq_getElem lt]
    show decide (s[i] < ps.length) = true
    exact decide_eq_true lt'

/-- Where two contents both have a place, so has a third, with each tag above it from one of
the two. -/
def LeadsOn (before after given : Option Owned) (s : Path) : Prop :=
  Stands before s → Stands after s → Stands given s ∧ TagsFrom before after given s

/-- The condition on a row's window, for one valid reference. -/
theorem leads_on {st : State σ} {v : SValuation} {a' : ArrivalAt σ} {z p : Place}
    {before after given : Option Owned} {r x : String} {t : RefTarget} {g : Held}
    (h : leadsBelow σ st v a' t.root z before after given = true) (mem : (r, x) ∈ st.roots)
    (known : st.placesKnown x = true) (at_ : a'.place r = some p) (still : σ.refValid a'.history p.root = true)
    (listed : t ∈ st.targetsOf st.nodes.length x) (sel : RefTarget.selected v (evalAll σ v st) t = true)
    (content : contentIn (evalAll σ v st) x = some g) {s : Path}
    (held : (⟨z.root, z.path ++ s⟩ : Place) ∈ heldPlaces g) : LeadsOn before after given s := by
  intro hb ha
  unfold leadsBelow at h
  have one := List.all_eq_true.1 h (r, x) mem
  dsimp only at one
  have live : (st.placesKnown x && ((a'.place r).any fun x => σ.refValid a'.history x.root) &&
      (st.targetsOf st.nodes.length x).any fun u => u.root == t.root && u.selected v (evalAll σ v st)) = true := by
    rw [known, at_, Option.any_some, still, Bool.true_and, Bool.true_and]
    exact List.any_eq_true.2 ⟨t, listed, by simp [sel]⟩
  rw [live, Bool.not_true, Bool.false_or, content] at one
  have two := List.all_eq_true.1 one _ (List.mem_flatMap.2 ⟨g, List.mem_cons_self, held⟩)
  dsimp only at two
  rw [covers_append z s, List.drop_left, aggregates_stand.2 hb, aggregates_stand.2 ha] at two
  simp only [Bool.not_true, Bool.and_self, Bool.false_or, Bool.and_eq_true] at two
  refine ⟨aggregates_stand.1 two.1, fun r i t eq => ?_⟩
  have here := List.all_eq_true.1 two.2 r.length (List.mem_range.2 (by rw [eq]; simp))
  rw [eq, List.take_left] at here
  exact (Bool.or_eq_true_iff.1 here).imp (fun h => beq_iff_eq.1 h) fun h => beq_iff_eq.1 h

/-- What a window put into a content leaves of a path that leads on below the window. -/
theorem put_leads {m m' w' : Owned} {d : Option Owned} {q r : Path} (put : w'.putPart q m = some m')
    (st : Stands (some m) r) (agree : TagsKept d (some m) r)
    (below : ∀ s, r = q ++ s → Stands (some w') s ∧ TagsKept (d.bind (·.at? q)) (some w') s) :
    Stands (some m') r ∧ TagsKept d (some m') r := by
  by_cases same : m.at? q = some w'
  · have eq : some m = some m' := by
      rw [← put]
      unfold Owned.putPart
      rw [ite_eq_left same]
    rw [← eq]
    exact ⟨st, agree⟩
  obtain ⟨under, above, beside, _⟩ := putPart_reads put same
  have each : ∀ x i s, r = x ++ i :: s →
      (∃ hp t ps, m'.at? x = some (.agg hp t ps) ∧ i < ps.length) ∧
        (m'.at? x).bind Owned.tag? = (d.bind (·.at? x)).bind Owned.tag? := by
    intro x i s eq
    by_cases h : q <+: x
    · obtain ⟨y, rfl⟩ := h
      obtain ⟨stands, tags⟩ := below (y ++ i :: s) (by rw [eq, List.append_assoc])
      rw [under y, bind_at_append]
      exact ⟨stands y i s rfl, tags y i s rfl⟩
    · have shape : shapeAt (some m') x = shapeAt (some m) x := by
        by_cases h2 : x <+: q
        · exact above x h2 fun e => h (e ▸ List.prefix_refl _)
        · rw [shapeAt_some, shapeAt_some, beside x h h2]
      obtain ⟨hp, t, ps, old, lt⟩ := st x i s eq
      have old : m.at? x = some (.agg hp t ps) := old
      obtain ⟨k, ys, now, len⟩ := shape_agg old shape
      refine ⟨⟨k, t, ys, now, len ▸ lt⟩, ?_⟩
      have tag : (m.at? x).bind Owned.tag? = (d.bind (·.at? x)).bind Owned.tag? := agree x i s eq
      exact (congrArg (·.bind Owned.tag?) now).trans ((congrArg (·.bind Owned.tag?) old).symm.trans tag)
  exact ⟨fun x i s eq => (each x i s eq).1, fun x i s eq => (each x i s eq).2⟩

end Kernel.StateProof.NamedPlaces

namespace Kernel.StateProof.SavedInput

open NamedPlaces

variable {σ : StateSetting} {locs : List HeaderLoc} {root : String} {projection : Option String} {base : Option Place}
  {parent : Option Held} {ty refTy : Option σ.Ty} {g : Held} {cs : List (Option Owned)}

/-- A window put into one of the contents. The places held below the window are found in the
window given by the comparison of the row's operands. -/
theorem NamesHeld.window {m m' w' : Owned} {before after : Option Owned} {q : Path}
    (n : NamesHeld σ locs root projection base parent ty refTy g cs) (now : some m ∈ cs) (hb : before ∈ cs)
    (ha : after ∈ cs) (put : w'.putPart q m = some m')
    (leads : ∀ p ∈ heldPlaces g, ∀ s, RangeSource.versionPath ⟨root, "", projection, []⟩ base parent p = some (q ++ s) →
      LeadsOn (before.bind (·.at? q)) (after.bind (·.at? q)) (some w') s) :
    NamesHeld σ locs root projection base parent ty refTy g (some m' :: cs) := by
  intro p hp
  obtain ⟨d, hd, hr, mode, r, T, u, el, path, hty, type, agree, all⟩ := n p hp
  have stands : ∀ c ∈ cs, Stands c r := by
    intro c hc
    obtain ⟨_, rfl, named⟩ := all c hc
    exact named.stands
  obtain ⟨st, tags⟩ : Stands (some m') r ∧ TagsKept before (some m') r := by
    refine put_leads put (stands _ now) (agree _ hb _ now) fun s eq => ?_
    have low : Stands before (q ++ s) := eq ▸ stands _ hb
    have high : Stands after (q ++ s) := eq ▸ stands _ ha
    have both : TagsKept before after (q ++ s) := eq ▸ agree _ hb _ ha
    obtain ⟨here, from_⟩ := leads p hp s (path.trans (congrArg some eq)) low.below high.below
    exact ⟨here, from_.agree (.refl _ _) both.below⟩
  refine ⟨d, hd, hr, mode, r, T, u, el, path, hty, type, agree.cons hb tags, fun c hc => ?_⟩
  rcases List.mem_cons.1 hc with eq | hc
  · obtain ⟨_, same, named⟩ := all _ now
    cases same
    exact ⟨m', eq, wild_kept _ ((agree _ now _ hb).trans tags) st named.along, st⟩
  · exact all c hc

open CallWrites (stored_version window_full window_given window_path window_before content_placeOf placeOf_append)
open Extend (ThroughInv CallFormed WF)
open Writes (Same)

/-- A reference in a state made by a call: the root has a version of the type it had, and
the places held are named in it as in the other contents, `rest`. -/
def NamedAfter (st X : State σ) (u : SValuation) (root ev : String) (refTy : Option σ.Ty) (g : Held)
    (locs : List HeaderLoc) (rest : List (Option Owned)) : Prop :=
  ∃ y, X.rootVer root = some y ∧ X.tyOf y = st.tyOf ev ∧
    NamesHeld σ locs root (st.projectionOf root) (u.place root)
      ((st.projectionOf root).bind (contentIn (evalAll σ u st))) (st.tyOf ev) refTy g
      (contentValue (evalAll σ u X) y :: rest)

/-- One window of a table row's call. -/
theorem NamedAfter.window (laws : StateLaws σ) {st X : State σ} {info : CallInfo σ} {a a' : ArrivalAt σ}
    {u : SValuation} {params : List (RootEntry σ.toRelSetting)} {result : RootEntry σ.toRelSetting} (w : WF st)
    (cf : CallFormed info st) (inv : ThroughInv st X) {op : String} (hop : σ.rowOp info.callee = some op)
    (hran : rowExecuted σ info.callee params result a.store a'.store = true)
    (hrow : rowAgrees σ st info u a a' params = true) {k : Nat} {t : TableTarget}
    (hx : (k, t) ∈ (tableCall st info op).windows) {root ev : String} (hroot : st.rootVer root = some ev) {c : Held}
    (K : CallWrites.Captured st u a a' root c) {refTy : Option σ.Ty} {g : Held} {locs : List HeaderLoc}
    {rest : List (Option Owned)} (hb : contentValue (evalAll σ u st) ev ∈ rest)
    (ha : ownedOf (rootContent st a' root) ∈ rest)
    (leads : ∀ z before after given, leadsBelow σ st u a' root z before after given = true →
      ∀ s, (⟨z.root, z.path ++ s⟩ : Place) ∈ heldPlaces g → LeadsOn before after given s)
    (n : NamedAfter st X u root ev refTy g locs rest) :
    NamedAfter st (storedStep info.site (tableCall st info op) X (k, t)) u root ev refTy g locs rest := by
  obtain ⟨y, now, type, names⟩ := n
  cases hrv : X.rootVer t.src.root with
  | none =>
    simp only [storedStep, hrv]
    exact ⟨y, now, type, names⟩
  | some old =>
    cases hty : X.tyOf old with
    | none =>
      simp only [storedStep, hrv, hty]
      exact ⟨y, now, type, names⟩
    | some ty' =>
      obtain ⟨X', step⟩ : ∃ X', storedStep info.site (tableCall st info op) X (k, t) = X' := ⟨_, rfl⟩
      obtain ⟨ver, _, inv', ⟨_, _, hnodes⟩, _, self, other, tyv, content⟩ :=
        stored_version (u := u) laws w cf inv hx (window_full hop hrow hx) hrv hty step
      rw [step]
      by_cases at_ : t.src.root = root
      · rw [at_] at hrv self
        have eq : y = old := Option.some.inj (now.symm.trans hrv)
        rw [eq] at type names
        refine ⟨ver, self, tyv.trans (hty.symm.trans type), ?_⟩
        cases hp : (contentValue (evalAll σ u X) old).bind
            ((tableCall st info op).puts σ u (evalAll σ u st) st.tyOf k t) with
        | none =>
          rw [hp] at content
          have content : contentIn (evalAll σ u X') ver = contentIn (evalAll σ u X) old := content
          rw [Writes.contentValue_eq, content, ← Writes.contentValue_eq]
          exact names
        | some m' =>
          rw [hp] at content
          have content : contentIn (evalAll σ u X') ver = some (.owned m') := content
          obtain ⟨m, hm, put⟩ := Option.bind_eq_some_iff.1 hp
          obtain ⟨z, q, w', wk, hpl, hput, hafter, _, below⟩ := window_given hop hran hrow hx put
          have Kt : CallWrites.Captured st u a a' t.src.root c := by rw [at_]; exact K
          have hq := window_path hx Kt hpl
          have was := window_before hx
          rw [at_] at was below
          have eqv : t.before = ev := Option.some.inj (was.symm.trans hroot)
          rw [eqv] at below
          have stored : (ownedOf (rootContent st a' root)).bind (·.at? q) = some wk := by
            rw [K.after]
            exact (content_placeOf a'.store hq).trans hafter
          rw [hm] at names
          rw [Writes.contentValue_eq, content]
          have put_ := names.window List.mem_cons_self (List.mem_cons_of_mem _ hb) (List.mem_cons_of_mem _ ha) hput
            (fun e he s path => by
              have lands := K.path "" e (q ++ s) path
              have place : e = ⟨z.root, z.path ++ s⟩ := Option.some.inj (lands.symm.trans (placeOf_append hq s))
              rw [stored]
              exact leads z _ _ _ below s (place ▸ he))
          refine put_.weaken (fun _ h => h) fun d hd => ?_
          rcases List.mem_cons.1 hd with h | h
          · rw [h]
            exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
      · have C : Same X X' u u := Same.of_kept inv.wf.wellFormed inv'.wf.wellFormed
          (fun n hn => by rw [hnodes]; exact List.mem_cons_of_mem _ hn) u
        have has : X.has y = true := has_of_isVer (inv.wf.rootsVer _ (mem_of_lookup _ now))
        refine ⟨y, (other root fun h => at_ h.symm).trans now, (C.types _ has).trans type, ?_⟩
        rw [C.value has]
        exact names

end Kernel.StateProof.SavedInput
