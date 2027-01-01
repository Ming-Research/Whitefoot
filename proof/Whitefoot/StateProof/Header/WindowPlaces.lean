module

public import Whitefoot.StateProof.Header.HeadsAbove
public import Whitefoot.StateProof.Header.HeldPlaces
public import Whitefoot.StateProof.Header.ReturnedPlaces
public import Whitefoot.StateProof.CallWrites

/-!
# Places kept by the windows a table row gives [STATE-6, REF-4]

After its writes a table row's call puts into each version it wrote the window the row
gives at the versions' operands (`storedStep`). A reference that is still valid leads to a
place above the window, beside it or below it. Above and beside it each value keeps its kind.
Below it the row's window has a value of the kind there in the version before the call or in the
store after it (`leadsBelow`). Those two are of one kind by the invariant. What is said of a part of
a run holds of the run it was taken of, which need not be valid after the call (`Under.leads`).
-/

@[expose] public section


namespace Kernel.StateProof.NamedPlaces

open HeaderPlaces Kernel.StateProof.CallWrites

variable {σ : StateSetting}

/-- Where two contents each have a value with parts above a place, a third has a value of the
kind of one of them. -/
def LeadsOn (old new out : Option Owned) (s : Path) : Prop :=
  ∀ r i t, s = r ++ i :: t → ∀ k l, kindAt old r = some k → kindAt new r = some l →
    kindAt out r = some k ∨ kindAt out r = some l

/-- The condition on a row's window, for one valid reference. -/
theorem leads_on {st : State σ} {v : SValuation} {a' : ArrivalAt σ} {z p : Place}
    {old new out : Option Owned} {r x : String} {t : RefTarget} {g : Held}
    (h : leadsBelow σ st v a' t.root z old new out = true) (mem : (r, x) ∈ st.roots)
    (known : st.placesKnown x = true) (at_ : a'.place r = some p) (still : σ.refValid a'.history p.root = true)
    (listed : t ∈ st.targetsOf st.nodes.length x) (sel : RefTarget.selected v (evalAll σ v st) t = true)
    (content : contentIn (evalAll σ v st) x = some g) {s : Path}
    (held : (⟨z.root, z.path ++ s⟩ : Place) ∈ heldPlaces g) : LeadsOn old new out s := by
  intro c i u eq k l hk hl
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
  rw [covers_append z s, List.drop_left, Bool.not_true, Bool.false_or] at two
  have here := List.all_eq_true.1 two c.length (List.mem_range.2 (by rw [eq]; simp))
  rw [eq, List.take_left] at here
  have hk : (old.bind (·.at? c)).bind Owned.kind? = some k := hk
  have hl : (new.bind (·.at? c)).bind Owned.kind? = some l := hl
  simp only [Bool.or_eq_true, Option.isNone_iff_eq_none, decide_eq_true_eq] at here
  rcases here with ((none_ | none_) | e) | e
  · rw [hk] at none_
    cases none_
  · rw [hl] at none_
    cases none_
  · exact .inl (e.trans hk)
  · exact .inr (e.trans hl)

/-- A window put into a content gives the values below its place. Every other value keeps its kind. -/
theorem kinds_put {m m' w' : Owned} {q : Path} (put : w'.putPart q m = some m') (r : Path) :
    kindAt (some m') r = kindAt (some m) r ∨ ∃ y, r = q ++ y ∧ kindAt (some m') r = kindAt (some w') y := by
  by_cases same : m.at? q = some w'
  · have eq : m = m' := by
      unfold Owned.putPart at put
      rw [ite_eq_left same] at put
      exact Option.some.inj put
    rw [eq]
    exact .inl rfl
  by_cases low : q <+: r
  · obtain ⟨y, rfl⟩ := low
    exact .inr ⟨y, rfl, kindAt_of_at ((putPart_reads put same).1 y)⟩
  · cases q with
    | nil => exact absurd List.nil_prefix low
    | cons j q =>
      unfold Owned.putPart at put
      rw [ite_eq_right same] at put
      have set : m.setAt (j :: q) (some w') = some m' := put
      exact .inl (kindAt_of_node (AlikeProof.setAt_node_beside set low))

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
    (leads : ∀ p ∈ heldPlaces g, ∀ s, LandsFrom projection base parent p (q ++ s) →
      LeadsOn (before.bind (·.at? q)) (after.bind (·.at? q)) (some w') s) :
    NamesHeld σ locs root projection base parent ty refTy g (some m' :: cs) := by
  refine n.add (fun _ _ => rfl) fun p hp u way r i s eq k each => ?_
  rcases kinds_put put r with same | ⟨y, rfl, same⟩
  · exact same.trans (each _ now)
  · have old := each _ hb
    have new := each _ ha
    rw [kindAt_append] at old new
    have split : u = q ++ (y ++ i :: s) := by rw [eq, List.append_assoc]
    rcases leads p hp (y ++ i :: s) (by rw [← split]; exact way) y i s rfl k k old new with e | e <;> exact same.trans e

/-- What the condition says of one part of a run it says of the whole run: the values above an
element are above the part too. -/
theorem Under.leads {h : Held} (under : Under projection base parent h g)
    {c : Place} (mem : c ∈ heldPlaces g) {before after out : Option Owned} {z : Place} {q : Path}
    (at_ : LandsFrom projection base parent z q)
    (own : ∀ s, LandsFrom projection base parent c (q ++ s) → LeadsOn before after out s)
    {p : Place} (hp : p ∈ heldPlaces h) {s : Path} (way : LandsFrom projection base parent p (q ++ s)) :
    LeadsOn before after out s := by
  intro r i t eq
  have here := at_.append r
  obtain ⟨over, ne⟩ := under p hp _ way (q ++ r) i t (by rw [eq, List.append_assoc]) _ here c mem
  obtain ⟨j, rest, lands⟩ : ∃ j rest, LandsFrom projection base parent c (q ++ (r ++ j :: rest)) := by
    obtain ⟨cr, cp⟩ := c
    obtain ⟨rootEq, rest, pathEq⟩ := ov_covers_iff.1 over
    dsimp only at rootEq pathEq
    subst rootEq
    subst pathEq
    cases rest with
    | nil => exact absurd (by rw [List.append_nil]) ne
    | cons j rest =>
      have l := here.append (j :: rest)
      rw [List.append_assoc q r (j :: rest)] at l
      exact ⟨j, rest, l⟩
  exact own _ lands r j rest rfl

open Kernel.StateProof.CallWrites (stored_version window_full window_given window_path window_before content_placeOf placeOf_append)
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

/-- The path of a window leads from the root's place, or from its capture, to the window's. -/
theorem window_lands {st : State σ} {info : CallInfo σ} {u : SValuation} {op : String} {k : Nat}
    {t : TableTarget} (hx : (k, t) ∈ (tableCall st info op).windows) {z : Place} {q : Path}
    (hpl : t.place u (evalAll σ u st) = some (z, q)) :
    LandsFrom (st.projectionOf t.src.root) (u.place t.src.root)
      ((st.projectionOf t.src.root).bind (contentIn (evalAll σ u st))) z q := by
  obtain ⟨_, ref, before, _, _, _, hte⟩ := Extend.tableTarget_spec (Extend.windows_targets hx)
  unfold TableTarget.place at hpl
  split at hpl
  · split at hpl
    · obtain ⟨q', h4, h5⟩ := Option.map_eq_some_iff.1 hpl
      cases h5
      rw [hte] at h4 ⊢
      exact versionPath_lands h4
    · cases hpl
  · cases hpl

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
    (leads : ∀ z q wk w',
      LandsFrom (st.projectionOf root) (u.place root) ((st.projectionOf root).bind (contentIn (evalAll σ u st))) z q →
      (ownedOf (rootContent st a' root)).bind (·.at? q) = some wk →
      leadsBelow σ st u a' root z ((contentValue (evalAll σ u st) ev).bind (·.at? q)) (some wk) (some w') = true →
      ∀ p ∈ heldPlaces g, ∀ s, LandsFrom (st.projectionOf root) (u.place root)
        ((st.projectionOf root).bind (contentIn (evalAll σ u st))) p (q ++ s) →
          LeadsOn ((contentValue (evalAll σ u st) ev).bind (·.at? q)) (some wk) (some w') s)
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
              have lands := window_lands hx hpl
              rw [at_] at lands
              rw [stored]
              exact leads z q wk w' lands stored below e he s path)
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
