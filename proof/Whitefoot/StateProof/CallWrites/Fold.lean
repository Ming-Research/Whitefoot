module

public import Whitefoot.StateProof.CallWrites.Places
public import Whitefoot.StateProof.Extend.Call

/-!
# The versions a call's writes leave

`callWritten` writes the entries of the call's row one after another. Each
entry takes its places from the state before the call and its new parts from
one input of the written root, so whatever the entries before it did, each
root's version holds what `Became` says: the content it had, where no place
was written; the input itself, where that is no owned value; or its value
before the call with the parts at the written paths taken from the input
(`Mixed`). `fold_reached` proves it along the fold, each step by
`writeThrough_contents`.
-/

@[expose] public section


namespace Kernel
namespace StateProof
namespace CallWrites

open Growing Extend Writes CallReads

variable {σ : StateSetting}

/-! ## The places of one entry -/

theorem any_some {α : Type} {o : Option α} {f : α → Bool} (h : o.any f = true) : ∃ x, o = some x ∧ f x = true := by
  cases o with
  | none => cases h
  | some x => exact ⟨x, rfl, h⟩

/-- The path of a root's version a written place has. -/
def pathOf (st : State σ) (u : SValuation) (r ref : String) (z : Place) : Option Path :=
  (st.rangeSource r ref).versionPath (u.place r) ((st.projectionOf r).bind (contentIn (evalAll σ u st))) z

/-- `rowPlaces`, taken apart. -/
theorem rowPlaces_spec {st : State σ} {u : SValuation} {s : Store} {ref : String} {t : RefTarget} {row : RowRegion}
    {ps : List Place} (h : rowPlaces σ st u s ref t row = some ps) :
    ∃ c ty w stored target,
      contentIn (evalAll σ u st) (st.rangeSource t.root ref).ref = some c ∧
      (st.tyOf (st.rangeSource t.root ref).ref).bind σ.referent = some ty ∧
      (st.rootVer t.root).bind (contentValue (evalAll σ u st)) = some w ∧
      (st.rangeSource t.root ref).stored (u.place t.root) ((st.projectionOf t.root).bind (contentIn (evalAll σ u st))) s =
        some stored ∧
      (st.rangeSource t.root ref).selected (u.place t.root) ((st.projectionOf t.root).bind (contentIn (evalAll σ u st)))
        c w = some target ∧
      row.places σ (fun x => ((row.positions.map fun x => (x, contentIndex (evalAll σ u st) x)).lookup x).join) ty c
        (some target) = some ps ∧
      ∀ z ∈ ps, ∃ q, pathOf st u t.root ref z = some q ∧ writesAlike w stored q = true := by
  unfold rowPlaces at h
  dsimp only at h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨c, hc, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨ty, hty, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨w, hw, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨stored, hs, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨target, ht, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨ps', _, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨_, hg, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨_, hg', h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
  have he : ps' = ps := Option.some.inj h
  rw [he] at hg hg'
  exact ⟨c, ty, w, stored, target, hc, hty, hw, hs, ht, of_guard_some hg, fun z hz =>
    any_some (List.all_eq_true.1 (of_guard_some hg') z hz)⟩

/-- An entry has places only through a reference whose locations name what it
holds. -/
theorem rowPlaces_within {st : State σ} {u : SValuation} {s : Store} {ref : String} {t : RefTarget} {row : RowRegion}
    {ps : List Place} (h : rowPlaces σ st u s ref t row = some ps) : heldWithin σ st u t ref = true := by
  unfold rowPlaces at h
  dsimp only at h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨_, hg, _⟩ := Option.bind_eq_some_iff.1 h
  exact of_guard_some hg

theorem bind_owned (x : Option Owned) : (x.bind fun a => some (Held.owned a)) = x.map Held.owned := by
  cases x <;> rfl

/-- What an entry's version holds, its places resolved. -/
theorem applyRegion_eq {src : RangeSource} {row : RowRegion} {args : List (String × Option Int)}
    {base : Option Place} {parent cap : Option Held} {refTy : Option σ.Ty} {before : Option Owned}
    (old : Option Owned) (input : Option Held) {c : Held} {ty : σ.Ty} {w target : Owned} {ps : List Place}
    (hc : cap = some c) (hty : refTy.bind σ.referent = some ty) (hb : before = some w)
    (hs : src.selected base parent c w = some target)
    (hp : row.places σ (fun x => (args.lookup x).join) ty c (some target) = some ps) :
    src.applyRegion σ row args base parent cap refTy before old input =
      (ownedOf input).elim input fun post => (old.bind fun o =>
        ps.foldlM (fun (acc : Owned) z => (src.versionPath base parent z).map (takeShared post acc)) o).map Held.owned := by
  subst hc
  subst hb
  unfold RangeSource.applyRegion
  simp only [Option.bind_eq_bind, Option.bind_some, hty, hs, hp]
  cases ownedOf input with
  | none => rfl
  | some post =>
    cases old with
    | none => rfl
    | some o => exact bind_owned _

/-- Where an entry's version holds something, its places are resolved. -/
theorem applyRegion_some {src : RangeSource} {row : RowRegion} {args : List (String × Option Int)}
    {base : Option Place} {parent cap input : Option Held} {refTy : Option σ.Ty} {before old : Option Owned} {r : Held}
    (h : src.applyRegion σ row args base parent cap refTy before old input = some r) :
    ∃ c ty w target ps, cap = some c ∧ refTy.bind σ.referent = some ty ∧ before = some w ∧
      src.selected base parent c w = some target ∧
      row.places σ (fun x => (args.lookup x).join) ty c (some target) = some ps := by
  unfold RangeSource.applyRegion at h
  cases cap with
  | none => simp only [Option.bind_eq_bind, Option.bind_none, reduceCtorEq] at h
  | some c =>
    cases hty : refTy.bind σ.referent with
    | none => simp only [Option.bind_eq_bind, Option.bind_some, Option.bind_none, hty, reduceCtorEq] at h
    | some ty =>
      cases before with
      | none => simp only [Option.bind_eq_bind, Option.bind_some, Option.bind_none, hty, reduceCtorEq] at h
      | some w =>
        cases hs : src.selected base parent c w with
        | none => simp only [Option.bind_eq_bind, Option.bind_some, Option.bind_none, hty, hs, reduceCtorEq] at h
        | some target =>
          cases hp : row.places σ (fun x => (args.lookup x).join) ty c (some target) with
          | none => simp only [Option.bind_eq_bind, Option.bind_some, Option.bind_none, hty, hs, hp, reduceCtorEq] at h
          | some ps => exact ⟨c, ty, w, target, ps, rfl, rfl, rfl, hs, hp⟩

/-- The content of the version one entry makes, in a later state. -/
theorem region_content {st S : State σ} {u : SValuation} (hw : WF st) (C : Same st S u u) {t : RefTarget}
    {ref name old before : String} {row : RowRegion} {ty : σ.Ty} {s : Store} {ps : List Place}
    (href : st.has (st.canon ref) = true) (hrow : ∀ p ∈ row.positions, st.has p = true)
    (hb : st.rootVer t.root = some before) (h : rowPlaces σ st u s ref t row = some ps) :
    nodeContent σ u (evalAll σ u S) S.tyOf
      ⟨name, .ver (.region old before (st.writeSource (st.locationsOf t) t.root ref) row), ty⟩ =
      (ownedOf (u.own name)).elim (u.own name) fun post => ((contentValue (evalAll σ u S) old).bind fun o =>
        ps.foldlM (fun (acc : Owned) z => (pathOf st u t.root ref z).map (takeShared post acc)) o).map Held.owned := by
  obtain ⟨c, ty', w, _, target, hc, hty, hv, _, hsel, hpl, _⟩ := rowPlaces_spec h
  have hsrc := rangeSource_has hw t.root href
  have hrefh := hsrc _ List.mem_cons_self
  have hbh : st.has before = true := has_of_isVer (hw.rootsVer _ (mem_of_lookup _ hb))
  rw [hb] at hv
  have hv' : contentValue (evalAll σ u st) before = some w := hv
  have hpar : (st.rangeSource t.root ref).projection.bind (contentIn (evalAll σ u S)) =
      (st.projectionOf t.root).bind (contentIn (evalAll σ u st)) :=
    parent_congr (memo := evalAll σ u S) (memo' := evalAll σ u st) _
      fun x hx => C.content x (hsrc x (List.mem_cons_of_mem _ hx))
  have hargs : (row.positions.map fun x => (x, contentIndex (evalAll σ u S) x)) =
      row.positions.map fun x => (x, contentIndex (evalAll σ u st) x) :=
    List.map_congr_left fun x hx => by rw [C.index (hrow x hx)]
  have hin := heldWithin_at (rowPlaces_within h) hb
  rw [show (st.rangeSource t.root ref).projection.bind (contentIn (evalAll σ u st)) =
      (st.rangeSource t.root ref).projection.bind (contentIn (evalAll σ u S)) from hpar.symm,
    ← C.content _ hrefh, ← C.types _ hrefh, ← C.types _ hbh, ← C.value hbh] at hin
  show (if (st.writeSource (st.locationsOf t) t.root ref).within σ (u.place t.root)
      ((st.rangeSource t.root ref).projection.bind (contentIn (evalAll σ u S)))
      (contentIn (evalAll σ u S) (st.rangeSource t.root ref).ref) (S.tyOf (st.rangeSource t.root ref).ref)
      (S.tyOf before) (contentValue (evalAll σ u S) before) = true then _ else none) = _
  rw [ite_eq_left hin]
  show (st.writeSource (st.locationsOf t) t.root ref).applyRegion σ row (row.positions.map fun x => (x, contentIndex (evalAll σ u S) x))
    (u.place t.root) ((st.rangeSource t.root ref).projection.bind (contentIn (evalAll σ u S)))
    (contentIn (evalAll σ u S) (st.rangeSource t.root ref).ref) (S.tyOf (st.rangeSource t.root ref).ref)
    (contentValue (evalAll σ u S) before) (contentValue (evalAll σ u S) old) (u.own name) = _
  rw [hargs, hpar]
  exact applyRegion_eq _ _ ((C.content _ hrefh).trans hc) (by rw [C.types _ hrefh]; exact hty)
    ((C.value hbh).trans hv') hsel hpl

/-! ## One root after some of the writes -/

/-- What a root's version holds once the parts at the paths of `Q` are
written, `input` being what the store holds of the root after the call. `F`
are the paths the whole call writes. -/
def Became (F Q : Path → Prop) (input new old : Option Held) : Prop :=
  ((∀ x, ¬ Q x) ∧ new = old) ∨ (ownedOf input = none ∧ new = input) ∨
    ∃ w p m, old = some (.owned w) ∧ ownedOf input = some p ∧ new = some (.owned m) ∧ Mixed Q w p m ∧
      ∀ q, Q q → Due F w p q

theorem Became.congr {F Q Q' : Path → Prop} {input new old : Option Held} (h : Became F Q input new old)
    (he : ∀ x, Q x ↔ Q' x) : Became F Q' input new old := by
  rcases h with ⟨h1, h2⟩ | h | ⟨w, p, m, h1, h2, h3, h4, h5⟩
  · exact Or.inl ⟨fun x hx => h1 x ((he x).2 hx), h2⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨w, p, m, h1, h2, h3, h4.congr he, fun q hq => h5 q ((he q).2 hq)⟩)

/-- One entry more of the row, on what the root's version became before it. -/
theorem Became.next {F Q Q' : Path → Prop} {input old before new : Option Held} (h : Became F Q input old before)
    {w : Owned} (hw : before = some (.owned w)) (f : Place → Option Path) {ps : List Place}
    (hf : ∀ p, ownedOf input = some p → ∀ z ∈ ps, ∃ q, f z = some q ∧ Due F w p q)
    (hn : new = (ownedOf input).elim input fun post => ((ownedOf old).bind fun o =>
      ps.foldlM (fun (acc : Owned) z => (f z).map (takeShared post acc)) o).map Held.owned)
    (he : ∀ x, Q' x ↔ Q x ∨ ∃ z ∈ ps, f z = some x) : Became F Q' input new before := by
  cases hi : ownedOf input with
  | none =>
    rw [hi] at hn
    exact Or.inr (Or.inl ⟨hi, hn⟩)
  | some p =>
    rw [hi] at hn
    have hm : ∃ m, old = some (.owned m) ∧ Mixed Q w p m ∧ ∀ q, Q q → Due F w p q := by
      rcases h with ⟨h1, h2⟩ | ⟨h1, _⟩ | ⟨w', p', m, h1, h2, h3, h4, h5⟩
      · exact ⟨w, h2.trans hw, (Mixed.start w p).congr fun x => ⟨False.elim, h1 x⟩, fun q hq => absurd hq (h1 q)⟩
      · rw [hi] at h1
        cases h1
      · rw [hw] at h1
        rw [hi] at h2
        cases h1
        cases h2
        exact ⟨m, h3, h4, h5⟩
    obtain ⟨m, hold, M, T⟩ := hm
    obtain ⟨m', h1, M'⟩ := takeParts_mixed f ps M fun z hz => (hf p hi z hz).imp fun _ h => h.1
    refine Or.inr (Or.inr ⟨w, p, m', hw, hi, ?_, M'.congr fun x => (he x).symm, fun q hq => ?_⟩)
    · rw [hn, hold]
      exact congrArg (Option.map Held.owned) h1
    · rcases (he q).1 hq with h2 | ⟨z, hz, h2⟩
      · exact T q h2
      · obtain ⟨q', h3, h4⟩ := hf p hi z hz
        rw [h2] at h3
        cases h3
        exact h4

/-! ## The state after some of the writes -/

/-- One entry of the row, the `k`-th. -/
def writeStep (info : CallInfo σ) (b : State σ) (s : State σ) (x : (String × RowRegion) × Nat) :
    State σ :=
  s.writeThrough x.1.1 (s.targetsOf s.nodes.length x.1.1) (x.1.2.path ++ x.1.2.suffix) .effect (info.writeName x.2)
    { locs := b.locationsOf, entry := some (x.1.2, b.roots) }

theorem callWritten_eq (st : State σ) (info : CallInfo σ) :
    callWritten σ st info = (callWrites σ info st.canon).zipIdx.foldl (writeStep info st) st := by
  unfold callWritten
  dsimp only
  congr 1

/-- The targets of an entry the arrival selects. -/
def chosenTargets (st : State σ) (u : SValuation) (e : String × RowRegion) : List RefTarget :=
  (st.targetsOf st.nodes.length e.1).filter (RefTarget.selected u (evalAll σ u st))

/-- The paths of the root `r` that an entry writes. -/
def PathsOf (st : State σ) (u : SValuation) (s : Store) (e : String × RowRegion) (r : String) (x : Path) : Prop :=
  ∃ t ps, chosenTargets st u e = [t] ∧ rowPlaces σ st u s e.1 t e.2 = some ps ∧ t.root = r ∧
    ∃ z ∈ ps, pathOf st u r e.1 z = some x

/-- What each root's version became in `S`, a state some of the writes left. -/
structure Reached (st : State σ) (u : SValuation) (input : String → Option Held) (F Q : String → Path → Prop)
    (S : State σ) : Prop where
  inv : ThroughInv st S
  mem : ∀ rv ∈ S.roots, ∃ o, (rv.1, o) ∈ st.roots ∧ S.tyOf rv.2 = S.tyOf o ∧
    Became (F rv.1) (Q rv.1) (input rv.1) (contentIn (evalAll σ u S) rv.2) (contentIn (evalAll σ u S) o)
  ver : ∀ r n, S.rootVer r = some n → ∃ o, st.rootVer r = some o ∧ S.tyOf n = S.tyOf o ∧
    Became (F r) (Q r) (input r) (contentIn (evalAll σ u S) n) (contentIn (evalAll σ u S) o)
  rooted : ∀ r, (st.rootVer r).isSome = true → (S.rootVer r).isSome = true

theorem Reached.start {st : State σ} (w : WF st) (u : SValuation) (input : String → Option Held)
    (F : String → Path → Prop) : Reached st u input F (fun _ _ => False) st :=
  ⟨ThroughInv.start w, fun rv h => ⟨rv.2, h, rfl, Or.inl ⟨fun _ h => h, rfl⟩⟩,
    fun _ n h => ⟨n, h, rfl, Or.inl ⟨fun _ h => h, rfl⟩⟩, fun _ h => h⟩

theorem Reached.congr {st S : State σ} {u : SValuation} {input : String → Option Held}
    {F Q Q' : String → Path → Prop} (R : Reached st u input F Q S) (he : ∀ r x, Q r x ↔ Q' r x) :
    Reached st u input F Q' S :=
  ⟨R.inv, fun rv h => by
    obtain ⟨o, h1, h2, h3⟩ := R.mem rv h
    exact ⟨o, h1, h2, h3.congr (he rv.1)⟩, fun r n h => by
    obtain ⟨o, h1, h2, h3⟩ := R.ver r n h
    exact ⟨o, h1, h2, h3.congr (he r)⟩, R.rooted⟩

theorem writeStep_kept (info : CallInfo σ) (b : State σ) (s : State σ)
    (x : (String × RowRegion) × Nat) : NodesKept s (writeStep info b s x) := by
  unfold writeStep
  rw [writeThrough_eq]
  exact foldl_inv (NodesKept s) _ (fun b a _ h y n hy => throughStep_kept _ _ _ _ _ b a y n (h y n hy)) s fun _ _ h => h

theorem writes_kept (info : CallInfo σ) (st0 : State σ) (l : List ((String × RowRegion) × Nat))
    (s : State σ) : NodesKept s (l.foldl (writeStep info st0) s) :=
  foldl_inv (NodesKept s) l (fun b a _ h y n hy => writeStep_kept info st0 b a y n (h y n hy)) s fun _ _ h => h

/-- What an entry of a formed call's row reads. -/
theorem entry_reads {st : State σ} (w : WF st) {info : CallInfo σ} (hf : CallFormed info st) {e : String × RowRegion}
    (he : e ∈ callWrites σ info st.canon) :
    st.has (st.canon e.1) = true ∧ ∀ p ∈ e.2.positions, st.has p = true := by
  unfold callWrites at he
  obtain ⟨wr, hwr, hact⟩ := List.mem_filterMap.1 he
  obtain ⟨ref, row, h1, h2, h3⟩ := hf.writes wr hwr
  rw [hact] at h1
  cases h1
  exact ⟨by rw [w.canon h3]; exact h3, fun p hp => has_of_isVal (h2 p hp)⟩

theorem place_reads {st : State σ} {e : String × RowRegion} (h : ∀ p ∈ e.2.positions, st.has p = true) :
    WriteReads st (e.2.path ++ e.2.suffix) .effect := by
  refine ⟨fun p hp => h p ?_, fun x hx => by cases hx⟩
  rw [Extend.subscripts_append] at hp
  unfold RowRegion.positions
  rcases List.mem_append.1 hp with hp | hp
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hp))
  · exact List.mem_append_left _ (List.mem_append_right _ hp)

theorem step_inv (laws : StateLaws σ) {st S : State σ} (w : WF st) {info : CallInfo σ} (hf : CallFormed info st)
    (I : ThroughInv st S) {e : String × RowRegion} (he : e ∈ callWrites σ info st.canon) (k : Nat) :
    ThroughInv st (writeStep info st S (e, k)) := by
  obtain ⟨href, hpos⟩ := entry_reads w hf he
  have hname := writeName_prefixed info k
  unfold writeStep
  refine writeThrough_inv I (targetsOf_ok I.wf _ _) (fun j => ⟨?_, ?_⟩) href (place_reads hpos) fun e' he' => ?_
  · exact prefixed_version laws hf (prefixed_more (prefixed_more hname "#") (toString j))
  · exact prefixed_version laws hf (prefixed_more (prefixed_more hname "?") (toString j))
  · rw [← Option.some.inj he']
    exact ⟨hpos, fun rv hrv => has_of_isVer (w.rootsVer rv hrv)⟩

/-- The names of an entry's versions are new, whatever entries came before. -/
theorem entry_names (laws : StateLaws σ) {st S : State σ} {info : CallInfo σ} (hf : CallFormed info st) {k : Nat}
    (W : Wrote info.site k 0 st S) {c : Char} (hc : c = '#' ∨ c = '?') {i : Nat} {y : String}
    (hy : y.toList = (info.site ++ " write ").toList ++ ((toString k).toList ++ c :: (toString i).toList)) :
    VersionName S y := by
  have hv := prefixed_version laws hf (written_prefixed hy)
  refine ⟨has_false_iff.2 fun n hn hne => ?_, by rw [W.aliases]; exact hv.free, hv.noConst, hv.notRead⟩
  obtain ⟨new, hnodes, hnamed⟩ := W.nodes
  rw [hnodes] at hn
  rcases List.mem_append.1 hn with h | h
  · obtain ⟨i', j', c', hc', hlt, hn'⟩ := hnamed n h
    refine named_apart (site := info.site) (i := k) (j := i) (y := n.name) ⟨i', j', c', hc', by omega, hn'⟩ hc ?_
    rw [hne]
    exact hy
  · exact has_false_iff.1 hv.new n h hne

theorem entry_formed (laws : StateLaws σ) {st S : State σ} (w : WF st) {info : CallInfo σ} (hf : CallFormed info st)
    {k : Nat} (W : Wrote info.site k 0 st S) (I : ThroughInv st S) {e : String × RowRegion}
    (he : e ∈ callWrites σ info st.canon) :
    ThroughFormed S e.1 (st.targetsOf st.nodes.length e.1) (e.2.path ++ e.2.suffix) .effect (info.writeName k)
      { locs := st.locationsOf, entry := some (e.2, st.roots) } := by
  obtain ⟨href, hpos⟩ := entry_reads w hf he
  have hk := I.rooted.adds.kept
  have hname := writeName_prefixed info k
  refine ⟨fun t ht => (targetsOf_ok w _ _ t ht).mono hk, fun i _ => ⟨?_, ?_⟩, fun i _ x => ⟨?_, ?_⟩, fun _ => ?_,
    (place_reads hpos).mono hk, fun e' he' => ?_⟩
  · exact entry_names laws hf W (Or.inl rfl) (fresh_chars info.site k i)
  · exact entry_names laws hf W (Or.inr rfl) (chosen_chars info.site k i)
  · exact prefixed_ne_entry hf.formed.site (prefixed_more (prefixed_more hname "#") (toString i)) x
  · exact prefixed_ne_entry hf.formed.site (prefixed_more (prefixed_more hname "?") (toString i)) x
  · rw [I.rooted.canon]
    exact hk.has href
  · rw [← Option.some.inj he']
    exact ⟨fun p hp => hk.has (hpos p hp), fun rv hrv => hk.has (has_of_isVer (w.rootsVer rv hrv))⟩

theorem entry_targets {st S : State σ} (w : WF st) {info : CallInfo σ} {k : Nat} (W : Wrote info.site k 0 st S)
    (I : ThroughInv st S) {ref : String} (href : st.has (st.canon ref) = true) :
    S.targetsOf S.nodes.length ref = st.targetsOf st.nodes.length ref := by
  refine targets_grow w.wellFormed (fun y hy => ?_) (fun y hy => I.wf.canon (I.rooted.adds.kept.has hy)) ?_ href
    (congrFun I.rooted.canon ref)
  · obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 hy
    rw [I.rooted.adds.kept y n hn, hn]
  · obtain ⟨new, hnodes, _⟩ := W.nodes
    rw [hnodes, List.length_append]
    omega

/-- **One entry of the row** carries what the versions became to the state
after it. -/
theorem step_reached (laws : StateLaws σ) {st S : State σ} (w : WF st) {info : CallInfo σ} (hf : CallFormed info st)
    {u : SValuation} {s : Store} {input : String → Option Held} {F Q : String → Path → Prop} {k : Nat}
    (W : Wrote info.site k 0 st S) (R : Reached st u input F Q S) {e : String × RowRegion}
    (he : e ∈ callWrites σ info st.canon) {t : RefTarget} {ps : List Place} (hone : chosenTargets st u e = [t])
    (hpl : rowPlaces σ st u s e.1 t e.2 = some ps)
    (htakes : ∀ v, (st.rootVer t.root).bind (contentValue (evalAll σ u st)) = some v →
      ∀ p, ownedOf (input t.root) = some p → ∀ z ∈ ps, ∃ q, pathOf st u t.root e.1 z = some q ∧ Due (F t.root) v p q)
    (hin : ∀ n ∈ (writeStep info st S (e, k)).nodes, st.has n.name = false →
      ∀ old before src row, n.kind = .ver (.region old before src row) → u.own n.name = input src.root) :
    Reached st u input F (fun r x => Q r x ∨ PathsOf st u s e r x) (writeStep info st S (e, k)) := by
  obtain ⟨href, hpos⟩ := entry_reads w hf he
  have formed := entry_formed laws w hf W R.inv he
  have C0 := Same.of_kept w.wellFormed R.inv.wf.wellFormed R.inv.rooted.adds.nodes u
  obtain ⟨pre, post, hts, hpre, hsel, hpost⟩ := List.filter_eq_cons_iff.1 hone
  have hpost' := List.filter_eq_nil_iff.1 hpost
  have hmem : ∀ x ∈ pre ++ t :: post, x ∈ st.targetsOf st.nodes.length e.1 := by
    rw [hts]
    exact fun _ h => h
  have hselS : ∀ x ∈ pre ++ t :: post, x.selected u (evalAll σ u S) = x.selected u (evalAll σ u st) :=
    fun x hx => selected_same C0 (targetsOf_ok w _ _ x (hmem x hx))
  have hselt : t.selected u (evalAll σ u S) = true :=
    (hselS t (List.mem_append_right _ List.mem_cons_self)).trans hsel
  have hno : ∀ x ∈ pre ++ post, x.selected u (evalAll σ u S) = false := by
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · rw [hselS x (List.mem_append_left _ hx)]
      simpa using hpre x hx
    · rw [hselS x (List.mem_append_right _ (List.mem_cons_of_mem _ hx))]
      simpa using hpost' x hx
  obtain ⟨_, _, v, _, _, _, _, hv, _, _, _, _⟩ := rowPlaces_spec hpl
  obtain ⟨before, hb, hbv⟩ := Option.bind_eq_some_iff.1 hv
  obtain ⟨old, hr⟩ := Option.isSome_iff_exists.1 (R.rooted t.root (by rw [hb]; rfl))
  obtain ⟨ty, hty⟩ := version_typed R.inv.wf hr
  obtain ⟨S', hS'⟩ : ∃ S', S' = writeStep info st S (e, k) := ⟨_, rfl⟩
  rw [← hS'] at hin ⊢
  have hSe : S' = S.writeThrough e.1 (st.targetsOf st.nodes.length e.1) (e.2.path ++ e.2.suffix) .effect
      (info.writeName k) { locs := st.locationsOf, entry := some (e.2, st.roots) } := by
    rw [hS']
    unfold writeStep
    rw [entry_targets w W R.inv href]
  obtain ⟨A, C, _, hmine, hothers, ⟨o', hnode⟩, hver⟩ := writeThrough_contents R.inv.wf formed hts hselt hno hr hty hSe
  have I' : ThroughInv st S' := ⟨R.inv.rooted.trans A.inv.rooted, A.inv.wf, fun y hy =>
    (A.inv.new y hy).elim (fun h => (R.inv.new y h).imp id fun h => A.inv.rooted.adds.kept.isVer h) Or.inr⟩
  have C' := Same.of_kept w.wellFormed A.inv.wf.wellFormed I'.rooted.adds.nodes u
  have hlt : pre.length < (st.targetsOf st.nodes.length e.1).length := by
    rw [hts, List.length_append, List.length_cons]
    omega
  have hown : u.own (State.writtenVersion (info.writeName k) pre.length) = input t.root := by
    obtain ⟨hm, _⟩ := node?_mem hnode
    have hn : st.has (State.writtenVersion (info.writeName k) pre.length) = false := by
      cases hh : st.has (State.writtenVersion (info.writeName k) pre.length) with
      | false => rfl
      | true =>
        have h1 := (formed.names pre.length hlt).1.new
        rw [R.inv.rooted.adds.kept.has hh] at h1
        cases h1
    have h2 := hin _ hm hn o' _ (S.writeSource (st.locationsOf t) t.root e.1) e.2 rfl
    exact h2
  -- The version the entry gives its root.
  obtain ⟨o, ho, hto, hB⟩ := R.ver t.root old hr
  rw [hb] at ho
  cases ho
  have hbh : st.has before = true := has_of_isVer (w.rootsVer _ (mem_of_lookup _ hb))
  have holdh : S.has old = true := has_of_tyOf hty
  have hbS : S.has before = true := R.inv.rooted.adds.kept.has hbh
  have hbty : S'.tyOf before = some ty := (C.types before hbS).trans (hto.symm.trans hty)
  have hregion : throughVersion e.1 (e.2.path ++ e.2.suffix) .effect
      { locs := st.locationsOf, entry := some (e.2, st.roots) } S t old =
      .region old before (st.writeSource (st.locationsOf t) t.root e.1) e.2 := by
    show Ver.region old ((st.rootVer t.root).getD old) (S.writeSource (st.locationsOf t) t.root e.1) e.2 = _
    rw [R.inv.rooted.writeSource, hb]
    rfl
  have hroot : ∀ r x, PathsOf st u s e r x → r = t.root := by
    rintro r x ⟨t', _, h1, _, h2, _⟩
    rw [hone] at h1
    cases h1
    exact h2.symm
  have hnew : Became (F t.root) (fun x => Q t.root x ∨ PathsOf st u s e t.root x) (input t.root)
      (nodeContent σ u (evalAll σ u S') S'.tyOf ⟨State.writtenVersion (info.writeName k) pre.length,
        .ver (throughVersion e.1 (e.2.path ++ e.2.suffix) .effect
          { locs := st.locationsOf, entry := some (e.2, st.roots) } S t old), ty⟩)
      (contentIn (evalAll σ u S') before) := by
    refine Became.next (Q := Q t.root) (old := contentIn (evalAll σ u S') old) (w := v) ?_ ?_
      (pathOf st u t.root e.1) (htakes v hv) ?_ ?_
    · rw [C.content old holdh, C.content before hbS]
      exact hB
    · rw [C'.content before hbh]
      exact contentValue_some hbv
    · rw [hregion, region_content w C' href hpos hb hpl, hown, contentValue_eq]
    · intro x
      constructor
      · rintro (h | ⟨t', ps', h1, h2, _, h3⟩)
        · exact Or.inl h
        · rw [hone] at h1
          cases h1
          rw [hpl] at h2
          cases h2
          exact Or.inr h3
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr ⟨t, ps, hone, hpl, rfl, h⟩
  have hkeep : ∀ (r n o1 : String), r ≠ t.root → S.has o1 = true →
      contentIn (evalAll σ u S') n = contentIn (evalAll σ u S') o1 → S'.tyOf n = S'.tyOf o1 →
      ∀ o2, st.has o2 = true → S.tyOf o1 = S.tyOf o2 →
      Became (F r) (Q r) (input r) (contentIn (evalAll σ u S) o1) (contentIn (evalAll σ u S) o2) →
      S'.tyOf n = S'.tyOf o2 ∧ Became (F r) (fun x => Q r x ∨ PathsOf st u s e r x) (input r)
        (contentIn (evalAll σ u S') n) (contentIn (evalAll σ u S') o2) := by
    intro r n o1 hne h1 h2 h3 o2 h4 h5 h6
    have h4' := R.inv.rooted.adds.kept.has h4
    refine ⟨by rw [h3, C.types o1 h1, h5, C.types o2 h4'], ?_⟩
    rw [h2, C.content o1 h1, C.content o2 h4']
    exact h6.congr fun x => ⟨Or.inl, fun h => h.elim id fun h => absurd (hroot r x h) hne⟩
  refine ⟨I', fun rv hrv => ?_, fun r n hn => ?_, fun r h => A.rooted r (R.rooted r h)⟩
  · by_cases hrr : rv.1 = t.root
    · obtain ⟨h1, h2⟩ := hmine rv hrv hrr
      refine ⟨before, ?_, h1.trans hbty.symm, ?_⟩
      · rw [hrr]
        exact mem_of_lookup _ hb
      · rw [h2, hrr]
        exact hnew
    · obtain ⟨o1, h1, h2, h3⟩ := hothers rv hrv hrr
      obtain ⟨o2, h4, h5, h6⟩ := R.mem _ h1
      exact ⟨o2, h4, hkeep rv.1 rv.2 o1 hrr (has_of_isVer (R.inv.wf.rootsVer _ h1)) h2 h3 o2
        (has_of_isVer (w.rootsVer _ h4)) h5 h6⟩
  · by_cases hrr : r = t.root
    · subst hrr
      obtain ⟨h1, h2⟩ := hmine (t.root, n) (mem_of_lookup _ hn) rfl
      refine ⟨before, hb, h1.trans hbty.symm, ?_⟩
      have h2' : contentIn (evalAll σ u S') n = _ := h2
      rw [h2']
      exact hnew
    · obtain ⟨o1, h1, h2, h3⟩ := hver r n hrr hn
      obtain ⟨o2, h4, h5, h6⟩ := R.ver r o1 h1
      exact ⟨o2, h4, hkeep r n o1 hrr (has_of_isVer (R.inv.wf.rootsVer _ (mem_of_lookup _ h1))) h2 h3 o2
        (has_of_isVer (w.rootsVer _ (mem_of_lookup _ h4))) h5 h6⟩

/-- **The entries of the row, one after another.** -/
theorem fold_reached (laws : StateLaws σ) {st : State σ} (w : WF st) {info : CallInfo σ} (hf : CallFormed info st)
    {u : SValuation} {s : Store} {input : String → Option Held} {F : String → Path → Prop} : ∀ (l : List (String × RowRegion)) (k : Nat)
    (S : State σ) (Q : String → Path → Prop), Wrote info.site k 0 st S → Reached st u input F Q S →
    (∀ e ∈ l, e ∈ callWrites σ info st.canon ∧ ∃ t ps, chosenTargets st u e = [t] ∧
      rowPlaces σ st u s e.1 t e.2 = some ps ∧
      ∀ v, (st.rootVer t.root).bind (contentValue (evalAll σ u st)) = some v →
        ∀ p, ownedOf (input t.root) = some p → ∀ z ∈ ps, ∃ q, pathOf st u t.root e.1 z = some q ∧
          Due (F t.root) v p q) →
    (∀ n ∈ ((l.zipIdx k).foldl (writeStep info st) S).nodes, st.has n.name = false →
      ∀ old before src row, n.kind = .ver (.region old before src row) → u.own n.name = input src.root) →
    Reached st u input F (fun r x => Q r x ∨ ∃ e ∈ l, PathsOf st u s e r x)
      ((l.zipIdx k).foldl (writeStep info st) S)
  | [], k, S, Q, _, R, _, _ => R.congr fun r x => ⟨Or.inl, fun h => h.elim id fun ⟨_, h, _⟩ => nomatch h⟩
  | e :: l, k, S, Q, W, R, h, hin => by
    rw [List.zipIdx_cons, List.foldl_cons] at hin ⊢
    obtain ⟨he, t, ps, h1, h2, h3⟩ := h e List.mem_cons_self
    have hkept := writes_kept info st (l.zipIdx (k + 1)) (writeStep info st S (e, k))
    have W' : Wrote info.site (k + 1) 0 st (writeStep info st S (e, k)) :=
      writeThrough_wrote W hf.formed.nodes _ _ _ _ rfl _
    have hsub : ∀ n ∈ (writeStep info st S (e, k)).nodes, n ∈
        ((l.zipIdx (k + 1)).foldl (writeStep info st) (writeStep info st S (e, k))).nodes := fun n hn =>
      (node?_mem (hkept _ _ (node?_of_mem (step_inv laws w hf R.inv he k).wf.nodup hn))).1
    have R' := step_reached laws w hf W R he h1 h2 h3 fun n hn => hin n (hsub n hn)
    refine (fold_reached laws w hf l (k + 1) _ _ W' R' (fun e' he' => h e' (List.mem_cons_of_mem _ he')) hin).congr
      fun r x => ⟨?_, ?_⟩
    · rintro ((h | h) | ⟨e', he', h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨e, List.mem_cons_self, h⟩
      · exact Or.inr ⟨e', List.mem_cons_of_mem _ he', h⟩
    · rintro (h | ⟨e', he', h⟩)
      · exact Or.inl (Or.inl h)
      · rcases List.mem_cons.1 he' with hee | he'
        · rw [hee] at h
          exact Or.inl (Or.inr h)
        · exact Or.inr ⟨e', he', h⟩

end CallWrites
end StateProof
end Kernel
