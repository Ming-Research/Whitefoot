module

public import Whitefoot.StateProof.Bounds.Places
public import Whitefoot.StateProof.Header.Iterations
public import Whitefoot.StateProof.Header.Overlaid
public import Whitefoot.StateProof.Header.Written

/-!
# What the version check gives at a loop's back edge (STATE-5)

The check starts with the version on entering the loop. Each node it adds
gives the type of that version and a description of what may differ from
it. `listed_induction` reads those descriptions in the input's valuation.
The root need not be a parameter, or have any written place.
-/

@[expose] public section


namespace Kernel
namespace StateProof
namespace HeaderPlaces

open Growing Iterations

variable {σ : StateSetting}

/-- What the formation check supplies for one root that the header takes
from the entering state in whole or in part. -/
theorem backedge_listed {entering input : State σ} {nexts : List (State σ)} {h : HeaderInfo}
    (kept : h.keptByNexts entering nexts = true) (next : input ∈ nexts)
    {r old now : String} (part : h.takesPart r = true)
    (first : entering.rootVer r = some old) (last : input.rootVer r = some now) :
    (h.placesOf r).any ChangedPlace.everyValue = false ∧
    ((h.placesOf r).isEmpty = false → ∀ d, entering.formal? r = some d → d.rows ≠ []) ∧
    (entering.listedVersions input r old (h.placesOf r)).lookup now = some .listed := by
  have empty := (Bool.and_eq_true_iff.1
    (List.all_eq_true.1 (Bool.and_eq_true_iff.1 kept).2 _ next)).2
  have out : r ∉ h.unlisted entering input := by rw [List.isEmpty_iff.1 empty]; simp
  have no : ((h.placesOf r).any ChangedPlace.everyValue ||
      !(h.placesOf r).isEmpty && (entering.formal? r).any (·.rows.isEmpty) ||
      (entering.listedVersions input r old (h.placesOf r)).lookup now != some .listed) = false := by
    apply Bool.eq_false_iff.2
    intro bad
    apply out
    refine List.mem_map.2 ⟨(r, old), List.mem_filter.2 ⟨mem_of_lookup _ first, ?_⟩, rfl⟩
    dsimp only
    rw [part, last]
    exact bad
  simp only [Bool.or_eq_false_iff] at no
  refine ⟨no.1.1, fun nonempty d formal nil => ?_, ?_⟩
  · have impossible := no.1.2
    simp [nonempty, formal, nil] at impossible
  · exact Classical.byContradiction fun ne => Bool.eq_false_iff.1 no.2 (bne_iff_ne.2 ne)

/-- The nodes of the entering state are also nodes of this input. -/
theorem backedge_nodes (laws : StateLaws σ) {entering input : State σ} {nexts : List (State σ)} {h : HeaderInfo}
    (kept : h.keptByNexts entering nexts = true) (next : input ∈ nexts) :
    ∀ n ∈ entering.nodes, n ∈ input.nodes := by
  have one := List.all_eq_true.1 (Bool.and_eq_true_iff.1 kept).2 _ next
  have nodes := (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 one).1).2
  intro n mem
  rw [← Bounds.nodes_same_eq laws _ _ nodes] at mem
  exact List.mem_of_mem_drop mem

/-- A root indexed by a captured range is indexed by disjoint places
and the capture refers to the type used for the versions. Both properties
are needed for writes through the parameter itself. -/
theorem backedge_projection (laws : StateLaws σ) {entering input : State σ}
    (wf : entering.WellFormed = true) (shares : SharesRoots entering input) {a : ArrivalAt σ} {v : SValuation}
    (cover : CoversUnder σ input a v) {r old : String} (first : entering.rootVer r = some old)
    {ty : σ.Ty} (typed : entering.tyOf old = some ty) :
    ApartIn ((entering.projectionOf r).bind (contentIn (evalAll σ v input))) ∧
    ∀ x, entering.projectionOf r = some x → (input.tyOf x).bind σ.referent = some ty := by
  cases formal : entering.formal? r with
  | none => simp [State.projectionOf, formal, ApartIn]
  | some d =>
    cases mode : d.mode with
    | none => simp [State.projectionOf, formal, mode, ApartIn, guard, option_failure]
    | some m =>
      have projected : entering.projectionOf r = some d.capture := by
        simp [State.projectionOf, formal, mode, guard]
      have other : input.formal? r = some d := by
        rw [formal?_known shares.wf, shares.known, ← formal?_known wf, formal]
      obtain ⟨now, mem, eq⟩ := shares.roots (r, old) (mem_of_lookup _ first)
      obtain ⟨p, _, h⟩ := cover.2.2.2.1 (r, now) mem
      unfold RootAgreement at h
      dsimp only at h
      rw [other] at h
      obtain ⟨c, t, F⟩ := formalParts_of laws h
      have same : t = ty := Option.some.inj (F.verTy.symm.trans (eq.trans typed))
      subst t
      rw [projected, Option.bind_some, F.capture]
      constructor
      · intro b es ks got
        cases got
        have held := F.held
        simp only [captureTyped, Bool.and_eq_true] at held
        exact held.1.1.2
      · intro x name
        cases name
        have ok := ((Extend.wellFormed_iff.1 shares.wf).known (r, d) (known_of_formal other)).typed
        obtain ⟨u, hu, rest⟩ := CallWrites.any_some ok
        obtain ⟨w, hw, same⟩ := CallWrites.any_some rest
        have wu := laws.same_ty _ _ same
        exact hu.trans (congrArg some (wu.trans (Option.some.inj (hw.symm.trans F.entryTy))))

/-- In the input's own valuation each version the fold keeps has the
entering type. A property of its content follows by proving it of the
entering version and of the result of each checked version definition. -/
theorem listed_induction (laws : StateLaws σ) {entering input : State σ} (v : SValuation)
    (wf : input.WellFormed = true) {r old now : String} {ty : σ.Ty} {cs : List ChangedPlace}
    (tyFirst : entering.tyOf old = some ty) (tyOld : input.tyOf old = some ty)
    (listed : (entering.listedVersions input r old cs).lookup now = some .listed)
    (P : Differing → Option Held → Prop) (base : P .listed (contentIn (evalAll σ v input) old))
    (step : ∀ (known : String → Option Differing) (name : String) (k : Ver) (d : Differing),
      (∀ x e, known x = some e → input.tyOf x = some ty ∧ P e (contentIn (evalAll σ v input) x)) →
      k.differing σ r (entering.projectionOf r) cs known = some d →
      P d (nodeContent σ v (evalAll σ v input) input.tyOf ⟨name, .ver k, ty⟩)) :
    P .listed (contentIn (evalAll σ v input) now) := by
  let Good := fun (l : List (String × Differing)) => ∀ x d, (x, d) ∈ l →
    input.tyOf x = some ty ∧ P d (contentIn (evalAll σ v input) x)
  suffices good : Good (entering.listedVersions input r old cs) from (good _ _ (mem_of_lookup _ listed)).2
  unfold State.listedVersions
  refine Extend.foldl_inv Good _ (fun l n hn prev => ?_) _ ?_
  · have mem : n ∈ input.nodes := List.mem_of_mem_take (List.mem_reverse.1 hn)
    obtain ⟨name, kind, t⟩ := n
    cases kind with
    | val => exact prev
    | ver k =>
      dsimp only
      split
      · next same =>
        rw [tyFirst] at same
        have eq : t = ty := laws.same_ty _ _ same
        subst t
        split
        · next d checked =>
          intro x e hx
          rcases List.mem_cons.1 hx with eq | rest
          · cases eq
            refine ⟨tyOf_of_mem (wf_parts wf).1 mem, ?_⟩
            have value := node_content wf v mem
            change contentIn (evalAll σ v input) name = nodeContent σ v (evalAll σ v input) input.tyOf
              ⟨name, .ver k, ty⟩ at value
            rw [value]
            exact step _ name k d (fun y e got => prev _ _ (mem_of_lookup l got)) checked
          · exact prev _ _ rest
        · exact prev
      · exact prev
  · intro x d mem
    cases List.mem_singleton.1 mem
    exact ⟨tyOld, base⟩

/-! ## The content of a checked version -/

/-- The comparison is of the contents the two versions give. Listing
a path does not imply that the older version holds a value there. -/
def AtPlaces (N R : PlaceSet) (o : Owned) (result : Option Held) : Prop :=
  ∀ y, result = some (.owned y) → DiffersAt N R o y

variable {v : SValuation} {memo : List (String × Option Held)} {types : String → Option σ.Ty}
  {name old : String} {ty : σ.Ty} {o : Owned} {cs : List ChangedPlace} {projected : Bool}

theorem AtPlaces.value {N R : PlaceSet} {w : Owned} (h : AtPlaces N R o (contentIn memo old))
    (hw : contentValue memo old = some w) : DiffersAt N R o w :=
  h w (contentValue_some hw)

theorem written_at {N R : PlaceSet} {w : Owned} {q : Path} {put : Option Owned}
    (prev : DiffersAt N R o w) (named : N (tagsTo (some o) q)) :
    AtPlaces N R o ((w.writeAt q put).map Held.owned) := by
  intro y got
  obtain ⟨z, set, eq⟩ := Option.map_eq_some_iff.1 got
  cases eq
  have ok := writeAt_some set
  exact prev.write named ok.2 ok.1

theorem path_named {P : SPath} {s : Tagged} {t : σ.Ty}
    (steps : TagSteps σ projected ty P s t) : namedAt σ [{ path := P }] projected ty s := by
  obtain ⟨a, b, eq, named⟩ := TagSteps.named (c := { path := P }) rfl steps
  exact ⟨_, List.mem_cons_self, a, b, eq, named⟩

/-- A direct write follows the path in the old version. -/
theorem direct_differs {path : SPath} {wk : WriteKind}
    (ok : cs.any ChangedPlace.everyValue = false) (listed : placesListed cs [{ path := path }] = true)
    (typed : types old = some ty)
    (prev : AtPlaces (namedAt σ cs false ty) (roomsAt σ cs false ty) o (contentIn memo old)) :
    AtPlaces (namedAt σ cs false ty) (roomsAt σ cs false ty) o
      (nodeContent σ v memo types ⟨name, .ver (.write old path wk), ty⟩) := by
  intro y got
  cases empty : path.isEmpty with
  | true =>
    have nil := List.isEmpty_iff.1 empty
    subst path
    exact .named (listed_named ok listed (path_named (.here false ty)))
  | false =>
    simp only [nodeContent, empty, Bool.false_eq_true, ite_false, typed] at got
    cases hw : contentValue memo old with
    | none => rw [hw] at got; cases got
    | some w =>
      have prior := prev.value hw
      simp only [hw] at got
      cases walk : walkPath σ (contentIndex memo) w ty path with
      | none => rw [walk] at got; cases got
      | some pair =>
        obtain ⟨q, t⟩ := pair
        have named := listed_named ok listed (path_named (walkPath_tags path w ty walk))
        have here := (named_back (named_closed cs false ty) prior named).elim id id
        rw [walk] at got
        split at got
        · next eq _ =>
          cases eq
          exact written_at prior here y got
        · next eq _ =>
          cases eq
          split at got
          · cases got
          · exact written_at prior here y got
        · cases got

/-- For a write through a reference, obtaining a new content requires the
address in the old version. A location alone would not give that address. -/
theorem slots_differs (laws : StateLaws σ) {src : RangeSource} {path : SPath} {wk : WriteKind}
    (ok : cs.any ChangedPlace.everyValue = false)
    (listed : (src.changes { path := path }).any (placesListed cs) = true)
    (apart : ApartIn (src.projection.bind (contentIn memo)))
    (refers : ∀ x, src.projection = some x → (types x).bind σ.referent = some ty)
    (typed : types old = some ty)
    (prev : AtPlaces (namedAt σ cs src.projection.isSome ty) (roomsAt σ cs src.projection.isSome ty) o
      (contentIn memo old)) :
    AtPlaces (namedAt σ cs src.projection.isSome ty) (roomsAt σ cs src.projection.isSome ty) o
      (nodeContent σ v memo types ⟨name, .ver (.slots old src path wk), ty⟩) := by
  intro y got
  obtain ⟨places, changes, includes⟩ := CallWrites.any_some listed
  simp only [nodeContent, typed] at got
  split at got
  case isFalse => cases got
  next within =>
    obtain ⟨w, hw, got⟩ := Option.bind_eq_some_iff.1 got
    obtain ⟨⟨p, q⟩, address, got⟩ := Option.bind_eq_some_iff.1 got
    rw [hw] at within
    have named := address_named laws address apart (fun _ eq => ⟨by rw [eq]; rfl, refers _ eq⟩) within changes
    have prior := prev.value hw
    have here := (named_back (named_closed cs src.projection.isSome ty) prior
      (listed_named ok includes named)).elim id id
    dsimp only at got
    split at got
    · next empty =>
      rw [List.isEmpty_iff.1 empty] at here
      exact .named here
    · exact written_at prior here y got

/-- A nested header takes either the entering content or an overlay at its
own listed places. A whole-root overlay is covered only by a list that
names the root. -/
theorem nested_differs {places : List ChangedPlace}
    (ok : cs.any ChangedPlace.everyValue = false) (listed : placesListed cs places = true)
    (typed : types old = some ty)
    (prev : AtPlaces (namedAt σ cs projected ty) (roomsAt σ cs projected ty) o (contentIn memo old)) :
    AtPlaces (namedAt σ cs projected ty) (roomsAt σ cs projected ty) o
      (nodeContent σ v memo types ⟨name, .ver (.header old places projected), ty⟩) := by
  intro y got
  simp only [nodeContent, typed] at got
  split at got
  · next whole =>
    obtain ⟨c, mem, all⟩ := List.any_eq_true.1 whole
    have eq := ChangedPlace.eq_of_whole all
    subst c
    refine .named (listed_named ok listed ⟨_, mem, [], [], rfl, ?_⟩)
    exact TagNames.part rfl (by simp) (.here projected ty)
  · split at got
    · next w t x hw ht _ =>
      cases ht
      cases got
      exact (prev.value hw).trans ((overlay_differs projected w x ty places).mono
        (fun _ => listed_named ok listed) (fun _ => listed_rooms listed))
    · exact prev y got

/-! ## Conditional writes and joins -/

/-- The extra places of a window while the table row has yet to put its
result there. Only a source with a location can have such an effect.
The reference's place is read in version coordinates. -/
def withWindow (src : RangeSource) (N : PlaceSet) (o : Owned) (q : Path) : PlaceSet :=
  fun s => N s ∨ (src.locs.isEmpty = false ∧ tagsTo (some o) q <+: s)

theorem window_closed {N : PlaceSet} (closed : ∀ r s, N r → N (r ++ s)) (src : RangeSource) (o : Owned) (q : Path) :
    ∀ s t, withWindow src N o q s → withWindow src N o q (s ++ t) :=
  fun s t h => h.imp (closed _ _) fun pre => ⟨pre.1, pre.2.trans (List.prefix_append s t)⟩

/-- An effect can cover a whole window where a row changes only part of
it. Until the row supplies that window, the content can differ anywhere
in it. If the condition of no outstanding target holds, even that extra
change is absent. -/
def Tracks (v : SValuation) (memo : List (String × Option Held)) (N R : PlaceSet) (o : Owned) :
    Differing → Option Held → Prop
  | .listed, result => AtPlaces N R o result
  | .window src _ due, result =>
    (∀ p ks q, contentIn memo src.ref = some (.ref p ks) →
      src.versionPath (v.place src.root) (src.projection.bind (contentIn memo)) p = some q →
        AtPlaces (withWindow src N o q) R o result) ∧
    (∀ l, due = some l → (∀ pair ∈ l, (v.holds pair.1 && choiceHolds memo pair.2) = false) →
      AtPlaces N R o result)

variable {N R : PlaceSet} {known : String → Option Differing} {d : Differing}
  {r : String} {projection : Option String}

theorem tracks_window_key {a b : RangeSource} {before due result}
    (same : a.windowKey = b.windowKey)
    (h : Tracks v memo N R o (.window a before due) result) :
    Tracks v memo N R o (.window b before due) result := by
  simp only [RangeSource.windowKey, Prod.mk.injEq] at same
  have windows : ∀ q, withWindow a N o q = withWindow b N o q := by
    intro q
    funext s
    simp only [withWindow, same.2.2.2]
  simp only [Tracks, windows, RangeSource.versionPath, same.1, same.2.1, same.2.2.1] at h
  exact h

theorem tracks_listed {result : Option Held} (h : AtPlaces N R o result) (d : Differing) :
    Tracks v memo N R o d result := by
  cases d with
  | listed => exact h
  | window =>
    refine ⟨fun _ _ _ _ _ y got => ?_, fun _ _ _ => h⟩
    exact (h y got).mono (fun _ n => .inl n) (fun _ u => .inl u)

/-- Only the arm the valuation takes needs to supply a content. A pending
window in that arm remains pending under the arm's condition. -/
theorem cond_tracks {c : Cond} {choice : Option TargetChoice} {yes no : String}
    (prev : ∀ x e, known x = some e → Tracks v memo N R o e (contentIn memo x))
    (checked : (Ver.cond c choice yes no).differing σ r projection cs known = some d) :
    Tracks v memo N R o d (nodeContent σ v memo types ⟨name, .ver (.cond c choice yes no), ty⟩) := by
  simp only [Ver.differing] at checked
  simp only [nodeContent]
  split at checked
  · next left right =>
    cases checked
    split
    · exact prev _ _ left
    · exact prev _ _ right
  · next src before left right =>
    cases checked
    split
    · next active =>
      refine ⟨(prev _ _ left).1, ?_⟩
      rintro l eq off
      cases eq
      have bad := off _ List.mem_cons_self
      exact absurd active (Bool.eq_false_iff.1 bad)
    · exact tracks_listed (prev _ _ right) _
  · next src before src' before' due left right =>
    split at checked
    · next eq =>
      obtain ⟨key, rfl⟩ := eq
      have other := tracks_window_key key (prev _ _ right)
      cases checked
      split
      · next active =>
        refine ⟨(prev _ _ left).1, ?_⟩
        rintro l eq off
        cases eq
        exact absurd active (Bool.eq_false_iff.1 (off _ List.mem_cons_self))
      · refine ⟨other.1, ?_⟩
        rintro l eq off
        cases eq
        exact (prev _ _ right).2 due rfl fun pair mem => off pair (List.mem_cons_of_mem _ mem)
    · cases checked
  · cases checked

theorem joined_differs {j : String} {ins : List String}
    (prev : ∀ x ∈ ins, AtPlaces N R o (contentIn memo x)) :
    AtPlaces N R o (nodeContent σ v memo types ⟨name, .ver (.joined j ins), ty⟩) := by
  intro y got
  simp only [nodeContent] at got
  cases taken : v.took j with
  | none => rw [taken] at got; cases got
  | some i =>
    simp only [taken] at got
    cases which : ins[i]? with
    | none => rw [which] at got; cases got
    | some x =>
      rw [which] at got
      exact prev x (List.mem_of_getElem? which) y got

/-! ## The effect of one entry of a call's row -/

/-- The row selects each place in `w`, the version before the call. Its
parts are taken one at a time in the version that earlier writes left. -/
theorem takeParts_differs {w post : Owned} (closed : ∀ r s, N r → N (r ++ s))
    (before : DiffersAt N R o w) (f : Place → Option Path) :
    ∀ (ps : List Place) {a y : Owned}, DiffersAt N R o a →
      (∀ z ∈ ps, ∀ q, f z = some q → w.unmapped q = true → N (tagsTo (some o) q)) →
      ps.foldlM (fun (acc : Owned) z => (f z).map (takeShared post acc)) a = some y →
      DiffersAt N R o y
  | [], a, y, prior, _, got => by
    obtain rfl : a = y := Option.some.inj got
    exact prior
  | z :: ps, a, y, prior, listed, got => by
    have step : ((f z).map (takeShared post a)).bind
        (fun b => ps.foldlM (fun (acc : Owned) p => (f p).map (takeShared post acc)) b) = some y := got
    obtain ⟨b, hb, tail⟩ := Option.bind_eq_some_iff.1 step
    obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 hb
    refine takeParts_differs closed before f ps (prior.takeShared ?_)
      (fun p mem => listed p (List.mem_cons_of_mem _ mem)) tail
    intro clear
    apply Classical.byContradiction
    intro out
    have plain := DiffersAt.unmapped_before closed before prior out clear
    exact out (listed z List.mem_cons_self q hq plain)

/-- An owned result of an effect comes from applying the selected parts to
the old version. The comparison only needs the places of the entry where
those selections succeeded. -/
theorem region_differs {src : RangeSource} {before : String} {row : RowRegion}
    (closed : ∀ r s, N r → N (r ++ s)) (typed : types before = some ty)
    (start : AtPlaces N R o (contentIn memo before)) (prior : AtPlaces N R o (contentIn memo old))
    (listed : ∀ (h : Held) (arr : σ.Ty) (w sel : Owned) (idx : String → Option Int) (ps : List Place),
      contentValue memo before = some w → contentIn memo src.ref = some h →
      (types src.ref).bind σ.referent = some arr →
      src.within σ (v.place src.root) (src.projection.bind (contentIn memo)) (some h)
        (types src.ref) (some ty) (some w) = true →
      src.selected (v.place src.root) (src.projection.bind (contentIn memo)) h w = some sel →
      row.places σ idx arr h (some sel) = some ps →
      ∀ z ∈ ps, ∀ q, src.versionPath (v.place src.root) (src.projection.bind (contentIn memo)) z = some q →
        w.unmapped q = true → N (tagsTo (some o) q)) :
    AtPlaces N R o (nodeContent σ v memo types ⟨name, .ver (.region old before src row), ty⟩) := by
  intro y got
  simp only [nodeContent, typed] at got
  split at got
  case isFalse => cases got
  next within =>
    obtain ⟨h, arr, w, sel, ps, cap, ref, hw, selected, places⟩ := CallWrites.applyRegion_some got
    rw [cap, hw] at within
    rw [CallWrites.applyRegion_eq (args := row.positions.map fun x => (x, contentIndex memo x))
      _ _ cap ref hw selected places] at got
    cases inp : ownedOf (v.own name) with
    | none =>
      rw [inp] at got
      have eq : v.own name = some (.owned y) := got
      rw [eq] at inp
      cases inp
    | some post =>
      rw [inp] at got
      obtain ⟨out, fold, eq⟩ := Option.map_eq_some_iff.1 got
      cases eq
      obtain ⟨a, ha, fold⟩ := Option.bind_eq_some_iff.1 fold
      exact takeParts_differs closed (start.value hw) _ ps (prior.value ha)
        (listed h arr w sel _ ps hw cap ref within selected places) fold

/-- Where the locations name the whole change, the row gives another
listed version. -/
theorem listed_region (laws : StateLaws σ) {src : RangeSource} {before : String} {row : RowRegion}
    (ok : cs.any ChangedPlace.everyValue = false) (some_ : src.locs.isEmpty = false)
    (listed : (src.changes row).any (placesListed cs) = true)
    (apart : ApartIn (src.projection.bind (contentIn memo))) (typed : types before = some ty)
    (start : AtPlaces (namedAt σ cs src.projection.isSome ty) (roomsAt σ cs src.projection.isSome ty) o
      (contentIn memo before))
    (prior : AtPlaces (namedAt σ cs src.projection.isSome ty) (roomsAt σ cs src.projection.isSome ty) o
      (contentIn memo old)) :
    AtPlaces (namedAt σ cs src.projection.isSome ty) (roomsAt σ cs src.projection.isSome ty) o
      (nodeContent σ v memo types ⟨name, .ver (.region old before src row), ty⟩) := by
  obtain ⟨places, changes, includes⟩ := CallWrites.any_some listed
  refine region_differs (named_closed _ _ _) typed start prior ?_
  intro h arr w sel idx ps hw _ ref within selected at_ z mem q hq plain
  have named := listed_named ok includes (row_named laws apart within some_ changes ref selected at_ mem hq plain)
  exact (named_back (named_closed _ _ _) (start.value hw) named).elim id id

/-- For an entry whose window the table row will supply, the check keeps
the path to the window as an extra permitted change. -/
theorem window_region {src : RangeSource} {before : String} {row : RowRegion}
    (locs : src.locs.isEmpty = false) (closed : ∀ r s, N r → N (r ++ s)) (apart : ApartIn (src.projection.bind (contentIn memo)))
    (typed : types before = some ty) (start : AtPlaces N R o (contentIn memo before))
    (prior : Tracks v memo N R o (.window src before none) (contentIn memo old)) :
    Tracks v memo N R o (.window src before none)
      (nodeContent σ v memo types ⟨name, .ver (.region old before src row), ty⟩) := by
  refine ⟨fun p ks q cap hq => ?_, fun _ eq => nomatch eq⟩
  have more := window_closed closed src o q
  have begins := (tracks_listed (v := v) (memo := memo) start (.window src before none)).1 p ks q cap hq
  refine region_differs more typed begins (prior.1 p ks q cap hq) ?_
  intro h arr w sel idx ps _ held _ _ _ places z mem path at_ _
  obtain rfl : h = .ref p ks := Option.some.inj (held.symm.trans cap)
  obtain ⟨part, _, _, place⟩ := places_part places mem
  have eq : (⟨p.root, p.path ++ part.path⟩ : Place) = z := Option.some.inj place
  rw [← eq, versionPath_append apart hq] at at_
  obtain rfl := Option.some.inj at_
  rw [tagsTo_append]
  exact .inr ⟨locs, List.prefix_append _ _⟩

end HeaderPlaces
end StateProof
end Kernel
