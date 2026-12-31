module

public import Whitefoot.DescribeProof.Expressions.ObservedMeasures
public import Whitefoot.DescribeProof.Forms.MovedRead
public import Whitefoot.DescribeProof.ReferencesSelect.WalksKept
public import Whitefoot.StateProof.Selections
public import Whitefoot.StateProof.Writes

/-!
# What a version holds where a reference leads (part L8, #2181)

A read through a reference takes, for the reference's one selected target, the
version the target's root holds now. `target_content` is that this version has
along the path what the store holds at the place the reference and the path
lead to, where the reference resolves in the store (`targetAt`) and the read is
one the version answers (`State.refReadAt`). `target_held` says it also of a read that
only a measure's contract answers, whose version has the measure alone.
-/

@[expose] public section


namespace Kernel

namespace FormsProof

open StateProof StateProof.Growing StateProof.ValueActs StateProof.Extend StateProof.Bounds

variable {σ : StateSetting}

/-! ## A path after a path -/

/-- A walk along one path and then another from the value found there is a walk
along both. -/
theorem walk_join {idx : String → Option Int} : ∀ {a : SPath} {w c : Owned} {ty t1 t2 : σ.Ty} {q1 q2 : Path} {b : SPath},
    walkPath σ idx w ty a = some (q1, t1) → w.at? q1 = some c → walkPath σ idx c t1 b = some (q2, t2) →
      walkPath σ idx w ty (a ++ b) = some (q1 ++ q2, t2)
  | [], w, c, ty, t1, t2, q1, q2, b, first, found, second => by
    simp only [walkPath, Option.some.injEq, Prod.mk.injEq] at first
    obtain ⟨rfl, rfl⟩ := first
    simp only [Owned.at?, Option.some.injEq] at found
    subst found
    exact second
  | s :: a, w, c, ty, t1, t2, q1, q2, b, first, found, second => by
    rw [DescribeProof.ReferencesSelect.walk_cons] at first
    rw [List.cons_append, DescribeProof.ReferencesSelect.walk_cons]
    obtain ⟨⟨p, el⟩, step, first⟩ := Option.bind_eq_some_iff.1 first
    rw [step, Option.bind_some]
    dsimp only at first ⊢
    cases part : w.at? p with
    | none =>
      rw [part] at first
      dsimp only at first
      split at first
      · cases first
        rw [part] at found
        cases found
      · cases first
    | some w1 =>
      rw [part] at first
      obtain ⟨⟨r, t⟩, walk, same⟩ := Option.map_eq_some_iff.1 first
      cases same
      rw [rel_at?_append, part] at found
      dsimp only
      rw [walk_join walk found second, Option.map_some, List.append_assoc]

/-- A walk in what the store holds at a place selects the place it ends at. -/
theorem selected_of_walk {S : Store} {idx : String → Option Int} {ty t : σ.Ty} {p : Place} {ks : List Place}
    {path : SPath} {W : Owned} {r : Path} (held : ownedAt S p = some W) (walk : walkPath σ idx W ty path = some (r, t)) :
    selectedPlace σ S idx ty (.ref p ks) path = some ⟨p.root, p.path ++ r⟩ := by
  unfold selectedPlace
  cases path with
  | nil =>
    simp only [walkPath, Option.some.injEq, Prod.mk.injEq] at walk
    obtain ⟨rfl, _⟩ := walk
    simp
  | cons s rest => simp [held, walk]

/-- What a path selects from the place another path selected, both together
select. -/
theorem selected_join {S : Store} {idx : String → Option Int} {base ty : σ.Ty} {h : Held} {a b : SPath} {p q : Place}
    {ks : List Place} {u : Owned} (first : selectedPlace σ S idx base h a = some p) (leads : pathTy σ base a = some ty)
    (second : selectedPlace σ S idx ty (.ref p ks) b = some q) (held : ownedAt S q = some u) :
    selectedPlace σ S idx base h (a ++ b) = some q := by
  obtain ⟨W, r, t, whole, rfl, walk, part⟩ := selected_ref second held
  cases h with
  | owned _ => simp [selectedPlace] at first
  | ref p0 ks0 =>
    obtain ⟨W0, r0, t0, whole0, rfl, walk0, part0⟩ := selected_ref first whole
    have same := Writes.walk_type walk0
    rw [leads] at same
    cases same
    have both := selected_of_walk (ks := ks0) whole0 (walk_join walk0 part0 walk)
    rw [both]
    simp only [List.append_assoc]
  | range b0 es ks0 =>
    obtain ⟨x, rest, z, el, q0, c, r0, t0, rfl, index, low, element, at_, whole0, walk0, part0, rfl⟩ :=
      selected_range first whole
    have same := Writes.walk_type walk0
    have inner : pathTy σ el rest = some ty := by
      have := leads
      simp only [pathTy, element, Option.bind_some] at this
      exact this
    rw [inner] at same
    cases same
    have both := selected_of_walk (ks := []) whole0 (walk_join walk0 part0 walk)
    have under : ∀ (tail : SPath) (e : Place), selectedPlace σ S idx el (.ref q0 []) tail = some e →
        selectedPlace σ S idx base (.range b0 es ks0) (.index x :: tail) = some e := by
      intro tail e eq
      simpa [selectedPlace, index, low, guard, element, derefStep, at_] using eq
    rw [List.cons_append, under _ _ both]
    simp only [List.append_assoc]

/-! ## What an address names -/

/-- Where a version holds, at the place each target of a capture has in it, what
the store holds there, it holds along an address what the store holds at the
address. -/
theorem address_held {src : RangeSource} {S : Store} {idx : String → Option Int} {base : Option Place}
    {parent capture : Option Held} {ty : Option σ.Ty} {V u : Owned} {path : SPath} {q : Place} {k : Path}
    (address : src.address σ idx base parent capture ty (some V) path = some (q, k)) (held : ownedAt S q = some u)
    (keeps : ∀ h e, capture = some h → ((∃ ks, h = .ref e ks) ∨ ∃ b es ks, h = .range b es ks ∧ e ∈ es) →
      ∀ w k0, ownedAt S e = some w → src.versionPath base parent e = some k0 → V.at? k0 = some w) :
    V.at? k = some u := by
  have below : ∀ (e : Place) (k0 r : Path) (el t : σ.Ty) (rest : SPath) (child : Owned) (h : Held), capture = some h →
      ((∃ ks, h = .ref e ks) ∨ ∃ b es ks, h = .range b es ks ∧ e ∈ es) → src.versionPath base parent e = some k0 →
      V.at? k0 = some child → walkPath σ idx child el rest = some (r, t) → q = ⟨e.root, e.path ++ r⟩ →
      V.at? (k0 ++ r) = some u := by
    intro e k0 r el t rest child h is_ among at_ part walk same
    subst same
    rw [ownedAt_suffix] at held
    obtain ⟨w, whole, inner⟩ := Option.bind_eq_some_iff.1 held
    have eq := keeps h e is_ among w k0 whole at_
    rw [rel_at?_append, eq]
    exact inner
  unfold RangeSource.address at address
  split at address
  · next p ks =>
    unfold RangeSource.placeAddress at address
    obtain ⟨k0, at_, address⟩ := Option.bind_eq_some_iff.1 address
    obtain ⟨el, _, address⟩ := Option.bind_eq_some_iff.1 address
    obtain ⟨w, is_, address⟩ := Option.bind_eq_some_iff.1 address
    cases is_
    split at address
    · obtain ⟨_, _, address⟩ := Option.bind_eq_some_iff.1 address
      have ends := Prod.mk.inj (Option.some.inj address)
      rw [← ends.1] at held
      rw [← ends.2]
      exact keeps _ p rfl (.inl ⟨ks, rfl⟩) u k0 held at_
    · obtain ⟨child, part, address⟩ := Option.bind_eq_some_iff.1 address
      obtain ⟨⟨tail, t⟩, walk, address⟩ := Option.bind_eq_some_iff.1 address
      have ends := Prod.mk.inj (Option.some.inj address)
      rw [← ends.2]
      exact below p k0 tail el t path child _ rfl (.inl ⟨ks, rfl⟩) at_ part walk ends.1.symm
  · unfold RangeSource.elementAddress at address
    split at address
    · next x rest =>
      obtain ⟨z, _, address⟩ := Option.bind_eq_some_iff.1 address
      obtain ⟨_, _, address⟩ := Option.bind_eq_some_iff.1 address
      obtain ⟨h, is_, address⟩ := Option.bind_eq_some_iff.1 address
      split at address
      · next p step =>
        have among : ∃ b es ks, h = .range b es ks ∧ p ∈ es := by
          cases h with
          | owned _ => cases step
          | ref _ _ => cases step
          | range b es ks =>
            obtain ⟨e, at_, same⟩ := Option.map_eq_some_iff.1 (show (es[z.toNat]?).map Sum.inl = some (.inl p) from step)
            cases same
            exact ⟨b, es, ks, rfl, List.mem_of_getElem? at_⟩
        obtain ⟨k0, at_, address⟩ := Option.bind_eq_some_iff.1 address
        obtain ⟨el, _, address⟩ := Option.bind_eq_some_iff.1 address
        obtain ⟨w, same, address⟩ := Option.bind_eq_some_iff.1 address
        cases same
        split at address
        · obtain ⟨_, _, address⟩ := Option.bind_eq_some_iff.1 address
          have ends := Prod.mk.inj (Option.some.inj address)
          rw [← ends.1] at held
          rw [← ends.2]
          exact keeps _ p is_ (.inr among) u k0 held at_
        · obtain ⟨child, part, address⟩ := Option.bind_eq_some_iff.1 address
          obtain ⟨⟨tail, t⟩, walk, address⟩ := Option.bind_eq_some_iff.1 address
          have ends := Prod.mk.inj (Option.some.inj address)
          rw [← ends.2]
          exact below p k0 tail el t rest child h is_ (.inr among) at_ part walk ends.1.symm
      · cases address
    · cases address

/-- An address is one of a version that has a content. -/
theorem address_version {src : RangeSource} {idx : String → Option Int} {base : Option Place}
    {parent capture : Option Held} {ty : Option σ.Ty} {version : Option Owned} {path : SPath} {r : Place × Path}
    (address : src.address σ idx base parent capture ty version path = some r) : ∃ V, version = some V := by
  unfold RangeSource.address at address
  split at address
  · unfold RangeSource.placeAddress at address
    obtain ⟨_, _, address⟩ := Option.bind_eq_some_iff.1 address
    obtain ⟨_, _, address⟩ := Option.bind_eq_some_iff.1 address
    obtain ⟨V, is_, _⟩ := Option.bind_eq_some_iff.1 address
    exact ⟨V, is_⟩
  · unfold RangeSource.elementAddress at address
    split at address
    · obtain ⟨_, _, address⟩ := Option.bind_eq_some_iff.1 address
      obtain ⟨_, _, address⟩ := Option.bind_eq_some_iff.1 address
      obtain ⟨_, _, address⟩ := Option.bind_eq_some_iff.1 address
      split at address
      · obtain ⟨_, _, address⟩ := Option.bind_eq_some_iff.1 address
        obtain ⟨_, _, address⟩ := Option.bind_eq_some_iff.1 address
        obtain ⟨V, is_, _⟩ := Option.bind_eq_some_iff.1 address
        exact ⟨V, is_⟩
      · cases address
    · cases address

/-! ## What a target's version holds -/

/-- The version of a range parameter's referent lists the elements the
parameter captured, so an offset of the run is the slot of that number. A version of
selected entries is read through the capture instead (`State.plainSource`). -/
def RunsListed (σ : StateSetting) (st : State σ) : Prop :=
  ∀ root ref ver ty, st.projectionOf root = some ref → st.rootVer root = some ver → st.tyOf ver = some ty →
    σ.entryElement ty = none → ∀ (V : Owned) (z : Int), 0 ≤ z → z.toNat < V.partCount →
      (σ.slot ty V z).map (σ.toRelSetting.slotPath ty) = some [z.toNat]

/-- A path through a reference leads where the path from what the reference holds does. -/
theorem selected_through {st : State σ} {v : SValuation} {S : Store} {ref : String} {t : RefTarget} {path : SPath}
    {q : Place} {h : Held} {rty : σ.Ty} (held : contentIn (evalAll σ v st) (st.canon ref) = some h)
    (refers : (st.tyOf (st.canon ref)).bind σ.referent = some rty)
    (place : throughPlace σ st v S ref t path = some q) :
    selectedPlace σ S (contentIndex (evalAll σ v st)) rty h (path.canonical st.canon) = some q := by
  unfold throughPlace at place
  obtain ⟨_, _, place⟩ := Option.bind_eq_some_iff.1 place
  obtain ⟨h', is_, place⟩ := Option.bind_eq_some_iff.1 place
  rw [held] at is_
  cases is_
  obtain ⟨ty', is_, place⟩ := Option.bind_eq_some_iff.1 place
  rw [refers] at is_
  cases is_
  obtain ⟨p1, selected, place⟩ := Option.bind_eq_some_iff.1 place
  have last : p1 = q := by
    dsimp only at place
    split at place
    all_goals
      obtain ⟨_, _, place⟩ := Option.bind_eq_some_iff.1 place
      obtain ⟨_, _, place⟩ := Option.bind_eq_some_iff.1 place
      obtain ⟨_, _, place⟩ := Option.bind_eq_some_iff.1 place
      exact Option.some.inj place
  rw [← last]
  exact selected

/-- What an address below a reference starts from is the same by the reference's own name. -/
theorem source_canon {st : State σ} (well : st.WellFormed = true) {v : SValuation} {ref : String} {h : Held}
    {root : String} {c : Capture} (held : contentIn (evalAll σ v st) (st.canon ref) = some h) :
    st.rangeSource root (c.source (st.canon ref)) = st.rangeSource root (c.source ref) := by
  have refHas : st.has (st.canon ref) = true := by
    obtain ⟨n, mem, name⟩ := node_of_content held
    rw [← name]
    exact has_of_mem mem
  cases c <;> simp only [Capture.source, State.rangeSource, canon_of_has well refHas]

/-- The version of a target that is not a plain place, at the address of what the store holds
below the reference, holds the same, where the version may be read along the target's path. -/
theorem saved_held (laws : StateLaws σ) {st : State σ} (well : st.WellFormed = true) {a : ArrivalAt σ}
    {v : SValuation} (covers : CoversUnder σ st a v) {ref : String} {t : RefTarget} {path : SPath} {q : Place}
    {k : Path} {u : Owned} {h : Held} {rty : σ.Ty} (operands : ∀ y ∈ t.path.subscripts ++ t.operands, st.has y = true)
    (held : contentIn (evalAll σ v st) (st.canon ref) = some h) (resolves : targetAt σ st v a.store t h rty = true)
    (other : t.capture ≠ .plain) (ordinary : t.entriesLength = false) (known : st.versionRead t.root t.path = true) (owned : ownedAt a.store q = some u)
    (address : (st.rangeSource t.root (t.capture.source ref)).address σ (contentIndex (evalAll σ v st)) (v.place t.root)
      ((st.projectionOf t.root).bind (contentIn (evalAll σ v st)))
      (contentIn (evalAll σ v st) (st.canon (t.capture.source ref))) (st.tyOf (st.canon (t.capture.source ref)))
      ((st.rootVer t.root).bind (contentValue (evalAll σ v st))) path = some (q, k)) :
    ∃ V, (st.rootVer t.root).bind (contentValue (evalAll σ v st)) = some V ∧ V.at? k = some u := by
  obtain ⟨p, ver, baseTy, here, at_, _, typed, source⟩ := sourceAt_of_targetAt (v' := v) (memo := evalAll σ v st)
    (tyOf := st.tyOf) resolves (fun _ _ => rfl) (fun _ _ => ⟨rfl, rfl⟩) (fun _ _ => rfl) rfl
  obtain ⟨p', there, agrees⟩ := covers.2.2.2.1 (t.root, ver) (StateProof.mem_of_lookup _ at_)
  dsimp only at there agrees
  have same : p' = p := by
    rw [covers.2.1, there] at here
    exact Option.some.inj here
  subst same
  have holds := versionOf_of_agreement laws agrees
  have fixed : ∀ y ∈ t.path.subscripts, st.canon y = y ∧ st.node? y = st.node? y := fun y inside =>
    ⟨canon_of_has well (operands y (List.mem_append_left _ inside)), rfl⟩
  have source_ : (st.rangeSource t.root (t.capture.source ref)) =
      ⟨t.root, st.canon (t.capture.source ref), st.projectionOf t.root, []⟩ := rfl
  rw [source_] at address
  rw [at_, Option.bind_some] at address ⊢
  obtain ⟨V, value⟩ := address_version address
  rw [value] at address
  refine ⟨V, value, ?_⟩
  have refersBase : ∀ c, st.projectionOf t.root = some c → (st.tyOf c).bind σ.referent = some baseTy := fun c projection =>
    (formal_base laws well agrees projection typed).2
  refine address_held address owned fun g e is_ among w k0 whole path0 => ?_
  have run : ∀ (target : σ.Ty) (b : Place) (es : List Place),
      RunAt (evalAll σ v st) a.store (st.projectionOf t.root) p' baseTy target t b es → e ∈ es → V.at? k0 = some w := by
    intro target b es run mem
    obtain ⟨V', value', each⟩ := run_held (t := st) well holds typed rfl (.inr known) fixed refersBase run
      (st.canon (t.capture.source ref))
    rw [value] at value'
    cases value'
    obtain ⟨k1, path1, content, _⟩ := each e mem
    rw [here, path1] at path0
    cases path0
    rw [content]
    exact whole
  have below : PlaceBelow (evalAll σ v st) a.store (st.projectionOf t.root) p' baseTy t e → V.at? k0 = some w := by
    rintro ⟨parent, isParent, ⟨q0, known0, cover⟩, inside⟩
    obtain ⟨V', k1, value', path1, content⟩ := saved_place (t := st) (ref := st.canon (t.capture.source ref)) well holds
      typed rfl (.inr known) fixed refersBase isParent known0 cover (inside _) whole
    rw [value] at value'
    cases value'
    rw [here, path1] at path0
    cases path0
    exact content
  cases h with
  | owned _ => exact source.elim
  | range b es ks =>
    have isSource : t.capture.source ref = ref := by
      have isRun := source.1
      cases capture : t.capture <;> first
        | rfl
        | (rw [capture] at isRun; simp [Capture.isRun, Capture.mode?] at isRun)
    rw [isSource, held] at is_
    cases is_
    rcases among with ⟨_, same⟩ | ⟨_, _, _, same, mem⟩
    · cases same
    · cases same
      exact run _ _ _ source.2 mem
  | ref q0 ks =>
    rcases source with ⟨plain, _⟩ | ⟨saved, _, _, below'⟩ | ⟨number, _⟩ |
      ⟨par, below_, g', ty', capture, _, content, _, _, _, either⟩
    · exact absurd plain other
    · have isSource : t.capture.source ref = ref := by
        cases capture : t.capture <;> first
          | rfl
          | (rw [capture] at saved; simp [Capture.isSaved] at saved)
      rw [isSource, held] at is_
      cases is_
      rcases among with ⟨_, same⟩ | ⟨_, _, _, same, _⟩
      · cases same
        exact below below'
      · cases same
    · rw [ordinary] at number; cases number
    · have isSource : t.capture.source ref = par := by rw [capture]; rfl
      have parHas : st.has par = true := operands par (List.mem_append_right _ (by
        unfold RefTarget.operands Capture.operands
        rw [capture]
        simp [Capture.parent?]))
      rw [isSource, canon_of_has well parHas, content] at is_
      cases is_
      rcases either with ⟨b, es, ks', same, run', _⟩ | ⟨q', ks', same, below'⟩
      · subst same
        rcases among with ⟨_, same⟩ | ⟨_, _, _, same, mem⟩
        · cases same
        · cases same
          exact run _ _ _ run' mem
      · subst same
        rcases among with ⟨_, same⟩ | ⟨_, _, _, same, _⟩
        · cases same
          exact below below'
        · cases same

/-- A read below a target that names one place walks the version by its type where the
version has no source of its own. -/
theorem walked_content {st : State σ} {v : SValuation} {memo : List (String × Option Held)} {t : RefTarget}
    {ver origin : String} {path : SPath} {x : Held} (no : st.plainSource t.root ver = none)
    (whole : readContent σ memo st.tyOf ver path = some x) :
    RefRead.content { target := t, version := ver, path, origin, source := st.plainSource t.root ver }
      σ v memo st.tyOf = some x := by
  unfold RefRead.content
  simp only [no]
  exact whole

/-- One of an `Entries` parameter's version reads it at the offset of the parameter's capture. -/
theorem entry_content {st : State σ} {v : SValuation} {memo : List (String × Option Held)} {t : RefTarget}
    {ver origin c : String} {path : SPath} {V x : Owned} {q : Place} {k : Path} {ty el : σ.Ty} {parent : Held}
    (projection : st.projectionOf t.root = some c) (typed : st.tyOf ver = some ty) (view : σ.entryElement ty = some el)
    (canon : st.canon c = c) (captured : contentIn memo c = some parent) (value : contentValue memo ver = some V)
    (address : (⟨t.root, c, some c, []⟩ : RangeSource).address σ (contentIndex memo) (v.place t.root) (some parent)
      (some parent) (st.tyOf c) (some V) path = some (q, k)) (part : V.at? k = some x) :
    RefRead.content { target := t, version := ver, path, origin, source := st.plainSource t.root ver }
      σ v memo st.tyOf = some (.owned x) := by
  have source : st.plainSource t.root ver = some ⟨t.root, c, some c, []⟩ := by
    unfold State.plainSource
    rw [projection]
    show (st.tyOf ver).bind (fun ty => (guard ((σ.entryElement ty).isSome = true) : Option Unit).bind fun _ =>
      some (st.rangeSource t.root c)) = _
    rw [typed]
    show (guard ((σ.entryElement ty).isSome = true) : Option Unit).bind (fun _ => some (st.rangeSource t.root c)) = _
    rw [view]
    show some (st.rangeSource t.root c) = _
    unfold State.rangeSource
    rw [canon, projection]
  unfold RefRead.content
  simp only [source]
  unfold RangeSource.read
  simp only [value, captured, Option.bind_eq_bind, Option.bind_some, address, part, Option.map_some]

/-- What the version a read through a reference takes holds along the read's path: what
the store holds at the place the reference and the path lead to, or, where the read is
of a measure and the state knows that alone, a value with that measure. -/
theorem target_held (laws : StateLaws σ) {st : State σ} (well : st.WellFormed = true) (runs : RunsListed σ st)
    {a : ArrivalAt σ} {v : SValuation} (covers : CoversUnder σ st a v) {ref : String} {t : RefTarget} {path : SPath}
    {q : Place} {u : Owned} {h : Held} {rty ty : σ.Ty} {m : Option String}
    (operands : ∀ y ∈ t.path.subscripts ++ t.operands, st.has y = true)
    (held : contentIn (evalAll σ v st) (st.canon ref) = some h)
    (refers : (st.tyOf (st.canon ref)).bind σ.referent = some rty) (resolves : targetAt σ st v a.store t h rty = true)
    (place : throughPlace σ st v a.store ref t path = some q) (got : a.store.get? q = some (.owned u))
    (measured : ∀ k, m = some k → VersionTyped st v t.root ∧ ∃ z, σ.measure ty k u = some z)
    {origin : String} {r : RefRead} {c : Cond} (read : st.refReadAt ty ref (path.canonical st.canon) origin { t with cond := c } m = some r) :
    ∃ x, r.content σ v (evalAll σ v st) st.tyOf = some (.owned x) ∧
      (x = u ∨ σ.typed x ty = true ∧ ∃ k, m = some k ∧ σ.measure ty k x = σ.measure ty k u) := by
  have owned : ownedAt a.store q = some u := by
    unfold ownedAt
    rw [got]
  obtain ⟨p, ver, baseTy, here, at_, _, typed, source⟩ := sourceAt_of_targetAt (v' := v) (memo := evalAll σ v st)
    (tyOf := st.tyOf) resolves (fun _ _ => rfl) (fun _ _ => ⟨rfl, rfl⟩) (fun _ _ => rfl) rfl
  have selected : selectedPlace σ a.store (contentIndex (evalAll σ v st)) rty h (path.canonical st.canon) = some q :=
    selected_through held refers place
  have agreement := covers.2.2.2.1 (t.root, ver) (StateProof.mem_of_lookup _ at_)
  obtain ⟨p', there, agrees⟩ := agreement
  dsimp only at there agrees
  have same : p' = p := by
    rw [covers.2.1, there] at here
    exact Option.some.inj here
  subst same
  have holds := versionOf_of_agreement laws agrees
  have fixed : ∀ y ∈ t.path.subscripts, st.canon y = y ∧ st.node? y = st.node? y := fun y inside =>
    ⟨canon_of_has well (operands y (List.mem_append_left _ inside)), rfl⟩
  dsimp only [State.refReadAt] at read
  obtain ⟨ver', is_, read⟩ := Option.bind_eq_some_iff.1 read
  rw [at_] at is_
  cases is_
  split at read
  · next plain =>
    have plain : t.capture = .plain := by simpa using plain
    obtain ⟨_, _, read⟩ := Option.bind_eq_some_iff.1 read
    obtain ⟨_, checks, read⟩ := Option.bind_eq_some_iff.1 read
    obtain ⟨last, lastType, read⟩ := Option.bind_eq_some_iff.1 read
    obtain ⟨_, sameLast, read⟩ := Option.bind_eq_some_iff.1 read
    cases Option.some.inj read
    have pathType : pathTy σ baseTy (t.path ++ path.canonical st.canon) = some ty := by
      rw [typed, Option.bind_some] at lastType
      rw [← laws.same_ty _ _ (of_guard_some sameLast)]
      exact lastType
    have checks := of_guard_some checks
    simp only [Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true] at checks
    obtain ⟨⟨_, values⟩, known⟩ := checks
    have fixed' : ∀ y ∈ SPath.subscripts (t.path ++ path.canonical st.canon), st.canon y = y ∧ st.node? y = st.node? y :=
      fun y inside => ⟨canon_of_has well (StateProof.has_of_isVal (values y inside)), rfl⟩
    cases h with
    | owned _ => exact source.elim
    | range _ _ _ =>
      have run := source.1
      rw [plain] at run
      simp [Capture.isRun, Capture.mode?] at run
    | ref q0 ks =>
      rcases source with ⟨_, ⟨ty', leads, sameTy⟩, parent, isParent, first⟩ | ⟨saved, _⟩ | ⟨_, notPlain, _⟩ | ⟨_, _, _, _, element, _⟩
      rotate_left
      · rw [plain] at saved
        simp [Capture.isSaved] at saved
      · exact absurd plain notPlain
      · rw [plain] at element
        cases element
      have eq := laws.same_ty _ _ sameTy
      subst eq
      have whole := selected_join first leads selected owned
      cases projection : st.projectionOf t.root with
      | none =>
        rw [projection] at isParent
        cases Option.some.inj isParent
        obtain ⟨V, k, x, t', value, walk, part, alike⟩ : ∃ V k x t', contentValue (evalAll σ v st) ver = some V ∧
            walkPath σ (contentIndex (evalAll σ v st)) V baseTy (t.path ++ path.canonical st.canon) = some (k, t') ∧
            V.at? k = some x ∧
            (x = u ∨ σ.typed x ty = true ∧ ∃ k, m = some k ∧ σ.measure ty k x = σ.measure ty k u) := by
          rcases known with known | known
          · obtain ⟨V, k, t', value, _, walk, part⟩ := version_at (t := st) well holds typed projection rfl (.inr known)
              fixed' whole owned
            exact ⟨V, k, u, t', value, walk, part, .inl rfl⟩
          · obtain ⟨k0, is_, known⟩ := (Option.any_eq_true _ _).1 known
            obtain ⟨based, z, size⟩ := measured k0 is_
            have based := based ver baseTy at_ typed
            rw [projection] at based
            obtain ⟨V, k, x, value, walk, part, fits, same⟩ := measure_version_at laws well holds typed based projection
              known (fun y inside => (fixed' y inside).1) whole owned pathType size
            exact ⟨V, k, x, ty, value, walk, part, .inr ⟨fits, k0, is_, same.trans size.symm⟩⟩
        have unsourced : st.plainSource t.root ver = none := by
          cases is_ : st.plainSource t.root ver with
          | none => rfl
          | some _ =>
            obtain ⟨_, _, other, _⟩ := plainSource_spec is_
            rw [projection] at other
            cases other
        exact ⟨x, walked_content unsourced (readContent_of value typed walk part), alike⟩
      | some c =>
        obtain ⟨d, formal, mode, rfl⟩ := projection_formal projection
        rw [projection] at isParent
        obtain ⟨_, refersBase⟩ := formal_base laws well agrees projection typed
        obtain ⟨V, k, x0, value, address, part, alike⟩ : ∃ V k x, contentValue (evalAll σ v st) ver = some V ∧
            (⟨t.root, d.capture, some d.capture, []⟩ : RangeSource).address σ (contentIndex (evalAll σ v st)) (v.place t.root)
              (some parent) (some parent) (st.tyOf d.capture) (some V) (t.path ++ path.canonical st.canon) =
                some (q, k) ∧ V.at? k = some x ∧
            (x = u ∨ σ.typed x ty = true ∧ ∃ k, m = some k ∧ σ.measure ty k x = σ.measure ty k u) := by
          rcases known with known | known
          · obtain ⟨V, k, value, address, part⟩ := version_slot (t := st) (ref := d.capture) (base := v.place t.root) well
              holds typed formal mode rfl (.inr known) fixed' isParent refersBase whole owned
            exact ⟨V, k, u, value, address, part, .inl rfl⟩
          · obtain ⟨k0, is_, known⟩ := (Option.any_eq_true _ _).1 known
            obtain ⟨based, z, size⟩ := measured k0 is_
            have based := based ver baseTy at_ typed
            rw [projection] at based
            obtain ⟨V, k, x, value, address, part, fits, same⟩ := measure_version_slot (at0 := v.place t.root) laws well
              holds typed based formal mode known (fun y inside => (fixed' y inside).1) isParent refersBase whole owned
              pathType size
            exact ⟨V, k, x, value, address, part, .inr ⟨fits, k0, is_, same.trans size.symm⟩⟩
        rcases entries : σ.entryElement baseTy with _ | _
        rotate_left
        · have captured : contentIn (evalAll σ v st) d.capture = some parent := isParent
          obtain ⟨n, mem, name⟩ := node_of_content captured
          have known : st.has d.capture = true := by
            rw [← name]
            exact has_of_mem mem
          exact ⟨x0, entry_content projection typed entries (canon_of_has well known) captured value address part, alike⟩
        obtain ⟨_, es, ks', el, V', captured, _, element, value', _⟩ := versionOf_projected holds formal mode typed
        rw [value] at value'
        cases value'
        have isParent : contentIn (evalAll σ v st) d.capture = some parent := isParent
        rw [captured] at isParent
        cases isParent
        obtain ⟨x, rest, z, q1, c, r', t', isPath, index, low, inRun, first, walk, inner, _⟩ :=
          address_slot (src := ⟨t.root, d.capture, some d.capture, []⟩) rfl (versionOf_apart holds formal captured) refersBase element address part
        have room : z.toNat < V.partCount := by
          have counted := holds
          unfold VersionOf at counted
          rw [formal] at counted
          obtain ⟨h1, ty1, is_, _, _, counted⟩ := counted
          rw [captured] at is_
          cases is_
          rw [ite_eq_right Bool.false_ne_true] at counted
          obtain ⟨V1, value1, count⟩ := counted.2.2.1 _ _ _ rfl
          rw [value] at value1
          cases value1
          rw [count]
          exact (List.getElem?_eq_some_iff.1 inRun).1
        have slot := runs t.root d.capture ver baseTy projection at_ typed entries V z low room
        obtain ⟨n, slot, slotPath⟩ := Option.map_eq_some_iff.1 slot
        have walk' : walkPath σ (contentIndex (evalAll σ v st)) V baseTy (t.path ++ path.canonical st.canon) =
            some ([z.toNat] ++ r', t') := by
          rw [isPath]
          simp only [walkPath, element, index, slot, slotPath, first, walk, Option.map_some]
        have unsourced : st.plainSource t.root ver = none := by
          cases is_ : st.plainSource t.root ver with
          | none => rfl
          | some _ =>
            obtain ⟨_, _, _, other, view, _⟩ := plainSource_spec is_
            rw [typed] at other
            cases other
            rw [entries] at view
            cases view
        refine ⟨x0, walked_content unsourced (readContent_of value typed walk' ?_), alike⟩
        rw [rel_at?_append, first]
        exact inner
  · next other =>
    have other : t.capture ≠ .plain := by simpa using other
    obtain ⟨_, checks, read⟩ := Option.bind_eq_some_iff.1 read
    cases Option.some.inj read
    have checks := of_guard_some checks
    simp only [Bool.and_eq_true, List.all_eq_true] at checks
    obtain ⟨_, known⟩ := checks
    refine ⟨u, ?_, .inl rfl⟩
    show (st.rangeSource t.root (t.capture.source ref)).read σ v (evalAll σ v st) st.tyOf ver
      (t.capture.below ++ path.canonical st.canon) t.path = some (.owned u)
    rcases Writes.throughPlace_at place with ⟨plain, _⟩ | ⟨_, inside, k, address⟩
    · exact absurd (by simpa using plain) other
    rw [source_canon well held] at address
    have address := (rangeAddress_spec address).1
    have ordinary := heldWithin_ordinary inside
    simp only [ordinary, Bool.and_false, Bool.or_false] at known
    obtain ⟨V', value', part⟩ := saved_held laws well covers operands held resolves other ordinary known owned address
    have source_ : (st.rangeSource t.root (t.capture.source ref)) =
        ⟨t.root, st.canon (t.capture.source ref), st.projectionOf t.root, []⟩ := rfl
    rw [source_] at address ⊢
    dsimp only at address
    rw [at_, Option.bind_some] at address value'
    rw [value'] at address
    unfold RangeSource.read
    simp only [value', Option.bind_eq_bind, Option.bind_some, address, part, Option.map_some]

/-- What the version a read through a reference takes holds along the read's
path is what the store holds at the place the reference and the path lead to. -/
theorem target_content (laws : StateLaws σ) {st : State σ} (well : st.WellFormed = true) (runs : RunsListed σ st)
    {a : ArrivalAt σ} {v : SValuation} (covers : CoversUnder σ st a v) {ref : String} {t : RefTarget} {path : SPath}
    {q : Place} {u : Owned} {h : Held} {rty ty : σ.Ty}
    (operands : ∀ y ∈ t.path.subscripts ++ t.operands, st.has y = true)
    (held : contentIn (evalAll σ v st) (st.canon ref) = some h)
    (refers : (st.tyOf (st.canon ref)).bind σ.referent = some rty) (resolves : targetAt σ st v a.store t h rty = true)
    (place : throughPlace σ st v a.store ref t path = some q) (got : a.store.get? q = some (.owned u))
    {origin : String} {r : RefRead} {c : Cond} (read : st.refReadAt ty ref (path.canonical st.canon) origin { t with cond := c } = some r) :
    r.content σ v (evalAll σ v st) st.tyOf = some (.owned u) := by
  obtain ⟨x, content, same | ⟨_, _, none_, _⟩⟩ := target_held laws well runs covers operands held refers resolves place got
    (fun _ is_ => by cases is_) read
  · rw [content, same]
  · cases none_

end FormsProof

end Kernel
