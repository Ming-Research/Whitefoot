module

public import Whitefoot.DescribeProof.Forms.MovedRead
public import Whitefoot.StateProof.Header.Iterations

/-!
# Reads at a place a walk has found (part L8, #2181)

A row that has found a place reads it there, and the acts read it either below
a root they know or through the reference it was reached by. Each such read is
taken, and the name it gives has exactly what the store holds at the place.

- `root_read_taken`: a read below a root. Of a referent of a parameter the
  state knows only the parts the contract names (`State.versionRead`). A read of
  another part is a value of its own, which is chosen to be what the store has.
- `through_read_taken`: a read through a reference, given what the version the
  reference's one selected target is read in holds along the path.
-/

@[expose] public section


namespace Kernel

namespace FormsProof

open StateProof StateProof.Growing StateProof.ValueActs StateProof.Extend StateProof.Bounds

variable {σ : StateSetting}

/-! ## What a read leaves -/

/-- The place a root's path names does not depend on the inputs given to values
the state does not have. -/
theorem placeUnder_supply {st : State σ} {v : SValuation} {batch : List (String × Option Held)}
    (fresh : ∀ n ∈ st.nodes, batch.lookup n.name = none) (root : String) (path : SPath) :
    placeUnder σ st (v.supply batch) root path = placeUnder σ st v root path := by
  have same := evalAll_supply v st batch fresh
  have places : (v.supply batch).place = v.place := rfl
  unfold placeUnder placeAtPath
  simp only [rangeAddress, same, places]

theorem formalPlace_supply {st : State σ} {v : SValuation} {batch : List (String × Option Held)}
    (fresh : ∀ n ∈ st.nodes, batch.lookup n.name = none) (a : ArrivalAt σ) (root : String) (path : SPath) :
    formalPlace σ st (v.supply batch) a root path = formalPlace σ st v a root path := by
  unfold formalPlace
  simp only [evalAll_supply v st batch fresh]

/-- Where the node a read names has an owned value of its type, the read's new
nodes are taken and its name has that value. -/
theorem reading_done (laws : StateLaws σ) {st T : State σ} {v : SValuation} {name : String} {m : SNode σ} {u : Owned}
    (next : T.WellFormed = true) (named : ReadNamed st name T) (mem : m ∈ T.nodes) (called : m.name = T.canon name)
    (value : ∃ sv, m.kind = .val sv) (holds : contentIn (evalAll σ v T) m.name = some (.owned u))
    (fits : σ.typed u m.ty = true) :
    (∀ n ∈ T.nodes, st.has n.name = false → (contentIn (evalAll σ v T) n.name).isSome = true ∧
      ∀ h, contentIn (evalAll σ v T) n.name = some h → typedHeld σ h n.ty = true) ∧
      contentIn (evalAll σ v T) (T.canon name) = some (.owned u) ∧ T.isVal (T.canon name) = true := by
  refine ⟨fun x inside unseen => ?_, by rw [← called]; exact holds, ?_⟩
  · have own : x.name = name := by
      rcases named.nodes x inside with old | own
      · rw [has_of_mem old] at unseen
        cases unseen
      · exact own
    have one : x = m := node_unique next inside mem (by
      rw [called, own]
      exact (named.self ⟨x, inside, own⟩).symm)
    subst one
    refine ⟨Option.isSome_iff_exists.2 ⟨_, holds⟩, fun h eq => ?_⟩
    have same := holds.symm.trans eq
    cases same
    unfold typedHeld
    rw [Bool.and_eq_true]
    exact ⟨inTypeRange_of_typed laws fits, fits⟩
  · rw [← called]
    unfold State.isVal
    rw [node?_of_mem (wf_parts next).1 mem]
    obtain ⟨_, kind, _⟩ := m
    obtain ⟨_, rfl⟩ := value
    rfl

/-! ## A read below a root -/

/-- What a version of a parameter's referent holds along a path it may be read
along is what the store holds where the parameter's capture leads. -/
theorem formal_holds (laws : StateLaws σ) {st : State σ} (well : st.WellFormed = true) {a : ArrivalAt σ}
    {v : SValuation} (covers : CoversUnder σ st a v) {root ver : String} {path : SPath} {q : Place} {u : Owned}
    {ty : σ.Ty} {d : FormalReads} (formal : st.formal? root = some d)
    (captured : a.capture d = contentIn (evalAll σ v st) d.capture) (at_ : st.rootVer root = some ver)
    (typed : st.tyOf ver = some ty) (reads : st.versionRead root (path.canonical st.canon) = true)
    (fixed : ∀ y ∈ SPath.subscripts (path.canonical st.canon), st.canon y = y)
    (place : formalPlace σ st v a root path = some q) (got : a.store.get? q = some (.owned u)) :
    (st.projectionOf root = none ∧
      readContent σ (evalAll σ v st) st.tyOf ver (path.canonical st.canon) = some (.owned u)) ∨
    st.projectionOf root = some d.capture ∧
      (st.rangeSource root d.capture).read σ v (evalAll σ v st) st.tyOf ver (path.canonical st.canon) =
        some (.owned u) := by
  obtain ⟨_, _, _, roots, _⟩ := covers
  obtain ⟨p, _, agrees⟩ := roots (root, ver) (StateProof.mem_of_lookup _ at_)
  dsimp only at agrees
  have holds := versionOf_of_agreement laws agrees
  have owned : ownedAt a.store q = some u := by
    unfold ownedAt
    rw [got]
  obtain ⟨h, content, selected⟩ : ∃ h, contentIn (evalAll σ v st) d.capture = some h ∧
      selectedPlace σ a.store (contentIndex (evalAll σ v st)) ty h (path.canonical st.canon) = some q := by
    unfold formalPlace at place
    obtain ⟨d', same, place⟩ := Option.bind_eq_some_iff.1 place
    cases formal.symm.trans same
    obtain ⟨ty', type, place⟩ := Option.bind_eq_some_iff.1 place
    rw [at_, Option.bind_some, typed] at type
    cases type
    obtain ⟨h, content, place⟩ := Option.bind_eq_some_iff.1 place
    exact ⟨h, captured.symm.trans content, place⟩
  have projection := projection_of_formal formal
  cases mode : d.mode with
  | none =>
    rw [mode] at projection
    have none_ : st.projectionOf root = none := projection
    obtain ⟨ks, rfl⟩ : ∃ ks, h = .ref p ks := by
      have parts := holds
      unfold VersionOf at parts
      rw [formal] at parts
      obtain ⟨h', ty', content', _, captureOf, _⟩ := parts
      rw [content] at content'
      cases content'
      unfold captureTyped at captureOf
      rw [mode] at captureOf
      cases h with
      | ref q' sel =>
        simp only [Bool.and_eq_true, beq_iff_eq] at captureOf
        exact ⟨sel, by rw [captureOf.1.2]⟩
      | range _ _ => simp at captureOf
      | owned _ => cases captureOf
    obtain ⟨V, r, ty', value, _, walk, part⟩ := version_at (t := st) well holds typed none_ rfl (.inr reads)
      (fun y inside => ⟨fixed y inside, rfl⟩) selected owned
    exact .inl ⟨none_, readContent_of value typed walk part⟩
  | some mode' =>
    rw [mode] at projection
    have some_ : st.projectionOf root = some d.capture := projection
    obtain ⟨has_, refers⟩ := formal_base laws well agrees some_ typed
    obtain ⟨V, r, value, address, part⟩ := version_slot (t := st) (ref := d.capture) (base := v.place root) well holds
      typed formal (by rw [mode]; rfl) rfl (.inr reads) (fun y inside => ⟨fixed y inside, rfl⟩) content refers selected
      owned
    have source : st.rangeSource root d.capture = ⟨root, d.capture, some d.capture, []⟩ := by
      unfold State.rangeSource
      rw [some_, canon_of_has well has_]
    refine .inr ⟨some_, ?_⟩
    rw [source]
    unfold RangeSource.read
    simp only [Option.bind_eq_bind, Option.bind_some, value, content, address, part, Option.map_some]

/-- What a read of the value `u` at the place `q` below a parameter's referent takes
of the arrival, beside that the root's path leads there: that the value has the type of
the path, that the referent may be read, and that what the parameter captured is what
was passed, from which the path leads to the place too. -/
structure FormalReadAt (σ : StateSetting) (st : State σ) (v : SValuation) (a : ArrivalAt σ) (root : String)
    (path : SPath) (q : Place) (u : Owned) (d : FormalReads) : Prop where
  fits : ∀ ty, st.versionType root path = some ty → σ.typed u ty = true
  valid : formalValid st a root = true
  holder : holderValid a root = true
  captured : a.capture d = contentIn (evalAll σ v st) d.capture
  leads : formalPlace σ st v a root path = some q

/-- A read below a root is taken and names what the store holds at the place,
where the root's path leads there both in its version and, below a parameter's
referent, from what the parameter captured. The value a read of a part that no
contract names has is an input of its own, which is what the store holds
(`input`). -/
theorem root_read_given (laws : StateLaws σ) {st : State σ} (well : st.WellFormed = true) {a : ArrivalAt σ}
    {v : SValuation} {name root : String} {path : SPath} (formed : (Act.read name root path : Act σ).formedIn st = true)
    (covers : CoversUnder σ st a v) {q : Place} {u : Owned} {ty : σ.Ty} (place : placeUnder σ st v root path = some q)
    (got : a.store.get? q = some (.owned u)) (type : st.versionType root path = some ty)
    (below : ∀ d, st.formal? root = some d → FormalReadAt σ st v a root path q u d)
    (input : (st.formal? root).isSome = true → st.versionRead root path = false → v.own name = some (.owned u)) :
    ActTaken σ st v a a (.read name root path) ∧
      contentIn (evalAll σ v (st.perform (.read name root path)))
        ((st.perform (.read name root path)).canon name) = some (.owned u) ∧
      (st.perform (.read name root path)).isVal ((st.perform (.read name root path)).canon name) = true := by
  cases formal : st.formal? root with
  | none =>
    obtain ⟨taken, content, value, _⟩ := read_taken laws well formed covers formal place got
    exact ⟨taken, content, value⟩
  | some d =>
    obtain ⟨fits, valid, holder, captured, leads⟩ := below d formal
    have fits := fits ty type
    have next : (st.readPlace name root path).WellFormed = true :=
      wellFormed_iff.2 (perform_addsWF laws (wellFormed_iff.1 well) _ formed).2
    simp only [Act.formedIn, Bool.and_eq_true] at formed
    obtain ⟨⟨fresh, capture⟩, _⟩ := formed
    have subscripts := capturePath_subscripts capture
    have type' := type
    unfold State.versionType at type'
    cases at_ : st.rootVer root with
    | none => rw [at_] at type'; simp at type'
    | some ver =>
      rw [at_, Option.bind_some] at type'
      cases node : st.node? ver with
      | none => rw [node] at type'; simp at type'
      | some n =>
        obtain ⟨nm, kind, base⟩ := n
        rw [node] at type'
        cases kind with
        | val _ => simp at type'
        | ver k =>
          have typed : st.tyOf ver = some base := by
            unfold State.tyOf
            rw [node]
            rfl
          have readable := readable_of_wf well
          have new := (fresh_parts fresh).1
          have named := readPlace_named laws readable new (fresh_alias fresh) (fresh_ne_entry fresh) root path
          obtain ⟨m, mem, called, ofType, value, found⟩ := readPlace_found laws readable new (fresh_alias fresh) at_
            (by rw [typed]; exact type')
          have fits' : σ.typed u m.ty = true := by
            rw [ofType]
            exact fits
          have inRange := inTypeRange_of_typed laws fits'
          have has_ : ∀ y ∈ SPath.subscripts (path.canonical st.canon), st.has y = true := by
            intro y inside
            rw [subscripts_canonical] at inside
            obtain ⟨z, written, rfl⟩ := List.mem_map.1 inside
            exact StateProof.has_of_isVal (List.all_eq_true.1 subscripts z written)
          rcases found with ⟨unknown, own, kind⟩ | ⟨known, found⟩
          · have given_ : v.own name = some (.owned u) := input (by rw [formal]; rfl) unknown
            have holds := (holds1_of_node next mem kind (v := v) (by
              rw [own_content _ _ _ kind, own]
              exact given_) inRange).content
            obtain ⟨nodes, content, isVal⟩ := reading_done laws next named mem called value holds fits'
            refine ⟨⟨rfl, nodes, valid, holder, ?_, by
              show (contentIn (evalAll σ v (st.readPlace name root path))
                ((st.readPlace name root path).canon name)).isSome = true
              rw [content]
              rfl, named_owned laws next mem called holds fits'⟩, content, isVal⟩
            rw [Bool.or_eq_true]
            refine .inr ?_
            unfold independentRead
            dsimp only
            rw [leads, Option.bind_some, got, given_, valid, type]
            simp only [Bool.true_and, Option.any_some, typedHeld, fits, Bool.and_true, sameHeld, Held.same, decide_true]
            rw [← ofType]
            exact inRange
          · have fixed : ∀ y ∈ SPath.subscripts (path.canonical st.canon), st.canon y = y :=
              fun y inside => canon_of_has well (has_ y inside)
            have known' : st.versionRead root (path.canonical st.canon) = true := by
              rw [versionRead_congr (s := st) rfl fun y written i => positionMatches_congr (by
                rw [canon_of_has well (has_ (st.canon y) (by
                  rw [subscripts_canonical]
                  exact List.mem_map_of_mem written))]) i]
              exact known
            have both := formal_holds laws well covers formal captured at_ typed known' fixed leads got
            have holds : contentIn (evalAll σ v (st.readPlace name root path)) m.name = some (.owned u) := by
              rcases found with ⟨plain, reads⟩ | ⟨ref, projected, kind⟩
              · rcases both with ⟨_, content⟩ | ⟨some_, _⟩
                · have content' : readContent σ (evalAll σ v (st.readPlace name root path))
                      (st.readPlace name root path).tyOf ver (path.canonical st.canon) = some (.owned u) := by
                    rw [readContent_sub v well next named.spec.sub (has_of_node? node) has_]
                    exact content
                  exact (holdsRead_value laws next mem value reads content' inRange).content
                · rw [plain] at some_
                  cases some_
              · rcases both with ⟨none', _⟩ | ⟨some_, content⟩
                · rw [projected] at none'
                  cases none'
                · rw [projected] at some_
                  cases some_
                  refine (holds1_of_node next mem kind ?_ inRange).content
                  have hasCapture : st.has d.capture = true :=
                    StateProof.has_of_isVal (wf_known well _ (known_of_formal formal)).2
                  have each : ∀ y ∈ m.reads, st.has y = true := by
                    intro y inside
                    unfold SNode.reads at inside
                    rw [kind] at inside
                    have source : st.rangeSource root d.capture = ⟨root, d.capture, some d.capture, []⟩ := by
                      unfold State.rangeSource
                      rw [projected, canon_of_has well hasCapture]
                    rw [source] at inside
                    have listed : y ∈ ver :: d.capture :: d.capture :: SPath.subscripts (path.canonical st.canon) := inside
                    simp only [List.mem_cons] at listed
                    rcases listed with same | same | same | listed
                    · rw [same]; exact has_of_node? node
                    · rw [same]; exact hasCapture
                    · rw [same]; exact hasCapture
                    · exact has_ y listed
                  rw [nodeContent_congr v m (fun y inside => content_cases v well next named.spec.sub (.inl (each y inside)))
                    (fun y inside => tyOf_cases well next named.spec.sub (.inl (each y inside)))]
                  unfold nodeContent
                  rw [kind]
                  exact content
            obtain ⟨nodes, content, isVal⟩ := reading_done laws next named mem called value holds fits'
            exact ⟨⟨rfl, nodes, valid, holder, by rw [known]; rfl, by
              show (contentIn (evalAll σ v (st.readPlace name root path))
                ((st.readPlace name root path).canon name)).isSome = true
              rw [content]
              rfl, named_owned laws next mem called holds fits'⟩, content, isVal⟩

/-- A read below a root is taken with some value for its own input, and with
whatever value it is taken, its name has what the store holds. -/
theorem root_read_taken (laws : StateLaws σ) {st : State σ} (well : st.WellFormed = true) {a : ArrivalAt σ}
    {v : SValuation} {name root : String} {path : SPath} (formed : (Act.read name root path : Act σ).formedIn st = true)
    (covers : CoversUnder σ st a v) {q : Place} {u : Owned} {ty : σ.Ty} (place : placeUnder σ st v root path = some q)
    (got : a.store.get? q = some (.owned u)) (type : st.versionType root path = some ty)
    (below : ∀ d, st.formal? root = some d → FormalReadAt σ st v a root path q u d) :
    (∃ batch : List (String × Option Held), (∀ n ∈ st.nodes, batch.lookup n.name = none) ∧
      ActTaken σ st (v.supply batch) a a (.read name root path)) ∧
    ∀ batch : List (String × Option Held), (∀ n ∈ st.nodes, batch.lookup n.name = none) →
      ActTaken σ st (v.supply batch) a a (.read name root path) →
      contentIn (evalAll σ (v.supply batch) (st.perform (.read name root path)))
        ((st.perform (.read name root path)).canon name) = some (.owned u) ∧
      (st.perform (.read name root path)).isVal ((st.perform (.read name root path)).canon name) = true := by
  have given_ := fun (batch : List (String × Option Held)) (fresh : ∀ n ∈ st.nodes, batch.lookup n.name = none) input =>
    root_read_given (v := v.supply batch) laws well formed (coversUnder_supply batch fresh covers)
      (by rw [placeUnder_supply fresh]; exact place) got type
      (fun d formal =>
        let ⟨fits, valid, holder, captured, leads⟩ := below d formal
        ⟨fits, valid, holder, by rw [evalAll_supply v st batch fresh]; exact captured,
          by rw [formalPlace_supply fresh]; exact leads⟩) input
  have new : st.has name = false := by
    simp only [Act.formedIn, Bool.and_eq_true] at formed
    exact (fresh_parts formed.1.1).1
  constructor
  · have fresh : ∀ n ∈ st.nodes, ([(name, some (Held.owned u))] : List (String × Option Held)).lookup n.name = none := by
      intro n inside
      have other : (n.name == name) = false := by simpa using not_named new inside
      rw [List.lookup_cons, other]
      rfl
    exact ⟨_, fresh, (given_ _ fresh fun _ _ => by simp [SValuation.supply]).1⟩
  · intro batch fresh taken
    refine (given_ batch fresh fun formal unknown => ?_).2
    obtain ⟨d, formal⟩ := Option.isSome_iff_exists.1 formal
    obtain ⟨_, _, _, _, known, _⟩ := taken
    rw [unknown, Bool.false_or] at known
    unfold independentRead at known
    dsimp only at known
    rw [formalPlace_supply fresh, (below d formal).leads, Option.bind_some, got] at known
    simp only [Bool.and_eq_true, Option.any_eq_true] at known
    obtain ⟨_, _, _, _, same⟩ := known
    exact sameHeld_eq same

/-! ## A read through a reference -/

/-- What `State.refReadAt` gives is a read of the target it is given, at its origin. -/
theorem refReadAt_target {st : State σ} {ty : σ.Ty} {ref origin : String} {suffix : SPath} {target : RefTarget}
    {r : RefRead} {m : Option String} (h : st.refReadAt ty ref suffix origin target m = some r) :
    r.origin = origin ∧ r.target = target := by
  unfold State.refReadAt at h
  obtain ⟨version, _, h⟩ := Option.bind_eq_some_iff.1 h
  split at h
  · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
    cases Option.some.inj h
    exact ⟨rfl, rfl⟩
  · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
    cases Option.some.inj h
    exact ⟨rfl, rfl⟩

/-- The reads of a reference's targets are selected as the targets are. -/
theorem reads_selected {o : Option String} {v : SValuation} {memo : List (String × Option Held)}
    {f : String × RefTarget → Option RefRead} (of_ : ∀ p r, f p = some r → r.origin = p.1 ∧ r.target = p.2) :
    ∀ (l : List (String × RefTarget)) {rs : List RefRead}, l.mapM f = some rs →
      (rs.filter (RefRead.selected o v memo)).map RefRead.target =
        l.filterMap fun (name, t) => if o == some name && t.selected v memo then some t else none
  | [], rs, h => by
    simp at h
    subst h
    rfl
  | p :: l, rs, h => by
    rw [List.mapM_cons] at h
    obtain ⟨r, here, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨rest, there, h⟩ := Option.bind_eq_some_iff.1 h
    cases Option.some.inj h
    obtain ⟨origin, target⟩ := of_ p r here
    have ih := reads_selected (o := o) (v := v) (memo := memo) of_ l there
    obtain ⟨name, t⟩ := p
    dsimp only at origin target
    have same : RefRead.selected o v memo r = (o == some name && t.selected v memo) := by
      unfold RefRead.selected
      rw [origin, target]
    rw [List.filter_cons, List.filterMap_cons]
    dsimp only
    rw [same]
    cases (o == some name && t.selected v memo) with
    | true =>
      simp only [ite_true, List.map_cons, ih, target]
    | false =>
      simp only [Bool.false_eq_true, ite_false, ih]

/-- Two lists of reads that one node may stand for select reads of one content. -/
theorem reads_same {o : Option String} {v : SValuation} {memo : List (String × Option Held)}
    {tyOf : String → Option σ.Ty} {same : RefRead → RefRead → Bool}
    (alike : ∀ r s, same r s = true → RefRead.selected o v memo r = RefRead.selected o v memo s ∧
      r.content σ v memo tyOf = s.content σ v memo tyOf) :
    ∀ (l l' : List RefRead), State.listSame same l l' = true →
      (l.filter (RefRead.selected o v memo)).map (fun r => r.content σ v memo tyOf) =
        (l'.filter (RefRead.selected o v memo)).map (fun r => r.content σ v memo tyOf)
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | r :: l, s :: l', h => by
    have h' : (same r s && State.listSame same l l') = true := h
    rw [Bool.and_eq_true] at h'
    obtain ⟨sel, content⟩ := alike r s h'.1
    have ih := reads_same alike l l' h'.2
    rw [List.filter_cons, List.filter_cons, sel]
    cases RefRead.selected o v memo s with
    | true => simp only [ite_true, List.map_cons, content, ih]
    | false => simpa only [Bool.false_eq_true, ite_false] using ih

/-- What a node that reads through a reference holds, by the one read selected. -/
theorem refRead_content {v : SValuation} {memo : List (String × Option Held)} {tyOf : String → Option σ.Ty}
    {n : SNode σ} {reads : List RefRead} {selection : RefSelection} (kind : n.kind = .val (.refRead reads selection))
    {o : Option Held}
    (one : (reads.filter (RefRead.selected (selection.origin v.took) v memo)).map
      (fun r => r.content σ v memo tyOf) = [o]) : nodeContent σ v memo tyOf n = o := by
  unfold nodeContent
  rw [kind]
  dsimp only
  cases l : reads.filter (RefRead.selected (selection.origin v.took) v memo) with
  | nil => rw [l] at one; cases one
  | cons r rest =>
    rw [l] at one
    cases rest with
    | nil => exact (List.cons.inj one).1
    | cons _ _ => cases one

/-- A read through a valid reference is taken and names what the store holds at
the place the reference's one selected target leads to, where the version that
target is read in holds it too. -/
theorem through_read_taken (laws : StateLaws σ) {st : State σ} (well : st.WellFormed = true) {a : ArrivalAt σ}
    {v : SValuation} {name ref : String} {path : SPath}
    (formed : (Act.readThrough name ref path : Act σ).formedIn st = true) {q : Place} {u : Owned} {t : RefTarget}
    (valid : referenceValid st a v ref = true)
    (full : (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) = [t])
    {c : Cond} (route : v.holds c = true)
    (one : st.selectedReadTargets ref v (evalAll σ v st) = [{ t with cond := c }])
    (place : throughReadPlace σ st v a.store ref t path = some q) (got : a.store.get? q = some (.owned u))
    (fits : ∀ ty selection reads, st.refReads ref path = some (ty, selection, reads) → σ.typed u ty = true)
    (content : ∀ ty selection reads, st.refReads ref path = some (ty, selection, reads) → ∀ r ∈ reads, r.target = { t with cond := c } →
      r.content σ v (evalAll σ v st) st.tyOf = some (.owned u)) :
    ActTaken σ st v a a (.readThrough name ref path) ∧
      contentIn (evalAll σ v (st.perform (.readThrough name ref path)))
        ((st.perform (.readThrough name ref path)).canon name) = some (.owned u) ∧
      (st.perform (.readThrough name ref path)).isVal ((st.perform (.readThrough name ref path)).canon name) = true := by
  have wf := wellFormed_iff.1 well
  have next : (st.readThrough name ref path).WellFormed = true :=
    wellFormed_iff.2 (perform_addsWF laws wf _ formed).2
  simp only [Act.formedIn, Bool.and_eq_true] at formed
  obtain ⟨⟨fresh, some_⟩, _⟩ := formed
  obtain ⟨⟨ty, selection, reads⟩, all_⟩ := Option.isSome_iff_exists.1 some_
  have fits := fits _ _ _ all_
  have content := content _ _ _ all_
  have inRange := inTypeRange_of_typed laws fits
  have ok := refReads_ok laws wf all_
  have readable := readable_of_wf well
  have new := (fresh_parts fresh).1
  have named := readThrough_named laws readable new (fresh_alias fresh) (fresh_ne_entry fresh) ref path
  have chosen : (reads.filter (RefRead.selected (selection.origin v.took) v (evalAll σ v st))).map
      (fun r => r.content σ v (evalAll σ v st) st.tyOf) = [some (.owned u)] := by
    have targets : (reads.filter (RefRead.selected (selection.origin v.took) v (evalAll σ v st))).map RefRead.target =
        [{ t with cond := c }] := by
      unfold State.selectedReadTargets at one
      unfold State.refReads at all_
      obtain ⟨_, _, rest⟩ := Option.bind_eq_some_iff.1 all_
      obtain ⟨⟨sel, ts⟩, given_, rest⟩ := Option.bind_eq_some_iff.1 rest
      obtain ⟨_, _, rest⟩ := Option.bind_eq_some_iff.1 rest
      obtain ⟨rs, each, rest⟩ := Option.bind_eq_some_iff.1 rest
      cases Option.some.inj rest
      rw [given_] at one
      rw [reads_selected (fun p r h => refReadAt_target h) ts each]
      exact one
    cases l : reads.filter (RefRead.selected (selection.origin v.took) v (evalAll σ v st)) with
    | nil => rw [l] at targets; cases targets
    | cons r rest =>
      rw [l] at targets
      obtain ⟨here, there⟩ := List.cons.inj targets
      rw [List.map_eq_nil_iff.1 there, List.map_cons, List.map_nil]
      have inside : r ∈ reads.filter (RefRead.selected (selection.origin v.took) v (evalAll σ v st)) := by
        rw [l]
        exact List.mem_cons_self
      have inside := (List.mem_filter.1 inside).1
      rw [content r inside here]
  suffices found : ∃ m ∈ (st.readThrough name ref path).nodes, m.name = (st.readThrough name ref path).canon name ∧
      m.ty = ty ∧ (∃ sv, m.kind = .val sv) ∧
      contentIn (evalAll σ v (st.readThrough name ref path)) m.name = some (.owned u) by
    obtain ⟨m, mem, called, rfl, value, holds⟩ := found
    obtain ⟨nodes, content', isVal⟩ := reading_done laws next named mem called value holds fits
    exact ⟨⟨rfl, nodes, valid, t, q, _, ⟨full, c, route, one⟩, place, got, content',
      named_owned laws next mem called holds fits⟩, content', isVal⟩
  have many : ∀ T : State σ, st.readThrough name ref path = T → T = st.addValue name (.refRead reads selection) ty →
      ∃ m ∈ T.nodes, m.name = T.canon name ∧ m.ty = ty ∧ (∃ sv, m.kind = .val sv) ∧
        contentIn (evalAll σ v T) m.name = some (.owned u) := by
    intro T is_ eq
    rw [is_] at next named
    have mem : (⟨name, .val (.refRead reads selection), ty⟩ : SNode σ) ∈ T.nodes := by
      rw [eq, addValue_new_nodes st name _ ty new]
      exact List.mem_cons_self
    refine ⟨_, mem, by rw [eq]; exact (addValue_canon_self (fresh_alias fresh) _ _).symm, rfl, ⟨_, rfl⟩, ?_⟩
    refine (holds1_of_node next mem rfl ?_ inRange).content
    have each : ∀ y ∈ (⟨name, .val (.refRead reads selection), ty⟩ : SNode σ).reads, st.has y = true := by
      intro y inside
      have listed : y ∈ reads.flatMap RefRead.operands := inside
      obtain ⟨r, mem, listed⟩ := List.mem_flatMap.1 listed
      have ok := ok r mem
      simp only [RefRead.operands, List.mem_cons, List.mem_append] at listed
      rcases listed with same | (listed | listed) | listed
      · rw [same]; exact StateProof.has_of_isVer ok.ver
      · exact ok.path y listed
      · exact ok.choice y listed
      · exact ok.source y listed
    rw [nodeContent_congr v _ (fun y inside => content_cases v well next named.spec.sub (.inl (each y inside)))
      (fun y inside => tyOf_cases well next named.spec.sub (.inl (each y inside)))]
    exact refRead_content rfl chosen
  have single : ∀ r, reads = [r] → r.source.isNone = true → ∀ T : State σ, st.readThrough name ref path = T →
      T = st.readVer name r.version r.path →
      ∃ m ∈ T.nodes, m.name = T.canon name ∧ m.ty = ty ∧ (∃ sv, m.kind = .val sv) ∧
        contentIn (evalAll σ v T) m.name = some (.owned u) := by
    intro r only plain T is_ eq
    rw [is_] at next named
    have ok := ok r (by rw [only]; exact List.mem_singleton_self r)
    have source : r.source = none := Option.isNone_iff_eq_none.1 plain
    have whole : readContent σ (evalAll σ v st) st.tyOf r.version r.path = some (.owned u) := by
      rw [only] at chosen
      cases sel : RefRead.selected (selection.origin v.took) v (evalAll σ v st) r with
      | false => simp [sel] at chosen
      | true =>
        have eq : r.content σ v (evalAll σ v st) st.tyOf = some (.owned u) := by simpa [sel] using chosen
        unfold RefRead.content at eq
        rw [source] at eq
        exact eq
    have fixed : r.path.canonical st.canon = r.path :=
      canonical_self r.path fun y inside => canon_of_has well (ok.path y inside)
    have type : (st.tyOf r.version).bind (fun t => pathTy σ t (r.path.canonical st.canon)) = some ty := by
      rw [fixed]
      have typed := ok.typed
      rw [source] at typed
      simp only [Option.isSome_none, Bool.false_or] at typed
      obtain ⟨s, eq, same⟩ := (Option.any_eq_true _ _).1 typed
      rw [laws.same_ty _ _ same]
      exact eq
    obtain ⟨m, mem, called, ofType, value, found⟩ := readVer_found laws readable new (fresh_alias fresh) type
    rw [← eq] at mem called found
    refine ⟨m, mem, called, ofType, value, ?_⟩
    refine (holdsRead_value laws next mem value found (w := u) ?_ (by rw [ofType]; exact inRange)).content
    rw [fixed, readContent_sub v well next named.spec.sub (StateProof.has_of_isVer ok.ver) ok.path]
    exact whole
  have earlier : ∀ (older : SNode σ) (rs : List RefRead), older ∈ st.nodes → older.kind = .val (.refRead rs selection) →
      σ.sameTy ty older.ty = true →
      State.listSame (fun (r s : RefRead) =>
        r.origin == s.origin && r.version == s.version && r.path == s.path && r.source == s.source &&
          r.target.cond == s.target.cond && r.target.choice == s.target.choice && r.target.path == s.target.path) reads rs = true →
      ∀ T : State σ, st.readThrough name ref path = T → T = (st.alias name older.name).addTypeFacts name older.name ty →
      ∃ m ∈ T.nodes, m.name = T.canon name ∧ m.ty = ty ∧ (∃ sv, m.kind = .val sv) ∧
        contentIn (evalAll σ v T) m.name = some (.owned u) := by
    intro older rs mem kind sameTy same T is_ eq
    rw [is_] at next named
    refine ⟨older, named.spec.sub older mem, ?_, (laws.same_ty _ _ sameTy).symm, ⟨_, kind⟩, ?_⟩
    · rw [eq]
      exact (aliased_canon new readable.canon mem ty).symm
    · rw [content_sub v well next named.spec.sub older mem]
      refine (holds1_of_node well mem kind ?_ (by rw [← laws.same_ty _ _ sameTy]; exact inRange)).content
      refine refRead_content kind ?_
      rw [← reads_same (fun r s alike => ?_) reads rs same]
      · exact chosen
      · simp only [Bool.and_eq_true, beq_iff_eq] at alike
        obtain ⟨⟨⟨⟨⟨⟨origin, version⟩, path⟩, source⟩, cond⟩, choice⟩, basePath⟩ := alike
        constructor
        · unfold RefRead.selected RefTarget.selected
          rw [origin, cond, choice]
        · unfold RefRead.content
          rw [version, path, source, basePath]
  generalize is_ : st.readThrough name ref path = T
  have eq := is_
  unfold State.readThrough at eq
  rw [all_] at eq
  dsimp only [Id.run, pure, bind] at eq
  repeat' split at eq
  all_goals first
    | (rename_i cond
       simp only [Bool.and_eq_true] at cond
       exact single _ (by first | rfl | assumption) cond.2 T is_ eq.symm)
    | exact many T is_ eq.symm
    | (next older found =>
       have holds := List.find?_some found
       split at holds
       · next rs sel kind =>
         simp only [Bool.and_eq_true, beq_iff_eq] at holds
         obtain ⟨⟨rfl, same⟩, sameTy⟩ := holds
         exact earlier older rs (List.mem_of_find?_eq_some found) kind sameTy (by simpa using same) T is_ eq.symm
       · cases holds)

end FormsProof

end Kernel
