module

public import Whitefoot.DescribeProof.Forms.EdgeRoots
public import Whitefoot.DescribeProof.Headers.Stays
public import Whitefoot.DescribeProof.Others.Roots
public import Whitefoot.DescribeProof.TransferShapes

/-!
# No iteration opens a root of the header's state (part L8, #2183)

An atomic statement's state has a root of its own, named by the statement's
position, and the acts that open it are taken from the statement's own point
(`source_opens`). The state at a loop's header has such a root only of a
statement around the loop (`header_open`), and the loop's body is made of other
statements, so a stretch from the header leaves each root of the header's state
where it is (`since_places`).
-/

@[expose] public section


namespace Kernel.DescribeProof.Headers

open StateProof FormsProof AtomicPoints
open _root_.Kernel.DescribeProof.Formed
open RootsLive (in_function next_listed)

section Function

variable {σ : StateSetting} {f : SourceFn}

/-! ## The acts of an edge -/

/-- The roots the acts open are of the atomic statement at the position, and none of the
acts writes a call's effect. -/
def OpensAt (f : SourceFn) (pos : SPos) (acts : List (Act σ)) : Prop :=
  ∀ act ∈ acts, writesEffect act = false ∧
    ∀ r ver ty site, act = .atomic r ver ty site → AtomicPoints.RootAt f pos r

theorem opensAt_nil {pos : SPos} : OpensAt (σ := σ) f pos [] := fun _ h => by cases h

theorem opensAt_append {pos : SPos} {xs ys : List (Act σ)} (h : OpensAt f pos xs) (h' : OpensAt f pos ys) :
    OpensAt f pos (xs ++ ys) := fun act mem => (List.mem_append.1 mem).elim (h act) (h' act)

theorem opensAt_filter {pos : SPos} {xs : List (Act σ)} {keep : Act σ → Bool} (h : OpensAt f pos xs) :
    OpensAt f pos (xs.filter keep) := fun act mem => h act (List.mem_filter.1 mem).1

theorem opensAt_closed {pos : SPos} {xs : List (Act σ)} (h : Opening.Closed xs) : OpensAt f pos xs := by
  intro act mem
  have shut := h act mem
  refine ⟨closed_no_effect shut, fun r ver ty site eq => ?_⟩
  rw [eq] at shut
  cases shut

theorem edge_opens {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {e : SymEdge σ} (flat : Flat f.body)
    (mem : e ∈ symEdgesOf prm sp src f e.src) :
    OpensAt f e.src.pos e.acts ∧ ∀ c, e.call = some c → OpensAt f e.src.pos c.after := by
  refine ⟨?_, fun c called => opensAt_closed ((symEdges_inside prm sp src flat e mem).2 c called)⟩
  by_cases first : prodAt f.body e.src.pos = some "atomic_stmt" ∧ e.src.phase = 0
  · obtain ⟨s0, stands, kind⟩ := Option.map_eq_some_iff.1 first.1
    obtain ⟨_, _, all, _⟩ := symEdges_first stands first.2 kind e mem
    intro act here
    rcases all act here with shut | ⟨x, target, targets, _, _, _, is⟩
    · refine ⟨closed_no_effect shut, fun r ver ty site eq => ?_⟩
      rw [eq] at shut
      cases shut
    · refine ⟨by rw [is]; rfl, fun r ver ty site eq => ?_⟩
      rw [eq] at is
      injection is with root
      exact ⟨s0, x, target, stands, kind, targets, root⟩
  · exact opensAt_closed (Opening.symEdges_shut prm sp src (fun kind zero => first ⟨kind, zero⟩) e mem)

/-! ## The acts of a transfer -/

/-- The acts a transfer takes from a point open roots of the statement there
alone. -/
def OpensFrom (f : SourceFn) (i : Into σ SPt) : Prop :=
  (∀ x ∈ DescribeProof.Formed.takes i, OpensAt f x.1.pos x.2) ∧
    ∀ p before info after, i = .continuation p before info after → OpensAt f p.pos after

def Each (f : SourceFn) (pts : List (SPt × Into σ SPt)) : Prop := ∀ x ∈ pts, OpensFrom f x.2

theorem each_append {xs ys : List (SPt × Into σ SPt)} (h : Each f xs) (h' : Each f ys) : Each f (xs ++ ys) :=
  fun x mem => (List.mem_append.1 mem).elim (h x) (h' x)

theorem each_cons {x : SPt × Into σ SPt} {xs : List (SPt × Into σ SPt)} (h : OpensFrom f x.2) (h' : Each f xs) :
    Each f (x :: xs) := by
  intro y mem
  rcases List.mem_cons.1 mem with rfl | mem
  · exact h
  · exact h' y mem

theorem each_nil : Each (σ := σ) f [] := fun _ h => by cases h

theorem opens_entry {sig : EntrySig σ} : OpensFrom f (.entry sig : Into σ SPt) :=
  ⟨fun _ h => (by cases h), fun _ _ _ _ h => (by cases h)⟩

theorem opens_step {p : SPt} {acts : List (Act σ)} (h : OpensAt f p.pos acts) : OpensFrom f (.step p acts) :=
  ⟨fun x mem => by rw [List.mem_singleton.1 mem]; exact h, fun _ _ _ _ eq => by cases eq⟩

theorem opens_header {p : SPt} {acts : List (Act σ)} {i : HeaderInfo} (h : OpensAt f p.pos acts) :
    OpensFrom f (.header p acts i) :=
  ⟨fun x mem => by rw [List.mem_singleton.1 mem]; exact h, fun _ _ _ _ eq => by cases eq⟩

theorem opens_invariant {p : SPt} {acts : List (Act σ)} {inv : LocalInvariant} {site : String}
    (h : OpensAt f p.pos acts) : OpensFrom f (.invariant p acts inv site) :=
  ⟨fun x mem => by rw [List.mem_singleton.1 mem]; exact h, fun _ _ _ _ eq => by cases eq⟩

theorem opens_join {j : String} {fork : SPt} {ins : List (SPt × List (Act σ))}
    (h : ∀ x ∈ ins, OpensAt f x.1.pos x.2) : OpensFrom f (.join j fork ins) :=
  ⟨h, fun _ _ _ _ eq => by cases eq⟩

theorem opens_call {p : SPt} {before after : List (Act σ)} {info : CallInfo σ} (h : OpensAt f p.pos before)
    (h' : OpensAt f p.pos after) : OpensFrom f (.continuation p before info after) := by
  refine ⟨fun x mem => by rw [List.mem_singleton.1 mem]; exact h, fun _ _ _ _ eq => ?_⟩
  cases eq
  exact h'

theorem chain_opens (f : SourceFn) (inv : SPos → Option LocalInvariant) (base : SPt) (label : String) :
    ∀ (passed : List Passed) (start : SPt × List (Act σ)) (j : Nat) (pts : List (SPt × Into σ SPt)),
      start.1.pos = base.pos → OpensAt f base.pos start.2 → Each f pts →
        Each f (passChain f inv base label start passed j pts).1 ∧
          (passChain f inv base label start passed j pts).2.1.1.pos = base.pos ∧
          OpensAt f base.pos (passChain f inv base label start passed j pts).2.1.2
  | [], _, _, _, same, acts, each => ⟨each, same, acts⟩
  | .header _ :: _, _, _, _, same, acts, each => ⟨each, same, acts⟩
  | .invariant _ :: rest, start, _, _, same, acts, each => by
    rw [passChain]
    split
    · dsimp only
      rw [List.partition_eq_filter_filter]
      exact chain_opens f inv base label rest _ _ _ rfl (opensAt_filter acts)
        (each_append each (each_cons (opens_invariant (by rw [same]; exact opensAt_filter acts)) each_nil))
    · exact chain_opens f inv base label rest _ _ _ same acts each

variable {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {settled : List (SPt × HeaderInfo)}

theorem chainOf_opens (flat : Flat f.body) {x : EdgeChain σ} (mem : x ∈ fnChains prm sp src f) :
    Each f x.2.1 ∧ OpensAt f x.2.2.1.1.pos x.2.2.1.2 := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp mem
  obtain ⟨before, post⟩ := edge_opens flat (live_at prm sp src f he).1
  have goes : ∀ (start : SPt × List (Act σ)) (pts : List (SPt × Into σ SPt)), start.1.pos = (SPt.of e.src).pos →
      OpensAt f e.src.pos start.2 → Each f pts →
        Each f (passChain f (sp.localInvariant f) (SPt.of e.src) s!"edge {e.k}" start e.passed 0 pts).1 ∧
          OpensAt f (passChain f (sp.localInvariant f) (SPt.of e.src) s!"edge {e.k}" start e.passed 0 pts).2.1.1.pos
            (passChain f (sp.localInvariant f) (SPt.of e.src) s!"edge {e.k}" start e.passed 0 pts).2.1.2 := by
    intro start pts same acts each
    obtain ⟨one, two, three⟩ := chain_opens f (sp.localInvariant f) (SPt.of e.src) s!"edge {e.k}" e.passed start 0 pts
      same acts each
    exact ⟨one, by rw [two]; exact three⟩
  unfold chainOf
  cases eq : e.call with
  | none => exact goes _ _ rfl before each_nil
  | some c =>
    have after := post c eq
    dsimp only
    rw [List.partition_eq_filter_filter]
    exact goes _ _ rfl (opensAt_filter after) (each_cons (opens_call before (opensAt_filter after)) each_nil)

theorem header_opens (flat : Flat f.body) {part : HeaderPart σ} {q : SPos}
    (h : fnHeaderPart prm sp src f settled q = some part) :
    Each f part.1 ∧ ∀ x ∈ part.2.1.2, OpensAt f x.1.pos x.2 := by
  unfold fnHeaderPart headerPartOf at h
  dsimp only at h
  split at h
  · rename_i e vs entering header0 rest found
    have base := (chainOf_opens flat (List.mem_of_find?_eq_some found)).2
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    let H : SPt := { fn := f.name, pos := q, tag := "header" }
    obtain ⟨steps, same, last⟩ :=
      chain_opens (σ := σ) f (sp.localInvariant f) H "header" rest (H, []) 0 [] rfl opensAt_nil each_nil
    refine ⟨each_cons (opens_header base) (each_append steps (each_cons (opens_step ?_) each_nil)), ?_⟩
    · rw [same]
      exact last
    · intro x hx
      obtain ⟨⟨_, _, _, _⟩, mem, rfl⟩ := List.mem_map.mp hx
      exact (chainOf_opens flat (List.mem_filter.mp mem).1).2
  · cases h

/-- A shared predecessor has a visitor whose original walk ends with
exactly the retained point and pending acts. -/
theorem retained_opens (flat : Flat f.body) {sig : EntrySig σ} (entry : sp.entry f = some sig)
    {e : SymEdge σ} (he : e ∈ liveEdges prm sp src f) :
    OpensAt f (edgeEnd prm sp src f e).1.pos (edgeEnd prm sp src f e).2 := by
  obtain ⟨u, hu, _, eq⟩ := end_origin entry he
  rw [eq]
  have mem : chainOf f (sp.localInvariant f) u ∈ fnChains prm sp src f := List.mem_map.mpr ⟨u, hu, rfl⟩
  exact (chainOf_opens flat mem).2

theorem joined_opens (flat : Flat f.body) {sig : EntrySig σ} (entry : sp.entry f = some sig)
    {x} (hx : x ∈ fnJoined prm sp src f) : OpensFrom f x.1.2 := by
  obtain ⟨_, _, h⟩ := List.mem_filterMap.mp hx
  constructor
  · intro pair hp
    obtain ⟨e, he, _, _, rfl⟩ := joined_last h pair hp
    exact retained_opens flat entry he
  · intro p before info after eq
    rcases joined_form h with ⟨_, _, is⟩ | ⟨_, _, _, is⟩ <;> rw [is] at eq <;> cases eq

theorem staged_opens (flat : Flat f.body) {sig : EntrySig σ} (entry : sp.entry f = some sig) :
    Each f (fnPointsOnEdges prm sp src f) := by
  have raw : ∀ e ∈ liveEdges prm sp src f, Each f (chainOf f (sp.localInvariant f) e).2.1 :=
    fun e he => (chainOf_opens flat (show chainOf f (sp.localInvariant f) e ∈ fnChains prm sp src f from
      List.mem_map.mpr ⟨e, he, rfl⟩)).1
  have staged : ∀ a ∈ fnReads prm sp src f,
      let x := EdgeLayout.readInput (fnReads prm sp src f) a
      OpensAt f x.1.pos x.2 := by
    intro a ha
    obtain ⟨b, hb, eq⟩ := read_input_origin entry ha
    obtain ⟨e, he, _, _, _, row⟩ := read_origin prm sp src f hb
    rw [eq]
    exact (raw e he _ row).1 b.input (List.mem_singleton.mpr rfl)
  intro y hy
  rcases assigned_stage entry hy with ⟨e, he, row, _⟩ | ⟨a, ha, _, _, _, made, row⟩
  · exact raw e he _ row
  obtain ⟨_, _, direct | joined⟩ := stage_slot entry ha made
  · rw [direct] at row
    rw [List.mem_singleton.mp row]
    exact opens_invariant (staged a ha)
  obtain ⟨_, _, _, _, _, shape, _, _, inputs⟩ := joined
  rw [shape] at row
  rcases List.mem_cons.mp row with eq | row
  · rw [eq]
    apply opens_join
    intro x hx
    obtain ⟨b, hb, rfl⟩ := inputs x hx
    exact staged b hb
  · rw [List.mem_singleton.mp row]
    exact opens_invariant opensAt_nil

theorem ending_opens (flat : Flat f.body) {x} (hx : x ∈ (exitEdges prm sp src f).filterMap SymEdge.exitPoints) :
    Each f x.1 := by
  obtain ⟨e, he, eq⟩ := List.mem_filterMap.mp hx
  have mem := (List.mem_filter.mp he).1
  rw [fnEdges_eq] at mem
  obtain ⟨here, _, _, _⟩ := edge_at prm sp src f (List.mem_filter.mp mem).1
  obtain ⟨before, post⟩ := edge_opens flat here
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp eq
  cases call : e.call with
  | none => exact each_cons (opens_step before) each_nil
  | some c => exact each_cons (opens_call before opensAt_nil) (each_cons (opens_step (post c call)) each_nil)

theorem built_opens (flat : Flat f.body) {sig : EntrySig σ} (entry : sp.entry f = some sig) :
    Each f (buildFn prm sp src f settled).table := by
  rw [buildFn_table _ _ _ _ _ entry]
  let E : SPt := { fn := f.name, pos := [], tag := "entry" }
  obtain ⟨first, same, last⟩ :=
    chain_opens (σ := σ) f (sp.localInvariant f) E "entry" (entryWith f).2 (E, []) 0 [] rfl opensAt_nil each_nil
  refine each_append (each_append (each_append (each_append
    (each_cons opens_entry (each_append first (each_cons (opens_step ?_) each_nil))) ?_) ?_) ?_) ?_
  · rw [show (entryChain (σ := σ) (sp.localInvariant f) f).2.1.1.pos = E.pos from same]
    exact last
  · exact staged_opens flat entry
  · intro y hy
    obtain ⟨part, mem, hy⟩ := List.mem_flatMap.mp hy
    obtain ⟨_, _, h⟩ := List.mem_filterMap.mp mem
    exact (header_opens flat h).1 y hy
  · intro y hy
    obtain ⟨x, mem, rfl⟩ := List.mem_map.mp hy
    exact joined_opens flat entry mem
  · intro y hy
    obtain ⟨x, mem, hy⟩ := List.mem_flatMap.mp hy
    exact ending_opens flat mem y hy

/-- And so do the acts a further iteration takes. -/
theorem nexts_open (flat : Flat f.body) {sig : EntrySig σ} (entry : sp.entry f = some sig) {y p : SPt}
    {ins : List (SPt × List (Act σ))} {acts : List (Act σ)} (mem : (y, ins) ∈ (buildFn prm sp src f settled).nexts)
    (here : (p, acts) ∈ ins) : y.fn = f.name ∧ OpensAt f p.pos acts := by
  obtain ⟨_, _, _, at', _⟩ := next_from entry mem here
  rw [buildFn_nexts _ _ _ _ _ entry] at mem
  obtain ⟨part, there, eq⟩ := List.mem_map.mp mem
  obtain ⟨_, _, found⟩ := List.mem_filterMap.mp there
  have list : (EdgeLayout.nexts (fnReads prm sp src f) part.2.1).2 = ins := congrArg Prod.snd eq
  rw [← list] at here
  obtain ⟨z, hz, same⟩ := back_origin (fnReads prm sp src f) [] part.2.1.2 (p, acts) here
  obtain ⟨_, _, _, _, _, _, _, _, each, _⟩ := headerPart_full found
  obtain ⟨e, he, _, _, rfl⟩ := each z hz
  have pair : (p, acts) = edgeEnd prm sp src f e := same
  refine ⟨congrArg SPt.fn at', ?_⟩
  rw [(Prod.mk.inj pair).1, (Prod.mk.inj pair).2]
  exact retained_opens flat entry he

end Function

/-! ## The program's code -/

variable {R : Reader} {src : SourceProgram}

/-- The acts of an edge open roots of the atomic statement at the edge's source
alone. -/
theorem source_opens (accepts : R.Accepts src) (reads : R.Reads src) {p r : SPt} {acts : List (Act (R.setting src))}
    (edge : EdgeActs R src p acts r ∨ CallActs R src p acts r) :
    acts = [] ∨ ∃ f ∈ (R.source src).fns, r.fn = f.name ∧ OpensAt f p.pos acts := by
  have table : ∀ {i : Into (R.setting src) SPt}, SymCode.into (R.symbolic src) r = i → i ≠ .step r [] →
      ∃ f ∈ (R.source src).fns, r.fn = f.name ∧ OpensFrom f i := by
    intro i into other
    obtain ⟨f, hf, named, mem⟩ := in_function reads into other
    obtain ⟨settled, eq, _, _⟩ := part_nexts R src f
    obtain ⟨sig, entry, _⟩ := reads.entry f hf
    rw [eq] at mem
    exact ⟨f, hf, named, built_opens (not_nested accepts.contexts hf) entry _ mem⟩
  have taken : ∀ {i : Into (R.setting src) SPt}, SymCode.into (R.symbolic src) r = i →
      (p, acts) ∈ DescribeProof.Formed.takes i →
        acts = [] ∨ ∃ f ∈ (R.source src).fns, r.fn = f.name ∧ OpensAt f p.pos acts := by
    intro i into mem
    by_cases other : i = .step r []
    · subst other
      exact .inl (congrArg Prod.snd (List.mem_singleton.1 mem))
    · obtain ⟨f, hf, named, opens⟩ := table into other
      exact .inr ⟨f, hf, named, opens.1 _ mem⟩
  rcases edge with (into | ⟨_, _, _, into, mem⟩ | ⟨_, into⟩ | ⟨_, _, into⟩ | next) | ⟨pre, info, post, into, rfl⟩
  · exact taken into (List.mem_singleton.2 rfl)
  · exact taken into mem
  · exact taken into (List.mem_singleton.2 rfl)
  · exact taken into (List.mem_singleton.2 rfl)
  · obtain ⟨ins, mem, here⟩ := next_listed next
    rw [symbolic_nexts] at mem
    obtain ⟨f, hf, mem⟩ := List.mem_flatMap.1 mem
    obtain ⟨settled, _, _, nexts⟩ := part_nexts R src f
    obtain ⟨sig, entry, _⟩ := reads.entry f hf
    rw [nexts] at mem
    exact .inr ⟨f, hf, nexts_open (not_nested accepts.contexts hf) entry mem here⟩
  · obtain ⟨f, hf, named, one, two⟩ := table into (by intro h; cases h)
    exact .inr ⟨f, hf, named,
      opensAt_append (one (p, pre) (List.mem_singleton.2 rfl)) (two _ _ _ _ rfl)⟩

/-- A root of the state at a loop's header that stands for a referent is a
reference parameter's, or that of an atomic statement around the loop. -/
theorem header_open (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src)) {f : SourceFn}
    (hf : f ∈ (R.source src).fns) {pos : SPos} {st : State (R.setting src)}
    (state : R.stateAt src (headerPt f pos) = some st) {r ver : String} (has : st.rootVer r = some ver)
    (ref : referentBinding r ≠ none) :
    (∃ x ∈ f.params, r = referentName x) ∨ ∃ b, AtomicPoints.RootAt f b r ∧ AtomicPoints.Around f.body b pos := by
  obtain ⟨settled, sig, entry, counts, P, _⟩ := RootTypes.part_placed R src accepts reads laws hf
  obtain ⟨rootTy, pageTy, map⟩ := RootTypes.map_read reads hf
  have O := RootTypes.walk_ok (S := stateAt (R.symbolic src) (R.derives src)) (jump := fun _ _ => False) reads
    laws hf map entry (RootTypes.entry_formed P entry) counts
  have known : ∀ e ∈ liveEdges (R.params src) (R.stateParams src) (R.source src) f, ∀ st,
      stateAt (R.symbolic src) (R.derives src) (SPt.of e.src) = some st →
      RootTypes.At (RootTypes.WantArrived (R.params src) (R.stateParams src) (R.source src) f)
        (RootTypes.Reached (R.params src) (R.stateParams src) (R.source src) f) e.src.pos e.src.phase st := by
    intro e he st hst
    obtain ⟨_, efn, ecaller⟩ := live_at _ _ _ _ he
    rw [SPt.of_plain ecaller] at hst
    exact (RootTypes.base_all laws (P.states laws entry) entry O _ st hst efn).1 (.inl tagClass_empty) st hst
  have W := open_walk reads laws hf (not_nested accepts.contexts hf) entry (RootTypes.entry_formed P entry) O known
  have typed := (RootTypes.base_all laws (P.states laws entry) entry W _ st state rfl).2.2 tagClass_header st state
  obtain ⟨ty, ht⟩ := Writes.version_typed (Extend.wellFormed_iff.1 (accepted_wellFormed R src accepts reads laws _ _ state)) has
  exact typed r ty (RootTypes.rootTyOf_some has ht) ref

/-- No edge from a point of the loop opens a root of the header's state. -/
theorem body_shuts (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src)) {q e : SPt}
    {eacts : List (Act (R.setting src))} {h : HeaderInfo} (into : SymCode.into (R.symbolic src) q = .header e eacts h)
    {st : State (R.setting src)} (state : R.stateAt src q = some st) {x : String} (root : (st.rootVer x).isSome = true)
    {p r : SPt} {acts : List (Act (R.setting src))} (edge : EdgeActs R src p acts r ∨ CallActs R src p acts r)
    (from_ : p = q ∨ InBody R src q p) (to_ : r.fn = q.fn) : Shuts acts x := by
  intro act mem z ver ty site eq same
  subst same
  rcases source_opens accepts reads edge with none_ | ⟨g, hg, named, opens⟩
  · rw [none_] at mem
    cases mem
  obtain ⟨f, hf, pos, rfl, kind⟩ := loop_header reads into
  obtain rfl : g = f := function_same reads hg hf (named.symm.trans to_)
  have at_ := (opens act mem).2 z ver ty site eq
  obtain ⟨ver', has⟩ := Option.isSome_iff_exists.1 root
  obtain ⟨y, name⟩ := at_.referent
  have under : pos <+: p.pos := by
    rcases from_ with rfl | within
    · exact List.prefix_refl _
    · exact within.1.2.1
  have ref : referentBinding z ≠ none := by
    rw [name, referentBinding_referentName]
    exact Option.some_ne_none _
  rcases header_open accepts reads laws hg state has ref with ⟨w, param, is⟩ | ⟨b, there, around⟩
  · exact RootTypes.param_binder reads hg param y _ (referentName_inj (is.symm.trans name))
  · obtain ⟨y', name'⟩ := there.referent
    have key := RootTypes.binder_position (referentName_inj (name.symm.trans name'))
    have same : p.pos = b := List.append_cancel_right key
    exact around.2.2 (around.2.1.eq_of_length_le (by rw [← same]; exact under.length_le))

/-- An edge of the code by its acts. -/
theorem acts_edge {p r : SPt} {acts : List (Act (R.setting src))}
    (edge : EdgeActs R src p acts r ∨ CallActs R src p acts r) : R.EdgeTo src p r := by
  rcases edge with (into | ⟨_, _, _, into, mem⟩ | ⟨_, into⟩ | ⟨_, _, into⟩ | next) | ⟨_, _, _, into, _⟩
  · exact .inl (by rw [into]; exact List.mem_singleton.2 rfl)
  · exact .inl (taken_incoming (by rw [into]; exact mem))
  · exact .inl (by rw [into]; exact List.mem_singleton.2 rfl)
  · exact .inl (by rw [into]; exact List.mem_singleton.2 rfl)
  · exact .inr ⟨_, next⟩
  · exact .inl (by rw [into]; exact List.mem_singleton.2 rfl)

variable {env : Env} {start : EntryStart} {received : start.Formed} {w : Witness R} {permits : HostPermits}
  {s : StrandId} {act : ActId}

/-- A stretch inside a loop leaves each root of the header's state at its place. -/
theorem since_places (covered : StepStaysCovered) (h : StaticPremises w permits src env start received) {q e : SPt}
    {eacts : List (Act (R.setting src))} {info : HeaderInfo}
    (into : SymCode.into (R.symbolic src) q = .header e eacts info) {st : State (R.setting src)}
    (state : R.stateAt src q = some st) {visited ms : List (Machine SourcePt)} {p : SPt}
    {previous a : ArrivalAt (R.setting src)} {earlier inputs : SValuation → Prop}
    (since : R.Since src s act (InBody R src q) q visited previous earlier ms p a inputs) {x : String}
    (root : (st.rootVer x).isSome = true) {z : Place} (at_ : previous.place x = some z) : a.place x = some z :=
  since_place covered h (fun _ _ _ within edge => body_shuts h.accepts h.reads h.laws into state root edge
    (body_edge h.reads into (acts_edge edge) within) within.1.1) since at_

end Kernel.DescribeProof.Headers
