module

public import Whitefoot.DescribeProof.Others.Edges
public import Whitefoot.DescribeProof.RootTypes.Proved

/-!
# A state has an atomic statement's root only where the statement is open

A state of an accepted program's symbolic code that has the root of the object
of an atomic statement is at a point where such a statement has begun and has
not completed, and its other roots that stand for a referent are the reference
parameters' (`root_open`). The root comes with the edge of the statement's
first row, and each edge that leaves the statement lets it go; between them the
walk over the function's code (`WalkOk`) keeps the statement open.

Nothing here formalizes a sentence of the specification: it is proof machinery
over the symbolic code.
-/

@[expose] public section


namespace Kernel.DescribeProof.AtomicPoints

open StateProof StateProof.Growing StateProof.ValueActs
open StateProof.Extend hiding Plain
open _root_.Kernel.DescribeProof.Formed (liveEdges Good symEdges_fine same_of_nodup_map tagClass_empty entryLoop
  prodAt stmtAt_length)
open RootTypes (Gives AllWanted Does At EdgeKeeps WalkOk Want WantArrived Clean Reached goneAt leaving
  rootTyOf_leaving base_all part_placed walk_ok entry_formed)
open Opening (opening Closed)

variable {σ : StateSetting} {f : SourceFn}

/-! ## The roots of atomic statements -/

/-- The root of the object of the atomic statement at `a`. -/
def RootAt (f : SourceFn) (a : SPos) (r : String) : Prop :=
  ∃ s x target, stmtAt f.body a = some s ∧ s.stmt.prod = "atomic_stmt" ∧ (x, target) ∈ atomicTargets s.stmt ∧
    r = rootOf a x

theorem RootAt.atomic {a : SPos} {r : String} (h : RootAt f a r) : AtomicAt f.body a := by
  obtain ⟨s, _, _, stands, kind, _⟩ := h
  unfold AtomicAt prodAt
  rw [stands, Option.map_some, kind]

theorem RootAt.referent {a : SPos} {r : String} (h : RootAt f a r) : ∃ x, r = referentName (binderName x (a ++ [0])) := by
  obtain ⟨_, x, _, _, _, _, same⟩ := h
  exact ⟨x, same⟩

/-- A root that stands for what a reference points to is a parameter's referent, or
the root of the object of an atomic statement that `on` holds of. -/
def OnlyWhere (f : SourceFn) (on : SPos → Prop) (r : String) : Prop :=
  referentBinding r ≠ none → (∃ x ∈ f.params, r = referentName x) ∨ ∃ a, RootAt f a r ∧ on a

theorem OnlyWhere.mono {on on' : SPos → Prop} {r : String} (h : OnlyWhere f on r)
    (sub : ∀ a, RootAt f a r → on a → on' a) : OnlyWhere f on' r := fun root => by
  rcases h root with param | ⟨a, is, at_⟩
  · exact .inl param
  · exact .inr ⟨a, is, sub a is at_⟩

/-- A name that stands for a referent is that of its binding's referent. -/
theorem referent_name {r x : String} (h : referentBinding r = some x) : r = referentName x := by
  unfold referentBinding at h
  split at h
  · rename_i rest chars
    obtain rfl := Option.some.inj h
    have back := congrArg List.reverse chars
    rw [List.reverse_reverse, List.reverse_cons] at back
    apply String.toList_injective
    rw [referentName, String.toList_append, String.toList_ofList, show "^".toList = ['^'] by decide]
    exact back
  · cases h

/-! ## Acts -/

/-- An act that opens no state gives a type to no root that is another place's. -/
theorem gives_own {act : Act σ} (h : opening act = false) {t : State σ} {r : String} {ty : σ.Ty}
    (g : Gives t act r ty) : referentBinding r = none := by
  cases act
  case declare x root v ver =>
    have g : r = root ∧ _ := g
    rw [g.1]
    simpa [opening] using h
  all_goals first
    | exact (g : False).elim
    | cases h

theorem own_nowhere {on : SPos → Prop} {r : String} (h : referentBinding r = none) : OnlyWhere f on r :=
  fun no => absurd h no

theorem wanted_of {W : String → σ.Ty → Prop} : ∀ {acts : List (Act σ)},
    (∀ act ∈ acts, ∀ t r ty, Gives t act r ty → W r ty) → ∀ st : State σ, AllWanted W st acts
  | [], _, _ => trivial
  | _ :: _, h, st => ⟨fun r ty g => h _ List.mem_cons_self st r ty g,
      wanted_of (fun act mem => h act (List.mem_cons_of_mem _ mem)) _⟩

theorem leaving_inj : ∀ {l l' : List String}, leaving (σ := σ) l = leaving l' → l = l'
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | a :: l, b :: l', h => by
    have h : Act.leave a :: leaving (σ := σ) l = Act.leave b :: leaving l' := h
    obtain ⟨h1, h2⟩ := List.cons.inj h
    rw [Act.leave.inj h1, leaving_inj h2]

open Classical in
/-- The roots an edge lets leave, where its acts do nothing else. -/
noncomputable def goneBy (e : SymEdge σ) : List String :=
  if h : e.call = none ∧ ∃ left, e.acts = leaving left then h.2.choose else []

theorem gone_lets {r : String} {e : SymEdge σ} (h : Lets r e) : r ∈ goneBy e := by
  obtain ⟨left, acts, mem⟩ := h.acts
  have is : e.call = none ∧ ∃ left, e.acts = leaving left := ⟨h.call, left, acts⟩
  unfold goneBy
  rw [dite_eq_left is, leaving_inj (is.2.choose_spec.symm.trans acts)]
  exact mem

theorem gone_acts {r : String} {e : SymEdge σ} (h : r ∈ goneBy e) :
    e.call = none ∧ ∃ left, e.acts = leaving left ∧ r ∈ left := by
  unfold goneBy at h
  split at h
  · rename_i is
    exact ⟨is.1, _, is.2.choose_spec, h⟩
  · cases h

/-- Acts that do one thing to the types of the roots do another, where the types they
give are wanted and the roots to leave are ones they do nothing but let leave. -/
theorem does_other {passes : Prop} {W W' : String → σ.Ty → Prop} {gone gone' : List String} {Q : State σ → Prop}
    {s : State σ} {acts : List (Act σ)} (d : Does passes W gone Q s acts)
    (wanted : ∀ act ∈ acts, ∀ t r ty, Gives t act r ty → W' r ty)
    (off : ∀ r ∈ gone', ∃ left, acts = leaving left ∧ r ∈ left) : Does passes W' gone' (fun _ => True) s acts := by
  obtain ⟨core, rest, eq, plain, _⟩ := d
  refine ⟨core, rest, eq, plain, fun _ => ⟨wanted_of (fun act mem => wanted act ?_) _, fun r hr => ?_, trivial⟩⟩
  · rw [eq]
    exact List.mem_append_left _ mem
  · obtain ⟨left, same, mem⟩ := off r hr
    by_cases there : r ∈ rest
    · exact .inl there
    · refine .inr ?_
      rw [eq] at same
      obtain ⟨c1, c2, rfl, h1, h2⟩ := List.map_eq_append_iff.1 same.symm
      obtain rfl := leaving_inj (σ := σ) (l := c2) (l' := rest) h2
      have h1 : leaving c1 = core := h1
      rw [← h1, rootTyOf_leaving, ite_eq_left ((List.mem_append.1 mem).resolve_right there)]

/-! ## Headers -/

/-- The atomic statements open at the point after a loop's header are those around
the loop. -/
theorem header_open {body : List Tree} {pos q : SPos} {phase : Nat} (h : entryLoop body pos phase = some q)
    {a : SPos} (atomic : AtomicAt body a) : Open body a pos phase ↔ Around body a q := by
  have odd : q.length % 2 = 1 ∧ ¬ AtomicAt body q := by
    have kind := Formed.header_kind h
    refine ⟨?_, fun at' => ?_⟩
    · rcases kind with kind | kind <;>
      · unfold prodAt at kind
        obtain ⟨s, stands, _⟩ := Option.map_eq_some_iff.1 kind
        exact stmtAt_length _ _ _ stands
    · rcases kind with kind | kind <;>
      · rw [AtomicAt, kind] at at'
        exact absurd (Option.some.inj at') (by decide)
  have shape : closedPhase phase = false ∧ phase ≠ 7 ∧ (pos = q ∨ ∃ j, pos = q ++ [0] ++ [j]) := by
    rcases Formed.entryLoop_cases h with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl, _⟩ | ⟨_, j, _, _, _, rfl, rfl⟩
    · exact ⟨rfl, by decide, .inl rfl⟩
    · exact ⟨rfl, by decide, .inl rfl⟩
    · exact ⟨rfl, by decide, .inr ⟨j, rfl⟩⟩
  constructor
  · intro o
    have around := o.2.resolve_right fun e => shape.2.1 e.2.1
    rcases shape.2.2 with rfl | ⟨j, rfl⟩
    · exact around
    · have pre := prefix_snoc around.2.1 around.2.2
      have pre := prefix_snoc pre fun e => by
        have := atomic.odd
        rw [e, List.length_append, List.length_singleton] at this
        omega
      exact ⟨atomic, pre, fun e => odd.2 (e ▸ atomic)⟩
  · intro around
    refine ⟨shape.1, .inl ?_⟩
    rcases shape.2.2 with rfl | ⟨j, rfl⟩
    · exact around
    · exact around.trans ((List.prefix_append _ _).trans (List.prefix_append _ _))

/-! ## The walk -/

section Walk

variable {prm : RowParams} {src : Source} {sp : SourceStateParams σ} {bound : List (String × Owned)}
  {settled : List (SPt × HeaderInfo)} {sig : EntrySig σ} {S : SPt → Option (State σ)}
  {jump : SPos → SPos → Prop}

/-- A root of a function's entry state that stands for a referent is a parameter's. -/
theorem entry_nowhere (reads : StateReading src prm sp bound) (laws : StateLaws σ) (hf : f ∈ src.fns)
    (entry : sp.entry f = some sig) (formed : sig.formed = true) {r : String} {ty : σ.Ty}
    (h : (stateAtEntry σ sig).rootTyOf r = some ty) {on : SPos → Prop} : OnlyWhere f on r := by
  intro ref
  obtain ⟨p, hp, h⟩ := RootTypes.rootTyOf_entry laws formed h
  have param : p.1 ∈ f.params := by
    obtain ⟨sig', entry', _, names, _⟩ := reads.entry f hf
    rw [entry] at entry'
    cases entry'
    rw [← names]
    exact List.mem_map.2 ⟨p, hp, rfl⟩
  rcases h with ⟨same, _⟩ | ⟨_, same, _⟩
  · obtain ⟨x, is⟩ := Option.ne_none_iff_exists'.1 ref
    exact absurd (same.symm.trans (referent_name is))
      (RootTypes.binding_no_referent reads hf (List.mem_append_left _ param) x)
  · exact .inl ⟨p.1, param, same⟩

/-- The walk over a function's code keeps an atomic statement open where its object's
root is in the state, and so it does where a point has the state of another statement's
that the same atomic statements are around. -/
theorem open_walk_by {J : SPos → SPos → Prop} (reads : StateReading src prm sp bound) (laws : StateLaws σ)
    (hf : f ∈ src.fns) (flat : Flat f.body) (entry : sp.entry f = some sig) (formed : sig.formed = true)
    (O : WalkOk prm sp src f settled sig S jump (WantArrived prm sp src f) (Want prm sp src f)
      (fun _ => Clean prm sp src f) (Reached prm sp src f) (fun e => goneAt prm src f e.src.pos e.src.phase))
    (known : ∀ e ∈ liveEdges prm sp src f, ∀ st, S (SPt.of e.src) = some st →
      At (WantArrived prm sp src f) (Reached prm sp src f) e.src.pos e.src.phase st)
    (beside : ∀ pos pos', J pos pos' → ∀ a, Around f.body a pos → Around f.body a pos') :
    WalkOk prm sp src f settled sig S J (fun pos phase r _ => OnlyWhere f (Open f.body · pos phase) r)
      (fun pos phase r _ => OnlyWhere f (fun a => Open f.body a pos phase ∨ a = pos ∧ phase = 0) r)
      (fun q r _ => OnlyWhere f (Around f.body · q) r) (fun _ _ _ => True) goneBy := by
  have opens : ∀ e ∈ liveEdges prm sp src f, ∀ act ∈ e.acts, ∀ t r ty, Gives t act r ty →
      OnlyWhere f (fun a => Open f.body a e.src.pos e.src.phase ∨ a = e.src.pos ∧ e.src.phase = 0) r := by
    intro e he act mem t r ty g
    have at_ := (Formed.live_at _ _ _ _ he).1
    by_cases first : prodAt f.body e.src.pos = some "atomic_stmt" ∧ e.src.phase = 0
    · obtain ⟨s0, stands, kind⟩ := Option.map_eq_some_iff.1 first.1
      obtain ⟨_, _, all, _⟩ := symEdges_first stands first.2 kind e at_
      rcases all act mem with h | ⟨x, target, targets, v, ty', ver, rfl⟩
      · exact own_nowhere (gives_own h g)
      · exact fun _ => .inr ⟨e.src.pos, ⟨s0, x, target, stands, kind, targets, g.1⟩, .inr ⟨rfl, first.2⟩⟩
    · exact own_nowhere (gives_own (Opening.symEdges_shut prm sp src (fun kind zero => first ⟨kind, zero⟩) e at_ act mem) g)
  have stays : ∀ e ∈ liveEdges prm sp src f, ∀ r,
      OnlyWhere f (fun a => Open f.body a e.src.pos e.src.phase ∨ a = e.src.pos ∧ e.src.phase = 0) r → r ∉ goneBy e →
        OnlyWhere f (Open f.body · e.dst.pos e.dst.phase) r := by
    intro e he r way off root
    have at_ := (Formed.live_at _ _ _ _ he).1
    have live := (Formed.live_edge he).2
    rcases way root with param | ⟨a, is, open_⟩
    · exact .inl param
    obtain ⟨s0, x, target, stands, kind, targets, rfl⟩ := id is
    rcases open_ with o | ⟨rfl, zero⟩
    · rcases o.2 with around | ⟨rfl, seven, _⟩
      · by_cases twelve : e.src.phase = 12
        · obtain ⟨b, t, found, stands', lets⟩ := symEdges_twelve twelve e at_
          obtain rfl := Option.some.inj ((flat.innermost around).symm.trans found)
          obtain rfl := Option.some.inj (stands.symm.trans stands')
          exact absurd (gone_lets (lets _ _ targets)) off
        · exact .inr ⟨a, is, (symEdges_inside prm sp src flat e at_).1 live a ⟨around, o.1, twelve⟩⟩
      · exact absurd (gone_lets (symEdges_seven stands seven kind e at_ _ _ targets)) off
    · exact .inr ⟨_, is, (symEdges_first stands zero kind e at_).2.1 _ (.inr rfl)⟩
  have loops : ∀ e ∈ liveEdges prm sp src f, ∀ q, Formed.headerOf e.passed = some q →
      entryLoop f.body e.dst.pos e.dst.phase = some q := fun e he q headed =>
    (Formed.live_arrives prm sp src f e he).1.1.symm.trans headed
  refine { cleanEntry := fun r ty h => h.mono fun a is around => ?_
           cleanHead := fun e he q headed r ty h => h.mono fun a is around =>
             (header_open (loops e he q headed) is.atomic).2 around
           wantWay := fun _ _ _ _ h => h.mono fun _ _ => .inl
           stable := fun _ _ => RootTypes.stable_true
           entry := fun r ty h => entry_nowhere reads laws hf entry formed h
           moved := fun pos pos' jump _ _ h => h.mono fun a _ o =>
             ⟨o.1, o.2.elim (fun around => .inl (beside pos pos' jump a around)) fun own => absurd own.2.1 (by decide)⟩
           resPlain := fun _ _ => trivial
           resHeader := fun _ _ _ _ => trivial
           resJoin := fun _ _ _ _ _ _ _ => trivial
           edge := fun e he st hst _ => ?_
           left := fun e he r ty way off => ⟨stays e he r way off, fun q headed => (stays e he r way off).mono
             fun a is o => (header_open (loops e he q headed) is.atomic).1 o⟩
           binder := fun e he q o b own headed opened counted => ?_ }
  · exact absurd (List.prefix_nil.1 around.2.1) (ne_nil_of_odd is.atomic.odd)
  · have old := O.edge e he st hst (known e he st hst)
    have closed := (symEdges_inside prm sp src flat e (Formed.live_at _ _ _ _ he).1).2
    refine ⟨fun called => does_other (old.acts called) (opens e he) fun r hr => (gone_acts hr).2,
      fun _ _ _ => wanted_of (opens e he) _, fun call called t w val => does_other (old.after call called t w val)
        (fun act mem _ r ty g => own_nowhere (gives_own (closed call called act mem) g)) fun r hr => ?_⟩
    have none_ := (gone_acts hr).1
    rw [called] at none_
    cases none_
  · obtain ⟨called, passes, has⟩ := O.binder e he q o b own headed opened counted
    exact ⟨called, passes, fun st hst _ hf => has st hst (known e he st hst) hf⟩

/-- The same in a code whose every point has the state of its own edges. -/
theorem open_walk (reads : StateReading src prm sp bound) (laws : StateLaws σ) (hf : f ∈ src.fns) (flat : Flat f.body)
    (entry : sp.entry f = some sig) (formed : sig.formed = true)
    (O : WalkOk prm sp src f settled sig S jump (WantArrived prm sp src f) (Want prm sp src f)
      (fun _ => Clean prm sp src f) (Reached prm sp src f) (fun e => goneAt prm src f e.src.pos e.src.phase))
    (known : ∀ e ∈ liveEdges prm sp src f, ∀ st, S (SPt.of e.src) = some st →
      At (WantArrived prm sp src f) (Reached prm sp src f) e.src.pos e.src.phase st) :
    WalkOk prm sp src f settled sig S (fun _ _ => False) (fun pos phase r _ => OnlyWhere f (Open f.body · pos phase) r)
      (fun pos phase r _ => OnlyWhere f (fun a => Open f.body a pos phase ∨ a = pos ∧ phase = 0) r)
      (fun q r _ => OnlyWhere f (Around f.body · q) r) (fun _ _ _ => True) goneBy :=
  open_walk_by reads laws hf flat entry formed O known fun _ _ no => no.elim

end Walk

/-! ## The program's code -/

/-- A root of a state of an accepted program's symbolic code that stands for a referent
is a reference parameter's, or that of an atomic statement's object at a point where
such a statement is open. -/
theorem root_open (R : Reader) (src : SourceProgram) (accepts : R.Accepts src) (reads : R.Reads src)
    (laws : StateLaws (R.setting src)) {f : SourceFn} (hf : f ∈ (R.source src).fns) {pt : SourcePt}
    (fn : pt.fn = f.name) (caller : pt.caller = none) {st : State (R.setting src)}
    (state : stateAt (R.symbolic src) (R.derives src) (SPt.of pt) = some st) {r ver : String}
    (has : st.rootVer r = some ver) (ref : referentBinding r ≠ none) :
    (∃ x ∈ f.params, r = referentName x) ∨ ∃ b, RootAt f b r ∧ Open f.body b pt.pos pt.phase := by
  obtain ⟨settled, sig, entry, counts, P, _⟩ := part_placed R src accepts reads laws hf
  obtain ⟨rootTy, pageTy, map⟩ := RootTypes.map_read reads hf
  have O := walk_ok (S := stateAt (R.symbolic src) (R.derives src)) (jump := fun _ _ => False) reads laws hf
    map entry (entry_formed P entry) counts
  have known : ∀ e ∈ liveEdges (R.params src) (R.stateParams src) (R.source src) f, ∀ st,
      stateAt (R.symbolic src) (R.derives src) (SPt.of e.src) = some st →
      At (WantArrived (R.params src) (R.stateParams src) (R.source src) f)
        (Reached (R.params src) (R.stateParams src) (R.source src) f) e.src.pos e.src.phase st := by
    intro e he st hst
    obtain ⟨_, efn, ecaller⟩ := Formed.live_at _ _ _ _ he
    rw [SPt.of_plain ecaller] at hst
    exact (base_all laws (P.states laws entry) entry O _ st hst efn).1 (.inl tagClass_empty) st hst
  have W := open_walk reads laws hf (not_nested accepts.contexts hf) entry (entry_formed P entry) O known
  rw [SPt.of_plain caller] at state
  have at_ := (base_all laws (P.states laws entry) entry W _ st state fn).1 (.inl tagClass_empty) st state
  obtain ⟨ty, ht⟩ := Writes.version_typed at_.wf has
  exact at_.typed r ty (RootTypes.rootTyOf_some has ht) ref

end Kernel.DescribeProof.AtomicPoints
