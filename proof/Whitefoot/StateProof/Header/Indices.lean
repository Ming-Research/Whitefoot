module

public import Whitefoot.StateProof.Header.Targets

/-! # The opaque indices of a selected header path (REF-1) -/

@[expose] public section


namespace Kernel.HeaderPaths
open StateProof StateProof.HeaderArrived StateProof.HeaderSummary StateProof.SavedPaths

variable {σ : StateSetting} {T : Type} {tc : TypeCells T} {own : σ.Ty → Option T}

/-- The place steps above a run or unknown tail, with the header's names. -/
inductive Spine (σ : StateSetting) (tc : TypeCells T) (own : σ.Ty → Option T) :
    σ.Ty → SPath → List (StepR T) → Prop where
  | nil {ty} : Spine σ tc own ty [] []
  | field {ty u f i ss ps} :
    σ.field ty f = some (i, u) →
    Spine σ tc own u ss ps → Spine σ tc own ty (.field f :: ss) (.field i :: ps)
  | payload {ty u v f vs k i ss ps} :
    σ.variants ty = some vs → indexIn v vs = some k → σ.payloadField ty v f = some (i, u) →
    Spine σ tc own u ss ps → Spine σ tc own ty (.payload v f :: ss) (.payload k i :: ps)
  | index {ty u b i x ss ps} :
    own ty = some b → σ.element ty = some u → own u = tc.elem b → (tc.elem b).isSome = true →
    Spine σ tc own u ss ps → Spine σ tc own ty (.index x :: ss) (.index b i :: ps)

/-- Stop where the summary starts to keep a reference instead of names. -/
def front : List ShapeStep → SPath
  | [] | .run _ :: _ => []
  | .place s :: ss => s :: front ss

theorem front_path (d : HeaderLoc) : front d.steps = d.path := by
  unfold HeaderLoc.path
  generalize d.steps = ss
  induction ss with
  | nil => rfl
  | cons s ss ih => cases s <;> simp [front, ih]

theorem Steps.spine {ty ss ps} (h : Steps σ tc own ty ss ps) (key : String) :
    ∃ qs, qs <+: ps ∧ Spine σ tc own ty (namedFrom key (front ss)) qs ∧
      ((ss.all fun s => match s with | .place _ => true | .run _ => false) = true → qs = ps) := by
  induction h generalizing key with
  | nil => exact ⟨[], ⟨[], rfl⟩, .nil, fun _ => rfl⟩
  | run | entriesLength => exact ⟨[], ⟨_, rfl⟩, .nil, by simp⟩
  | @field ty u f i ss ps he _ ih =>
    obtain ⟨qs, ⟨tail, ht⟩, paired, full⟩ := ih (key ++ SStep.key (.field f))
    refine ⟨.field i :: qs, ⟨tail, by rw [List.cons_append, ht]⟩, .field he paired, ?_⟩
    intro all
    rw [List.all_cons] at all
    rw [full (Bool.and_eq_true_iff.mp all).2]
  | @payload ty u v f vs k i ss ps hv hk he _ ih =>
    obtain ⟨qs, ⟨tail, ht⟩, paired, full⟩ := ih (key ++ SStep.key (.payload v f))
    refine ⟨.payload k i :: qs, ⟨tail, by rw [List.cons_append, ht]⟩, .payload hv hk he paired, ?_⟩
    intro all
    rw [List.all_cons] at all
    rw [full (Bool.and_eq_true_iff.mp all).2]
  | @index ty u b i x ss ps hb hu he hs _ ih =>
    obtain ⟨qs, ⟨tail, ht⟩, paired, full⟩ := ih (key ++ "[]")
    refine ⟨.index b i :: qs, ⟨tail, by rw [List.cons_append, ht]⟩, .index hb hu he hs paired, ?_⟩
    intro all
    rw [List.all_cons] at all
    rw [full (Bool.and_eq_true_iff.mp all).2]

/-- Position of a subscript, counted from the root through all enclosing fields. -/
structure Hit (path : SPath) (tags : List StepTag) (x : String) : Prop where
  kinds : ((path.zip tags).all fun p => p.1.hasTag p.2) = true
  fits : tags.length ≤ path.length
  last : (path.take tags.length).getLast? = some (.index x)

theorem Hit.cons {ss tags x tag} {s : SStep} (h : Hit ss tags x) (kind : s.hasTag tag = true) :
    Hit (s :: ss) (tag :: tags) x := by
  refine ⟨?_, Nat.succ_le_succ h.fits, ?_⟩
  · simp only [List.zip_cons_cons, List.all_cons, kind, h.kinds, Bool.and_self]
  · rw [List.length_cons, List.take_succ_cons, List.getLast?_cons, h.last]
    rfl

def Pairs (j : Nat) (r : String) (root : SRoot) (pre : List StepTag) (ss : SPath) (ps : List (StepR T)) : Prop :=
  let syms := (headerSteps j r root pre ps).flatMap StepR.syms
  syms.length = ss.subscripts.length ∧
    ∀ e ∈ syms.zip ss.subscripts, ∃ tags, e.1 = .header j r root (pre ++ tags) 0 ∧ Hit ss tags e.2

theorem Pairs.skip {j r root pre ss} {ps : List (StepR T)} {s : SStep} {tag : StepTag}
    (h : Pairs j r root (pre ++ [tag]) ss ps) (kind : s.hasTag tag = true) :
    ∀ e ∈ ((headerSteps j r root (pre ++ [tag]) ps).flatMap StepR.syms).zip ss.subscripts,
      ∃ tags, e.1 = .header j r root (pre ++ tags) 0 ∧ Hit (s :: ss) tags e.2 := by
  intro e he
  obtain ⟨tags, eq, hit⟩ := h.2 e he
  exact ⟨tag :: tags, by simpa only [List.append_assoc, List.singleton_append] using eq, hit.cons kind⟩

theorem Spine.pairs {ty ss ps} (h : Spine σ tc own ty ss ps) (j : Nat) (r : String)
    (root : SRoot) (pre : List StepTag) : Pairs j r root pre ss ps := by
  induction h generalizing pre with
  | nil => exact ⟨rfl, fun _ he => nomatch he⟩
  | @field _ _ f i _ _ _ _ ih =>
    have tail := ih (pre ++ [.field i])
    exact ⟨tail.1, tail.skip (s := .field f) rfl⟩
  | @payload _ _ v f _ k i _ _ _ _ _ _ ih =>
    have tail := ih (pre ++ [.payload k i])
    exact ⟨tail.1, tail.skip (s := .payload v f) rfl⟩
  | @index _ _ b i x ss ps _ _ _ _ _ ih =>
    have tail := ih (pre ++ [.index])
    refine ⟨congrArg Nat.succ tail.1, ?_⟩
    intro e he
    change e ∈ (Sym.header j r root (pre ++ [.index]) 0, x) ::
      ((headerSteps j r root (pre ++ [.index]) ps).flatMap StepR.syms).zip ss.subscripts at he
    rcases List.mem_cons.1 he with rfl | he
    · exact ⟨[.index], rfl, by simp [SStep.hasTag], Nat.succ_le_succ (Nat.zero_le _), by simp⟩
    · exact tail.skip (s := .index x) rfl e he

private theorem onlySome {α : Type} {xs : List α} {f : α → Option String} {d : α} {x : String}
    (nd : xs.Nodup) (mem : d ∈ xs) (yes : f d = some x) (no : ∀ e ∈ xs, e ≠ d → f e = none) :
    xs.filterMap f = [x] := by
  induction xs with
  | nil => contradiction
  | cons e es ih =>
    rw [List.filterMap_cons]
    obtain ⟨apart, nd⟩ := List.nodup_cons.1 nd
    rcases List.mem_cons.1 mem with eq | rest
    · subst e
      rw [yes, List.filterMap_eq_nil_iff.2 (fun a ha => no a (List.mem_cons_of_mem _ ha) (by
        rintro rfl
        contradiction))]
    · rw [no e List.mem_cons_self (by rintro rfl; contradiction)]
      exact ih nd rest (fun a ha => no a (List.mem_cons_of_mem _ ha))

variable {E I : State σ} {h : HeaderInfo} {nexts : List (State σ)} {a0 a : ArrivalAt σ}
  {v0 v w : SValuation} {ls : List HeaderLoc} {d : HeaderLoc}
  {b : Body T} {pr : Nat → Query T → Bool} {j : Nat} {heads : Nat → Option String}
  {input : AState T} {g : Holder T} {loc : Loc T}

theorem lookup [DecidableEq T] (read : Reading tc own b pr j heads E I h input)
    (A : Arrived E I h nexts a0 a v0 v w) (mem : g ∈ input.holders) (req : required (reboundAt b j) g = true)
    (hr : (g.name, ls) ∈ h.summaries) (hd : d ∈ ls)
    (m : Matches tc own (headerSummaries E h) j g.name d loc)
    {tags x} (hit : Hit (h.indexPath g.name d.root d.path) tags x)
    (hx : x ∈ (h.indexPath g.name d.root d.path).subscripts) :
    identityIn heads (headerSummaries E h) (.header j g.name loc.known.root tags 0) = some x := by
  let S := headerSummaries E h
  let value := fun e : HeaderLoc =>
    if loc.known.root.isRootOf S e.root then (h.target (headerBases E h) g.name e).identity tags 0 else none
  have yes : value d = some x := by
    have root : loc.known.root.isRootOf S d.root = true := m.root
    simp only [value, root, ite_true, RefTarget.identity, HeaderInfo.target, hit.kinds, hit.last]
    exact ite_eq_left (Bool.and_eq_true_iff.mpr ⟨rfl, decide_eq_true hit.fits⟩)
  have no : ∀ e ∈ ls, e ≠ d → value e = none := by
    intro e he ne
    cases number : e.numbered with
    | true =>
      have short : (h.target (headerBases E h) g.name e).path = [] := by
        show h.indexPath g.name e.root e.path = []
        rw [numbered_path number]
        rfl
      simp [value, RefTarget.identity, short]
    | false =>
    have off : ¬ loc.known.root.isRootOf S e.root = true :=
      fun eq => ne (one_location A.ok hr he hd (read.distinct ls _ hr e he d hd _ eq m.root)
        (number.trans (unnumbered hx).symm))
    exact ite_eq_right off
  have one := onlySome (A.locations_nodup hr) hd yes no
  have listed : x ∈ h.indices :=
    List.mem_eraseDups.2 (List.mem_flatMap.2 ⟨_, hr, List.mem_flatMap.2 ⟨_, hd, hx⟩⟩)
  have isVal : S.isVal x = true := by
    unfold State.isVal
    rw [(summariesShape A.ok).indices x listed]
  obtain ⟨_, _, D⟩ := (summariesShape A.ok).done _ _ hr
  have summary : S.summaryOf (headSummary h.name g.name) = h.targets (headerBases E h) g.name ls := by
    unfold State.summaryOf
    change (match (headerSummaries E h).node? (h.summaryName g.name) with
      | some ⟨_, .val (.summary ts), _⟩ => ts
      | _ => []) = _
    rw [D.value]
  unfold identityIn
  simp only [Sym.keyed, read.ordinary g mem req, Bool.false_eq_true, ite_false, read.head]
  rw [summary, HeaderInfo.targets, List.filterMap_map]
  change (match (ls.filterMap value).eraseDups with
    | [y] => if S.isVal y then some y else none
    | _ => none) = _
  rw [one]
  change (if S.isVal x then some x else none) = _
  rw [ite_eq_left isVal]

/-- The recorded steps are a prefix of the ownership location. Every
symbol of that prefix has a partner. Plain targets use the whole path. -/
theorem alignment [DecidableEq T] (read : Reading tc own b pr j heads E I h input)
    (A : Arrived E I h nexts a0 a v0 v w) (mem : g ∈ input.holders) (req : required (reboundAt b j) g = true)
    (hr : (g.name, ls) ∈ h.summaries) (hd : d ∈ ls)
    (m : Matches tc own (headerSummaries E h) j g.name d loc) :
    let S := headerSummaries E h
    let path := h.indexPath g.name d.root d.path
    ∃ ty ps, S.versionType d.root [] = some ty ∧ ps <+: loc.known.steps ∧
      Spine σ tc own ty path ps ∧ (d.plain = true → ps = loc.known.steps) ∧
      (ps.flatMap StepR.syms).length = path.subscripts.length ∧
      ∀ e ∈ (ps.flatMap StepR.syms).zip path.subscripts, identityIn heads S e.1 = some e.2 := by
  obtain ⟨ty, ht, steps⟩ := m.typed
  rcases steps with steps | ⟨number, _⟩
  case inr =>
    have none_ : h.indexPath g.name d.root d.path = [] := by
      rw [numbered_path number]
      rfl
    simp only [none_]
    exact ⟨ty, [], ht, List.nil_prefix, .nil, (fun plain => by
      rw [numbered_nonplain number] at plain
      cases plain), rfl, (fun _ he => by cases he)⟩
  obtain ⟨ps, pref, paired, full⟩ := steps.spine (nameBase h g.name d.root)
  rw [front_path, ← indexPath_named] at paired
  have named : headerSteps j g.name loc.known.root [] ps = ps := by
    obtain ⟨tail, eq⟩ := pref
    have fix := m.named
    rw [← eq] at fix
    suffices ∀ (xs ys : List (StepR T)) (pre : List StepTag),
        headerSteps j g.name loc.known.root pre (xs ++ ys) = xs ++ ys →
        headerSteps j g.name loc.known.root pre xs = xs from this ps tail [] fix
    intro xs
    induction xs with
    | nil => exact fun _ _ _ => rfl
    | cons u us ih =>
      intro ys pre e
      rw [List.cons_append, headerSteps, List.cons.injEq] at e
      rw [headerSteps, e.1, ih ys _ e.2]
  have pairs := paired.pairs j g.name loc.known.root []
  unfold Pairs at pairs
  rw [named] at pairs
  refine ⟨ty, ps, ht, pref, paired, fun plain => full (Bool.and_eq_true_iff.mp plain).2, pairs.1, ?_⟩
  intro e he
  obtain ⟨tags, eq, hit⟩ := pairs.2 e he
  rw [eq, List.nil_append]
  exact lookup read A mem req hr hd m hit (List.of_mem_zip he).2

end Kernel.HeaderPaths
