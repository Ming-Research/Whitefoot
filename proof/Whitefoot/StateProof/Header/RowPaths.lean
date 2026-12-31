module

public import Whitefoot.StateProof.Header.CarriedReads
public import Whitefoot.OwnProofs.CaptureEdges

/-! # The references of a row follow its history

A row binds some references and keeps the others. The state after each event
is read together with the event, so the target of a reference has the path the
row's history records for it, also where a target selects nothing. -/

@[expose] public section


namespace Kernel.HeaderPaths

open StateProof CaptureArrival

variable {σ : StateSetting} {C P T : Type} [Code C P] [DecidableEq T]

/-- The indices written below a reference that is read through. The target of
the new reference has the old one's indices and then `more`. An old target that
goes on past the known steps, or stops before a selection of several slots,
gets no index the known steps would misplace. -/
structure Extends (I S : State σ) (v u : SValuation) (val : Valuation) (from_ to : RefTarget)
    (steps : List (StepR T)) (ls : List (Loc T)) : Prop where
  root : ∀ r : SRoot, r.isRootOf I from_.root = true → r.isRootOf S to.root = true
  path : ∃ more, to.path.subscripts = from_.path.subscripts ++ more ∧
    (∀ (k : Nat) y i, more[k]? = some y → (steps.flatMap StepR.syms)[k]? = some i →
      contentIndex (evalAll σ u S) y = some (Int.ofNat (val i))) ∧
    ∀ l ∈ ls, l.known.root.isRootOf I from_.root = true →
      match l with
      | .path p => (p.steps.flatMap StepR.syms).length = from_.path.subscripts.length ∨
          from_.path.subscripts.length ≤ (p.steps.flatMap StepR.syms).length ∧ more = []
      | .cover a .. => (a.steps.flatMap StepR.syms).length ≤ from_.path.subscripts.length ∨ more = []
  same : ∀ y ∈ from_.path.subscripts, contentIndex (evalAll σ u S) y = contentIndex (evalAll σ v I) y

omit [DecidableEq T] in
/-- A projection of an aligned reference is aligned with the extended path. -/
theorem Aligned.extended {I S : State σ} {v u : SValuation} {val : Valuation} {name src : String}
    {steps : List (StepR T)} {ls : List (Loc T)} {l : Loc T} (mem : l ∈ ls) (here : Aligned I v val src l)
    (forms : ∀ t, Picks I v src t → ∃ t', Picks S u name t' ∧ Extends I S v u val t t' steps ls) :
    Aligned S u val name (l.extend steps) := by
  obtain ⟨t, picked, rooted, reads⟩ := here
  obtain ⟨t', now, ext⟩ := forms t picked
  obtain ⟨more, path, new, level⟩ := ext.path
  have bound := level l mem rooted
  refine ⟨t', now, ?_, ?_⟩
  · have same : (l.extend steps).known.root = l.known.root := by cases l <;> rfl
    rw [same]
    exact ext.root _ rooted
  intro k y i atY atI
  rw [path] at atY
  have old : k < t.path.subscripts.length → (l.known.steps.flatMap StepR.syms)[k]? = some i →
      contentIndex (evalAll σ u S) y = some (Int.ofNat (val i)) := by
    intro lt known
    rw [List.getElem?_append_left lt] at atY
    rw [ext.same y (List.mem_of_getElem? atY)]
    exact reads k y i atY known
  cases l with
  | path p =>
    have atI : (p.steps.flatMap StepR.syms ++ steps.flatMap StepR.syms)[k]? = some i := by
      rw [← List.flatMap_append]
      exact atI
    have bound : (p.steps.flatMap StepR.syms).length = t.path.subscripts.length ∨
      t.path.subscripts.length ≤ (p.steps.flatMap StepR.syms).length ∧ more = [] := bound
    by_cases lt : k < t.path.subscripts.length
    · refine old lt ?_
      have inside : k < (p.steps.flatMap StepR.syms).length := by
        rcases bound with eq | ⟨le, _⟩ <;> omega
      rw [List.getElem?_append_left inside] at atI
      exact atI
    · have ge := Nat.le_of_not_lt lt
      rw [List.getElem?_append_right ge] at atY
      rcases bound with eq | ⟨_, none_⟩
      · rw [← eq] at atY ge
        rw [List.getElem?_append_right ge] at atI
        exact new _ y i atY atI
      · rw [none_] at atY
        simp at atY
  | cover a tgt suffix measured =>
    have atI : (a.steps.flatMap StepR.syms)[k]? = some i := atI
    have bound : (a.steps.flatMap StepR.syms).length ≤ t.path.subscripts.length ∨ more = [] := bound
    by_cases lt : k < t.path.subscripts.length
    · exact old lt atI
    · rcases bound with le | none_
      · have inside := (List.getElem?_eq_some_iff.1 atI).1
        omega
      · rw [List.getElem?_append_right (Nat.le_of_not_lt lt), none_] at atY
        simp at atY

/-- The states a row's events pass, and what the source's reading says of each
event: a reference it does not bind keeps its version, and one it forms has the
written path, whose operands are read there. -/
structure RowStates (d : RowDone C P T) (at_ : Nat → State σ) (reads : Nat → SValuation) (val : Valuation) : Prop where
  grows : ∀ k < d.node.evs.length, Between (at_ k) (at_ k) (at_ (k+1)) (reads k) (reads (k+1))
  kept : ∀ pre e post, d.node.evs = pre ++ e :: post → ∀ g ∈ (d.captures pre).input.holders,
    g.name ∉ e.boundRefs → g.name ∉ e.begun → ∀ ver, (at_ pre.length).rootVer g.name = some ver →
      (at_ (pre.length + 1)).rootVer g.name = some ver ∧
      ∀ t ∈ (at_ pre.length).targetsOf (at_ pre.length).nodes.length ver,
        (reads (pre.length + 1)).holds t.cond = (reads pre.length).holds t.cond
  begun : ∀ pre e post, d.node.evs = pre ++ e :: post → ∀ name ∈ e.begun,
    ∃ t, Picks (at_ (pre.length + 1)) (reads (pre.length + 1)) name t ∧
      (SRoot.state name).isRootOf (at_ (pre.length + 1)) t.root = true
  written : ∀ pre e post, d.node.evs = pre ++ e :: post → ∀ name p, e.formedPlace d.context name = some p →
    holderOf d.context p = none → ∃ t, Picks (at_ (pre.length + 1)) (reads (pre.length + 1)) name t ∧
      p.root.isRootOf (at_ (pre.length + 1)) t.root = true ∧
      Positions (at_ (pre.length + 1)) (reads (pre.length + 1)) t p.steps val
  projected : ∀ pre e post, d.node.evs = pre ++ e :: post → ∀ name src steps,
    e.formedPlace d.context name = some ⟨.binding src, .deref :: steps⟩ →
    ∀ g ∈ (d.captures pre).input.holders, g.name = src → g.invalid = none →
    ∀ t, Picks (at_ pre.length) (reads pre.length) src t →
      ∃ t', Picks (at_ (pre.length + 1)) (reads (pre.length + 1)) name t' ∧
        Extends (at_ pre.length) (at_ (pre.length + 1)) (reads pre.length) (reads (pre.length + 1)) val t t'
          steps g.targets

/-- Each path of the row's history is the path of the state's one target. -/
theorem RowStates.follows {d : RowDone C P T} {at_ : Nat → State σ} {reads : Nat → SValuation} {val : Valuation}
    (row : RowStates d at_ reads val) {tracks : Holder T → Loc T → Prop}
    (start : ∀ g ∈ d.input.holders, g.invalid = none →
      ∀ L ∈ g.targets, tracks g L → Aligned (at_ 0) (reads 0) val g.name L) :
    ∀ (rev post : List (Ev T)), d.node.evs = rev.reverse ++ post →
      ∀ g ∈ (d.captures rev.reverse).input.holders, g.invalid = none →
        ∀ L ∈ g.targets, CaptureArrival.history d tracks rev g L →
        Aligned (at_ rev.length) (reads rev.length) val g.name L
  | [], _, _, g, mem, valid, L, hL, track => by
    have input : (d.captures []).input = d.input := (d.capturePositions []).2.2.1
    exact start g (input ▸ mem) valid L hL track
  | e :: rev, post, split, g, mem, valid, L, hL, track => by
    have split' : d.node.evs = rev.reverse ++ e :: post := by
      rw [split, List.reverse_cons, List.append_assoc]
      rfl
    have earlier := RowStates.follows row start rev (e :: post) split'
    have len : rev.reverse.length = rev.length := List.length_reverse
    have track : EventOrigin d rev.reverse e (CaptureArrival.history d tracks rev) g L := track
    show Aligned (at_ (rev.length + 1)) (reads (rev.length + 1)) val g.name L
    cases track with
    | kept before unbound unopened prior =>
      have here := earlier g before valid L hL prior
      obtain ⟨t, ⟨ver, root, _⟩, _⟩ := id here
      have facts := row.kept _ e post split' g before unbound unopened ver (len ▸ root)
      rw [len] at facts
      have lt : rev.length < d.node.evs.length := by
        rw [split', List.length_append, List.length_reverse, List.length_cons]
        omega
      have grows := row.grows _ lt
      exact here.moved (grows.follows root root facts.1 facts.2) grows.formalAfter rfl (List.prefix_refl _)
        fun _ _ => rfl
    | atomic opens =>
      obtain ⟨t, picked, rooted⟩ := row.begun _ e post split' g.name opens
      rw [len] at picked rooted
      refine ⟨t, picked, rooted, ?_⟩
      intro k y i _ atI
      simp [Loc.known] at atI
    | formed x slot source written origin =>
      cases origin with
      | direct free =>
        obtain ⟨t, picked, rooted, values⟩ := row.written _ e post split' g.name _ written free
        rw [len] at picked rooted values
        exact ⟨t, picked, rooted, values⟩
      | @through src steps parent l holder found usable member prior =>
        have before := List.mem_of_find?_eq_some found
        have named : parent.name = src := by simpa using List.find?_some found
        have here := earlier parent before usable l member prior
        rw [named] at here
        have forms := row.projected _ e post split' g.name src steps written parent before named usable
        rw [len] at forms
        exact here.extended member forms

/-- What a completed row leaves for the edge out of it. -/
theorem RowStates.finished {d : RowDone C P T} {at_ : Nat → State σ} {reads : Nat → SValuation} {val : Valuation}
    (row : RowStates d at_ reads val) {tracks : Holder T → Loc T → Prop}
    (start : ∀ g ∈ d.input.holders, g.invalid = none →
      ∀ L ∈ g.targets, tracks g L → Aligned (at_ 0) (reads 0) val g.name L) :
    ∀ g ∈ d.output.holders, g.invalid = none →
      ∀ L ∈ g.targets, CaptureArrival.history d tracks d.node.evs.reverse g L →
      Aligned (at_ d.node.evs.length) (reads d.node.evs.length) val g.name L := by
  have all := row.follows start d.node.evs.reverse [] (by simp)
  rw [List.reverse_reverse, List.length_reverse, (d.capturePositions d.node.evs).2.2.1, ← d.output_after] at all
  exact all

/-- An edge keeps the paths of the references its destination does not rename. -/
theorem carried_over {d : RowDone C P T} {j : Nat} {G : TargetMap} {tracks : Holder T → Loc T → Prop}
    {next : Valuation} {I S : State σ} {v u : SValuation} (formal : ∀ x, S.formal? x = I.formal? x)
    (done : ∀ g ∈ d.output.holders, g.invalid = none → ∀ L ∈ g.targets,
      CaptureArrival.history d tracks d.node.evs.reverse g L → Aligned I v (d.R.val d.m d.f) g.name L)
    {x : Holder T} {L : Loc T} (track : Arrived d j G tracks next x L) (off : x.name ∉ reboundAt d.b j)
    (usable : ∀ g ∈ d.output.holders, g.name = x.name → g.invalid = none) (follows : Follows I S v u x.name) :
    Aligned S u next x.name L := by
  obtain ⟨g, mem, same, w, tr, root, _, keep⟩ := track
  obtain ⟨steps, values⟩ := keep off
  have here := done g mem (usable g mem same) w.loc tr.1.member tr.2.1
  rw [same] at here
  exact here.moved follows formal root steps fun i hi => values i (Loc.mem_syms_of_known hi)

/-- The edge into a header gives each reference it renames the target the state
selects, with the integers of the path before the renaming. -/
theorem edge_selects {d : RowDone C P T} {j : Nat} {G : TargetMap} {tracks : Holder T → Loc T → Prop}
    {next : Valuation} {tc : TypeCells T} {own : σ.Ty → Option T} {b : Body T} {pr : Nat → Query T → Bool}
    {heads : Nat → Option String} {input : AState T} {E I : State σ} {h : HeaderInfo} {nexts : List (State σ)}
    {a0 a : ArrivalAt σ} {v0 v : SValuation} {rt : Root → Option T} {act : ActId}
    (read : Reading tc own b pr j heads E I h input)
    (A : HeaderArrived.Arrived E I h nexts a0 a v0 v (h.atArrival E I a v (h.indexValues I v)))
    (path : Corresponds tc own rt b j heads input E I h a act v (h.atArrival E I a v (h.indexValues I v))
      (h.atArrival E I a v (h.indexValues I v)))
    (done : ∀ g ∈ d.output.holders, g.invalid = none → ∀ L ∈ g.targets,
      CaptureArrival.history d tracks d.node.evs.reverse g L → Aligned I v (d.R.val d.m d.f) g.name L)
    {x : Holder T} (mem : x ∈ input.holders) (req : required (reboundAt b j) x = true)
    (placed : a.place x.name = some (Place.binding act x.name))
    (live : σ.refValid a.history (Place.binding act x.name).root = true)
    (facts : LocalFacts tc own rt E h j a (h.atArrival E I a v (h.indexValues I v)) act x)
    {L : Loc T} (track : CaptureArrival.Arrived d j G tracks next x L) (renamed : x.name ∈ reboundAt d.b j)
    (usable : ∀ g ∈ d.output.holders, g.name = x.name → g.invalid = none) :
    Selects tc own j E I h v (h.atArrival E I a v (h.indexValues I v)) next x L := by
  obtain ⟨g, out, same, w, tr, root, turn, _⟩ := track
  obtain ⟨agree, retained⟩ := turn renamed
  have here := done g out (usable g out same) w.loc tr.1.member tr.2.1
  rw [same] at here
  obtain ⟨t, picked, rooted, reads⟩ := here
  exact delivered_selects read A path mem req placed live facts picked rooted reads root agree retained

#print axioms RowStates.finished
#print axioms edge_selects

end Kernel.HeaderPaths
