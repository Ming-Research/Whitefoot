module

public import Whitefoot.SafetyProof.HostInstance
public import Whitefoot.StateProof.SuppliedComparison
public import Whitefoot.CallProof.Arguments
public import Whitefoot.StateCallsAgree
public import Whitefoot.DescribeStatements.Premises

@[expose] public section

namespace Kernel.MemberEntry
open StateProof.SuppliedComparison

variable {T K : Type} {actual formal : Boundary T K} {i : Nat}
  {args : List CallArg} {paths : List CodePath} {p : CodePath}

/-- The row writes the entire reference at this ordinal. -/
def WholeWrite (b : Boundary T K) (i : Nat) : Prop :=
  ∃ e ∈ b.row, e.cat = .writes ∧ e.steps = [] ∧ b.params.findIdx? (·.name == e.root) = some i

theorem WholeWrite.effect (w : WholeWrite actual i)
    (arg : args[i]? = some (.ref paths)) (choice : p ∈ paths) :
    (⟨i, ⟨true, p⟩, some []⟩ : CallEffect) ∈ actual.substRow args := by
  obtain ⟨e, mem, cat, steps, idx⟩ := w
  refine List.mem_flatMap.mpr ⟨e, mem, ?_⟩
  simp only [idx, arg]
  exact List.mem_map.mpr ⟨p, choice, by simp [cat, steps]⟩

variable [DecidableEq T] [TypeSys T] [ContractReads K]

/-- On the formal's self paths no proper prefix can hide a missing write.
The site vector itself might have both a path and a proper prefix of it. -/
theorem WholeWrite.formalAt (w : WholeWrite actual i)
    (agree : agrees actual formal args = true)
    {param : BoundaryParam T} (atParam : formal.params[i]? = some param)
    (ref : param.mode ≠ .owned) : WholeWrite formal i := by
  let path : CodePath := ⟨.refParam param.name, []⟩
  have atSelf : (selfArgs formal)[i]? = some (.ref [path]) := by
    simp [selfArgs, atParam, ref, path]
  have rows := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp agree).1).2).1
  obtain ⟨f, mem, cov⟩ := List.any_eq_true.mp
    (List.all_eq_true.mp rows _ (w.effect atSelf List.mem_cons_self))
  obtain ⟨e, listed, part⟩ := List.mem_flatMap.mp mem
  cases idx : formal.params.findIdx? (·.name == e.root) with
  | none => simp [idx] at part
  | some j =>
    have same : i = j := by
      simp only [idx] at part
      split at part
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp part
        exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
          (Bool.and_eq_true_iff.mp cov).1).1).1
      · cases part
    subst j
    simp only [idx, atSelf, List.map_singleton, List.mem_singleton] at part
    subst f
    simp [covers, path] at cov
    exact ⟨e, listed, cov.1, cov.2, idx⟩

theorem updateEffect {m : Bool} {reads : List CodePath} {name : String}
    (arg : args[i]? = some (.byValue m (some p) reads name)) :
    (⟨i, ⟨m, p⟩, none⟩ : CallEffect) ∈ byValueEffects args := by
  refine List.mem_flatMap.mpr ⟨i, List.mem_range.mpr (List.getElem?_eq_some_iff.mp arg).choose, ?_⟩
  simp [arg]


variable {site : CallSite} {self : Boundary T K} {o : OverlapAt T}

/-- The region reading gives a row entry. Distinct signature names make
its first lookup coincide with the ordinal of the captured value. -/
theorem HostWriteAt.boundary {R : Reader} {src : SourceProgram} {target : CallTarget}
    {sig ty written d fn writes hs q} {tyOf : T → (R.setting src).Ty} {path : List String}
    (selected : HostWriteAt (R.setting src) sig hs i q)
    (ag : DeclarationAgrees R src target sig ty written d)
    (kind : target.kind = .host fn writes false)
    (views : CallViewsAgree sig.fn sig tyOf actual)
    (binding : SuppliedBinding path target.name site actual formal) :
    WholeWrite actual i ∧ WholeWrite formal i := by
  obtain ⟨x, a, _, _, arg, name, _⟩ := selected
  obtain ⟨r, hr, eq⟩ := List.mem_map.mp name
  have whole := (ag.host _ _ _ kind).2.2.2.1 r (by rwa [← ag.name])
  obtain ⟨y, region⟩ := r
  change y = x at eq
  subst y
  change region = _ at whole
  subst region
  obtain ⟨ss, entry, writtenAsWhole⟩ :=
    regionsWritten_left (Bool.and_eq_true_iff.mp views.regions).2 hr
  have empty : ss = [] := by
    have h : ss.map declaredStep = [] := of_decide_eq_true writtenAsWhole
    simpa using h
  subst ss
  obtain ⟨e, mem, same⟩ := List.mem_map.mp entry
  obtain ⟨root, steps⟩ := Prod.mk.inj same
  obtain ⟨listed, cat⟩ := List.mem_filter.mp mem
  have here : (actual.params.map (·.name))[i]? = some x := by
    rw [← views.params, List.getElem?_map, arg]
    rfl
  rw [List.getElem?_map] at here
  obtain ⟨param, atParam, named⟩ := Option.map_eq_some_iff.mp here
  have unique : (actual.params.map (·.name)).Nodup := by
    rw [← views.params]
    exact List.pairwise_map.mpr (StateProof.params_apart ag.formed).1
  have row : WholeWrite actual i := by
    refine ⟨e, listed, beq_iff_eq.mp cat, steps, ?_⟩
    obtain ⟨lt, hp⟩ := List.getElem?_eq_some_iff.mp atParam
    refine List.findIdx?_eq_some_iff_getElem.mpr ⟨lt, ?_, fun j less matchName => ?_⟩
    · exact beq_iff_eq.mpr (by rw [hp, named, root])
    · exact List.pairwise_iff_getElem.mp (List.pairwise_map.mp unique) j i _ lt less
        (by rw [hp, named, ← root]; exact beq_iff_eq.mp matchName)
  refine ⟨row, ?_⟩
  unfold SuppliedBinding at binding
  split at binding
  · exact binding.symm ▸ row
  have ref := views.modes _ (List.mem_of_getElem? arg) _ (List.mem_of_getElem? atParam) named.symm
  have modes := of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp binding.2).1).1).1
  have eq := congrArg (fun xs => xs[i]?) modes
  simp only [List.getElem?_map, atParam, Option.map_some] at eq
  obtain ⟨fp, hf, same⟩ := Option.map_eq_some_iff.mp eq.symm
  apply row.formalAt binding.2 hf
  have mode : fp.mode = param.mode := (Prod.mk.inj same).1
  intro owned
  rw [← mode, owned] at ref
  cases ref

/-- The second operand can be another write or a by-value access.
The direction returned by the judgment depends on formal row order. -/
theorem WholeWrite.compared (w : WholeWrite formal i)
    (arg : site.args[i]? = some (.ref paths)) (choice : p ∈ paths)
    {other : CallEffect} (mem : other ∈ callAccesses formal site.args)
    (ne : i ≠ other.arg)
    (checked : (eff5Check (o.withRow self) formal site).isNone = true) :
    ∃ x y, o.resolve p = some x ∧ o.resolve other.access.path = some y ∧
      (judgeLoc o.tc (o.withRow self).pr x y = .disjoint ∨
       judgeLoc o.tc (o.withRow self).pr y x = .disjoint) :=
  CallProof.compared_locations checked (StateProof.ComparedCalls.own_compared
    (List.mem_append_left _ (w.effect arg choice)) mem (.inl ne)) rfl

open CallProof

/-- One occurrence of an argument in the comparison store. Root names
can differ from the addresses used in the unredirected control. -/
def SelectsAt (o : OverlapAt T) (v : Valuation) (s : Store) (a : ActId)
    (targets : Nat × String → Option Sel) (rename : Root → Root) (path : CodePath) (q : Place) : Prop :=
  ∃ l x, o.resolve path = some l ∧ LocStands o.tc v s a targets l x ∧ q.renamed rename ∈ x.places

variable {v : Valuation} {entry s : Store} {a : ActId} {targets : Nat × String → Option Sel}
  {rename : Root → Root} {x y : Place}

theorem WholeWrite.apart (w : WholeWrite formal i)
    (arg : site.args[i]? = some (.ref paths)) (choice : p ∈ paths)
    {other : CallEffect} (mem : other ∈ callAccesses formal site.args)
    (ne : i ≠ other.arg)
    (checked : (eff5Check (o.withRow self) formal site).isNone = true)
    (facts : RowComparison.RowFacts o.tc (o.withRow self).pr v entry s a)
    (left : SelectsAt o v s a targets rename p x)
    (right : SelectsAt o v s a targets rename other.access.path y) :
    x.overlaps y = false := by
  obtain ⟨l, r, hl, hr, verdict⟩ := w.compared arg choice mem ne checked
  obtain ⟨l', u, hl', hu, hx⟩ := left
  obtain ⟨r', z, hr', hz, hy⟩ := right
  cases Option.some.inj (hl'.symm.trans hl)
  cases Option.some.inj (hr'.symm.trans hr)
  have apart : u.Apart z := by
    rcases verdict with h | h
    · exact ViewsProof.locationsApart facts h hu.held hz.held hu.target hz.target hu.select hz.select
    · exact (ViewsProof.locationsApart facts h hz.held hu.held hz.target hu.target hz.select hu.select).swap
  have clear := StorePut.not_covers_of_overlaps (apart.1 _ (Sel.places_reach hx) _ (Sel.places_reach hy))
  apply Bool.eq_false_iff.mpr
  intro overlap
  rcases Bool.or_eq_true_iff.mp overlap with h | h
  · exact Bool.eq_false_iff.mp clear.1 (Place.renamed_covers h)
  · exact Bool.eq_false_iff.mp clear.2 (Place.renamed_covers h)

/-- Take the check from acceptance at the specified node. A by-value
update has its own ordinal zero, even for a copy. -/
theorem hostSeparation {R : Reader} {src : SourceProgram} {target : CallTarget}
    {sig ty written d fn writes hs} {tyOf : T → (R.setting src).Ty} {path : List String}
    {prog : Prog T K} {states : String → Nat → OverlapAt T}
    {caller : String} {f : Fn T K} {body : BodyView T} {n : Nat}
    (ag : DeclarationAgrees R src target sig ty written d)
    (kind : target.kind = .host fn writes false)
    (views : CallViewsAgree sig.fn sig tyOf actual)
    (binding : SuppliedBinding path target.name site actual formal)
    (accepted : Accepted prog states) (lookup : prog.fn? caller = some f)
    (read : f.body = some body) (node : (body.node n).callSite? = some site)
    (resolved : boundaryOf prog site.callee = some formal)
    (facts : RowComparison.RowFacts (states caller n).tc ((states caller n).withRow f.boundary).pr v entry s a)
    (selection : ∀ j q, HostWriteAt (R.setting src) sig hs j q →
      ∃ ps p, site.args[j]? = some (.ref ps) ∧ p ∈ ps ∧ SelectsAt (states caller n) v s a targets rename p q)
    (first : HostWriteAt (R.setting src) sig hs i x) :
    (∀ j y, i ≠ j → HostWriteAt (R.setting src) sig hs j y → x.overlaps y = false) ∧
    ∀ move p offsets name y, site.args[0]? = some (.byValue move (some p) offsets name) →
      SelectsAt (states caller n) v s a targets rename p y → x.overlaps y = false := by
  have pass := (accepted_body accepted lookup read).2 n
  rw [fn_name lookup] at pass
  obtain ⟨b, hb, check⟩ := accepted_call pass node
  cases Option.some.inj (hb.symm.trans resolved)
  have ok := congrArg Option.isNone check
  have w := (first.boundary ag kind views binding).2
  obtain ⟨_, _, arg, choice, left⟩ := selection _ _ first
  constructor
  · intro j q ne second
    obtain ⟨_, _, arg', choice', right⟩ := selection _ _ second
    have write := (second.boundary ag kind views binding).2.effect arg' choice'
    exact w.apart arg choice (List.mem_append_left _ write) ne ok facts left right
  · intro move p offsets name q atZero right
    have ne : i ≠ 0 := by
      intro eq
      subst i
      rw [atZero] at arg
      cases arg
    exact w.apart arg choice (List.mem_append_right _ (updateEffect atZero)) ne ok facts left right

#print axioms HostWriteAt.boundary
#print axioms WholeWrite.compared
#print axioms updateEffect
#print axioms hostSeparation

end Kernel.MemberEntry
