module

public import Whitefoot.DescribeProof.KnownReferents.SourceFixes

/-!
# The acts that give a reference to a fixed place (part L8, #2272)

A reference the source finds a place for below a root is formed of a place whose steps are
known. The acts of that place know its root, or read the binding its steps start through,
which refers to the whole of the root or to a place above the one found
(`SourceOf.reached`). The steps then lead to the very place the source finds, so the acts
give a reference to it (`SpotMade`), by a borrow of the place or a copy of the binding
(`SourceOf.atom_spot`).
-/

@[expose] public section


namespace Kernel.DescribeProof.KnownReferents

open RootTypes (steps_as scopeReads)

variable {σ : StateSetting} {rd : ActReads σ} {F : Fixes}

/-! ## A place reached through a binding -/

/-- The place `p` is what the binding `b` refers to or a part of it, and no step is a range. -/
def StartsThrough (rd : ActReads σ) (p : Tree) (b : String) : Prop :=
  ∃ y a rest, p.kids = .node "pbase" [.leaf y] :: a :: rest ∧ List.lookup y.text rd.names = some b ∧
    isReferentStep a = true ∧ ∀ s ∈ rest, hasNode s.kids "range_tail" = false

theorem StartsThrough.no_run {p : Tree} {b : String} (h : StartsThrough rd p b) : runBorrow? p = none := by
  obtain ⟨y, a, rest, kids, _, ref, range⟩ := h
  cases borrows : runBorrow? p with
  | none => rfl
  | some run =>
    exfalso
    obtain ⟨last, step, _⟩ := run_borrow_parts borrows
    have mem := List.mem_of_getLast? last
    rw [kids] at mem
    have more : ∀ t, run.step.kids ≠ [.leaf t] := by
      intro t one
      obtain ⟨_, _, _, hk, _⟩ := step
      rw [one] at hk
      cases hk
    rcases List.mem_cons.1 mem with is | mem
    · exact more y (by rw [is] <;> rfl)
    rcases List.mem_cons.1 mem with is | mem
    · rw [← is] at ref
      unfold isReferentStep at ref
      split at ref
      · next t one => exact more t one
      · cases ref
    · cases step.ranged.symm.trans (range _ mem)

/-- The place without its last step is reached through the same binding, where that step is
no referent. -/
theorem StartsThrough.front {p : Tree} {b pr : String} (h : StartsThrough rd p b)
    (last : ∀ s, p.kids.getLast? = some s → isReferentStep s = false) :
    StartsThrough rd (.node pr p.kids.dropLast) b := by
  obtain ⟨y, a, rest, kids, scope, ref, range⟩ := h
  rcases last_step rest with rfl | ⟨front, l, rfl⟩
  · have no := last a (by rw [kids]; rfl)
    rw [ref] at no
    cases no
  · refine ⟨y, a, front, ?_, scope, ref, fun s mem => range s (List.mem_append_left _ mem)⟩
    show p.kids.dropLast = _
    rw [kids]
    exact List.dropLast_concat (l₁ := .node "pbase" [.leaf y] :: a :: front)

/-- The acts of such a place start with the read of the binding. -/
theorem StartsThrough.first {p : Tree} {b name : String} {fuel : Nat} {acts : List (Act σ)} {at_ : PlaceAt}
    (h : StartsThrough rd p b) (got : placeActs rd name fuel p = some (acts, at_)) :
    ∃ as, acts = .read (name ++ " reference") b [] :: as := by
  obtain ⟨y, a, rest, kids, scope, ref, range⟩ := h
  cases fuel with
  | zero =>
    unfold placeActs at got
    cases got
  | succ fuel =>
    obtain ⟨x, r, steps, kids', scope', how⟩ := place_cases got
    obtain ⟨same, rfl⟩ := List.cons.inj (kids.symm.trans kids')
    cases same
    obtain rfl := Option.some.inj (scope.symm.trans scope')
    rcases how with ⟨_, more, _⟩ | ⟨_, _, _, as, _, _, _, rfl, _⟩ | ⟨above, s, tail, _, _, _, _, eq, _, ranged, _⟩
    · rw [((steps_plain more).1 a List.mem_cons_self).2] at ref
      cases ref
    · exact ⟨as, rfl⟩
    · exfalso
      have mem : s ∈ a :: rest := by
        rw [eq]
        exact List.mem_append_right _ List.mem_cons_self
      rcases List.mem_cons.1 mem with is | mem
      · rw [← is] at ref
        unfold isReferentStep at ref
        split at ref
        · next t one =>
          rw [one] at ranged
          cases ranged
        · cases ref
      · cases ranged.symm.trans (range _ mem)

/-- The acts that read a measure of such a place start with it too. -/
theorem StartsThrough.measured {p base : Tree} {b name : String} {fuel : Nat} {how : MeasureRead} {acts : List (Act σ)}
    (h : StartsThrough rd p b) (is : base = .node p.prod p.kids.dropLast)
    (last : ∀ s, p.kids.getLast? = some s → isReferentStep s = false)
    (got : measureActs rd name fuel p base how = some acts) :
    ∃ as x, acts = .read (name ++ " reference") b [] :: as ++ [x] := by
  cases fuel with
  | zero =>
    unfold measureActs at got
    cases got
  | succ fuel =>
  have sub : StartsThrough rd base b := by
    rw [is]
    exact h.front last
  cases how with
  | elements | entries =>
    unfold measureActs at got
    split at got
    · next run borrows =>
      rw [sub.no_run] at borrows
      cases borrows
    · obtain ⟨⟨as, q⟩, found, got⟩ := Option.bind_eq_some_iff.1 got
      obtain ⟨_, _, got⟩ := Option.bind_eq_some_iff.1 got
      obtain ⟨_, _, got⟩ := Option.bind_eq_some_iff.1 got
      cases got
      obtain ⟨t, rfl⟩ := sub.first found
      exact ⟨t, _, rfl⟩
  | constant _ | word _ =>
    unfold measureActs at got
    obtain ⟨_, _, got⟩ := Option.bind_eq_some_iff.1 got
    obtain ⟨⟨as, q⟩, found, got⟩ := Option.bind_eq_some_iff.1 got
    obtain ⟨t, rfl⟩ := sub.first found
    dsimp only at got
    split at got
    · cases got
      exact ⟨t, _, rfl⟩
    · obtain ⟨_, _, got⟩ := Option.bind_eq_some_iff.1 got
      cases got
      exact ⟨t, _, rfl⟩

/-- And so do those that read the place as an atom. -/
theorem StartsThrough.read {prm : RowParams} {src : Source} {name v b : String} {fuel : Nat} {pk : List Tree}
    {acts : List (Act σ)} (h : StartsThrough rd (.node "place" pk) b) (measures : rd.measure = measured? prm src)
    (got : atomActs rd name fuel (.node "atom" [.node "place" pk]) = some (acts, v)) :
    v = name ∧ ∃ as x, acts = .read (name ++ " reference") b [] :: as ++ [x] := by
  cases fuel with
  | zero =>
    unfold atomActs at got
    cases got
  | succ fuel =>
    have got : (match rd.measure (.node "place" pk) with
        | some (b, how) => (measureActs rd name fuel (.node "place" pk) b how).map fun as => (as, name)
        | none => (placeActs rd name fuel (.node "place" pk)).bind fun (as, q) =>
            (q.reading name).bind fun act => some (as ++ [act], name)) = some (acts, v) := by
      unfold atomActs at got
      exact got
    split at got
    · next base how measure =>
      obtain ⟨as, found, eq⟩ := Option.map_eq_some_iff.1 got
      cases eq
      rw [measures] at measure
      obtain ⟨is, last⟩ := measured_base measure
      exact ⟨rfl, h.measured is (fun s at_ => (last s at_).2) found⟩
    · obtain ⟨⟨as, q⟩, found, got⟩ := Option.bind_eq_some_iff.1 got
      obtain ⟨_, _, got⟩ := Option.bind_eq_some_iff.1 got
      cases got
      obtain ⟨t, rfl⟩ := h.first found
      exact ⟨rfl, t, _, rfl⟩

/-- The source fixes the place `front` below `R` for what the binding `b` refers to. -/
def Reaches (F : Fixes) (b R : String) (front : SPath) : Prop := F.refers b R ∧ front = [] ∨ F.spot b R front

/-- A reference formed below the read of such a binding is to the place below that one. -/
theorem Reaches.made {b R v held : String} {front path : SPath} {pre as : List (Act σ)} {ty : σ.Ty}
    (h : Reaches F b R front) (named : ∀ i, SStep.index i ∉ path) :
    SpotMade F ((pre ++ .read held b [] :: as) ++ [.refPart v held path ty]) v R (front ++ path) := by
  rcases h with ⟨refers, rfl⟩ | spot
  · exact .whole refers named
  · have made := (SpotMade.copy (as := pre) (v := held) spot).later as
    rw [← List.append_cons] at made
    exact .further made named

/-! ## The place the source finds -/

variable {src : Source} {prm : RowParams} {sp : SourceStateParams σ} {f : SourceFn} {q : SPos} {r b name v : String}
  {rp : ReferentPlace} {s p : Tree} {payload : SPath} {y : Tok} {steps : List Tree} {fuel : Nat} {acts : List (Act σ)}

/-- Where the search finds the whole of a root, it is the one the source fixes. -/
theorem selected_root {cells : Tree → Option SelectorCells} {R : String} (h : selectedReferent cells f q r = some rp)
    (off : rp.run = false) (point : referentAt f q r = some R) : rp.root = R ∧ rp.path = [] := by
  obtain ⟨old, hit, _, _, _, same⟩ := selected_parts h
  obtain rfl := same off
  unfold referentAt at point
  obtain ⟨other, found, point⟩ := Option.bind_eq_some_iff.1 point
  cases hit.symm.trans found
  split at point
  · next whole =>
    cases point
    exact ⟨rfl, List.isEmpty_iff.1 (Bool.and_eq_true_iff.1 whole).1⟩
  · cases point

/-- The acts of the place the statement borrows reach the place the source finds, without
the payload: below the root, or below the binding they read first. -/
theorem SourceOf.reached {at_ : PlaceAt} (S : SourceOf (prm.storage src) f r rp q s p payload y b steps)
    (off : rp.run = false) (got : placeActs (scopeReads prm sp src f q) name fuel p = some (acts, at_)) :
    (∀ i, SStep.index i ∉ at_.path) ∧ (at_.root = none → ∃ held, at_.through = some held) ∧
      (∀ R, at_.root = some R → R = rp.root ∧ rp.path = at_.path ++ payload) ∧
      ∀ held, at_.through = some held → held = name ++ " reference" ∧ StartsThrough (scopeReads prm sp src f q) p b ∧
        ∃ front, Reaches (sourceFixes prm src sp f) b rp.root front ∧ rp.path = front ++ (at_.path ++ payload) := by
  have known := S.known (S.off off).1
  have ranges := (S.off off).2
  obtain ⟨sfx, wild, direct, below⟩ := S.spot off
  cases fuel with
  | zero =>
    unfold placeActs at got
    cases got
  | succ fuel =>
    obtain ⟨x, r', steps', kids, scope, how⟩ := place_cases got
    obtain ⟨same, rfl⟩ := List.cons.inj (S.kids.symm.trans kids)
    have scope' : List.lookup y.text (scopeReads prm sp src f q).names = some b := S.scope
    cases same
    obtain rfl := Option.some.inj (scope'.symm.trans scope)
    rcases how with ⟨_, more, root, through, _⟩ | ⟨t, a, rest, as, rfl, one, more, rfl, root, through, _⟩ |
      ⟨above, t, rest, _, _, _, _, rfl, _, ranged, _⟩
    · obtain ⟨each, named⟩ := steps_plain more
      have head : (steps.head?.any isReferentStep) = false := by
        cases steps with
        | nil => rfl
        | cons a rest => exact (each a List.mem_cons_self).2
      rw [ite_eq_right (by rw [head]; exact Bool.false_ne_true)] at wild
      have path : sfx = at_.path := Option.some.inj (wild.symm.trans (steps_wild (steps_as _ _ _ _ _ more) known))
      obtain ⟨r1, p1⟩ := direct head
      refine ⟨named known, fun none_ => ?_, fun R is => ?_, fun held is => ?_⟩
      · rw [root] at none_
        cases none_
      · exact ⟨(Option.some.inj (root.symm.trans is)).symm.trans r1.symm, by rw [p1, path]⟩
      · rw [through] at is
        cases is
    · have ref : isReferentStep a = true := by
        unfold isReferentStep
        rw [one]
      have head : ((a :: rest).head?.any isReferentStep) = true := ref
      have wild : wildPath rest = some sfx := by
        rw [ite_eq_left head] at wild
        exact wild
      obtain ⟨_, named⟩ := steps_plain more
      have inner : KnownSteps rest := fun x mem => known x (List.mem_cons_of_mem _ mem)
      have path : sfx = at_.path := Option.some.inj (wild.symm.trans (steps_wild (steps_as _ _ _ _ _ more) inner))
      obtain ⟨rb, chosen, star, bare⟩ := S.base a rest rfl ref
      obtain ⟨r1, p1⟩ := below rb head chosen
      refine ⟨named inner, fun _ => ⟨_, through⟩, fun R is => ?_, fun held is => ?_⟩
      · obtain ⟨r2, whole⟩ := selected_root chosen (bare off) (root.symm.trans is)
        exact ⟨(r1.trans r2).symm, by rw [p1, whole, path, List.nil_append]⟩
      · refine ⟨(Option.some.inj (through.symm.trans is)).symm,
          ⟨_, a, rest, S.kids, scope', ref, fun x mem => ranges x (List.mem_cons_of_mem _ mem)⟩, rb.path, ?_,
          by rw [p1, path]⟩
        rw [r1]
        by_cases whole : rb.path = []
        · exact .inl ⟨⟨q, selected_whole chosen (bare off) whole⟩, whole⟩
        · exact .inr ⟨q, rb, chosen, bare off, whole, star, rfl, rfl⟩
    · cases ranged.symm.trans (ranges t (List.mem_append_right _ List.mem_cons_self))

/-- The atom that gives a reference to a place below a root, by a borrow of the place or a
copy of a binding, gives one to the place the source finds. -/
theorem SourceOf.atom_spot {ak : List Tree} (S : SourceOf (prm.storage src) f r rp q s p [] y b steps)
    (off : rp.run = false) (part : rp.path ≠ []) (refers : referredPlace? (.node "atom" ak) = some p)
    (made : atomActs (scopeReads prm sp src f q) name fuel (.node "atom" ak) = some (acts, v)) :
    SpotMade (sourceFixes prm src sp f) acts v rp.root rp.path := by
  have plain := S.plain off rfl
  have hb := S.scope
  unfold referredPlace? at refers
  split at refers
  · next amp _ hak =>
    cases refers
    have hak : ak = [.node "borrow_expr" [amp, p]] := hak
    subst ak
    cases fuel with
    | zero => cases made
    | succ fuel =>
      rw [atomActs] at made
      simp only [Tree.kids, plain.run, plain.entries, show (scopeReads prm sp src f q).descriptorFor p = none by
        unfold ActReads.descriptorFor; split <;> first | rfl | exact plain.descriptor] at made
      obtain ⟨⟨before, at_⟩, got, made⟩ := Option.bind_eq_some_iff.1 made
      obtain ⟨ty, _, made⟩ := Option.bind_eq_some_iff.1 made
      obtain ⟨form, formed, made⟩ := Option.bind_eq_some_iff.1 made
      cases made
      obtain ⟨offset, _, rooted, through⟩ := S.reached off got
      unfold PlaceAt.forming at formed
      split at formed
      · next R is =>
        cases formed
        obtain ⟨rfl, path⟩ := rooted R (PlaceAt.formationRoot_known is)
        rw [path, List.append_nil]
        exact .form offset
      · obtain ⟨held, thr, rfl⟩ := Option.map_eq_some_iff.1 formed
        obtain ⟨rfl, starts, front, way, path⟩ := through held thr
        obtain ⟨as, rfl⟩ := starts.first got
        rw [path, List.append_nil]
        exact way.made (pre := []) offset
  · next base hak =>
    cases refers
    have hak : ak = [.node "place" [base]] := hak
    subst ak
    obtain ⟨eq, rest⟩ := List.cons.inj (show [base, .node "psuffix" [wordLeaf "^"]] = _ from S.kids)
    subst base
    subst rest
    have ref : isReferentStep (.node "psuffix" [wordLeaf "^"]) = true := by first | rfl | decide
    have head : ([Tree.node "psuffix" [wordLeaf "^"]].head?.any isReferentStep) = true := ref
    obtain ⟨rb, chosen, star, bare⟩ := S.base _ _ rfl ref
    obtain ⟨sfx, wild, _, below⟩ := S.spot off
    rw [ite_eq_left head] at wild
    have wild : some ([] : SPath) = some sfx := wild
    cases wild
    obtain ⟨root, path⟩ := below rb head chosen
    have path : rp.path = rb.path := path.trans (List.append_nil _)
    have spot : (sourceFixes prm src sp f).spot b rp.root rp.path :=
      ⟨q, rb, chosen, bare off, fun none_ => part (path.trans none_), star, root.symm, path.symm⟩
    let p := Tree.node "place" [.node "pbase" [.leaf y]]
    cases fuel with
    | zero => cases made
    | succ fuel =>
      change (do
        let (as, at_) ← placeActs (scopeReads prm sp src f q) name fuel p
        return (as ++ [← at_.reading name], name)) = some (acts, v) at made
      cases fuel with
      | zero => cases made
      | succ n =>
        have hk : p.kids = [.node "pbase" [.leaf y]] := rfl
        rw [placeActs, hk] at made
        simp only [scopeReads, hb, Option.bind_some] at made
        cases made
        exact .copy (as := []) spot
  · cases refers

end Kernel.DescribeProof.KnownReferents
