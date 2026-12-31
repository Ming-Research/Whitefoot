module

public import Whitefoot.DescribeProof.Returns.OrderedOperands
public import Whitefoot.StateProof.DomainAtom

/-! # Aligning successful version and store lookups -/

@[expose] public section


namespace Kernel.DescribeProof.Returns

open StateProof

/-- The vectors agree at values. References keep their place, type and
version path, with no equality required for the unobserved contents. -/
inductive PairedOperands (σ : StateSetting) (st : State σ) (v : SValuation) (s : Store) :
    List TableOperand → List (RootEntry σ.toRelSetting) →
    List (σ.Ty × Owned) → List (σ.Ty × Owned) → Prop where
  | nil : PairedOperands σ st v s [] [] [] []
  | value {args params xs ys x w} {e : RootEntry σ.toRelSetting}
      (held : e.held = .owned w)
      (rest : PairedOperands σ st v s args params xs ys) :
      PairedOperands σ st v s (.value x :: args) (e :: params) ((e.ty, w) :: xs) ((e.ty, w) :: ys)
  | ref {args params xs ys ty p ks q a b} {ts : List TableTarget} {t : TableTarget}
      {e : RootEntry σ.toRelSetting}
      (held : e.held = .ref p ks)
      (only : (ts.filter fun u => u.target.selected v (evalAll σ v st)) = [t])
      (place : t.place v (evalAll σ v st) = some (p, q))
      (version : (contentValue (evalAll σ v st) t.before).bind (·.at? q) = some a)
      (actual : ownedAt s p = some b)
      (target : targetAt σ st v s t.target e.held ty = true)
      (rest : PairedOperands σ st v s args params xs ys) :
      PairedOperands σ st v s (.ref ts :: args) (e :: params) ((ty, a) :: xs) ((ty, b) :: ys)

variable {σ : StateSetting} {st : State σ} {v : SValuation} {s : Store}
  {params : List (RootEntry σ.toRelSetting)} {args : List TableOperand} {xs ys : List (σ.Ty × Owned)}

theorem OrderedOperands.paired (inputs : OrderedOperands σ st v s args params)
    (left : args.mapM (TableOperand.operand σ v (evalAll σ v st) st.tyOf) = some xs)
    (right : params.mapM (storeOperand σ s) = some ys) :
    PairedOperands σ st v s args params xs ys := by
  induction inputs generalizing xs ys with
  | nil =>
    cases left
    cases right
    exact .nil
  | value held ty read _ ih =>
    obtain ⟨_, _, rfl, hx, tx⟩ := DomainAtom.mapM_cons_some left
    obtain ⟨_, _, rfl, hy, ty'⟩ := DomainAtom.mapM_cons_some right
    simp only [TableOperand.operand, ty, read, Option.some.injEq] at hx
    simp only [storeOperand, held, Option.some.injEq] at hy
    cases hx
    cases hy
    exact .value held (ih tx ty')
  | @ref _ _ ty ts t e only read typed refers target _ ih =>
    obtain ⟨_, _, rfl, hx, tx⟩ := DomainAtom.mapM_cons_some left
    obtain ⟨_, _, rfl, hy, ty'⟩ := DomainAtom.mapM_cons_some right
    rw [selected_operand, only, List.findSome?_singleton] at hx
    unfold TableTarget.operand at hx
    rw [typed, Option.bind_some, refers] at hx
    cases hp : t.place v (evalAll σ v st) with
    | none => rw [hp] at hx; cases hx
    | some pq =>
      obtain ⟨p, q⟩ := pq
      have ref : ∃ ks, e.held = .ref p ks := by
        unfold TableTarget.place at hp
        rw [read] at hp
        split at hp
        · cases h : e.held with
          | ref z ks =>
            rw [h] at hp
            obtain ⟨_, _, eq⟩ := Option.map_eq_some_iff.mp hp
            cases eq
            exact ⟨ks, rfl⟩
          | owned => rw [h] at hp; cases hp
          | range => rw [h] at hp; cases hp
        · cases hp
      obtain ⟨ks, held⟩ := ref
      unfold storeOperand at hy
      rw [held, refers] at hy
      obtain ⟨b, actual, rfl⟩ := Option.map_eq_some_iff.mp hy
      rw [hp] at hx
      cases old : contentValue (evalAll σ v st) t.before with
      | none => rw [old] at hx; cases hx
      | some w =>
        rw [old] at hx
        obtain ⟨a, part, rfl⟩ := Option.map_eq_some_iff.mp hx
        exact .ref held only hp (by rw [old]; exact part) actual target (ih tx ty')

theorem PairedOperands.types (pair : PairedOperands σ st v s args params xs ys) :
    xs.map Prod.fst = ys.map Prod.fst := by
  induction pair with
  | nil => rfl
  | value _ _ ih | ref _ _ _ _ _ _ _ ih => simp only [List.map_cons, ih]

def refs (args : List TableOperand) : List (List TableTarget) :=
  args.filterMap fun
    | .ref ts => some ts
    | .value _ => none

private theorem position_at {k : Nat} {t : TableTarget} {ts : List TableTarget}
    (pair : PairedOperands σ st v s args params xs ys)
    (atRef : (refs args)[k]? = some ts) (mem : t ∈ ts)
    (selected : t.target.selected v (evalAll σ v st) = true) :
    ∃ p q, t.place v (evalAll σ v st) = some (p, q) ∧ (windowPlaces params)[k]? = some p := by
  induction pair generalizing k with
  | nil => cases k <;> cases atRef
  | value held _ ih =>
    simp only [windowPlaces, List.filterMap_cons, held]
    exact ih atRef
  | @ref args _ _ _ _ p _ q _ _ targets _ _ held only place _ _ _ _ ih =>
    change (targets :: refs args)[k]? = some ts at atRef
    cases k with
    | zero =>
      have eq : targets = ts := Option.some.inj atRef
      subst ts
      have chosen : t ∈ targets.filter (fun u => u.target.selected v (evalAll σ v st)) :=
        List.mem_filter.mpr ⟨mem, selected⟩
      rw [only, List.mem_singleton] at chosen
      subst t
      exact ⟨p, q, place, by simp [windowPlaces, held]⟩
    | succ j =>
      obtain ⟨r, path, atPlace, atWindow⟩ := ih (k := j) atRef
      exact ⟨r, path, atPlace, by simpa [windowPlaces, held] using atWindow⟩

theorem PairedOperands.position {call : TableCall} {k : Nat} {t : TableTarget} {p : Place} {q : Path}
    (pair : PairedOperands σ st v s call.operands params xs ys)
    (member : (k, t) ∈ call.windows) (place : t.place v (evalAll σ v st) = some (p, q)) :
    (windowPlaces params)[k]? = some p := by
  have selected : t.target.selected v (evalAll σ v st) = true := by
    unfold TableTarget.place at place
    split at place
    · assumption
    · contradiction
  unfold TableCall.windows at member
  obtain ⟨⟨ts, j⟩, atRef, target⟩ := List.mem_flatMap.mp member
  obtain ⟨_, mem, eq⟩ := List.mem_map.mp target
  cases eq
  obtain ⟨_, _, found, pos⟩ := position_at pair (List.mk_mem_zipIdx_iff_getElem?.mp atRef) mem selected
  cases found.symm.trans place
  exact pos

/-- Count references for the output ordinal, but count all operands
for the input index (including the count argument of split_off). -/
def heldRefs (entries : List (RootEntry σ.toRelSetting)) (base : Nat) : List (String × Nat) :=
  (entries.zipIdx base).filterMap fun x =>
    if x.1.held.targets.isSome then some (x.1.name, x.2) else none

private theorem version_at {k : Nat} {name : String} {i base : Nat}
    {t : TableTarget} {ts : List TableTarget} {p : Place} {q : Path}
    (pair : PairedOperands σ st v s args params xs ys)
    (atRef : (refs args)[k]? = some ts) (mem : t ∈ ts)
    (selected : t.target.selected v (evalAll σ v st) = true)
    (place : t.place v (evalAll σ v st) = some (p, q))
    (index : (heldRefs (σ := σ) params base)[k]? = some (name, i)) :
    ∃ j, i = base + j ∧ (xs.map Prod.snd)[j]? =
      (contentValue (evalAll σ v st) t.before).bind (·.at? q) := by
  induction pair generalizing k base with
  | nil => cases k <;> cases atRef
  | @value _ es _ _ _ _ e held _ ih =>
    have step : heldRefs (σ := σ) (e :: es) base = heldRefs (σ := σ) es (base + 1) := by
      simp [heldRefs, List.zipIdx_cons, held, Held.targets]
    rw [step] at index
    obtain ⟨j, eq, read⟩ := ih (k := k) (base := base + 1) atRef index
    exact ⟨j + 1, by omega, by simpa using read⟩
  | @ref more es _ _ _ _ _ _ _ _ targets _ e held only found version _ _ _ ih =>
    change (targets :: refs more)[k]? = some ts at atRef
    have step : heldRefs (σ := σ) (e :: es) base = (e.name, base) :: heldRefs (σ := σ) es (base + 1) := by
      simp [heldRefs, List.zipIdx_cons, held, Held.targets]
    rw [step] at index
    cases k with
    | zero =>
      have eq : targets = ts := Option.some.inj atRef
      subst ts
      have chosen : t ∈ targets.filter (fun u => u.target.selected v (evalAll σ v st)) :=
        List.mem_filter.mpr ⟨mem, selected⟩
      rw [only, List.mem_singleton] at chosen
      subst t
      cases found.symm.trans place
      have pos : (e.name, base) = (name, i) := Option.some.inj index
      exact ⟨0, (congrArg Prod.snd pos).symm, version.symm⟩
    | succ k =>
      obtain ⟨j, eq, read⟩ := ih (k := k) (base := base + 1) atRef index
      exact ⟨j + 1, by omega, by simpa using read⟩

theorem PairedOperands.version {call : TableCall} {k i : Nat} {name : String}
    {t : TableTarget} {p : Place} {q : Path}
    (pair : PairedOperands σ st v s call.operands params xs ys)
    (member : (k, t) ∈ call.windows) (place : t.place v (evalAll σ v st) = some (p, q))
    (index : (heldRefs (σ := σ) params 0)[k]? = some (name, i)) :
    (xs.map Prod.snd)[i]? = (contentValue (evalAll σ v st) t.before).bind (·.at? q) := by
  have selected : t.target.selected v (evalAll σ v st) = true := by
    unfold TableTarget.place at place
    split at place
    · assumption
    · contradiction
  unfold TableCall.windows at member
  obtain ⟨⟨ts, j⟩, atRef, target⟩ := List.mem_flatMap.mp member
  obtain ⟨_, mem, eq⟩ := List.mem_map.mp target
  cases eq
  obtain ⟨n, pos, read⟩ := version_at pair (List.mk_mem_zipIdx_iff_getElem?.mp atRef) mem selected place index
  rw [pos, Nat.zero_add]
  exact read

end Kernel.DescribeProof.Returns
