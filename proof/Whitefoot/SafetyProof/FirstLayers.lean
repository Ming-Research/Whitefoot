module

public import Whitefoot.SafetyProof.PrefixInduction
public import Whitefoot.CallProof.MemberTrace
public import Whitefoot.ConcurrencyProof.BorrowDependencies
public import Whitefoot.ConcurrencyProof.MemberBeside
public import Whitefoot.ConcurrencyProof.OwnStep

/-! # No layer before the first taken permission [PAR-1]

The route that keeps a frozen value for a step has a layer at each taken site
around the step. While no strict predecessor of the endpoint has taken a
permission, no step to the endpoint runs under a taken member, so its routes
have no layer to justify. The endpoint itself may just have taken one.
-/

@[expose] public section


namespace Kernel.PrefixInduction
open ReadyArrivalsProof

variable {C P Q : Type} [Code C P] {c : C} {env : Env} {m : Machine P}

/-- A member the endpoint has taken encloses no step made on the way there. -/
theorem not_under_first (none : Before c env NoneTaken m) {m₀ : Machine P} {actor : StrandId}
    (taken : StepTaken c env m m₀ actor) {x : Strand P} (look : m₀.strand? actor = some x)
    {y : StrandId} {k : MemberKey} (mem : (y, k) ∈ m.members) (tk : k.taken = true) :
    ¬ y <+: m₀.originOf actor := by
  intro pre
  obtain ⟨reach, m₁, step, rest⟩ := taken
  have untaken : NoneTaken m₀ := none m₀ m₁ (.strand actor) reach step rest
  have owner := MemberBeside.ownerOf reach look
  obtain ⟨ms, p, q, run, last, lt, here, _⟩ := CallProof.path_through (src := .strand actor) reach step rest
  subst last
  obtain ⟨j, st, g, members, cells, next, L⟩ := CallProof.member_launched run mem tk
  have before := Nat.le_of_lt lt
  rcases Nat.lt_or_ge j q with jq | qj
  · have old := members_of_reaches (run.started L.begins.lt) (run.reaches jq before) L.begins.listed
    rw [here] at old
    exact Bool.noConfusion (tk.symm.trans (untaken _ old))
  · have used := (StrandTrace.growth (run.started before)
      (run.reaches qj (Nat.le_of_lt L.begins.lt))).reserved (by rw [here]; exact owner.used)
    rw [L.id] at pre
    have := used _ _ pre
    omega

/-- So each route such a step keeps has its layers, for any views and any
reading of their places. -/
theorem layered_of_none (none : Before c env NoneTaken m) {m₀ : Machine P} {actor : StrandId}
    (taken : StepTaken c env m m₀ actor) {x : Strand P} (look : m₀.strand? actor = some x)
    (V : Views Q) (den : Denotes Q) {ls : List FrozenBorrow.Link} {o : ObjId}
    (route : FrozenBorrow.Order.Retaining m₀ actor ls o) :
    FrozenBorrow.Order.Layered c env V den m m₀ actor ls o :=
  ⟨route, fun _ _ _ _ _ _ _ _ _ left _ _ memY _ pre =>
    (not_under_first none taken look memY left.2.2.1 pre).elim⟩

/-- Row locality alone gives the layered routes at such an endpoint, for any
views and any reading of their places. -/
theorem layeredOfNone (none : Before c env NoneTaken m) (rows : RowsStayLocalIn c env m)
    (V : Views Q) (den : Denotes Q) :
    RowsKeptBy (FrozenBorrow.Order.Supported c env V den m) c env m := by
  have lift : ∀ (m₀ : Machine P) (st : Strand P), StepTaken c env m m₀ st.id → st ∈ m₀.strands →
      ∀ o, FrozenBorrow.Order.Keeps m₀ st.id o → FrozenBorrow.Order.Supported c env V den m m₀ st.id o := by
    rintro m₀ st taken mem o ⟨ls, route⟩
    exact ⟨ls, layered_of_none none taken (strand?_of_nodup (strandIds_nodup taken.1) mem) V den route⟩
  have plain := rows.keptBy
  exact ⟨fun m₀ st f callers s' evs ctl taken mem run idle frames row =>
      (plain.1 m₀ st f callers s' evs ctl taken mem run idle frames row).mono (lift m₀ st taken mem),
    fun m₀ st f callers o h seen next b reads taken mem mode frames len eq =>
      (plain.2 m₀ st f callers o h seen next b reads taken mem mode frames len eq).mono (lift m₀ st taken mem)⟩

end Kernel.PrefixInduction
