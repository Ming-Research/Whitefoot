module

public import Whitefoot.RowReachSites
public import Whitefoot.MachineKeyProof

/-!
# The places the row at a point of a code names

`rowAt_reach` puts the rows of a code with sites together: at each point the
code's row names only places that lead from the names in scope there, each in
the activation that the member around the point has it in, and from the values
the point holds. `Supplied` lists what has to be known of the point for a set of
places `T`. A member's row is the source's with names moved (`MemberAt.place`),
so a value it reads has to name places that stay in `T` when moved.

The guard of the atomic statement at a point reads in the same way
(`headerAt_reach`), at whichever machine it is tested.
-/

@[expose] public section


namespace Kernel.RowReaches

variable {T : Place → Prop} {N : String → Prop} {Got : ObjId → Prop} {c : SiteCode} {pt : SourcePt} {act : ActId}

/-- What is known at a point of a code of the names and the values its row takes. -/
structure Supplied (c : SiteCode) (T : Place → Prop) (N : String → Prop) (pt : SourcePt) (act : ActId) : Prop where
  under : ∀ {p : Place} (s : Path), T p → T ⟨p.root, p.path ++ s⟩
  state : ∀ o, T ⟨.state o, []⟩
  homed : Homed T pt.inside act N
  hidden : ∀ (x : String) (pos : SPos), N (hiddenName x pos)
  slot : ∀ i : Nat, N s!"#list{i}"
  displaced : N displacedName
  /-- The names at the point itself, but for the last step of a member. -/
  point : (∀ w, pt.caller = some (.member w) → pt.phase ≠ memberReturnPhase) → ∀ f pi,
    c.base.source.fn? pt.fn = some f → posInfo f pt.pos = some pi → PointNames N f pt.pos
  /-- The names at the statements of a site launched here. -/
  members : ∀ s, c.siteAt pt = some s → ∀ f p pi, c.base.source.fn? s.fn = some f → s.form = .run ∧ p ∈ s.positions ∨ p = s.first →
    posInfo f p = some pi → PointNames N f p
  /-- The reference variables declared outside a site launched here. -/
  used : ∀ s, c.siteAt pt = some s → s.form = .run → ∀ f, c.base.source.fn? s.fn = some f → ∀ n ∈ usedRefs f s.positions, N n
  cells : ∀ s, c.siteAt pt = some s → ∀ x ∈ s.cells c.base.params c.base.source, N x.root
  saved : ∀ e ∈ pt.refs, Within T e.2
  /-- What a member reads is already moved. -/
  moved : ∀ w, pt.caller = some (.member w) → ∀ h : Held, Within T h → Within (fun p => T (w.place act p)) h
  back : ∀ w, pt.caller = some (.member w) → ∀ n ∈ w.bound, (Place.binding act n).outsideCopies = true →
    T (Place.binding act n) ∧ T (Place.binding (w.owner act n) n)
  call : ∀ a, pt.caller = some (.call a) → pt.phase = 0 → ∀ f pi, c.base.source.fn? pt.fn = some f →
    posInfo f pt.pos = some pi →
      ∀ x, ("%arg." ++ x, Held.ref (Place.binding a x)) ∈ memberBindings a pi → T (Place.binding a x)

/-- A binding of the running activation that a member's row names, where it has
it. -/
theorem place_own {w : MemberAt} (n : String) : w.place act (Place.binding act n) = Place.binding (w.home act n) n := by
  simp [MemberAt.place, Place.binding]

/-- Moving a name into a member keeps what goes on below it. -/
theorem place_below {w : MemberAt} (p : Place) (s : Path) :
    w.place act ⟨p.root, p.path ++ s⟩ = ⟨(w.place act p).root, (w.place act p).path ++ s⟩ := by
  obtain ⟨root, path⟩ := p
  cases root with
  | binding a n =>
    unfold MemberAt.place
    dsimp only
    split <;> rfl
  | _ => rfl

/-- The names of a point are those of a row that runs outside any member. -/
theorem Supplied.own (G : Supplied c T N pt act) (out : pt.inside = none) : Names T act N where
  under := G.under
  own := by
    intro x h
    have at_ := G.homed x h
    rw [out] at at_
    exact at_
  state := G.state
  hidden := G.hidden
  slot := G.slot
  displaced := G.displaced

/-- And of the source's row that a member runs, before its names are moved. -/
theorem Supplied.member (G : Supplied c T N pt act) {w : MemberAt} (role : pt.caller = some (.member w)) :
    Names (fun p => T (w.place act p)) act N where
  under := by
    intro p s h
    show T (w.place act ⟨p.root, p.path ++ s⟩)
    rw [place_below]
    exact G.under s h
  own := by
    intro x h
    have at_ := G.homed x h
    have inside : pt.inside = some w := by simp only [SourcePt.inside, role]
    rw [inside] at at_
    show T (w.place act (Place.binding act x))
    rw [place_own]
    exact at_
  state := G.state
  hidden := G.hidden
  slot := G.slot
  displaced := G.displaced

private theorem source_outside {prm : RowParams} {src : Source} {r : SiteCaller} (role : pt.caller = some r) :
    RowReach T Got true (sourceRowOf prm src posInfo pt act) := by
  unfold sourceRowOf sourceRowWith
  rw [role]
  exact .outside _

/-- **The row at a point of a code names only places that lead from the names in
scope there and the values the point holds.** -/
theorem rowAt_reach {σ : StateSetting} {sp : SourceStateParams σ} {bound : List (String × Owned)}
    (reads : StateReading c.base.source c.base.params sp bound) (stands : RunsStand c)
    (rd : ReleasesNamed c.base.params) (fns : SourceNames.Fns c.base.source) (G : Supplied c T N pt act) :
    RowReach T Got true (c.rowAt pt act) := by
  cases site : c.siteAt pt with
  | some s =>
    simp only [SiteCode.rowAt, site]
    exact siteRow_reach G.homed (G.members s site) (G.used s site) (G.cells s site) G.saved
  | none =>
    cases role : pt.caller with
    | none =>
      simp only [SiteCode.rowAt, site, role]
      exact plainRow_reach stands (G.own (by simp only [SourcePt.inside, role])) rd fns pt
        (G.point fun w is => by rw [role] at is; cases is)
    | some r =>
      cases r with
      | call a =>
        simp only [SiteCode.rowAt, site, role]
        split
        · split
          · exact finishRet (vs := [])
          · split
            · rename_i first
              exact memberCallRow_reach reads fun f pi fn info =>
                ⟨G.under, fun {x} listed => G.call a role (beq_iff_eq.mp first) f pi fn info x listed⟩
            · exact source_outside role
        · exact source_outside role
      | member w =>
        simp only [SiteCode.rowAt, site, role]
        split
        · split
          · unfold MemberAt.handBack
            refine handBackEach_reach fun n hn => ?_
            obtain ⟨at_, outside⟩ := List.mem_filter.mp hn
            exact G.back w role n at_ outside
          · rename_i phase
            refine RowReach.member (T := fun p => T (w.place act p)) w act (fun _ h => h) (G.moved w role) ?_
            exact plainRow_reach (c := c.marking) stands (G.member role) ⟨rd.release, rd.remaining⟩ fns
              { pt with caller := none } (G.point fun _ _ is => phase (beq_iff_eq.mpr is))
        · exact source_outside role
      | launch _ _ _ =>
        simp only [SiteCode.rowAt, site, role]
        exact source_outside role

private theorem header_at {prm : RowParams} {src : Source} (S : Names T act N) (fns : SourceNames.Fns src)
    (point : ∀ f pi, src.fn? pt.fn = some f → posInfo f pt.pos = some pi → PointNames N f pt.pos) (vs : List Held) :
    TestReach T ((atomicHeaderAt prm src pt act).test vs) := by
  unfold atomicHeaderAt atomicHeaderBy
  split
  · rename_i f found
    split
    · rename_i pi info
      have at_ := point f pi found info
      split
      · exact header_reach S at_ (SourceNames.posInfo_plain (SourceNames.fnOf fns found) info).stmt
          (at_.scope pi info) vs
      · exact .result _
    · exact .result _
  · exact .result _

/-- **The guard of the atomic statement at a point reads only at places that lead
from the names in scope there.** -/
theorem headerAt_reach (fns : SourceNames.Fns c.base.source) (G : Supplied c T N pt act)
    (out : pt.inside = none ∨ ∃ w, pt.caller = some (.member w))
    (phase : ∀ w, pt.caller = some (.member w) → pt.phase ≠ memberReturnPhase) (vs : List Held) :
    TestReach T ((c.headerAt pt act).test vs) := by
  unfold SiteCode.headerAt
  split
  · rename_i w role
    exact (header_at (T := fun p => T (w.place act p)) (pt := { pt with caller := none }) (G.member role) fns
      (G.point phase) vs).member w act (fun _ h => h) (G.moved w role)
  · rename_i other
    have off : pt.inside = none := by
      rcases out with out | ⟨w, role⟩
      · exact out
      · exact absurd role (other w)
    exact header_at (G.own off) fns (G.point phase) vs

#print axioms rowAt_reach
#print axioms headerAt_reach

end Kernel.RowReaches
