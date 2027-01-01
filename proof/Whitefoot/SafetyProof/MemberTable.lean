module

public import Whitefoot.SiteViewsFormed
public import Whitefoot.StateProof.JudgedViews
public import Whitefoot.SafetyProof.LaunchPositions

/-! The member selected by a numbered launch and its independent judgment. -/

@[expose] public section


namespace Kernel.MemberEntry
open CallProof

def table (c : SiteCode) :=
  c.sites.flatMap fun s => (s.members c.base.params c.base.source).getD []

def slot (s : SourceSite) (k : Nat) := if s.form == .run then k else 0

def context (c : SiteCode) (s : SourceSite) (f : SourceFn) (m : SoloMember) :=
  MemberCtx.of c.base.params c.base.source f s.outer m
    ((s.cells c.base.params c.base.source).map (·.root)) s.inner

private theorem pair {prm : RowParams} {src : Source} {f : SourceFn} {outer : List SoloMember}
    {m : SoloMember} {cells : List String} {within : List (List SoloMember)} {x : Member SitePlace × Bool}
    (h : memberOf prm src f outer m cells within = some x) :
    let ctx := MemberCtx.of prm src f outer m cells within
    x = (ctx.view, ctx.proved) := by
  unfold memberOf at h
  dsimp only at h
  repeat' split at h
  all_goals cases h <;> rfl

private theorem selected {src : Source} {s : SourceSite} {xs : List (Member SitePlace)}
    {v : SiteView SitePlace} {k : Nat} {x : Member SitePlace}
    (read : s.view src xs = some v) (atSlot : xs[slot s k]? = some x)
    (many : s.form = .run → 2 ≤ xs.length) :
    v.member k = x ∧ v.fitsLaunch true (if s.form == .run then xs.length else k+1) = true := by
  cases form : s.form with
  | run =>
    have n := many form
    simp only [SourceSite.view, form, Option.some.injEq] at read
    subst v
    simp [slot, form] at atSlot
    simp [SiteView.member, List.getD, atSlot, SiteView.fitsLaunch, show xs.length ≠ 1 by omega]
  | loop | certified =>
    rcases xs with _ | ⟨a, _ | ⟨b, xs⟩⟩
    all_goals simp [SourceSite.view, form] at read
    all_goals
      simp [slot, form] at atSlot
      subst x
      first
      | (subst v; exact ⟨rfl, rfl⟩)
      | (split at read
         · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp read
           exact ⟨rfl, rfl⟩
         · cases read)

/-- Absence from the list of failures only has force for a listed pair. -/
theorem listedProved {c : SiteCode} {ctx : MemberCtx} {i : Nat}
    (entry : (table c)[i]? = some (ctx.view, ctx.proved))
    (ok : c.judges.obligations ctx.view = .proved) :
    (SiteTypes.read ctx.src).ready ctx.f.name = true ∧
      ((SiteTypes.read ctx.src).signatures.isEmpty = true ∧ ctx.owesNothing = true ∨
        ctx.member.owesNothing ctx.prm ctx.src ctx.f
          (soloCode ctx.prm ctx.src ctx.f (ctx.outer ++ [ctx.member])) = true) := by
  have yes : ctx.proved = true := by
    cases e : ctx.proved with
    | true => rfl
    | false =>
      have bad : (((table c).filter fun x => !x.2).map (·.1)).contains ctx.view = true :=
        List.contains_iff_mem.mpr (List.mem_map.mpr ⟨_, List.mem_filter.mpr
          ⟨List.mem_of_getElem? entry, by simp [e]⟩, rfl⟩)
      change (if (((table c).filter fun x => !x.2).map (·.1)).contains ctx.view then
        Derived.unproved else .proved) = .proved at ok
      rw [ite_eq_left bad] at ok
      cases ok
  simpa only [MemberCtx.proved, Bool.and_eq_true, Bool.or_eq_true] using yes

structure Indexed (c : SiteCode) (pt : SourcePt) (s : SourceSite) (k : Nat)
    (f : SourceFn) (m : SoloMember) : Prop where
  here : c.siteAt pt = some s
  fn : c.base.source.fn? s.fn = some f
  path : s.solo[slot s k]? = some m
  localPair : ∃ xs, s.members c.base.params c.base.source = some xs ∧
    xs[slot s k]? = some ((context c s f m).view, (context c s f m).proved)
  globalPair : ∃ i : Nat, (table c)[i]? = some ((context c s f m).view, (context c s f m).proved)
  member : (c.launchView pt).member k = (context c s f m).view
  fits : ∃ n, k < n ∧ (c.launchView pt).fitsLaunch true n = true

theorem Indexed.judgment {c : SiteCode} {pt : SourcePt} {s : SourceSite} {k : Nat}
    {f : SourceFn} {m : SoloMember} (h : Indexed c pt s k f m)
    (permission : (c.launchView pt).permits c.judges = true) :
    let ctx := context c s f m
    (SiteTypes.read c.base.source).ready f.name = true ∧
      ((SiteTypes.read c.base.source).signatures.isEmpty = true ∧ ctx.owesNothing = true ∨
        m.owesNothing c.base.params c.base.source f
          (soloCode c.base.params c.base.source f (s.outer ++ [m])) = true) := by
  obtain ⟨_, lt, fits⟩ := h.fits
  have bar := SiteView.unbarred _ _ fits permission lt
  rw [h.member] at bar
  obtain ⟨_, entry⟩ := h.globalPair
  apply listedProved entry
  simpa using (Bool.or_eq_false_iff.mp bar).2

theorem indexedAt {base : SourceCodeK} {pt : SourcePt} {s : SourceSite} {k : Nat}
    {f : SourceFn} {m : SoloMember} (here : (siteCodeOf base).siteAt pt = some s)
    (fn : base.source.fn? s.fn = some f) (path : s.solo[slot s k]? = some m) :
    Indexed (siteCodeOf base) pt s k f m := by
  obtain ⟨xs, v, made, view, read, _⟩ := siteCode_launchView here
  obtain ⟨f', fn', mapped⟩ := SourceSite.members_some made
  obtain rfl := Option.some.inj (fn'.symm.trans fn)
  have len := (mapM_some_each mapped).1
  obtain ⟨x, hx⟩ := get_of_length len.symm path
  obtain ⟨a, ha, member⟩ := mapM_get mapped hx
  obtain rfl := Option.some.inj (ha.symm.trans path)
  have eq := pair member
  subst x
  have mem : s ∈ (siteCodeOf base).sites := List.mem_of_find?_eq_some here
  have size : s.form = .run → 2 ≤ (xs.map Prod.fst).length := by
    intro run
    rcases (sitesOf_derived mem).2 with h | h
    · simpa [len, SourceSite.solo, run, SourceSite.positions] using h.2.1
    · exact absurd run h.1
  obtain ⟨sel, fits⟩ := selected (k := k) view (by rw [List.getElem?_map, hx]; rfl) size
  refine ⟨here, fn', ha, ⟨xs, made, hx⟩, List.mem_iff_getElem?.mp ?_, by rw [read]; exact sel, ?_⟩
  · exact List.mem_flatMap.mpr ⟨s, mem, by simp only [siteCodeOf, made, Option.getD_some]; exact List.mem_of_getElem? hx⟩
  · rw [read]
    refine ⟨_, ?_, fits⟩
    split
    · rename_i run
      have lt := (List.getElem?_eq_some_iff.mp hx).choose
      simpa [slot, run] using lt
    · exact Nat.lt_succ_self _

variable {code : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
  {p j : Nat} {st : Strand SourcePt} {g : Frame SourcePt} {es : Entries}
  {cs : List Cell} {q : SourcePt} {y : StrandId} {k : MemberKey}

/-- This takes the launch in the conclusion of sourceValues directly.
No choice of a new history, or of permissions for enclosing sites, is needed. -/
theorem launchIndexed (L : MemberLaunch code env ms p j st g es cs q y k)
    (derived : code.code = siteCodeOf code.code.base) :
    ∃ s f m, Indexed code.code g.point s k.index f m ∧
      siteRow code.code.base.params code.code.base.source s g.point g.act = .finish (.overlap es cs q) ∧
      ((s.form = .run ∧ ∃ pos, m = .statement s.first pos ∧ s.positions[k.index]? = some pos ∧
        siteMember code.code.base.params code.code.base.source s f g.point.inside g.act g.point.refs pos =
          .ok (es[k.index]'L.index)) ∨
       (s.form ≠ .run ∧ m = .iteration s.first ∧ ∃ pi lo hi refs inside,
         posInfo f s.first = some pi ∧ g.point.caller = some (.launch (some (lo, hi)) refs inside) ∧
         k.index < (hi - lo).toNat ∧
         (es[k.index]'L.index).2 = (loopBinder pi.stmt s.first, Held.owned (.int 64 false (lo + k.index))) ::
           ((loopMember s.fn f g.point.inside g.act s.first pi (g.point.refs.map (·.1))).inputs ++ g.point.refs))) := by
  obtain ⟨s, here, ⟨f, fn, made⟩, _, row⟩ := sourceLaunchRow L
  have pick {m : SoloMember} (path : s.solo[slot s k.index]? = some m) :
      Indexed code.code g.point s k.index f m := by
    rw [derived]
    exact indexedAt (derived ▸ here : (siteCodeOf code.code.base).siteAt g.point = some s) fn path
  by_cases form : s.form = .run
  · obtain ⟨f', pos, fn', hp, atPos⟩ := runAt L here form
    obtain rfl := Option.some.inj (fn'.symm.trans fn)
    exact ⟨s, f', .statement s.first pos, pick (by simp [slot, SourceSite.solo, form, hp]),
      row, .inl ⟨form, pos, rfl, hp, atPos⟩⟩
  have data : ∃ pi lo hi refs inside, posInfo f s.first = some pi ∧
      g.point.caller = some (.launch (some (lo, hi)) refs inside) := by
    unfold siteRow at row
    rw [fn] at row
    cases eq : s.form with
    | run => exact absurd eq form
    | loop | certified =>
      rw [eq] at row
      simp only at row
      split at row
      · exact ⟨_, _, _, _, _, by assumption, by assumption⟩
      · cases row
  obtain ⟨pi, lo, hi, refs, inside, info, saved⟩ := data
  refine ⟨s, f, .iteration s.first, pick ?_, row, .inr ⟨form, rfl, pi, lo, hi, refs, inside,
    info, saved, iterationAt fn info form saved row k.index L.index⟩⟩
  cases eq : s.form <;> simp [slot, SourceSite.solo, eq] <;> contradiction

#print axioms launchIndexed
#print axioms Indexed.judgment

end Kernel.MemberEntry

namespace Kernel.MemberEntry

private theorem accessed {v : SiteView SitePlace} {k : Nat} {a : FootAccess SitePlace}
    (mem : a ∈ (v.member k).accesses) : v.member k ∈ v.footMembers := by
  cases v with
  | loop | certified => exact List.mem_cons_self
  | run ms =>
    simp only [SiteView.member, SiteView.footMembers, List.getD] at *
    cases h : ms[k]? with
    | none => simp [h] at mem
    | some x => exact List.mem_of_getElem? h

/-- A cell mentioned by a member names the whole root in the starter's
activation or in the enclosing member that owns it. -/
theorem cellAt {base : SourceCodeK} {pt : SourcePt} {s : SourceSite}
    (here : (siteCodeOf base).siteAt pt = some s) (act : ActId)
    {k i : Nat} {a : FootAccess SitePlace}
    (mem : a ∈ (((siteCodeOf base).launchView pt).member k).accesses) (cell : a.use.cell? = some i) :
    ∃ r q c, (s.launchCells base.params base.source pt act)[i]? = some c ∧
      c.cell = Place.binding ((pt.inside.map fun w => w.home act r).getD act) r ∧
      a.place = some q ∧ q.place = ⟨.binding r, []⟩ ∧ q.offsets = [] ∧ q.current = none := by
  obtain ⟨r, q, atRoot, place⟩ := siteCode_viewTold here _ (accessed mem) _ mem _ cell
  rw [List.getElem?_map] at atRoot
  obtain ⟨spec, hs, rfl⟩ := Option.map_eq_some_iff.mp atRoot
  unfold SourceSite.launchCells
  rw [List.getElem?_map, hs]
  exact ⟨_, q, _, rfl, rfl, place⟩

private theorem unseenRead {ctx : MemberCtx} {a : FootAccess SitePlace} (mem : a ∈ ctx.unseen) :
    a.use.writes = false := by
  unfold MemberCtx.unseen at mem
  split at mem
  · contradiction
  split at mem <;> obtain ⟨x, _, rfl⟩ := List.mem_map.mp mem
  all_goals
    simp only [MemberCtx.otherRead, MemberCtx.access]
    cases ctx.cellOf _ <;> rfl

theorem Indexed.writeAt {c : SiteCode} {pt : SourcePt} {s : SourceSite} {k : Nat}
    {f : SourceFn} {m : SoloMember} (h : Indexed c pt s k f m) {a : FootAccess SitePlace}
    (mem : a ∈ ((c.launchView pt).member k).accesses) (write : a.use.writes = true) :
    ∃ p ∈ m.positions f, a ∈ (context c s f m).statementAccesses p := by
  rw [h.member] at mem
  rcases List.mem_append.mp mem with source | extra
  · exact List.mem_flatMap.mp source
  · exact absurd write (by simp [unseenRead extra])

end Kernel.MemberEntry
