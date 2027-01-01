import Fixtures.Dedup

/-!
# Probes of the places a call names at each step

`DestinationsRealized` reads a call node's places at each step, as part L4's
`stepRealizes` does. Two programs run by the machine, and their `example`s
prove the realization over every machine an execution reaches:

- a host call in a loop that writes through `buf[lo..hi]`, with `lo` and `hi`
  advanced each iteration: the places it writes are that iteration's, and the
  code realizes the program's calls (`RealizesCalls`);
- an update call whose target is `p^.count`, `p` a reference parameter
  [OP-12]: the callee's return writes the target's place, in the caller's
  caller's activation, and the code names that place (`DestinationsRealized`).

A path's places are part L4's (`OverlapAt.places`), so the row of a call reads
what those places read, a reference parameter's referent and the positions'
values, and the proofs follow the row's reads. A strand's step reads a cell's
copy in place of the cell (`Place.redirectBy`), which no strand of these runs
has: each probe's run is the root context's alone, and a `#guard` checks that
no machine of it has a copy, so every machine an execution reaches has none
(`noCopies_of_run`).
-/

namespace Probe.CallPlaces

open Kernel Probe.Calls Probe.Dedup

/-! ## Reading a row's execution back -/

/-- A strand that reaches no cell's copy reads each place its code names. -/
theorem redirectBy_nil (p : Place) : p.redirectBy [] = p := rfl

theorem reach_redirect (st : Strand Pt) : st.reach.redirect = st.redirect := by
  unfold Strand.reach
  split <;> rfl

/-- A read that goes on: the place the strand reaches held a value, and the
row went on from it. -/
theorem exec_read' {reach : StrandReach} {p : Place} {k : Held → Row Pt} {s s' : Store}
    {acc evs : List RowEvent} {c : Control Pt} (hx : execRow reach (.read p k) s acc = .ok s' evs c) :
    ∃ (h : Held) (acc' : List RowEvent), s.get? (p.redirectBy reach.redirect) = some h ∧
      execRow reach (k h) s acc' = .ok s' evs c := by
  simp only [execRow] at hx
  split at hx
  · exact ⟨_, _, by assumption, hx⟩
  · cases hx

/-- A read that goes on, of a strand that reaches no copy: the place held a
value. -/
theorem exec_read {reach : StrandReach} {p : Place} {k : Held → Row Pt} {s s' : Store}
    {acc evs : List RowEvent} {c : Control Pt} (hred : reach.redirect = [])
    (hx : execRow reach (.read p k) s acc = .ok s' evs c) :
    ∃ (h : Held) (acc' : List RowEvent), s.get? p = some h ∧ execRow reach (k h) s acc' = .ok s' evs c := by
  obtain ⟨h, acc', hg, hx'⟩ := exec_read' hx
  rw [hred] at hg
  exact ⟨h, acc', hg, hx'⟩

/-- A row that ends ends in its control. -/
theorem exec_finish {reach : StrandReach} {c₀ c : Control Pt} {s s' : Store} {acc evs : List RowEvent}
    (hx : execRow reach (.finish c₀) s acc = .ok s' evs c) : c = c₀ := by
  have hx' : (RowResult.ok s acc c₀ : RowResult Pt) = .ok s' evs c := hx
  cases hx'
  rfl

/-- A step that is not defined ends in no control. -/
theorem exec_outside {reach : StrandReach} {why : String} {s s' : Store} {acc evs : List RowEvent}
    {c : Control Pt} (hx : execRow reach (.outside why) s acc = .ok s' evs c) : False := by
  have hx' : (RowResult.stuck why : RowResult Pt) = .ok s' evs c := hx
  cases hx'

/-- Whether no strand of the first `n + 1` machines of the root context's run
reaches a cell's copy. -/
def rootNoCopies {C : Type} [Code C Pt] (c : C) (env : Env) (n : Nat) : Bool :=
  (List.range (n + 1)).all fun k => (nthRoot c env k).strands.all fun st => st.redirect.isEmpty

/-- Where the root context's run is all an execution reaches and none of its
machines has a copy, no strand an execution reaches has one. -/
theorem noCopies_of_run {C : Type} [Code C Pt] {c : C} {env : Env} {n : Nat} (h : rootRun c env n = true)
    (hc : rootNoCopies c env n = true) {m : Machine Pt} {s : StrandId} {st : Strand Pt}
    (hr : Reaches c env (Machine.start c) m) (hs : m.strand? s = some st) : st.reach.redirect = [] := by
  obtain ⟨k, hk, rfl⟩ := reaches_nthRoot h hr 0 (Nat.zero_le _) rfl
  have hall : ((nthRoot c env k).strands.all fun st => st.redirect.isEmpty) = true :=
    List.all_eq_true.mp hc k (List.mem_range.mpr (Nat.lt_succ_of_le hk))
  have hmem : st ∈ (nthRoot c env k).strands := List.mem_of_find?_eq_some hs
  have he : st.redirect.isEmpty = true := List.all_eq_true.mp hall st hmem
  rw [reach_redirect]
  cases hr' : st.redirect with
  | nil => rfl
  | cons x xs => rw [hr'] at he; cases he

/-! ## The places a site names, site by site -/

/-- What `DestinationsRealized` asks at the points a layout lists. -/
theorem destinations_by_site (c : Rows) (env : Env) (prog : Prog FTy Clause) (r : Realization FTy Pt)
    (l : List (Pt × String × Nat)) (hsite : ∀ pt, r.site pt = siteIn l pt)
    (h : EachSite (fun pt fn i => ∀ (m : Machine Pt) (s : StrandId) (st : Strand Pt) (fr : Frame Pt)
        (f : Fn FTy Clause) (b : BodyView FTy) (store : Store) (evs : List RowEvent) (ctl : Control Pt),
        RunningFrame c env m s st fr → fr.point = pt → prog.fn? fn = some f → f.body = some b →
        execRow st.reach (Code.rowAt c pt fr.act) m.store [] = .ok store evs ctl →
        CallControlRealized prog (r.placesAt m fr fn i) fr.act (b.node i) (b.contributes i) ctl) l) :
    DestinationsRealized c env prog r := by
  intro m s st fr fn i f b store evs ctl hrun hs hf hb hx
  rw [hsite] at hs
  exact eachSite_mem _ fr.point fn i l h (siteIn_mem l fr.point (fn, i) hs) m s st fr f b store evs ctl
    hrun rfl hf hb hx

/-- A point of function `fn`, in the body the program gives for `fn`. -/
theorem dest_site {c : Rows} {env : Env} {prog : Prog FTy Clause} {r : Realization FTy Pt} {pt : Pt}
    {fn : String} {i : Nat} {f₀ : Fn FTy Clause} {b₀ : BodyView FTy}
    (hf₀ : prog.fn? fn = some f₀) (hb₀ : f₀.body = some b₀)
    (h : ∀ (m : Machine Pt) (s : StrandId) (st : Strand Pt) (fr : Frame Pt) (store : Store)
        (evs : List RowEvent) (ctl : Control Pt),
        RunningFrame c env m s st fr → execRow st.reach (Code.rowAt c pt fr.act) m.store [] = .ok store evs ctl →
        CallControlRealized prog (r.placesAt m fr fn i) fr.act (b₀.node i) (b₀.contributes i) ctl) :
    ∀ (m : Machine Pt) (s : StrandId) (st : Strand Pt) (fr : Frame Pt) (f : Fn FTy Clause)
      (b : BodyView FTy) (store : Store) (evs : List RowEvent) (ctl : Control Pt),
      RunningFrame c env m s st fr → fr.point = pt → prog.fn? fn = some f → f.body = some b →
      execRow st.reach (Code.rowAt c pt fr.act) m.store [] = .ok store evs ctl →
      CallControlRealized prog (r.placesAt m fr fn i) fr.act (b.node i) (b.contributes i) ctl := by
  intro m s st fr f b store evs ctl hrun _ hf hb hx
  rw [hf₀] at hf
  cases hf
  rw [hb₀] at hb
  cases hb
  exact h m s st fr store evs ctl hrun hx

/-- A site whose row names no path's places: every way it ends is admitted
whatever the places. -/
theorem dest_rows {c : Rows} {env : Env} {prog : Prog FTy Clause} {r : Realization FTy Pt} {pt : Pt}
    {fn : String} {i : Nat} {b₀ : BodyView FTy}
    (h : ∀ (act : ActId) (places : CodePath → List Place),
      RowEnds (CallControlRealized prog places act (b₀.node i) (b₀.contributes i)) (fun _ => True)
        (Code.rowAt c pt act)) :
    ∀ (m : Machine Pt) (s : StrandId) (st : Strand Pt) (fr : Frame Pt) (store : Store)
      (evs : List RowEvent) (ctl : Control Pt),
      RunningFrame c env m s st fr → execRow st.reach (Code.rowAt c pt fr.act) m.store [] = .ok store evs ctl →
      CallControlRealized prog (r.placesAt m fr fn i) fr.act (b₀.node i) (b₀.contributes i) ctl :=
  fun _ _ _ fr _ _ _ _ hx => RowEnds.exec (h fr.act _) hx

/-- A host call whose row has one write entry writes that entry's places. -/
theorem hostWritePlaces_one (places : CodePath → List Place) (p : CodePath) :
    hostWritePlaces places [⟨true, p⟩] = places p := by
  first
    | simp [hostWritePlaces]
    | rfl

/-- The number a held integer holds, 0 for any other value. -/
def natOf : Held → Nat
  | .owned (.int _ _ n) => n.toNat
  | _ => 0

/-- The number a place holds in a store. -/
def natAt (s : Store) (p : Place) : Nat :=
  match s.get? p with
  | some h => natOf h
  | none => 0

theorem natAt_of {s : Store} {p : Place} {h : Held} (hg : s.get? p = some h) : natAt s p = natOf h := by
  unfold natAt
  rw [hg]

/-- A `u64` value. -/
def u64v (n : Nat) : Held := .owned (.int 64 false n)

/-! ## A host call in a loop that writes through `buf[lo..hi]`

`main(buf)` holds a range reference to the four elements of `s` in `buf`'s
entry target (`entryName`), through which a path rooted at the parameter
selects, as the invocation would pass it; `lo` and `hi` are its endpoints. Node 1 calls the host function `fill`, whose row
writes its argument, on `buf[lo..hi]`; node 2 advances `lo` and `hi` by two
and goes back to node 1 while `lo` is below 4; node 3 exits with `s[3]`. The
host writes 10 and 11 at its first call and 12 and 13 at its second. -/

/-- The four elements of `s`. -/
def elemsOf (a : ActId) : List Place := [0, 1, 2, 3].map fun k => (v a "s").below [k]

/-- Node 1's row: the places of `buf[lo..hi]`, from the referent and the
endpoints it reads at this step. -/
def fillRow (a : ActId) : Row Pt :=
  .read (v a (entryName "buf")) fun hb =>
    match hb with
    | .range ⟨_, some _⟩ es _ =>
      .read (v a "lo") fun hl => .read (v a "hi") fun hh =>
        .finish (.host "fill" [] false (v a "r") ((es.drop (natOf hl)).take (natOf hh - natOf hl)) (0, 2))
    | _ => .outside "buf holds no range reference"

def loopCode : Rows := Rows.ofFns [[
  fun a => .write (v a "s") (.owned (Owned.agg false 0 (Parts.ofList (List.replicate 4 (some (u8 0))))))
    (.write (v a (entryName "buf")) (.range (v a "s").run (elemsOf a))
      (.write (v a "lo") (u64v 0) (.write (v a "hi") (u64v 2) (.finish (.goto (0, 1)))))),
  fillRow,
  fun a => .read (v a "lo") fun hl => .read (v a "hi") fun hh =>
    .write (v a "lo") (u64v (natOf hl + 2)) (.write (v a "hi") (u64v (natOf hh + 2))
      (.finish (.goto (if natOf hl + 2 < 4 then (0, 1) else (0, 3))))),
  fun a => exitWith ((v a "s").below [3]) ]]

/-- `fill(target)`, a host function that does not wait and writes its
argument. -/
def fillFn : Fn FTy Clause :=
  { name := "fill", boundary := bnd [refP "target"] [ent .writes "target" []] (results := [.u8]),
    body := none, host := true }

/-- The call `fill(target: buf[lo..hi])`. -/
def fillSite : CallSite := { callee := "fill", args := [.ref [⟨.refParam "buf", [.range "lo" "hi"]⟩]] }

def mainL : Fn FTy Clause :=
  { name := "main", boundary := bnd [refP "buf"] [ent .writes "buf" []] (results := [.u8]),
    body := some (bodyOf [.other, .call fillSite 1, .other, callOf "exit_now"]) }
def progL : Prog FTy Clause := [mainL, fillFn, exitFn]
def layoutL : List (Pt × String × Nat) :=
  [((0, 0), "main", 0), ((0, 1), "main", 1), ((0, 2), "main", 2), ((0, 3), "main", 3)]

/-- The values of a frame's captured endpoints: `lo` and `hi` as the store
holds them at the step. -/
def loopVal (m : Machine Pt) (fr : Frame Pt) : Valuation := fun sym =>
  if sym = symIx "lo" then natAt m.store (v fr.act "lo")
  else if sym = symIx "hi" then natAt m.store (v fr.act "hi")
  else 0

def realL : Realization FTy Pt :=
  { site := siteIn layoutL, entry := fun n => if n = "main" then some (0, 0) else none,
    states := fun _ _ => overlapAt [], val := loopVal, variantOf := fun _ _ => none, okTag := 0,
    errTag := 1 }

/-- Two calls of `fill`, the first writing 10 and 11, the second 12 and 13. -/
def envL : Env :=
  { inputs := { hostWrites := fun _ k => if k == 0 then [.owned (u8 10), .owned (u8 11)]
                                         else [.owned (u8 12), .owned (u8 13)] } }

/-- The integer a place holds when a run ends. -/
def intAt (o : Outcome Pt) (p : Place) : Option Int :=
  match (machineOf o).store.get? p with
  | some (.owned (.int _ _ n)) => some n
  | _ => none

-- Each iteration's produced values land in that iteration's places: the
-- first call's in `s[0]` and `s[1]`, the second's in `s[2]` and `s[3]`.
#guard (elemsOf ([], 0)).map (intAt (run loopCode envL)) == [some 10, some 11, some 12, some 13]
#guard exitOf (run loopCode envL) == some 13
-- The run is the root context's alone and reaches no cell's copy.
#guard rootRun loopCode envL 12
#guard rootNoCopies loopCode envL 12

theorem fnL_main : progL.fn? "main" = some mainL := by
  first | rfl | (simp [Prog.fn?, List.find?, progL, mainL, fillFn, exitFn, hostFn]; done)
theorem fnL_fill : progL.fn? "fill" = some fillFn := by
  first | rfl | (simp [Prog.fn?, List.find?, progL, mainL, fillFn, exitFn, hostFn]; done)
theorem fnL_exit : progL.fn? "exit_now" = some exitFn := by
  first | rfl | (simp [Prog.fn?, List.find?, progL, mainL, fillFn, exitFn, hostFn]; done)

theorem loopVal_lo (m : Machine Pt) (fr : Frame Pt) :
    loopVal m fr (symIx "lo") = natAt m.store (v fr.act "lo") := by
  unfold loopVal
  exact ite_eq_left rfl

theorem loopVal_hi (m : Machine Pt) (fr : Frame Pt) :
    loopVal m fr (symIx "hi") = natAt m.store (v fr.act "hi") := by
  unfold loopVal
  rw [ite_eq_right (show symIx "hi" ≠ symIx "lo" by decide), ite_eq_left rfl]

/-- The write entry `fill`'s row has at the call, its argument's path
substituted. -/
theorem fill_subst :
    (fillFn.boundary.substRow fillSite.args).map (·.access) = [⟨true, ⟨.refParam "buf", [.range "lo" "hi"]⟩⟩] := by
  first | decide | rfl

/-- The places of `buf[lo..hi]` are the referent's elements from `lo` up to
`hi` at the step. -/
theorem places_range (val : Valuation) (st : Store) (act : ActId) (b : Place) (es : List Place)
    {start : Nat} {ks : List Place} (h : st.get? (v act (entryName "buf")) = some (.range ⟨b, some start⟩ es ks)) :
    (overlapAt []).places val st act (fun _ => none) ⟨.refParam "buf", [.range "lo" "hi"]⟩ =
      (es.drop (val (symIx "lo"))).take (val (symIx "hi") - val (symIx "lo")) := by
  have hr : rootSel st act (.refParam "buf") = some (.elems ⟨b, some start⟩ es) := by
    have h' : st.root? (.binding act (entryName "buf")) = some (.range ⟨b, some start⟩ es ks) := h
    simp only [rootSel, h']
  have e : (overlapAt []).places val st act (fun _ => none) ⟨.refParam "buf", [.range "lo" "hi"]⟩ =
      (((rootSel st act (.refParam "buf")).bind fun sel =>
        selStep callCells val st sel (.range .u64 (symIx "lo") (symIx "hi"))).map Sel.places).getD [] :=
    rfl
  rw [e, hr]
  rfl

/-- Node 1's host call writes the places of `buf[lo..hi]` at its step. -/
theorem fill_realized {m : Machine Pt} {fr : Frame Pt} {b : Place} {es : List Place} {hl hh : Held}
    {start : Nat} {ks : List Place} (hgb : m.store.get? (v fr.act (entryName "buf")) = some (.range ⟨b, some start⟩ es ks))
    (hgl : m.store.get? (v fr.act "lo") = some hl) (hgh : m.store.get? (v fr.act "hi") = some hh) :
    CallControlRealized progL (realL.placesAt m fr "main" 1) fr.act (.call fillSite 1) []
      (.host "fill" [] false (v fr.act "r") ((es.drop (natOf hl)).take (natOf hh - natOf hl)) (0, 2)) := by
  show ResultsTo (realL.placesAt m fr "main" 1) fr.act [] [v fr.act "r"] ∧
    ∀ g, progL.fn? "fill" = some g →
      (es.drop (natOf hl)).take (natOf hh - natOf hl) =
        hostWritePlaces (realL.placesAt m fr "main" 1) ((g.boundary.substRow fillSite.args).map (·.access))
  refine ⟨resultsTo_nil fun _ hd => ⟨"r", List.eq_of_mem_singleton hd⟩, ?_⟩
  intro g hg
  rw [fnL_fill] at hg
  cases hg
  rw [fill_subst, hostWritePlaces_one]
  show _ = (overlapAt []).places (loopVal m fr) m.store fr.act (fun _ => none) ⟨.refParam "buf", [.range "lo" "hi"]⟩
  rw [places_range _ _ _ _ _ hgb, loopVal_lo, loopVal_hi, natAt_of hgl, natAt_of hgh]

/-- What node 1's row ends in at any step of an execution under `envL`. -/
theorem fill_step {m : Machine Pt} {s : StrandId} {st : Strand Pt} {fr : Frame Pt} {store : Store}
    {evs : List RowEvent} {ctl : Control Pt} (hrun : RunningFrame loopCode envL m s st fr)
    (hx : execRow st.reach (Code.rowAt loopCode (0, 1) fr.act) m.store [] = .ok store evs ctl) :
    CallControlRealized progL (realL.placesAt m fr "main" 1) fr.act (.call fillSite 1) [] ctl := by
  have hred : st.reach.redirect = [] :=
    noCopies_of_run (n := 12) (by decide +kernel) (by decide +kernel) hrun.1 hrun.2.2.1
  obtain ⟨hb, _, hgb, hx⟩ := exec_read hred hx
  cases hb with
  | owned o => exact (exec_outside hx).elim
  | ref q => exact (exec_outside hx).elim
  | range b es =>
    obtain ⟨b, start⟩ := b
    cases start with
    | none => exact (exec_outside hx).elim
    | some _ =>
      obtain ⟨hl, _, hgl, hx⟩ := exec_read hred hx
      obtain ⟨hh, _, hgh, hx⟩ := exec_read hred hx
      obtain rfl := exec_finish hx
      exact fill_realized hgb hgl hgh

example : RealizesCalls loopCode envL progL realL := by
  refine realizesCalls_of loopCode envL progL realL layoutL (fun _ => rfl)
    ⟨?_, ?_, ?_, ?_, trivial⟩
    (destinations_by_site loopCode envL progL realL layoutL (fun _ => rfl) ⟨?_, ?_, ?_, ?_, trivial⟩)
  · exact site_at fnL_main rfl fun _ => node_other (by decide) (by decide) rfl
      (RowEnds.write _ _ _ (RowEnds.write _ _ _ (RowEnds.write _ _ _ (RowEnds.write _ _ _
        (RowEnds.finish _ trivial)))))
  · exact site_at fnL_main rfl fun _ => node_host (by decide) (by decide) rfl fnL_fill rfl
      (RowEnds.read _ _ fun hb => by
        cases hb with
        | range b es =>
          obtain ⟨b, start⟩ := b
          cases start with
          | none => exact RowEnds.outside _ (by unfold L6Stuck; decide)
          | some _ =>
            exact RowEnds.read _ _ fun _ => RowEnds.read _ _ fun _ =>
              RowEnds.finish _ (Or.inl ⟨_, _, _, _, rfl⟩)
        | owned o => exact RowEnds.outside _ (by unfold L6Stuck; decide)
        | ref q => exact RowEnds.outside _ (by unfold L6Stuck; decide))
  · exact site_at fnL_main rfl fun _ => node_other (by decide) (by decide) rfl
      (RowEnds.read _ _ fun _ => RowEnds.read _ _ fun _ => RowEnds.write _ _ _ (RowEnds.write _ _ _
        (RowEnds.finish _ trivial)))
  · exact site_at fnL_main rfl fun _ => node_host (by decide) (by decide) rfl fnL_exit rfl (exitWith_ends _)
  · exact dest_site fnL_main rfl (dest_rows fun _ _ =>
      RowEnds.write _ _ _ (RowEnds.write _ _ _ (RowEnds.write _ _ _ (RowEnds.write _ _ _
        (RowEnds.finish _ (by exact trivial))))))
  · exact dest_site fnL_main rfl fun _ _ _ _ _ _ _ hrun hx => fill_step hrun hx
  · exact dest_site fnL_main rfl (dest_rows fun _ _ =>
      RowEnds.read _ _ fun _ => RowEnds.read _ _ fun _ => RowEnds.write _ _ _ (RowEnds.write _ _ _
        (RowEnds.finish _ (by exact trivial))))
  · exact dest_site fnL_main rfl (dest_rows fun _ _ =>
      RowEnds.read _ _ fun _ => RowEnds.finish _ dest_end)

/-! ## An update call through a reference parameter [OP-12]

`main` holds `x`, whose fields are `value` and `count`, and calls `upd(p: &x)`,
which binds `p` and its entry target (`entryName`) to `x`'s place;
`upd`'s node 0 is the update `p^.count = g()`, which contributes the write of
`p.count`; `g` returns 7; `main` exits with `x.count`. -/

/-- The update's row: the place of `p^.count` from the referent it reads. -/
def updRow (a : ActId) : Row Pt :=
  .read (v a (entryName "p")) fun h =>
    match h with
    | .ref q _ => .finish (.call (2, 0) [] [q.below [nameIx "count"]] (1, 1))
    | _ => .outside "p holds no reference"

def updCode : Rows := Rows.ofFns [
  [ fun a => .write (v a "x") (.owned (Owned.agg false 0 (Parts.ofList [some (u8 0), some (u8 0)])))
      (.finish (.goto (0, 1))),
    fun a => .finish (.call (1, 0) [("p", .ref (v a "x")), (entryName "p", .ref (v a "x"))] [] (0, 2)),
    fun a => exitWith ((v a "x").below [nameIx "count"]) ],
  [ updRow, fun _ => .finish (.ret []) ],
  [ fun _ => .finish (.ret [u8 7]) ]
]

def updSite : CallSite := { callee := "upd", args := [.ref [loc "x"]] }
def gSite : CallSite := { callee := "g", args := [] }

/-- The target the update at node 0 writes. -/
def countOfP : PathAccess := ⟨true, ⟨.refParam "p", [.field "count"]⟩⟩

def mainU : Fn FTy Clause :=
  srcFn "main" (bodyOf [.other, .call updSite 0, callOf "exit_now"])
def updU : Fn FTy Clause :=
  { name := "upd", boundary := bnd [refP "p"] [ent .writes "p" [.field "count"]],
    body := some { bodyOf [.call gSite 1, .ret []] with
                   contributes := fun i => if i = 0 then [countOfP] else [] } }
def gU : Fn FTy Clause := srcFn "g" (bodyOf [retU8])
def progU : Prog FTy Clause := [mainU, updU, gU, exitFn]
def layoutU : List (Pt × String × Nat) :=
  [((0, 0), "main", 0), ((0, 1), "main", 1), ((0, 2), "main", 2), ((1, 0), "upd", 0), ((1, 1), "upd", 1),
   ((2, 0), "g", 0)]
def realU : Realization FTy Pt :=
  realOf layoutU fun n =>
    if n = "main" then some (0, 0) else if n = "upd" then some (1, 0) else if n = "g" then some (2, 0)
    else none

-- The callee's return writes the update's target, `x.count`.
#guard exitOf (run updCode {}) == some 7
#guard rootRun updCode {} 16
#guard rootNoCopies updCode {} 16

theorem fnU_main : progU.fn? "main" = some mainU := by
  first | rfl | (simp [Prog.fn?, List.find?, progU, mainU, updU, gU, srcFn, exitFn, hostFn]; done)
theorem fnU_upd : progU.fn? "upd" = some updU := by
  first | rfl | (simp [Prog.fn?, List.find?, progU, mainU, updU, gU, srcFn, exitFn, hostFn]; done)
theorem fnU_g : progU.fn? "g" = some gU := by
  first | rfl | (simp [Prog.fn?, List.find?, progU, mainU, updU, gU, srcFn, exitFn, hostFn]; done)

/-- The places of a field of `p^` are that field of `p`'s referent. -/
theorem places_field (val : Valuation) (st : Store) (act : ActId) (q : Place)
    {ks : List Place} (h : st.get? (v act (entryName "p")) = some (.ref q ks)) {f : String} :
    (overlapAt []).places val st act (fun _ => none) ⟨.refParam "p", [.field f]⟩ = [q.below [nameIx f]] := by
  have hr : rootSel st act (.refParam "p") = some (.one q) := by
    have h' : st.root? (.binding act (entryName "p")) = some (.ref q ks) := h
    simp only [rootSel, h']
  have e : (overlapAt []).places val st act (fun _ => none) ⟨.refParam "p", [.field f]⟩ =
      (((rootSel st act (.refParam "p")).bind fun sel =>
        selStep callCells val st sel (.field (nameIx f))).map Sel.places).getD [] :=
    rfl
  rw [e, hr]
  rfl

/-- `ResultsTo` at a node that contributes one target: the one destination is
a place of it. -/
theorem resultsTo_one {places : CodePath → List Place} {act : ActId} {t : CodePath} {d : Place}
    (h : d ∈ places t) : ResultsTo places act [⟨true, t⟩] [d] := by
  show [d].length = [(⟨true, t⟩ : PathAccess)].length ∧
    ∀ x ∈ [d].zip [(⟨true, t⟩ : PathAccess)], x.1 ∈ places x.2.path
  refine ⟨rfl, ?_⟩
  intro x hx
  obtain rfl := List.eq_of_mem_singleton hx
  exact h

/-- The update's call sends its result to the place of `p^.count` at its
step. -/
theorem upd_realized {m : Machine Pt} {fr : Frame Pt} {q : Place}
    {ks : List Place} (hg : m.store.get? (v fr.act (entryName "p")) = some (.ref q ks)) :
    CallControlRealized progU (realU.placesAt m fr "upd" 0) fr.act (.call gSite 1) [countOfP]
      (.call (2, 0) [] [q.below [nameIx "count"]] (1, 1)) := by
  show ResultsTo (realU.placesAt m fr "upd" 0) fr.act [countOfP] [q.below [nameIx "count"]] ∧
    RefArgsRealized progU (realU.placesAt m fr "upd" 0) gSite ([] : List (String × Held))
  refine ⟨resultsTo_one ?_, refArgs_nil rfl⟩
  show _ ∈ (overlapAt []).places (fun _ => 0) m.store fr.act (fun _ => none) ⟨.refParam "p", [.field "count"]⟩
  rw [places_field _ _ _ _ hg]
  exact List.mem_singleton_self _

/-- A call with one reference argument, of one path, binds its value to the
callee's parameter and to the parameter's entry target. -/
theorem refArgs_one {prog : Prog FTy Clause} {places : CodePath → List Place} {site : CallSite} {a : CodePath}
    {h : Held} {p : String} {g : Fn FTy Clause} (args : site.args = [.ref [a]])
    (found : prog.fn? site.callee = some g) (params : g.boundary.params = [refP p])
    (named : h.targets = some (places a)) : RefArgsRealized prog places site [(p, h), (entryName p, h)] := by
  refine ⟨by rw [args]; exact Nat.le_succ 1, ?_⟩
  intro k paths x hk hh
  rw [args] at hk
  cases k with
  | zero =>
    have e1 : (some (CallArg.ref [a]) : Option CallArg) = some (.ref paths) := hk
    have e2 : (some h : Option Held) = some x := hh
    cases e1
    cases e2
    refine ⟨⟨a, List.mem_singleton_self _, named⟩, ?_⟩
    intro g' q hg hp
    rw [found] at hg
    cases hg
    rw [params] at hp
    have e3 : (some (refP p) : Option (BoundaryParam FTy)) = some q := hp
    cases e3
    exact List.mem_cons_of_mem _ (List.mem_singleton_self _)
  | succ k =>
    have e1 : (none : Option CallArg) = some (.ref paths) := hk
    cases e1

/-- `main`'s call passes `x`'s place to `p`. -/
theorem upd_arg (m : Machine Pt) (fr : Frame Pt) :
    RefArgsRealized progU (realU.placesAt m fr "main" 1) updSite
      [("p", .ref (v fr.act "x")), (entryName "p", .ref (v fr.act "x"))] :=
  refArgs_one rfl fnU_upd rfl rfl

example : DestinationsRealized updCode {} progU realU := by
  refine destinations_by_site updCode {} progU realU layoutU (fun _ => rfl)
    ⟨?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · exact dest_site fnU_main rfl (dest_rows fun _ _ =>
      RowEnds.write _ _ _ (RowEnds.finish _ (by exact trivial)))
  · exact dest_site fnU_main rfl fun m _ _ fr _ _ _ _ hx => by
      obtain rfl := exec_finish hx
      exact And.intro (resultsTo_nil fun _ hd => by cases hd) (upd_arg m fr)
  · exact dest_site fnU_main rfl (dest_rows fun _ _ =>
      RowEnds.read _ _ fun _ => RowEnds.finish _ dest_end)
  · exact dest_site fnU_upd rfl fun m _ st fr _ _ _ hrun hx => by
      have hred : st.reach.redirect = [] :=
        noCopies_of_run (n := 16) (by decide +kernel) (by decide +kernel) hrun.1 hrun.2.2.1
      obtain ⟨h, _, hg, hx⟩ := exec_read hred hx
      cases h with
      | owned o => exact (exec_outside hx).elim
      | range b es => exact (exec_outside hx).elim
      | ref q =>
        obtain rfl := exec_finish hx
        exact upd_realized hg
  · exact dest_site fnU_upd rfl (dest_rows fun _ _ => RowEnds.finish _ (by exact trivial))
  · exact dest_site fnU_g rfl (dest_rows fun _ _ => RowEnds.finish _ (by exact trivial))

end Probe.CallPlaces
