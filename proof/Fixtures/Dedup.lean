import Fixtures.Calls

/-!
# Probes of EFF-3's licence to deduplicate an equal call

EFF-3's sentence on deduplicating a licensed call with an equal one; no
conformance case runs a deduplicated program. Each of three programs runs by
the machine as code `c` and as the code `c'` that deduplicates one of its
calls, and the `#guard`s check `PureLicenceSound`'s conclusion on the pair:
under inputs that differ from `c`'s only where a count the deduplication
shifts keys them, `c'` ends as `c` does, with the same history once the
events of the host functions the callee reaches (`hostReach`) are left out
of both and each context's remaining host calls renumbered. The `example`s
make each pair a case of the statement: both codes realize their program's
calls (`RealizesCalls`), `c'` the program whose deduplicated node copies the
results; `c'` is `c` deduplicated (`DedupedAt`); the two calls receive equal
arguments (`ArgsUnchangedBetween`); and the two inputs differ only where the
statement lets them (`OnlyCountedInputsDiffer`).

- (a) `h(); h(); exit_now`, `h` a host function with an empty row that does
  not wait;
- (b) `f(); f(); g(); exit_now`, `f` holding `h(); h()`, so the deduplicated
  node runs twice;
- (c) `g(); g(); k(); exit_now`, `g` a function with a definition whose body
  is `return h()`, under inputs that exhaust the context after `k`'s call.
-/

namespace Probe.Dedup

open Kernel Probe.Calls

/-! ## Code given by its rows -/

/-- Code given by its row at each point; function `k`'s rows are at the
points `(k, _)`, and function 0 is the entry. -/
structure Rows where
  rowAt : Pt → ActId → Row Pt

instance : Code Rows Pt where
  entry _ := (0, 0)
  rowAt c := c.rowAt

/-- Code of functions given as lists of rows, as a script's are. -/
def Rows.ofFns (fns : List (List (ActId → Row Pt))) : Rows := ⟨(⟨fns⟩ : Script).rowOf⟩

/-- Code `c` with the row at point `pt` replaced by `row`. -/
def Rows.put (c : Rows) (pt : Pt) (row : ActId → Row Pt) : Rows :=
  ⟨fun p act => if p = pt then row act else c.rowAt p act⟩

theorem Rows.put_same (c : Rows) (pt : Pt) (row : ActId → Row Pt) (act : ActId) :
    Code.rowAt (c.put pt row) pt act = row act := by
  show (if pt = pt then row act else c.rowAt pt act) = row act
  rw [ite_eq_left rfl]

theorem Rows.put_other (c : Rows) (pt : Pt) (row : ActId → Row Pt) (p : Pt) (act : ActId)
    (h : p ≠ pt) : Code.rowAt (c.put pt row) p act = Code.rowAt c p act := by
  show (if p = pt then row act else c.rowAt p act) = c.rowAt p act
  rw [ite_eq_right h]

/-- The argument of `exit_now` a held value gives. -/
def exitArgs : Held → List Owned
  | .owned o => [o]
  | .ref _ => []

/-- The status that carries a held value, as `status` carries a code. -/
def exitStatus : Held → Held
  | .owned o => .owned (.agg false 0 (.full o .nil))
  | h => h

/-- `exit_now` with the value a place holds. -/
def exitWith (p : Place) : Row Pt :=
  .read p fun x => .finish (.endExecution "exit_now" (exitArgs x) (exitStatus x))

/-! ## The programs the codes realize -/

/-- A host function with an empty row and no parameter. -/
def hostFn (n : String) (waits : Bool := false) (results : List FTy := [.u8]) : Fn FTy Clause :=
  { name := n, boundary := bnd [] [] (waits := waits) (results := results), body := none,
    host := true }

/-- `exit_now`, which waits and ends the execution. -/
def exitFn : Fn FTy Clause := hostFn "exit_now" true []

/-- A function with a definition, an empty row, no parameter and one `u8`
result. -/
def srcFn (n : String) (b : Body FTy) : Fn FTy Clause :=
  { name := n, boundary := bnd [] [] (results := [.u8]), body := some b }

/-- A body of the given nodes, its return sink and normal exit numbered after
them; the probes read no edge and no contribution of it. -/
def bodyOf (nodes : List (Node FTy)) : Body FTy :=
  { nodes, statements := List.range nodes.length, entry := 0, normalExit := nodes.length + 1,
    returnSink := nodes.length, succ := fun _ => [], contributes := fun _ => [] }

/-- A call of `callee` with no argument and one result. -/
def callOf (callee : String) : Node FTy := .call { callee, args := [] } 1

/-- A return of one `u8`. -/
def retU8 : Node FTy := .ret [(.owned, .u8)]

/-! ## Where each point is -/

/-- The function and node of each point a layout lists. -/
def siteIn : List (Pt × String × Nat) → Pt → Option (String × Nat)
  | [], _ => none
  | (p, x) :: l, pt => if p = pt then some x else siteIn l pt

theorem siteIn_mem (l : List (Pt × String × Nat)) (pt : Pt) (x : String × Nat)
    (h : siteIn l pt = some x) : (pt, x) ∈ l := by
  induction l with
  | nil => simp [siteIn] at h
  | cons e l ih =>
    obtain ⟨p, y⟩ := e
    unfold siteIn at h
    by_cases hp : p = pt
    · rw [ite_eq_left hp] at h
      cases h
      cases hp
      exact List.Mem.head _
    · rw [ite_eq_right hp] at h
      exact List.Mem.tail _ (ih h)

/-- Every entry of a layout meets `Q`: a conjunction, one conjunct for each
entry. -/
def EachSite (Q : Pt → String → Nat → Prop) : List (Pt × String × Nat) → Prop
  | [] => True
  | (pt, fn, i) :: l => Q pt fn i ∧ EachSite Q l

theorem eachSite_mem (Q : Pt → String → Nat → Prop) (pt : Pt) (fn : String) (i : Nat)
    (l : List (Pt × String × Nat)) (h : EachSite Q l) (hm : (pt, fn, i) ∈ l) : Q pt fn i := by
  induction l with
  | nil => cases hm
  | cons e l ih =>
    obtain ⟨p, g, j⟩ := e
    cases hm with
    | head => exact h.1
    | tail _ hm => exact ih h.2 hm

/-- A realization whose points are a layout's and whose entries are
`entries`'s; no probe reads a path, a variant or a tag. -/
def realOf (layout : List (Pt × String × Nat)) (entries : String → Option Pt) :
    Realization FTy Pt :=
  { site := siteIn layout, entry := entries, place := fun _ _ => none,
    variantOf := fun _ _ => none, okTag := 0, errTag := 1 }

/-- Code realizes a program's calls when the node at each point its layout
lists is realized. -/
theorem realizesCalls_of {T K C : Type} [Code C Pt] (c : C) (prog : Prog T K)
    (r : Realization T Pt) (l : List (Pt × String × Nat)) (hsite : ∀ pt, r.site pt = siteIn l pt)
    (h : EachSite (fun pt fn i => ∀ (act : ActId) (f : Fn T K) (b : Body T),
      prog.fn? fn = some f → f.body = some b → NodeRealized c prog r f b pt act i) l) :
    RealizesCalls c prog r := by
  intro pt act fn i f b hs hf hb
  rw [hsite] at hs
  exact eachSite_mem _ pt fn i l h (siteIn_mem l pt (fn, i) hs) act f b hf hb

/-- A point of function `fn` is realized when its node is, in the function
and body the program gives for `fn`. -/
theorem site_at {T K C : Type} [Code C Pt] {c : C} {prog : Prog T K} {r : Realization T Pt}
    {pt : Pt} {fn : String} {i : Nat} {f₀ : Fn T K} {b₀ : Body T}
    (hf₀ : prog.fn? fn = some f₀) (hb₀ : f₀.body = some b₀)
    (h : ∀ act, NodeRealized c prog r f₀ b₀ pt act i) :
    ∀ (act : ActId) (f : Fn T K) (b : Body T), prog.fn? fn = some f → f.body = some b →
      NodeRealized c prog r f b pt act i := by
  intro act f b hf hb
  rw [hf₀] at hf
  cases hf
  rw [hb₀] at hb
  cases hb
  exact h act

/-! ## The node a row realizes -/

theorem node_host {T K C : Type} [Code C Pt] {c : C} {prog : Prog T K} {r : Realization T Pt}
    {f : Fn T K} {b : Body T} {pt : Pt} {act : ActId} {i : Nat} {site : CallSite} {d : Nat}
    {g : Fn T K} (hi : i ≠ b.normalExit) (hn : b.node i = .call site d)
    (hg : prog.fn? site.callee = some g) (hh : g.host = true)
    (h : RowEnds (hostCallEnds r g site act) (fun why => ¬ L6Stuck why) (Code.rowAt c pt act)) :
    NodeRealized c prog r f b pt act i := by
  first
    | simpa [NodeRealized, hi, hn, hg, hh] using h
    | (unfold NodeRealized
       try dsimp only
       rw [ite_eq_right hi, hn]
       try dsimp only
       rw [hg]
       try dsimp only
       rw [ite_eq_left hh]
       exact h)

theorem node_source {T K C : Type} [Code C Pt] {c : C} {prog : Prog T K} {r : Realization T Pt}
    {f : Fn T K} {b : Body T} {pt : Pt} {act : ActId} {i : Nat} {site : CallSite} {d : Nat}
    {g : Fn T K} (hi : i ≠ b.normalExit) (hn : b.node i = .call site d)
    (hg : prog.fn? site.callee = some g) (hh : g.host = false)
    (h : RowEnds (sourceCallEnds r g site) (fun why => ¬ L6Stuck why) (Code.rowAt c pt act)) :
    NodeRealized c prog r f b pt act i := by
  first
    | simpa [NodeRealized, hi, hn, hg, hh] using h
    | (unfold NodeRealized
       try dsimp only
       rw [ite_eq_right hi, hn]
       try dsimp only
       rw [hg]
       try dsimp only
       rw [ite_eq_right (by rw [hh]; decide)]
       exact h)

theorem node_ret {T K C : Type} [Code C Pt] {c : C} {prog : Prog T K} {r : Realization T Pt}
    {f : Fn T K} {b : Body T} {pt : Pt} {act : ActId} {i : Nat} {w : List (PassMode × T)}
    (hi : i ≠ b.normalExit) (hn : b.node i = .ret w)
    (h : RowEnds (fun ctl => ∃ rs : List Held, ctl = .ret rs ∧ rs.length = f.boundary.results.length)
      (fun why => ¬ L6Stuck why) (Code.rowAt c pt act)) :
    NodeRealized c prog r f b pt act i := by
  first
    | simpa [NodeRealized, hi, hn] using h
    | (unfold NodeRealized
       try dsimp only
       rw [ite_eq_right hi, hn]
       exact h)

theorem node_other {T K C : Type} [Code C Pt] {c : C} {prog : Prog T K} {r : Realization T Pt}
    {f : Fn T K} {b : Body T} {pt : Pt} {act : ActId} {i : Nat}
    (hi : i ≠ b.normalExit) (hn : b.node i = .other)
    (h : RowEnds notCalling (fun why => ¬ L6Stuck why) (Code.rowAt c pt act)) :
    NodeRealized c prog r f b pt act i := by
  first
    | simpa [NodeRealized, hi, hn] using h
    | (unfold NodeRealized
       try dsimp only
       rw [ite_eq_right hi, hn]
       exact h)

/-- A host call of `fn`, which does not wait, with an empty row and so no
write place, ends a call node of it. -/
theorem hostCallEnds_host (r : Realization FTy Pt) (fn : String) (site : CallSite) (act : ActId)
    (args : List Owned) (dest : Place) (next : Pt) :
    hostCallEnds r (hostFn fn) site act (.host fn args false dest [] next) :=
  Or.inl ⟨args, dest, [], next, rfl, rfl⟩

/-- `exit_now` ends a call node of it whatever value it is given. -/
theorem exitWith_ends (r : Realization FTy Pt) (site : CallSite) (act : ActId) (p : Place) :
    RowEnds (hostCallEnds r exitFn site act) (fun why => ¬ L6Stuck why) (exitWith p) :=
  RowEnds.read _ _ fun _ => RowEnds.finish _ (Or.inr ⟨rfl, _, _, rfl⟩)

/-- A call of `g`'s entry with one destination for each of its results ends
a call node of it that starts no strand. -/
theorem sourceCallEnds_call (r : Realization FTy Pt) (g : Fn FTy Clause) (site : CallSite) (e : Pt)
    (args : List (String × Held)) (dests : List Place) (resume : Pt)
    (he : r.entry site.callee = some e) (hs : site.starts = false)
    (hd : dests.length = g.boundary.results.length) :
    sourceCallEnds r g site (.call e args dests resume) :=
  ⟨e, args, he, Or.inl ⟨hs, dests, resume, rfl, hd⟩⟩

/-- A copy calls nothing and goes on at `next`. -/
theorem rowEnds_copyRow {ctl : Control Pt → Prop} {out : String → Prop} (next : Pt)
    (h : ctl (.goto next)) : ∀ src dst : List Place, RowEnds ctl out (copyRow src dst next)
  | _ :: ss, _ :: ds => RowEnds.read _ _ fun _ => RowEnds.write _ _ _ (rowEnds_copyRow next h ss ds)
  | [], _ => RowEnds.finish _ h
  | _ :: _, [] => RowEnds.finish _ h

theorem callEnd_host (fn : String) (args : List Owned) (w : Bool) (d : Place) (ws : List Place)
    (n : Pt) : callEnd fn true (.host fn args w d ws n) = some ⟨args.map Held.owned, [d], n⟩ := by
  first
    | simp [callEnd]
    | (unfold callEnd; simp)

theorem callEnd_call (callee : String) (e : Pt) (args : List (String × Held)) (ds : List Place)
    (n : Pt) : callEnd callee false (.call e args ds n) = some ⟨args.map (·.2), ds, n⟩ := rfl

/-- The observable comparison of `PureLicenceSound` for a deduplicated call
of `callee`: the two histories with the events of the host functions it
reaches left out and each context's host calls renumbered, and the two
ends. -/
def sameUpToDedup (prog : Prog FTy Clause) (callee : String) (o o' : Outcome Pt) : Bool :=
  normalizeHost (dropCalls (hostReach prog callee) [] (history (traceOf o'))) ==
      normalizeHost (dropCalls (hostReach prog callee) [] (history (traceOf o))) &&
    (machineOf o').ended == (machineOf o).ended

/-! ## (a) `h(); h(); exit_now` -/

/-- A host where every host call's outcome is 7. -/
def hGives7 : Env := { inputs := { hostOutcome := fun _ _ => .owned (u8 7) } }

/-- (a): the second call's result is the status. -/
def twoH : Rows := Rows.ofFns [[
  fun a => .finish (.host "h" [] false (v a "x1") [] (0, 1)),
  fun a => .finish (.host "h" [] false (v a "x2") [] (0, 2)),
  fun a => exitWith (v a "x2") ]]

/-- (a) deduplicated: the second call copies the first call's result. -/
def twoHDeduped : Rows := twoH.put (0, 1) fun a => copyRow [v a "x1"] [v a "x2"] (0, 2)

def mainA : Fn FTy Clause := srcFn "main" (bodyOf [callOf "h", callOf "h", callOf "exit_now"])
def mainA' : Fn FTy Clause := srcFn "main" (bodyOf [callOf "h", .other, callOf "exit_now"])
def progA : Prog FTy Clause := [mainA, hostFn "h", exitFn]
def progA' : Prog FTy Clause := [mainA', hostFn "h", exitFn]
def layoutA : List (Pt × String × Nat) := [((0, 0), "main", 0), ((0, 1), "main", 1), ((0, 2), "main", 2)]
def realA : Realization FTy Pt := realOf layoutA fun n => if n = "main" then some (0, 0) else none

theorem fnA_main : progA.fn? "main" = some mainA := by
  first | rfl | (simp [Prog.fn?, List.find?, progA, mainA, srcFn, hostFn, exitFn]; done)
theorem fnA_h : progA.fn? "h" = some (hostFn "h") := by
  first | rfl | (simp [Prog.fn?, List.find?, progA, mainA, srcFn, hostFn, exitFn]; done)
theorem fnA_exit : progA.fn? "exit_now" = some exitFn := by
  first | rfl | (simp [Prog.fn?, List.find?, progA, mainA, srcFn, hostFn, exitFn]; done)
theorem fnA'_main : progA'.fn? "main" = some mainA' := by
  first | rfl | (simp [Prog.fn?, List.find?, progA', mainA', srcFn, hostFn, exitFn]; done)
theorem fnA'_h : progA'.fn? "h" = some (hostFn "h") := by
  first | rfl | (simp [Prog.fn?, List.find?, progA', mainA', srcFn, hostFn, exitFn]; done)
theorem fnA'_exit : progA'.fn? "exit_now" = some exitFn := by
  first | rfl | (simp [Prog.fn?, List.find?, progA', mainA', srcFn, hostFn, exitFn]; done)
theorem hostA_h : progA.isHost "h" = true := by
  first | rfl | ((rw [Prog.isHost, fnA_h]) <;> rfl) | (simp [Prog.isHost, fnA_h, hostFn]; done)

theorem siteA_0 {pt : Pt} (h : realA.site pt = some ("main", 0)) : pt = (0, 0) := by
  have hm := siteIn_mem layoutA pt _ h
  first
    | simpa [layoutA] using hm
    | (simp (config := { decide := true }) [layoutA] at hm; exact hm)
theorem siteA_1 {pt : Pt} (h : realA.site pt = some ("main", 1)) : pt = (0, 1) := by
  have hm := siteIn_mem layoutA pt _ h
  first
    | simpa [layoutA] using hm
    | (simp (config := { decide := true }) [layoutA] at hm; exact hm)

-- (a): both sides end with `exit_now(7)`, and the histories agree once `h`'s
-- events are left out and the counts renumbered.
#guard hostReach progA "h" == ["h"]
#guard exitOf (run twoH hGives7) == some 7
#guard exitOf (run twoHDeduped hGives7) == some 7
#guard normalizeHost (dropCalls (hostReach progA "h") [] (history (traceOf (run twoH hGives7)))) ==
  [Event.mk [] (.hostCall "exit_now" [u8 7] 0), Event.mk [] .ended]
#guard sameUpToDedup progA "h" (run twoH hGives7) (run twoHDeduped hGives7)

example : OnlyCountedInputsDiffer hGives7 hGives7 := ⟨rfl, rfl, rfl, rfl, rfl⟩

example : RealizesCalls twoH progA realA := by
  refine realizesCalls_of twoH progA realA layoutA (fun _ => rfl) ⟨?_, ?_, ?_, trivial⟩
  · exact site_at fnA_main rfl fun act => node_host (by decide) rfl fnA_h rfl
      (RowEnds.finish _ (hostCallEnds_host realA "h" _ act [] _ _))
  · exact site_at fnA_main rfl fun act => node_host (by decide) rfl fnA_h rfl
      (RowEnds.finish _ (hostCallEnds_host realA "h" _ act [] _ _))
  · exact site_at fnA_main rfl fun act => node_host (by decide) rfl fnA_exit rfl
      (exitWith_ends realA _ act (v act "x2"))

example : RealizesCalls twoHDeduped progA' realA := by
  refine realizesCalls_of twoHDeduped progA' realA layoutA (fun _ => rfl) ⟨?_, ?_, ?_, trivial⟩
  · exact site_at fnA'_main rfl fun act => node_host (by decide) rfl fnA'_h rfl
      (RowEnds.finish _ (hostCallEnds_host realA "h" _ act [] _ _))
  · exact site_at fnA'_main rfl fun act => node_other (by decide) rfl
      (rowEnds_copyRow (ctl := notCalling) (0, 2) trivial [v act "x1"] [v act "x2"])
  · exact site_at fnA'_main rfl fun act => node_host (by decide) rfl fnA'_exit rfl
      (exitWith_ends realA _ act (v act "x2"))

example : DedupedAt twoH twoHDeduped realA progA "main" "h" 0 1 := by
  refine ⟨fun pt act hne => Rows.put_other _ _ _ _ _ fun heq => hne (by subst heq; first | rfl | decide), ?_⟩
  intro pt act hs
  obtain rfl := siteA_1 hs
  refine ⟨[v act "x1"], [v act "x2"], (0, 2), rfl, Rows.put_same _ _ _ _, ?_, ?_⟩
  · intro pt' hs'
    obtain rfl := siteA_0 hs'
    exact RowEnds.finish _
      ⟨⟨[], [v act "x1"], (0, 1)⟩, by rw [hostA_h]; exact callEnd_host _ _ _ _ _ _, rfl⟩
  · exact RowEnds.finish _
      ⟨⟨[], [v act "x2"], (0, 2)⟩, by rw [hostA_h]; exact callEnd_host _ _ _ _ _ _, rfl, rfl⟩

example : ArgsUnchangedBetween twoH realA hGives7 progA "main" "h" 0 1 := by
  intro m m' s s' st st' fr fr' store store' accs accs' ctl ctl' ce ce' _ _ _ _ hs _ _ hs' _ hx hx'
    hc hc'
  rw [siteA_0 hs] at hx
  rw [siteA_1 hs'] at hx'
  obtain ⟨-, -, rfl⟩ := RowResult.ok.inj hx
  obtain ⟨-, -, rfl⟩ := RowResult.ok.inj hx'
  rw [hostA_h, callEnd_host] at hc
  rw [hostA_h, callEnd_host] at hc'
  obtain rfl := Option.some.inj hc
  obtain rfl := Option.some.inj hc'
  rfl

/-! ## (b) `f(); f(); g(); exit_now`, `f` holding `h(); h()` -/

/-- (b): `f` returns the second result of `h`; the entry runs `f` twice,
then the host function `g`, whose outcome is keyed by its count, and
`exit_now` with `g`'s result. -/
def fTwice : Rows := Rows.ofFns [
  [ fun a => .finish (.call (1, 0) [] [v a "r1"] (0, 1)),
    fun a => .finish (.call (1, 0) [] [v a "r2"] (0, 2)),
    fun a => .finish (.host "g" [] false (v a "y") [] (0, 3)),
    fun a => exitWith (v a "y") ],
  [ fun a => .finish (.host "h" [] false (v a "x1") [] (1, 1)),
    fun a => .finish (.host "h" [] false (v a "x2") [] (1, 2)),
    fun a => .consume (v a "x2") fun x => .finish (.ret [x]) ]
]

/-- (b) deduplicated: in each activation of `f` the second call copies the
first call's result, so the node runs twice and leaves out the counts 1 and 3
of the context's host calls. -/
def fTwiceDeduped : Rows := fTwice.put (1, 1) fun a => copyRow [v a "x1"] [v a "x2"] (1, 2)

def mainB : Fn FTy Clause :=
  srcFn "main" (bodyOf [callOf "f", callOf "f", callOf "g", callOf "exit_now"])
def fB : Fn FTy Clause := srcFn "f" (bodyOf [callOf "h", callOf "h", retU8])
def fB' : Fn FTy Clause := srcFn "f" (bodyOf [callOf "h", .other, retU8])
def progB : Prog FTy Clause := [mainB, fB, hostFn "h", hostFn "g", exitFn]
def progB' : Prog FTy Clause := [mainB, fB', hostFn "h", hostFn "g", exitFn]
def layoutB : List (Pt × String × Nat) :=
  [((0, 0), "main", 0), ((0, 1), "main", 1), ((0, 2), "main", 2), ((0, 3), "main", 3),
   ((1, 0), "f", 0), ((1, 1), "f", 1), ((1, 2), "f", 2)]
def realB : Realization FTy Pt :=
  realOf layoutB fun n => if n = "main" then some (0, 0) else if n = "f" then some (1, 0) else none

theorem fnB_main : progB.fn? "main" = some mainB := by
  first | rfl | (simp [Prog.fn?, List.find?, progB, mainB, fB, srcFn, hostFn, exitFn]; done)
theorem fnB_f : progB.fn? "f" = some fB := by
  first | rfl | (simp [Prog.fn?, List.find?, progB, mainB, fB, srcFn, hostFn, exitFn]; done)
theorem fnB_h : progB.fn? "h" = some (hostFn "h") := by
  first | rfl | (simp [Prog.fn?, List.find?, progB, mainB, fB, srcFn, hostFn, exitFn]; done)
theorem fnB_g : progB.fn? "g" = some (hostFn "g") := by
  first | rfl | (simp [Prog.fn?, List.find?, progB, mainB, fB, srcFn, hostFn, exitFn]; done)
theorem fnB_exit : progB.fn? "exit_now" = some exitFn := by
  first | rfl | (simp [Prog.fn?, List.find?, progB, mainB, fB, srcFn, hostFn, exitFn]; done)
theorem fnB'_main : progB'.fn? "main" = some mainB := by
  first | rfl | (simp [Prog.fn?, List.find?, progB', mainB, fB', srcFn, hostFn, exitFn]; done)
theorem fnB'_f : progB'.fn? "f" = some fB' := by
  first | rfl | (simp [Prog.fn?, List.find?, progB', mainB, fB', srcFn, hostFn, exitFn]; done)
theorem fnB'_h : progB'.fn? "h" = some (hostFn "h") := by
  first | rfl | (simp [Prog.fn?, List.find?, progB', mainB, fB', srcFn, hostFn, exitFn]; done)
theorem fnB'_g : progB'.fn? "g" = some (hostFn "g") := by
  first | rfl | (simp [Prog.fn?, List.find?, progB', mainB, fB', srcFn, hostFn, exitFn]; done)
theorem fnB'_exit : progB'.fn? "exit_now" = some exitFn := by
  first | rfl | (simp [Prog.fn?, List.find?, progB', mainB, fB', srcFn, hostFn, exitFn]; done)
theorem hostB_h : progB.isHost "h" = true := by
  first | rfl | ((rw [Prog.isHost, fnB_h]) <;> rfl) | (simp [Prog.isHost, fnB_h, hostFn]; done)
theorem entryB_f : realB.entry "f" = some (1, 0) := by
  first | rfl | decide | (simp [realB, realOf]; done)

theorem siteB_f0 {pt : Pt} (h : realB.site pt = some ("f", 0)) : pt = (1, 0) := by
  have hm := siteIn_mem layoutB pt _ h
  first
    | simpa [layoutB] using hm
    | (simp (config := { decide := true }) [layoutB] at hm; exact hm)
theorem siteB_f1 {pt : Pt} (h : realB.site pt = some ("f", 1)) : pt = (1, 1) := by
  have hm := siteIn_mem layoutB pt _ h
  first
    | simpa [layoutB] using hm
    | (simp (config := { decide := true }) [layoutB] at hm; exact hm)

/-- The host of `fTwice`: `h` gives 7, and `g`, the context's fifth host call
(count 4), gives 5. -/
def gAtFour : Env :=
  { inputs := { hostOutcome := fun _ k => .owned (u8 (if k == 4 then 5 else 7)) } }

/-- The inputs `fTwiceDeduped` runs under: the same host, with `g` now the
context's third host call (count 2). -/
def gAtTwo : Env :=
  { inputs := { hostOutcome := fun _ k => .owned (u8 (if k == 2 then 5 else 7)) } }

-- (b): `g` produces 5 on both sides and the execution ends with 5; the
-- histories agree once `h`'s events are left out of both and each context's
-- remaining calls renumbered. A form that leaves out one run of counts,
-- shifting the later ones by its length, gives `g` the count 3 on one side
-- and 2 on the other, since the deduplicated runs are the counts 1 and 3.
#guard hostReach progB "h" == ["h"]
#guard exitOf (run fTwice gAtFour) == some 5
#guard exitOf (run fTwiceDeduped gAtTwo) == some 5
#guard normalizeHost (dropCalls (hostReach progB "h") [] (history (traceOf (run fTwice gAtFour)))) ==
  [ Event.mk [] (.hostCall "g" [] 0), Event.mk [] (.hostProduce 0 (.owned (u8 5)) []),
    Event.mk [] (.hostResume 0), Event.mk [] (.hostCall "exit_now" [u8 5] 1), Event.mk [] .ended ]
#guard sameUpToDedup progB "h" (run fTwice gAtFour) (run fTwiceDeduped gAtTwo)

example : OnlyCountedInputsDiffer gAtFour gAtTwo := ⟨rfl, rfl, rfl, rfl, rfl⟩

example : RealizesCalls fTwice progB realB := by
  refine realizesCalls_of fTwice progB realB layoutB (fun _ => rfl)
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · exact site_at fnB_main rfl fun act => node_source (by decide) rfl fnB_f rfl
      (RowEnds.finish _ (sourceCallEnds_call realB _ _ (1, 0) [] [v act "r1"] (0, 1) entryB_f rfl rfl))
  · exact site_at fnB_main rfl fun act => node_source (by decide) rfl fnB_f rfl
      (RowEnds.finish _ (sourceCallEnds_call realB _ _ (1, 0) [] [v act "r2"] (0, 2) entryB_f rfl rfl))
  · exact site_at fnB_main rfl fun act => node_host (by decide) rfl fnB_g rfl
      (RowEnds.finish _ (hostCallEnds_host realB "g" _ act [] _ _))
  · exact site_at fnB_main rfl fun act => node_host (by decide) rfl fnB_exit rfl
      (exitWith_ends realB _ act (v act "y"))
  · exact site_at fnB_f rfl fun act => node_host (by decide) rfl fnB_h rfl
      (RowEnds.finish _ (hostCallEnds_host realB "h" _ act [] _ _))
  · exact site_at fnB_f rfl fun act => node_host (by decide) rfl fnB_h rfl
      (RowEnds.finish _ (hostCallEnds_host realB "h" _ act [] _ _))
  · exact site_at fnB_f rfl fun act => node_ret (by decide) rfl
      (RowEnds.consume _ _ fun x => RowEnds.finish _ ⟨[x], rfl, rfl⟩)

example : RealizesCalls fTwiceDeduped progB' realB := by
  refine realizesCalls_of fTwiceDeduped progB' realB layoutB (fun _ => rfl)
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · exact site_at fnB'_main rfl fun act => node_source (by decide) rfl fnB'_f rfl
      (RowEnds.finish _ (sourceCallEnds_call realB _ _ (1, 0) [] [v act "r1"] (0, 1) entryB_f rfl rfl))
  · exact site_at fnB'_main rfl fun act => node_source (by decide) rfl fnB'_f rfl
      (RowEnds.finish _ (sourceCallEnds_call realB _ _ (1, 0) [] [v act "r2"] (0, 2) entryB_f rfl rfl))
  · exact site_at fnB'_main rfl fun act => node_host (by decide) rfl fnB'_g rfl
      (RowEnds.finish _ (hostCallEnds_host realB "g" _ act [] _ _))
  · exact site_at fnB'_main rfl fun act => node_host (by decide) rfl fnB'_exit rfl
      (exitWith_ends realB _ act (v act "y"))
  · exact site_at fnB'_f rfl fun act => node_host (by decide) rfl fnB'_h rfl
      (RowEnds.finish _ (hostCallEnds_host realB "h" _ act [] _ _))
  · exact site_at fnB'_f rfl fun act => node_other (by decide) rfl
      (rowEnds_copyRow (ctl := notCalling) (1, 2) trivial [v act "x1"] [v act "x2"])
  · exact site_at fnB'_f rfl fun act => node_ret (by decide) rfl
      (RowEnds.consume _ _ fun x => RowEnds.finish _ ⟨[x], rfl, rfl⟩)

example : DedupedAt fTwice fTwiceDeduped realB progB "f" "h" 0 1 := by
  refine ⟨fun pt act hne => Rows.put_other _ _ _ _ _ fun heq => hne (by subst heq; first | rfl | decide), ?_⟩
  intro pt act hs
  obtain rfl := siteB_f1 hs
  refine ⟨[v act "x1"], [v act "x2"], (1, 2), rfl, Rows.put_same _ _ _ _, ?_, ?_⟩
  · intro pt' hs'
    obtain rfl := siteB_f0 hs'
    exact RowEnds.finish _
      ⟨⟨[], [v act "x1"], (1, 1)⟩, by rw [hostB_h]; exact callEnd_host _ _ _ _ _ _, rfl⟩
  · exact RowEnds.finish _
      ⟨⟨[], [v act "x2"], (1, 2)⟩, by rw [hostB_h]; exact callEnd_host _ _ _ _ _ _, rfl, rfl⟩

example : ArgsUnchangedBetween fTwice realB gAtFour progB "f" "h" 0 1 := by
  intro m m' s s' st st' fr fr' store store' accs accs' ctl ctl' ce ce' _ _ _ _ hs _ _ hs' _ hx hx'
    hc hc'
  rw [siteB_f0 hs] at hx
  rw [siteB_f1 hs'] at hx'
  obtain ⟨-, -, rfl⟩ := RowResult.ok.inj hx
  obtain ⟨-, -, rfl⟩ := RowResult.ok.inj hx'
  rw [hostB_h, callEnd_host] at hc
  rw [hostB_h, callEnd_host] at hc'
  obtain rfl := Option.some.inj hc
  obtain rfl := Option.some.inj hc'
  rfl

/-! ## (c) `g(); g(); k(); exit_now`, `g` a function whose body is `return h()` -/

/-- (c): `g`, a function with a definition and an empty row, returns the
outcome of the host function `h`; the entry calls `g` twice, then the host
function `k`, which `g` does not reach, then `exit_now` with `k`'s
result. -/
def gTwice : Rows := Rows.ofFns [
  [ fun a => .finish (.call (1, 0) [] [v a "r1"] (0, 1)),
    fun a => .finish (.call (1, 0) [] [v a "r2"] (0, 2)),
    fun a => .finish (.host "k" [] false (v a "y") [] (0, 3)),
    fun a => exitWith (v a "y") ],
  [ fun a => .finish (.host "h" [] false (v a "x") [] (1, 1)),
    fun a => .consume (v a "x") fun x => .finish (.ret [x]) ]
]

/-- (c) deduplicated: the second call of `g` copies the first call's result,
one step where the call took three, and makes no host call. -/
def gTwiceDeduped : Rows := gTwice.put (0, 1) fun a => copyRow [v a "r1"] [v a "r2"] (0, 2)

def mainC : Fn FTy Clause :=
  srcFn "main" (bodyOf [callOf "g", callOf "g", callOf "k", callOf "exit_now"])
def mainC' : Fn FTy Clause :=
  srcFn "main" (bodyOf [callOf "g", .other, callOf "k", callOf "exit_now"])
def gC : Fn FTy Clause := srcFn "g" (bodyOf [callOf "h", retU8])
def progC : Prog FTy Clause := [mainC, gC, hostFn "h", hostFn "k", exitFn]
def progC' : Prog FTy Clause := [mainC', gC, hostFn "h", hostFn "k", exitFn]
def layoutC : List (Pt × String × Nat) :=
  [((0, 0), "main", 0), ((0, 1), "main", 1), ((0, 2), "main", 2), ((0, 3), "main", 3),
   ((1, 0), "g", 0), ((1, 1), "g", 1)]
def realC : Realization FTy Pt :=
  realOf layoutC fun n => if n = "main" then some (0, 0) else if n = "g" then some (1, 0) else none

theorem fnC_main : progC.fn? "main" = some mainC := by
  first | rfl | (simp [Prog.fn?, List.find?, progC, mainC, gC, srcFn, hostFn, exitFn]; done)
theorem fnC_g : progC.fn? "g" = some gC := by
  first | rfl | (simp [Prog.fn?, List.find?, progC, mainC, gC, srcFn, hostFn, exitFn]; done)
theorem fnC_h : progC.fn? "h" = some (hostFn "h") := by
  first | rfl | (simp [Prog.fn?, List.find?, progC, mainC, gC, srcFn, hostFn, exitFn]; done)
theorem fnC_k : progC.fn? "k" = some (hostFn "k") := by
  first | rfl | (simp [Prog.fn?, List.find?, progC, mainC, gC, srcFn, hostFn, exitFn]; done)
theorem fnC_exit : progC.fn? "exit_now" = some exitFn := by
  first | rfl | (simp [Prog.fn?, List.find?, progC, mainC, gC, srcFn, hostFn, exitFn]; done)
theorem fnC'_main : progC'.fn? "main" = some mainC' := by
  first | rfl | (simp [Prog.fn?, List.find?, progC', mainC', gC, srcFn, hostFn, exitFn]; done)
theorem fnC'_g : progC'.fn? "g" = some gC := by
  first | rfl | (simp [Prog.fn?, List.find?, progC', mainC', gC, srcFn, hostFn, exitFn]; done)
theorem fnC'_h : progC'.fn? "h" = some (hostFn "h") := by
  first | rfl | (simp [Prog.fn?, List.find?, progC', mainC', gC, srcFn, hostFn, exitFn]; done)
theorem fnC'_k : progC'.fn? "k" = some (hostFn "k") := by
  first | rfl | (simp [Prog.fn?, List.find?, progC', mainC', gC, srcFn, hostFn, exitFn]; done)
theorem fnC'_exit : progC'.fn? "exit_now" = some exitFn := by
  first | rfl | (simp [Prog.fn?, List.find?, progC', mainC', gC, srcFn, hostFn, exitFn]; done)
theorem hostC_g : progC.isHost "g" = false := by
  first | rfl | ((rw [Prog.isHost, fnC_g]) <;> rfl) | (simp [Prog.isHost, fnC_g, gC, srcFn]; done)
theorem entryC_g : realC.entry "g" = some (1, 0) := by
  first | rfl | decide | (simp [realC, realOf]; done)

theorem siteC_0 {pt : Pt} (h : realC.site pt = some ("main", 0)) : pt = (0, 0) := by
  have hm := siteIn_mem layoutC pt _ h
  first
    | simpa [layoutC] using hm
    | (simp (config := { decide := true }) [layoutC] at hm; exact hm)
theorem siteC_1 {pt : Pt} (h : realC.site pt = some ("main", 1)) : pt = (0, 1) := by
  have hm := siteIn_mem layoutC pt _ h
  first
    | simpa [layoutC] using hm
    | (simp (config := { decide := true }) [layoutC] at hm; exact hm)

/-- The inputs of `gTwice`: `h` gives 7; `k`, the context's third host call
(count 2), gives 5; and the trusted base exhausts the context once it has
taken seven steps, the last of them `k`'s call, before `exit_now`. -/
def envC : Env :=
  { inputs := { hostOutcome := fun _ k => .owned (u8 (if k == 2 then 5 else 7)) },
    exhaust := fun s n => s == [] && n == 7 }

/-- The inputs `gTwiceDeduped` runs under: `k` is now the context's second
host call (count 1), and its call the context's fifth step, since the copy
takes one step where the call of `g` took three. -/
def envC' : Env :=
  { inputs := { hostOutcome := fun _ k => .owned (u8 (if k == 1 then 5 else 7)) },
    exhaust := fun s n => s == [] && n == 5 }

-- (c): `g` reaches `h`, so `h`'s events are the ones left out, and `k`'s
-- stay. The original ends exhausted after `k`'s call, and so does the
-- deduplicated code under inputs whose exhaustion comes two steps earlier;
-- under the original's own inputs it goes on to `exit_now`, so exhaustion
-- is among the inputs the deduplication shifts. Leaving out the events of
-- the callee `g` alone, which makes no host call itself, keeps `h`'s, and
-- the two histories differ.
#guard hostReach progC "g" == ["h"]
#guard (match run gTwice envC with
  | .stopped ss _ => ss == [([], Stop.exhausted)]
  | _ => false)
#guard normalizeHost (dropCalls (hostReach progC "g") [] (history (traceOf (run gTwice envC)))) ==
  [ Event.mk [] (.hostCall "k" [] 0), Event.mk [] (.hostProduce 0 (.owned (u8 5)) []),
    Event.mk [] (.hostResume 0) ]
#guard sameUpToDedup progC "g" (run gTwice envC) (run gTwiceDeduped envC')
#guard exitOf (run gTwiceDeduped envC) == some 7
#guard !sameUpToDedup progC "g" (run gTwice envC) (run gTwiceDeduped envC)

example : OnlyCountedInputsDiffer envC envC' := ⟨rfl, rfl, rfl, rfl, rfl⟩

example : RealizesCalls gTwice progC realC := by
  refine realizesCalls_of gTwice progC realC layoutC (fun _ => rfl)
    ⟨?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · exact site_at fnC_main rfl fun act => node_source (by decide) rfl fnC_g rfl
      (RowEnds.finish _ (sourceCallEnds_call realC _ _ (1, 0) [] [v act "r1"] (0, 1) entryC_g rfl rfl))
  · exact site_at fnC_main rfl fun act => node_source (by decide) rfl fnC_g rfl
      (RowEnds.finish _ (sourceCallEnds_call realC _ _ (1, 0) [] [v act "r2"] (0, 2) entryC_g rfl rfl))
  · exact site_at fnC_main rfl fun act => node_host (by decide) rfl fnC_k rfl
      (RowEnds.finish _ (hostCallEnds_host realC "k" _ act [] _ _))
  · exact site_at fnC_main rfl fun act => node_host (by decide) rfl fnC_exit rfl
      (exitWith_ends realC _ act (v act "y"))
  · exact site_at fnC_g rfl fun act => node_host (by decide) rfl fnC_h rfl
      (RowEnds.finish _ (hostCallEnds_host realC "h" _ act [] _ _))
  · exact site_at fnC_g rfl fun act => node_ret (by decide) rfl
      (RowEnds.consume _ _ fun x => RowEnds.finish _ ⟨[x], rfl, rfl⟩)

example : RealizesCalls gTwiceDeduped progC' realC := by
  refine realizesCalls_of gTwiceDeduped progC' realC layoutC (fun _ => rfl)
    ⟨?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · exact site_at fnC'_main rfl fun act => node_source (by decide) rfl fnC'_g rfl
      (RowEnds.finish _ (sourceCallEnds_call realC _ _ (1, 0) [] [v act "r1"] (0, 1) entryC_g rfl rfl))
  · exact site_at fnC'_main rfl fun act => node_other (by decide) rfl
      (rowEnds_copyRow (ctl := notCalling) (0, 2) trivial [v act "r1"] [v act "r2"])
  · exact site_at fnC'_main rfl fun act => node_host (by decide) rfl fnC'_k rfl
      (RowEnds.finish _ (hostCallEnds_host realC "k" _ act [] _ _))
  · exact site_at fnC'_main rfl fun act => node_host (by decide) rfl fnC'_exit rfl
      (exitWith_ends realC _ act (v act "y"))
  · exact site_at fnC'_g rfl fun act => node_host (by decide) rfl fnC'_h rfl
      (RowEnds.finish _ (hostCallEnds_host realC "h" _ act [] _ _))
  · exact site_at fnC'_g rfl fun act => node_ret (by decide) rfl
      (RowEnds.consume _ _ fun x => RowEnds.finish _ ⟨[x], rfl, rfl⟩)

example : DedupedAt gTwice gTwiceDeduped realC progC "main" "g" 0 1 := by
  refine ⟨fun pt act hne => Rows.put_other _ _ _ _ _ fun heq => hne (by subst heq; first | rfl | decide), ?_⟩
  intro pt act hs
  obtain rfl := siteC_1 hs
  refine ⟨[v act "r1"], [v act "r2"], (0, 2), rfl, Rows.put_same _ _ _ _, ?_, ?_⟩
  · intro pt' hs'
    obtain rfl := siteC_0 hs'
    exact RowEnds.finish _
      ⟨⟨[], [v act "r1"], (0, 1)⟩, by rw [hostC_g]; exact callEnd_call _ _ _ _ _, rfl⟩
  · exact RowEnds.finish _
      ⟨⟨[], [v act "r2"], (0, 2)⟩, by rw [hostC_g]; exact callEnd_call _ _ _ _ _, rfl, rfl⟩

example : ArgsUnchangedBetween gTwice realC envC progC "main" "g" 0 1 := by
  intro m m' s s' st st' fr fr' store store' accs accs' ctl ctl' ce ce' _ _ _ _ hs _ _ hs' _ hx hx'
    hc hc'
  rw [siteC_0 hs] at hx
  rw [siteC_1 hs'] at hx'
  obtain ⟨-, -, rfl⟩ := RowResult.ok.inj hx
  obtain ⟨-, -, rfl⟩ := RowResult.ok.inj hx'
  rw [hostC_g, callEnd_call] at hc
  rw [hostC_g, callEnd_call] at hc'
  obtain rfl := Option.some.inj hc
  obtain rfl := Option.some.inj hc'
  rfl

end Probe.Dedup
