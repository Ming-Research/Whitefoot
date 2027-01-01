import Fixtures.DerivedSites
import Whitefoot.RaceByEvents
import Whitefoot.SiteLaunches

/-! # What an outer reference holds at a launch

Each program launches a site whose members go through a reference declared
outside it. The root's strand is followed to the launch with the ledger it
leaves (`Ledger.step`), and what the members' views have for the reference is
compared with what the machine's store holds: one of the places listed selects,
by the numbers of the ledger, the slots the reference has (`holdsFormed`), and
they are the slots written here. The numbers of a place's offsets are those of
the moment its formation evaluated them, whatever the bindings and the
references it went through hold at the launch, and a current target is what the
variable referred to when control last arrived at the loop's header.

Each case checks a missing place and changed offset values. Further controls
change a header target or the slots held by a reference in the launch store. -/

namespace FormedReferences

open Kernel DerivedSites

def env : Env := { overlap := fun _ _ => true }

/-- A launch: its store, the activation that launches and the ledger there. -/
structure Launch where
  store : Store
  act : ActId
  ledger : Ledger

/-- What a point's function has for its references (`flowOf`), which is one table
for every point of a function: `w` is the entry function's. -/
def flowAt (code : SiteCode) (w : Option RefFlow) (pt : SourcePt) : Option RefFlow :=
  if pt.fn == code.base.source.entryPt.fn then w else flowOf code.base.params code.base.source pt

/-- The launch of a code's site at a point the root's strand stands at the
`turn`th time after the first, with the ledger of the steps to it. -/
def launchFrom (code : SiteCode) (w : Option RefFlow) (first : SPos) :
    Nat → Nat → Machine SourcePt → Ledger → Option Launch
  | 0, _, _, _ => none
  | n + 1, turn, m, L =>
    let launching : Option (Frame SourcePt) :=
      (m.strand? []).bind fun st => st.frames.head?.filter fun f => f.point.pos == first &&
        match execRow st.reach (Code.rowAt code f.point f.act) m.store [] with
        | .ok _ _ (.overlap ..) => true
        | _ => false
    let on := fun turn => (stepBy code env.inOrder m []).bind fun m' =>
      launchFrom code w first n turn m' (L.stepIn code (flowAt code w) m (.strand []) m')
    match launching, turn with
    | some f, 0 =>
      let ledger := L.atLaunch code.base.params code.base.source f
      some ⟨siteStore code.base.source ledger m f, f.act, ledger⟩
    | some _, turn + 1 => on turn
    | none, turn => on turn

structure Case where
  what : String
  source : Source
  site : SourceSite
  /-- How many launches of the site come before the one looked at. -/
  turn : Nat := 0
  name : String
  /-- The array the reference leads to, where it stands, and its slots. -/
  array : String × SPos
  slots : List Nat
  /-- The numbers of the offsets of each place listed. -/
  numbers : List (List (Option Nat))

def Case.code (c : Case) : SiteCode := ⟨{ source := c.source, params := params }, [c.site]⟩

/-- A case's launch, with its reference variable and the places listed for it. -/
abbrev Found := Launch × String × List (Option ResolvedPlace)

def Case.found (c : Case) : Option Found :=
  (launchFrom c.code (flowOf params c.source c.source.entryPt) c.site.first 1000 c.turn (Machine.start c.code) {}).bind fun l =>
    let scope := ((c.source.fn? c.site.fn).map (scopeAt · c.site.first)).getD []
    ((c.code.outerReferences c.site).find? fun (r, _) => scope.contains (c.name, r)).map fun (r, qs) => (l, r, qs)

/-- What `f` says of a launch found. -/
def asked {A : Type} (found : Option Found) (f : Launch → String → List (Option ResolvedPlace) → A) : Option A :=
  found.map fun (l, r, qs) => f l r qs

def Case.places (c : Case) (slots : List Nat) : List Place :=
  slots.map fun i => (Place.binding ([], 0) (binderName c.array.1 c.array.2)).below (Layout.slotPath i)

def holds (l : Launch) (r : String) (qs : List (Option ResolvedPlace)) : Bool := holdsFormed l.ledger l.store l.act r qs

def selected (l : Launch) (q : Option ResolvedPlace) : Option (List Place) :=
  q.bind (formedTargets l.ledger l.store l.act)

/-- Literal offsets are read directly from the path, including a path that
never consults the ledger. -/
def shiftLiteral : SiteOffset → SiteOffset
  | .lit n => .lit (n + 1)
  | o => o

/-- A ledger with one more in every number it keeps. -/
def shifted (L : Ledger) : Ledger :=
  let more := fun (e : LastBound) => { e with
    values := e.values.map (·.map (· + 1))
    whole := e.whole.map fun q => { q with offsets := q.offsets.map shiftLiteral } }
  { L with refs := fun act r => (L.refs act r).map more, headers := fun act key => (L.headers act key).map more }

/-- A ledger whose targets at the headers are what the variables refer to
now. -/
def present (L : Ledger) : Ledger :=
  { L with headers := fun act key => (L.headers act key).bind fun _ => L.refs act ((key.splitOn " at ").headD "") }

/-- What is wrong with a case. -/
def Case.wrong (c : Case) : List String :=
  let say := fun (ok : Option Bool) (what : String) => if ok == some true then [] else [s!"{c.what}: {what}"]
  let theirs := some (c.places c.slots)
  let found := c.found
  say (some ((sitesOf params c.source).contains c.site)) "no site" ++
    say (asked found holds) "it holds no place listed" ++
    say (asked found fun l _ qs => qs.any fun q => selected l q == theirs)
      s!"no place listed selects its slots: {reprStr (asked found fun l _ qs => qs.map (selected l))}" ++
    say (asked found fun l _ qs => qs.map (fun q => (q.map fun q => q.offsets.map (launchOffset l.ledger l.act)).getD [none])
        == c.numbers)
      s!"other numbers: {reprStr (asked found fun l _ qs => qs.map fun q => q.map fun q =>
        (q.offsets, q.offsets.map (launchOffset l.ledger l.act)))}" ++
    say (asked found fun l r qs => !holds l r (qs.filter fun q => selected l q != theirs)) "it holds without its place" ++
    say (asked found fun l r qs =>
      -- For a mixed path keep the literals fixed so they cannot mask a
      -- failure to consult the ledger for the other offsets.
      let changed := qs.map fun q => q.map fun p =>
        if p.offsets.all (· matches .lit _) && p.current.isNone then
          { p with offsets := p.offsets.map shiftLiteral }
        else p
      qs.all (fun q => q.all (·.offsets.isEmpty)) || !holds { l with ledger := shifted l.ledger } r changed)
      "it holds by other numbers"

/-- The loop at a position of `main`, the run of `n` statements there. -/
def loop (p : SPos) : SourceSite := { fn := "main", first := p, form := .loop }
def run (p : SPos) (n : Nat) : SourceSite := { fn := "main", first := p, count := n }

/-- `q` copies `r`, which leads to the element of `a` at `k`; then `k` is
assigned and `r` rebound. The read of `q^` keeps both out of the last run. -/
def copied : Source :=
  six ["  let k = 1_u64;", "  let r = &a[k];", "  let q = r;", "  set k = 2_u64;", "  set r = &a[0_u64];",
    "  let n = q^;", "  set q^ = 1_u64;", "  set a[0_u64] = 2_u64;"]

/-- The part `q` of the run that `r` led to. -/
def cut : Source :=
  six ["  let k = 1_u64;", "  let r = &a[k..5_u64];", "  let q = &r^[k..3_u64];", "  set k = 2_u64;",
    "  set r = &a[3_u64..6_u64];", "  set q^[0_u64] = 1_u64;", "  set a[5_u64] = 2_u64;"]

/-- `r` leads to `b`, one of two arrays. -/
def branched : Source :=
  mainOf ([array "a" 3, array "b" 3, "  let c = 0_u64;", "  let r = &a[0_u64..3_u64];", "  if c == 0_u64 {",
    "    set r = &b[c..3_u64];", "  }"] ++ times 3 ["    set r^[i] = i;"])

/-- `r` leads to a run at `k` elements into `a`, which each round moves. -/
def rounds : Source :=
  turning ["  let r = &a[0_u64..3_u64];"] (over "r" "set r^[i] = i;" ++ ["    set r = &a[3_u64..6_u64];"])

def alias : Source := unlike (["    let q = r;", "    set r = &p^[1_u64..5_u64];"] ++ over "q" "set q^[i] = i;")

/-- In the inner of two loops that rebind it, `r` leads to four elements of `a`,
then to a part of `p` that starts at the round's number and one. -/
def deeper : Source :=
  nestedRebinding [] (over "r" "set r^[i] = i;" ++ ["    let n = k + 1_u64;", "    set r = &p^[n..5_u64];"])

/-- The guard reads the captured length. It and the computation of n
can overlap, and the element loop remains permitted inside the guard. -/
def deeperLoop : SourceSite :=
  let guardPos := [4, 0, 0, 0, 0]
  { loop (guardPos ++ [0, 0]) with outer := [.statement guardPos guardPos] }

#guard (sitesOf params deeper).contains ((run [4, 0, 0, 0, 0] 2).holding params deeper deeperLoop)
#guard sitePermitted params deeper (loop [4, 0, 0, 0, 0, 0, 0])

/-- `q`, declared before both loops, keeps what `r` led to in the round before,
in the last round of the inner loop too. -/
def kept : Source :=
  nestedRebinding ["  let q = r;"]
    (over "q" "set q^[i] = i;" ++ ["    set q = r;", "    let n = k + 1_u64;", "    set r = &p^[n..5_u64];"])

/-- Each round makes `r` lead to a part of what it led to. -/
def narrowing : Source :=
  turning ["  let r = &a[0_u64..6_u64];"] (over "r" "set r^[i] = i;" ++
    ["    if 5_u64 <= r^.len {", "      set r = &r^[1_u64..5_u64];", "    }"])

/-- The member copies the range after launch. Only r can supply its lower
endpoint when the loop is launched. -/
def copiedRange : Source :=
  six (["  let k = 1_u64;", "  let r = &a[k..3_u64];"] ++ times 2 ["    let q = r;", "    set q^[i] = i;"])

def cases : List Case := [
  { what := "a copy of a reference rebound since", source := copied, site := run [7] 2, name := "q",
    array := ("a", [0]), slots := [1], numbers := [[some 1]] },
  { what := "a part of a run whose reference is rebound since", source := cut, site := run [6] 2, name := "q",
    array := ("a", [0]), slots := [2, 3], numbers := [[some 1, some 5, some 1, some 3]] },
  { what := "a reference that a branch has rebound", source := branched, site := loop [5], name := "r",
    array := ("b", [1]), slots := [0, 1, 2], numbers := [[some 0, some 3], [some 0, some 3]] },
  { what := "the first round of a loop that rebinds a reference", source := rounds, site := loop [3, 0, 0, 0, 0],
    name := "r", array := ("a", [0]), slots := [0, 1, 2], numbers := [[some 0, some 3]] },
  { what := "the second round", source := rounds, site := loop [3, 0, 0, 0, 0], turn := 1, name := "r", array := ("a", [0]),
    slots := [3, 4, 5], numbers := [[some 3, some 6]] },
  { what := "the first round's target through a copy, the reference rebound since", source := alias,
    site := loop [4, 0, 2, 0, 0], name := "q", array := ("a", [0]), slots := [0, 1, 2, 3], numbers := [[some 0, some 4]] },
  { what := "the second round's", source := alias, site := loop [4, 0, 2, 0, 0], turn := 1, name := "q",
    array := ("a", [0]), slots := [1, 2, 3, 4], numbers := [[some 0, some 6]] },
  { what := "the first round of two loops that rebind a reference", source := deeper, site := deeperLoop,
    name := "r", array := ("a", [0]), slots := [0, 1, 2, 3], numbers := [[some 0, some 4]] },
  { what := "the inner loop's second round", source := deeper, site := deeperLoop, turn := 1,
    name := "r", array := ("a", [0]), slots := [1, 2, 3, 4], numbers := [[some 0, some 6]] },
  { what := "the outer loop's second round", source := deeper, site := deeperLoop, turn := 2,
    name := "r", array := ("a", [0]), slots := [2, 3, 4], numbers := [[some 0, some 6]] },
  { what := "a copy of the inner loop's target in the outer loop's second round, the inner header reached since",
    source := kept, site := loop [5, 0, 0, 0, 0, 0, 0], turn := 2, name := "q", array := ("a", [0]),
    slots := [1, 2, 3, 4], numbers := [[some 0, some 6]] },
  { what := "a part of its own target that a round takes", source := narrowing, site := loop [3, 0, 0, 0, 0], turn := 1,
    name := "r", array := ("a", [0]), slots := [1, 2, 3, 4], numbers := [[some 0, some 6]] },
  { what := "the outside range copied by each iteration", source := copiedRange, site := loop [3], name := "r",
    array := ("a", [0]), slots := [1, 2], numbers := [[some 1, some 3]] }]

#eval show IO Unit from do
  let problems := cases.flatMap Case.wrong
  unless problems.isEmpty do throw <| IO.userError ("\n".intercalate problems)

-- A current target read from what the variable refers to at the launch, and not
-- from what it did at the header, is another: `r` has been rebound since.
#guard ((cases[5]?.bind fun c => asked c.found fun l r qs => holds { l with ledger := present l.ledger } r qs) == some false)

/-- The program whose references go through one another, with an assignment of
the offset's binding after. -/
def program : Source :=
  mainOf ([array "a" 6, array "b" 3] ++ partOfRun ++
    ["  let k = 1_u64;", "  let e = &b[k];", "  set k = 2_u64;"] ++
    times 2 ["    let x = e^;", "    let y = k;", "    set q^[i] = x;"])

/-- The loop also records the two independent declarations of `x` and `y`
as a run inside its iteration. The write that follows reads `x`. -/
def programLoop : SourceSite :=
  (loop [7]).holding params program { run [7, 0, 0] 2 with outer := [.iteration [7]] }

def partCase : Case :=
  { what := "the part through r", source := program, site := programLoop, name := "q", array := ("a", [0]),
    slots := [3, 4], numbers := [[some 2, some 6, some 1, some 3]] }

def element : Case :=
  { what := "the element at the old value of k", source := program, site := programLoop, name := "e", array := ("b", [1]),
    slots := [1], numbers := [[some 1]] }

def previous : Case :=
  { what := "the previous round's element", source := previousElement, site := run [3, 0, 0] 2, turn := 1,
    name := "r", array := ("a", [0]), slots := [0], numbers := [[some 0]] }

-- Both names must be found at the same site. There is no third one for `r`.
#guard (partCase.code.outerReferences partCase.site).length == 2
#eval show IO Unit from do
  let problems := [partCase, element, previous].flatMap Case.wrong
  unless problems.isEmpty do throw <| IO.userError ("\n".intercalate problems)

/-- Keep the reading fixed and change the reference held at the launch. -/
def holdsInstead (l : Launch) (r : String) (qs : List (Option ResolvedPlace)) (h : Held) : Bool :=
  holds { l with store := l.store.setRoot (.binding l.act r) (some h) } r qs

#guard (asked partCase.found fun l r qs =>
  let base : RunBase := (Place.binding l.act (binderName "a" [0])).run
  holdsInstead l r qs (.range base (partCase.places [3, 4])) &&
    !holdsInstead l r qs (.range base (partCase.places [2, 3]))) == some true

-- The current binder is 1. Substituting its element for the saved one fails.
#guard (asked previous.found fun l r qs =>
  let a := Place.binding l.act (binderName "a" [0])
  l.store.root? (.binding l.act (binderName "j" [3, 0])) == some (.owned (.int 64 false 1)) &&
    !holdsInstead l r qs (.ref (a.below (Layout.slotPath 1)))) == some true

-- A whole-array replacement ends validity under REF-2, but the binding
-- still names slot 1. Removing only head leaves that slot present too.
def replacement (removeHead : Bool) : Option Bool := do
  let c ← cases.head?
  let (l, r, qs) ← c.found
  let a := Place.binding l.act (binderName "a" [0])
  let fresh := l.store.setRoot a.root (some (.owned (.fullArray (List.replicate 6 (u64V 9)))))
  let st ← if removeHead then fresh.put (a.below [Layout.head]) none else some fresh
  let slot := a.below (Layout.slotPath 1)
  let here := { l with store := st }
  guard (st.placeExists slot && st.get? slot == some (.owned (u64V 9)))
  guard ((st.root? (.binding l.act r)).bind Held.targets == some [slot])
  guard (qs.all (·.isSome) && !qs.isEmpty)
  return holds here r qs

#guard replacement false == some true
#guard replacement true == some false

-- No candidate can explain an existing, nonempty run with an empty
-- list of alternatives. An unknown alternative still requires a holder.
def alternatives : Option (List Bool) := asked partCase.found fun l r _ =>
  let a := Place.binding l.act (binderName "a" [0])
  let removed := { l with store := l.store.setRoot (.binding l.act r) none }
  let gone := { l with store := l.store.setRoot a.root none }
  [holds l r [], holds l r [none], holds removed r [none],
   holdsInstead l r [none] (.owned (u64V 0)), holdsInstead l r [] (.range a.run []),
   holds gone r []]

#guard alternatives == some [false, true, false, false, true, true]

/-- The same statement opens two objects on successive iterations. The copy
must retain the state even after the statement's binder has been reassigned.
The read of `q^` keeps that assignment out of the run of the two writes. -/
def reopened : Source := programOf
  ["fn main() -> status: std::process::ExitStatus pure waits {",
   "  let a = shared_new::<u64>(value: 0_u64);",
   "  let b = shared_new::<u64>(value: 0_u64);",
   "  let h = &a;", "  let x = 0_u64;",
   "  for (i in 0_u64..2_u64) {",
   "    atomic s = &h^ {", "      let q = s;", "      set s = &x;", "      let n = q^;",
   "      set q^ = 1_u64;", "      set s^ = 2_u64;", "    }",
   "    set h = &b;", "  }",
   "  return std::process::exit_status(code: 0_u8);", "}"]

def openingParams : RowParams :=
  { params with callee := firstCaseParams.callee, readOnlyTarget := firstCaseParams.readOnlyTarget }

def openingSite : SourceSite := run [4, 0, 0, 0, 3] 2

/-- The executable selection and place mapping in LaunchReading.Selects.
Require a unique write and a unique machine place in each member. -/
def writeOf (m : Machine SourcePt) (f : Frame SourcePt) (L : Ledger) (member : Member SitePlace) : Option Place := do
  let [a] := member.accesses.filter (·.use.writes) | none
  let q ← a.place
  let [p] ← memberSelection reopened L m f (fun _ => 0) q | none
  return p

def openedAt (code : SiteCode) (w : Option RefFlow) (opens : SourcePt → List (String × String)) :
    Nat → Nat → Machine SourcePt → Ledger → ArrivalState SourcePt → Except String Place
  | 0, _, _, _, _ => .error "no launch in 200 steps"
  | fuel + 1, turn, m, L, records => do
    let some st := m.strand? [] | throw "missing root strand"
    let some f := st.frames.head? | throw "missing frame"
    let next := fun k => do
      let some n := stepBy code env.inOrder m [] | throw s!"stopped at {reprStr f.point}"
      let after := arrivalsInto { terminal := fun _ => none } (fun _ => []) opens (records.surviving m n) (stepArrivals m n) n
      openedAt code w opens fuel k n (L.stepIn code (flowAt code w) m (.strand []) n) after
    if f.point.pos != openingSite.first then next turn else
    match execRow st.reach (Code.rowAt code f.point f.act) m.store [] with
    | .ok _ _ (.overlap ..) =>
      if turn > 0 then next (turn - 1) else
      let act := f.act
      let ledger := L.atLaunch openingParams reopened f
      let l : Launch := ⟨siteStore reopened ledger m f, act, ledger⟩
      let some (.owned (.handle o)) := m.store.get? (Place.binding act (binderName "a" [0])) | throw "missing a"
      let some (.owned (.handle other)) := m.store.get? (Place.binding act (binderName "b" [1])) | throw "missing b"
      let some recd := ArrivalState.get records (recordKey [] f) | throw "missing arrival"
      let s := binderName "s" [4, 0, 0, 0]
      let q := binderName "q" [4, 0, 0, 0, 0]
      let x := Place.binding act (binderName "x" [3])
      let some original := recd.opened.lookup (referentName s) | throw "missing opening"
      let some handle := referredPlace m.store act (binderName "h" [2]) | throw "missing handle reference"
      unless m.store.get? handle == some (.owned (.handle o)) || m.store.get? handle == some (.owned (.handle other)) do
        throw "wrong handle"
      let some (.owned (.handle obj)) := m.store.get? handle | throw "handle is not live"
      unless original == (⟨.state obj, []⟩ : Place) do throw "arrival and handle disagree"
      unless referredPlace m.store act q == some original && referredPlace l.store act s == some x do
        throw "wrong copy or rebound variable"
      let .run [left, right] := code.launchView f.point | throw "missing run members"
      unless (ledger.opened act).lookup (referentName s) == some original do throw "ledger and arrival disagree"
      unless writeOf m f ledger left == some original && writeOf m f ledger right == some x do
        throw s!"wrong member selections {reprStr (writeOf m f ledger left, writeOf m f ledger right)}"
      unless writeOf m f { ledger with opened := fun _ => [] } left == none do throw "missing opening selected"
      let wrong : Place := if obj == o then ⟨.state other, []⟩ else ⟨.state o, []⟩
      let stale := { ledger with opened := fun _ => [(referentName s, wrong)] }
      unless writeOf m f stale left == some wrong && wrong != original do throw "stale opening undetected"
      let some qs := (code.outerReferences openingSite).lookup q | throw "missing outer reference"
      unless qs.map (selected l) == [some [original]] do throw "wrong outer selection"
      return original
    | _ => next turn

def openedTwice : Except String Unit := do
  let some f := reopened.fn? "main" | throw "source did not parse"
  let code : SiteCode := ⟨{ source := reopened, params := openingParams }, [openingSite]⟩
  let sym := siteSym openingParams reopened f
  let start := Machine.start code
  let atTurn := fun k => openedAt code (flowOf openingParams reopened reopened.entryPt) sym.opens 200 k start {} []
  let first ← atTurn 0
  let second ← atTurn 1
  unless first != second do throw "the second launch still uses the first object"
  let sites := sitesOf openingParams reopened
  unless sites.contains openingSite do throw s!"missing derived run in {reprStr sites}"

#eval show IO Unit from do
  if let .error why := openedTwice then throw (IO.userError why)

end FormedReferences
