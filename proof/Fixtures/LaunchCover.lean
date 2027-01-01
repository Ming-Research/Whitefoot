import Fixtures.ArgumentRuns
import Fixtures.LaunchConditions
import Fixtures.ReadCover

/-!
# What the places a member lists cover of the accesses it makes (#1920)

A site's judgment reads each member's places once, in the store of the launch
(`launchDenotes`). For each program below, `verdict` evaluates every access the
member makes to its launcher's bindings, from the launch to the member's end,
against the places the member lists there. It gives the accesses it found, so
that a run of which it finds none does not pass; the paths of those no listed
place covers; those `FootAccess.Covers` does not cover, which also takes a read
of a word that finds a listed place; and whether what the member lists to write
spares those words (`WritesSpareWordsAt`). `covered_iff` and `spares_sound` tie
the last three to the statements.

The accesses expected are read off each program: a storage holds its `len` at
0, its `cap` at 1, its `head` at 2, its slots under 3 and a run's boundaries
under 4 (`Layout`). The uncovered under the listed places alone are not none
for a function that reads `w[i]` of a ring, whose `head` and `cap` say which
slot that is, though the program is accepted. With the words, each program here
leaves none. The controls at the end stay uncovered.
-/

namespace LaunchCover

open Kernel
open OwnFixture (T Lowered cells u storage strct boxed segmentRunOf B at_ via bare lit nd retUnit retStatus rowReads
  rowWrites Finding checkFrom checkRun rootFrame expectEq)

abbrev Pt := OwnFixture.Pt

/-- A listed use of a place. -/
abbrev Use' := FootAccess (RPlace T)

def reads (p : RPlace T) : Use' := { use := .read, place := some p }
def writes (p : RPlace T) : Use' := { use := .write, place := some p }

/-! ## The accesses covered, decided -/

section
variable {P : Type} (tc : TypeCells T) (val : Valuation) (m : Machine P) (f : Frame P) (us : List Use')

/-- The reader of a site whose one member lists `us`, each a resolved place. -/
def reader : LaunchReading P (RPlace T) T :=
  .ofLaunch (fun _ => .run [{ accesses := us }])
    (fun _ => { tc, pr := fun _ => false, resolve := fun _ => none, opened := [] }) (fun _ q => some (.path q))
    (fun _ _ => val) (fun _ _ _ => none)

def selected (l : Loc T) : Option Sel := l.select tc val m.store f.act (fun _ => none)

def stands (l : Loc T) : Bool :=
  l.heldAt tc val m.store f.act (fun _ => none) && l.targetHeld tc val m.store f.act (fun _ => none)

/-- The machine places a listed place stands for at the launch. -/
def placesOf (q : RPlace T) : List Place :=
  if stands tc val m f (Loc.path q).duringCall then
    ((selected tc val m f (Loc.path q).duringCall).map Sel.reach).getD []
  else []

/-- The words a listed place is found through at the launch. -/
def wordsOf (q : RPlace T) : List Place :=
  if stands tc val m f (Loc.path q).duringCall && (selected tc val m f (Loc.path q).duringCall).isSome then
    ((Loc.path q).duringCall.positionReads tc).flatMap fun w => ((selected tc val m f w).map Sel.reach).getD []
  else []

/-- Whether some listed use covers an access: by a place, or, where `words`,
by a word of one. -/
def covered (words : Bool) (a : Access) : Bool :=
  us.any fun u => !u.own && (!a.writes || u.use.writes) &&
    match u.place with
    | none => true
    | some q => (placesOf tc val m f q).any (·.covers a.place) ||
        (words && (!a.writes && ((wordsOf tc val m f q).any (·.covers a.place) &&
          (u.use.cell?.isNone || !(placesOf tc val m f q).isEmpty))))

/-- Whether no listed place selects in a frozen value, and no listed write is at
or under a word a listed place is found through. -/
def spares : Bool :=
  (us.all fun u => u.place.all fun q => (selected tc val m f (Loc.path q).duringCall).all fun x => !x.inFrozen) &&
  us.all fun u => us.all fun v => v.own || !v.use.writes ||
    match u.place, v.place with
    | some p, some q => (wordsOf tc val m f p).all fun w => (placesOf tc val m f q).all fun y => !w.covers y
    | _, _ => true

variable {tc val m f us}

theorem mem_getD_reach {o : Option Sel} {x : Place} :
    x ∈ (o.map Sel.reach).getD [] ↔ ∃ sel, o = some sel ∧ x ∈ sel.reach := by
  cases o with
  | none => simp
  | some s => simp

theorem listed_zero {k : Nat} {q : RPlace T}
    (h : (SiteView.run [({ accesses := us } : Member (RPlace T))]).Lists k q) :
    k = 0 ∧ ∃ u ∈ us, u.place = some q := by
  match k, h with
  | 0, h => exact ⟨rfl, h⟩
  | _ + 1, h =>
    obtain ⟨u, hu, _⟩ := h
    have hu : u ∈ ([] : List Use') := hu
    cases hu

theorem place_iff {q : RPlace T} {x : Place} (listed : ∃ u ∈ us, u.place = some q) :
    (launchDenotes (reader tc val us) m f).place 0 q x ↔ x ∈ placesOf tc val m f q := by
  constructor
  · rintro ⟨_, l, v, el, hv, st, sel, hs, _, hx, rfl⟩
    cases el
    obtain rfl : val = v := (show v = val from hv).symm
    have held : stands tc val m f (Loc.path q).duringCall = true := Bool.and_eq_true_iff.mpr ⟨st.held, st.target⟩
    unfold placesOf
    split
    · exact mem_getD_reach.mpr ⟨sel, hs, hx⟩
    · exact absurd held (by assumption)
  · intro h
    unfold placesOf at h
    split at h
    · rename_i held
      obtain ⟨sel, hs, hx⟩ := mem_getD_reach.mp h
      have held := Bool.and_eq_true_iff.mp held
      exact ⟨listed, _, _, rfl, rfl, ⟨held.1, held.2⟩, sel, hs, _, hx, rfl⟩
    · cases h

theorem words_iff {q : RPlace T} {w : Place} (listed : ∃ u ∈ us, u.place = some q) :
    (launchDenotes (reader tc val us) m f).words 0 q w ↔ w ∈ wordsOf tc val m f q := by
  constructor
  · rintro ⟨_, l, v, el, hv, st, ⟨sel, hs⟩, wl, hwl, sel', hs', _, hx, rfl⟩
    cases el
    obtain rfl : val = v := (show v = val from hv).symm
    have held : stands tc val m f (Loc.path q).duringCall = true := Bool.and_eq_true_iff.mpr ⟨st.held, st.target⟩
    have some_ : (selected tc val m f (Loc.path q).duringCall).isSome = true :=
      Option.isSome_iff_exists.mpr ⟨sel, hs⟩
    unfold wordsOf
    split
    · exact List.mem_flatMap.mpr ⟨wl, hwl, mem_getD_reach.mpr ⟨sel', hs', hx⟩⟩
    · exact absurd (Bool.and_eq_true_iff.mpr ⟨held, some_⟩) (by assumption)
  · intro h
    unfold wordsOf at h
    split at h
    · rename_i both
      obtain ⟨held, some_⟩ := Bool.and_eq_true_iff.mp both
      have held := Bool.and_eq_true_iff.mp held
      obtain ⟨sel, hs⟩ := Option.isSome_iff_exists.mp some_
      obtain ⟨wl, hwl, hw⟩ := List.mem_flatMap.mp h
      obtain ⟨sel', hs', hx⟩ := mem_getD_reach.mp hw
      exact ⟨listed, _, _, rfl, rfl, ⟨held.1, held.2⟩, ⟨sel, hs⟩, wl, hwl, sel', hs', _, hx, rfl⟩
    · cases h

/-- The launch gives the offsets one value, so each word of a place finds each
place it stands for. -/
theorem found_of {k : Nat} {q : RPlace T} {x w : Place} (hx : (launchDenotes (reader tc val us) m f).place k q x)
    (hw : (launchDenotes (reader tc val us) m f).words k q w) :
    (launchDenotes (reader tc val us) m f).found k q x w := by
  obtain ⟨lists, l, v, el, hv, st, sx⟩ := hx
  obtain ⟨_, l', v', el', hv', _, rw'⟩ := hw
  cases Option.some.inj (el.symm.trans el')
  obtain rfl : v = v' := (show v = val from hv).trans (show v' = val from hv').symm
  exact ⟨lists, l, v, el, hv, st, sx, rw'⟩

/-- `covered true` decides `FootAccess.Covers` by a use of the list, read at
the launch. -/
theorem covered_iff {a : Access} :
    covered tc val m f us true a = true ↔
      ∃ x ∈ us, x.Covers (launchDenotes (reader tc val us) m f) 0 a := by
  unfold covered
  rw [List.any_eq_true]
  refine exists_congr fun x => and_congr_right fun hx => ?_
  have kinds : (!a.writes || x.use.writes) = true ↔ (a.writes = true → x.use.writes = true) := by
    cases a.writes <;> simp
  unfold FootAccess.Covers
  rw [Bool.and_eq_true, Bool.and_eq_true, kinds, Bool.not_eq_true', and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  cases hp : x.place with
  | none => exact ⟨fun _ => .inl rfl, fun _ => rfl⟩
  | some q =>
    have listed : ∃ y ∈ us, y.place = some q := ⟨x, hx, hp⟩
    constructor
    · intro h
      rcases (Bool.or_eq_true _ _).mp h with h | h
      · obtain ⟨y, hy, cov⟩ := List.any_eq_true.mp h
        exact .inr (.inl ⟨q, y, rfl, (place_iff listed).mpr hy, cov⟩)
      · obtain ⟨_, h⟩ := (Bool.and_eq_true _ _).mp h
        obtain ⟨r, h⟩ := (Bool.and_eq_true _ _).mp h
        obtain ⟨w, c⟩ := (Bool.and_eq_true _ _).mp h
        obtain ⟨w, hw, cov⟩ := List.any_eq_true.mp w
        refine .inr (.inr ⟨by simpa using r, q, w, rfl, (words_iff listed).mpr hw, cov, ?_⟩)
        rcases (Bool.or_eq_true _ _).mp c with c | c
        · exact .inl (Option.isNone_iff_eq_none.mp c)
        · cases e : placesOf tc val m f q with
          | nil => rw [e] at c; cases c
          | cons y ys =>
            have there := (place_iff listed).mpr (show y ∈ placesOf tc val m f q by rw [e]; exact List.mem_cons_self)
            exact .inr ⟨y, there, found_of there ((words_iff listed).mpr hw)⟩
    · rintro (h | ⟨q', y, e, hy, cov⟩ | ⟨r, q', w, e, hw, cov, c⟩)
      · cases h
      · cases e
        exact (Bool.or_eq_true _ _).mpr (.inl (List.any_eq_true.mpr ⟨y, (place_iff listed).mp hy, cov⟩))
      · cases e
        refine (Bool.or_eq_true _ _).mpr (.inr ?_)
        have found : (wordsOf tc val m f q).any (·.covers a.place) = true :=
          List.any_eq_true.mpr ⟨w, (words_iff listed).mp hw, cov⟩
        have cell : (x.use.cell?.isNone || !(placesOf tc val m f q).isEmpty) = true := by
          rcases c with c | ⟨y, hy, _⟩
          · rw [c]; rfl
          · have hy := (place_iff listed).mp hy
            cases e : placesOf tc val m f q with
            | nil => rw [e] at hy; cases hy
            | cons _ _ => exact Bool.or_true _
        rw [r, found, cell]
        rfl

/-- `spares` gives `WritesSpareWordsAt` at the launch. -/
theorem spares_sound (h : spares tc val m f us = true) : WritesSpareWordsAt (reader tc val us) m f := by
  obtain ⟨outside, h⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨?_, ?_⟩
  rotate_left
  · intro k q l v x lists el hv _ ex
    obtain ⟨_, u, hu, up⟩ := listed_zero lists
    cases el
    obtain rfl : val = v := (show v = val from hv).symm
    have all := List.all_eq_true.mp outside u hu
    rw [up] at all
    have ex : selected tc val m f (Loc.path q).duringCall = some x := ex
    rw [Option.all_some, ex, Option.all_some] at all
    simpa using all
  rintro k k' p q w y hw hy ⟨v, hv, own, vq, wr⟩
  obtain ⟨rfl, u, hu, up⟩ := listed_zero hw.1
  obtain ⟨rfl, _⟩ := listed_zero hy.1
  have hv : v ∈ us := hv
  have h := List.all_eq_true.mp (List.all_eq_true.mp h u hu) v hv
  rw [own, wr, up, vq] at h
  have h := List.all_eq_true.mp (List.all_eq_true.mp h w ((words_iff ⟨u, hu, up⟩).mp hw)) y
    ((place_iff ⟨v, hv, vq⟩).mp hy)
  simpa using h

end

/-! ## The accesses of a member that ran -/

/-- The accesses of a trace to bindings of the first activation. -/
def toCaller (es : List Event) : List Access :=
  es.filterMap fun e =>
    match e.kind with
    | .access a =>
      match a.place.root with
      | .binding act _ => if act == ([], 0) then some a else none
      | _ => none
    | _ => none

/-- An access by its kind, its binding and its path. -/
def spelled (a : Access) : String :=
  let kind := match a.kind with
    | .read => "read"
    | .write => "write"
    | .consume => "consume"
  let root := match a.place.root with
    | .binding _ x => x
    | _ => "no binding"
  s!"{kind} {root}{a.place.path}"

/-- What `verdict` finds of a member. -/
abbrev Found := List String × List Path × List Path × Bool

/-- The accesses, each once; the paths of those no listed place covers; of
those no word of one covers either; and whether the listed writes spare the
words. -/
def verdict {P : Type} (tc : TypeCells T) (val : Valuation) (us : List Use')
    (run : Machine P × Frame P × List Access) : Found :=
  let (m, f, accs) := run
  let left := fun (words : Bool) =>
    ((accs.filter fun a => !covered tc val m f us words a).map (·.place.path)).eraseDups
  ((accs.map spelled).eraseDups, left false, left true, spares tc val m f us)

/-- The machine at the launch, `p`, its frame, and the accesses from there
until the first activation goes on at `q`. -/
def ranFrom (tc : TypeCells T) (L : Lowered) (p q : Pt) : Option (Machine Pt × Frame Pt × List Access) := do
  let stop := fun (s : Pt) => (checkFrom tc {} L (· == s) 400 (Machine.start L) [] [] [] [] []).machine
  let m := stop p
  let n := stop q
  let (_, f) ← rootFrame m
  let (_, g) ← rootFrame n
  guard (f.point == p && g.point == q)
  return (m, f, toCaller (n.trace.toList.drop m.trace.size))

/-- What refuses a program, what its run finds, and the verdict on the member
that runs from `p` until `q`. -/
def shown (L : Lowered) (us : List Use') (tc : TypeCells T := cells) (val : Valuation := Sym.own)
    (p : Pt := (0, 1)) (q : Pt := (0, 2)) :
    List String × List Finding × Option Found :=
  ((checkOwnership tc L.pr L.prog).map fun r => s!"{r.rule}", (checkRun L (cells := tc)).findings.take 3,
    (ranFrom tc L p q).map (verdict tc val us))

/-- The same of a program of `ArgumentRuns`, whose premises say what it fails. -/
def shownCase (x : ArgumentRuns.Case) (us : List Use') : List String × Option Found :=
  (x.failures, do
    let ms := ArgumentRuns.machines (← x.runs.head?)
    let first := fun (pt : Pt) => ms.findSome? fun m =>
      (ArgumentRuns.running m).findSome? fun (_, f) => if f.point == pt then some (m, f) else none
    let (m, f) ← first (0, 1)
    let (n, _) ← first (0, 2)
    return verdict cells Sym.own us (m, f, toCaller (n.trace.toList.drop m.trace.size)))

/-! ## An element of a ring -/

def ring : T := "Ring<u64>"

/- `f(r: &Ring<u64>, i: u64) reads(r[i])`: the read of `head` and of `cap`
that finds the element is under no place the call lists. -/
#eval expectEq "an element of a ring" (shown ReadCover.ringElement.low [reads (at_ "w" [.index ring 0])])
  ([], [], some (["read w[2]", "read w[1]", "read w[3, 1]"],
    [[Layout.head], [Layout.cap]], [], true))

/-- `r[0] = same(r[0])`: the call's result is written back to the element. -/
def writtenBack : Lowered :=
  let x := ReadCover.onRing (rowWrites "r") [] [.update (ReadCover.element 0) 2 [] []]
  let same : Body T := {
    params := [("old", "u64", .own)], results := ["u64"],
    nodes := [nd [.ret [.leaf (bare (B "old"))] none] []] }
  { x with prog := x.prog ++ [same] }

#eval expectEq "an element of a ring written back by a call" (shown writtenBack [writes (at_ "w" [.index ring 0])])
  ([], [], some (["read w[2]", "read w[1]", "read w[3, 1]", "write w[3, 1]"],
    [[Layout.head], [Layout.cap]], [], true))

#print axioms covered_iff
#print axioms spares_sound

/-! ## Members that move a window's end -/

open ArgumentRuns in
/-- Appends to `Slots` twice, beside a reference to its element 3: the second
slot is `w.next` of no store but the one after the first append. -/
def appended (t : T) : List Use' :=
  [reads (at_ "a" [.index t 3]), writes (at_ "a" [.measure Layout.len]), writes (at_ "a" [.part t .next])]

#eval expectEq "two appends" (shownCase ArgumentRuns.appendTwice (appended "Slots<u64>"))
  ([], some (["read a[0]", "read a[1]", "read a[2]", "write a[3, 4]", "write a[0]", "write a[3, 5]"],
    [[Layout.cap], [Layout.head]], [], true))
#eval expectEq "an append on a ring" (shownCase ArgumentRuns.appendOnRing (appended ring))
  ([], some (["read a[0]", "read a[1]", "read a[2]", "write a[3, 2]", "write a[0]"],
    [[Layout.cap], [Layout.head]], [], true))

open ArgumentRuns ViewsFixture in
/-- `f(&a)` on a ring, whose body runs `code` and exhibits `shows`, a list for
each of its nodes, under `row`. -/
def onWindow (held : Owned) (row : EffRow) (shows : List (List PathAccess)) (code : List (ActId → Row Pt)) :
    Case where
  prog := [main [node [1], (callTo 1 [.ref [own "a"]], [2], [])],
    { name := fnName 1, boundary := bnd [refP "w" ring] row,
      body := bodyOf ((shows.zipIdx.map fun (s, i) => node [i + 1] s) ++ [finished]) }]
  code := [[initial held, fun a => call 1 [("w", .ref (Probe.v a "a"))] (0, 2), exit], code ++ [leave]]
  roots := [[(.binding "a", ring)], [(.refParam "w", ring)]]

open ArgumentRuns in
/-- Go on from a ring's `len`, `head` and `cap`. -/
def numbers (w : Place) (k : Nat → Nat → Nat → Row Pt) : Row Pt :=
  .read (lenOfWindow w) fun n => .read (w.below [Layout.head]) fun h => .read (w.below [Layout.cap]) fun c =>
    k (OwnFixture.natOf n) (OwnFixture.natOf h) (OwnFixture.natOf c)

open ArgumentRuns ViewsFixture in
/-- Appends, then takes the element back: `w.last` then names the slot
`w.next` named at the launch. -/
def appendThenTake : Case :=
  onWindow (window 4 8 6) [writesLast, writesLen, writesNext] [appends (par "w") ++ takes (par "w")]
    [into "w" fun w => appendTo w (numbers w fun n h c => .consume (slot w ((h + n - 1) % c)) fun _ =>
      .write (lenOfWindow w) (.owned (u (n - 1))) (goTo (1, 1)))]

#eval expectEq "an append, then a take of the last"
  (shownCase appendThenTake [writes (at_ "a" [.measure Layout.len]), writes (at_ "a" [.part ring .next]),
    writes (at_ "a" [.part ring .last])])
  ([], some (["read a[0]", "read a[1]", "read a[2]", "write a[3, 2]", "write a[0]", "consume a[3, 2]"],
    [[Layout.cap], [Layout.head]], [], true))

open ArgumentRuns ViewsFixture Probe.Calls in
/-- Takes the first element, which moves `head`, then reads the new first. The
row of a take at the front writes the whole ring [PRE-1]. -/
def takeFrontThenRead : Case :=
  onWindow (window 4 8 6) [ent .writes "w" []] [[wr (par "w")], [rd (par "w")]]
    [into "w" fun w => numbers w fun n h c => .consume (slot w h) fun _ =>
        .write (w.below [Layout.head]) (.owned (u ((h + 1) % c)))
          (.write (lenOfWindow w) (.owned (u (n - 1))) (goTo (1, 1))),
      into "w" fun w => numbers w fun _ h _ => .read (slot w h) fun _ => goTo (1, 2)]

#eval expectEq "a take of the first, then a read" (shownCase takeFrontThenRead [writes (B "a")])
  ([], some (["read a[0]", "read a[2]", "read a[1]", "consume a[3, 6]", "write a[2]", "write a[0]", "read a[3, 7]"],
    [], [], true))

open ArgumentRuns ViewsFixture in
/-- Reads the numbers a take of the last reads, on an empty ring, where
`w.last` names no slot. -/
def takeOfEmpty : Case :=
  onWindow (window 0 8 6) takeRow [takes (par "w")] [into "w" fun w => numbers w fun _ _ _ => goTo (1, 1)]

#eval expectEq "a part of an empty ring, which holds no slot"
  (shownCase takeOfEmpty [writes (at_ "a" [.measure Layout.len]), writes (at_ "a" [.part ring .last])])
  ([], some (["read a[0]", "read a[2]", "read a[1]"],
    [[Layout.head], [Layout.cap]], [], true))

/-! ## An empty range -/

/-- Forms `r[1..1]` of `Slots`, whose slots no word places. Forming it reads
nothing of the launcher's storage, so there is no access to cover, and the
expected accesses are none. -/
def emptyRange : Lowered :=
  { prog := [{
      locals := [("w", "Slots<u64>", .own)],
      nodes := [
        nd [.init "w" (.leaf (lit (storage 3 4 0 [some (u 3), some (u 4), some (u 5), none])))] [1],
        nd [.call 1 [.ref (B "w")] [] [] false] [2],
        nd [.scopeExit [["w"]]] [3],
        nd [retStatus 0] []] },
      { params := [("r", "Slots<u64>", .ref)], locals := [("e", "Range<u64>", .ref)], row := [rowReads "r"],
        nodes := [nd [.formRange "e" (via "r") 1 1] [1], nd [.scopeExit [["e"]]] [2], nd [retUnit] []] }],
    facts := [(1, .le 1 1), (1, .leLen 1 ⟨.refParam "r", []⟩)] }

#eval expectEq "an empty range" (shown emptyRange [reads (at_ "w" [.range "Slots<u64>" 1 1])])
  ([], [], some ([],
    [], [], true))

/-! ## A value replaced under the place that is read -/

/-- Replaces an enum's variant, then reads the new variant's payload. -/
def variantReplaced : Lowered :=
  { prog := [{
      locals := [("e", "E", .own)],
      nodes := [
        nd [.init "e" (.leaf (lit (.agg false 0 (Parts.ofList [some (u 1), some (u 2)]))))] [1],
        nd [.call 1 [.ref (B "e")] [B "e"] [] false] [2],
        nd [.scopeExit [["e"]]] [3],
        nd [retStatus 0] []] },
      { params := [("r", "E", .ref)], row := [rowWrites "r"],
        nodes := [
          nd [.assign (via "r") (.agg false 1 [lit (u 5), lit (u 6)]), .scopeExit []] [1],
          nd [.test (via "r") 1] [2, 3],
          nd [.read (via "r" [.payload 1 0])] [3],
          nd [retUnit] []] }],
    nodeFacts := [((1, 2), .variant (via "r") 1), ((1, 2), .variant ⟨.refParam "r", []⟩ 1)] }

#eval expectEq "an enum's variant replaced, then read" (shown variantReplaced [writes (B "e")])
  ([], [], some (["read e[]", "write e[]", "read e[0]"],
    [], [], true))

/-- Inserts the entry of a key the caller passes, then reads it. -/
def entryInserted : Lowered :=
  { prog := [{
      locals := [("table", "Map<u8>", .own), ("bytes", "Array<u8>", .own)],
      nodes := [
        nd [.init "table" (.leaf (lit (.emptyMap 0))),
          .init "bytes" (.leaf (lit (OwnFixture.full [.int 8 false 7, .int 8 false 97, .int 8 false 255])))] [1],
        nd [.call 1 [.ref (B "table"), .ref (at_ "bytes" [.range "Array<u8>" 1 3])] [B "table"] [] false] [2],
        nd [.scopeExit [["table", "bytes"]]] [3],
        nd [retStatus 0] []] },
    { params := [("m", "Map<u8>", .ref), ("k", "Range<u8>", .ref)], row := [rowWrites "m", rowReads "k"],
      syms := [(5, "k")],
      nodes := [
        nd [.assign (via "m" [.key 5]) (.leaf (lit (.agg false 1 (.full (.int 8 false 7) .nil)))), .scopeExit []] [1],
        nd [.read (via "m" [.key 5])] [2],
        nd [.scopeExit [["m", "k"]]] [3],
        nd [retUnit] []] }],
    facts := [(0, .le 1 3), (0, .leLen 3 (B "bytes")),
      (1, .apart ⟨.refParam "m", [.key 5]⟩ ⟨.refParam "k", []⟩),
      (1, .apart ⟨.refParam "k", []⟩ ⟨.refParam "m", [.key 5]⟩)] }

/-- The number of the key the call passes, which is its entry's slot. -/
def slot : Nat := Sparse.index [97, 255]

def keyed : Valuation := fun s => if s == .at 5 then slot else s.own

#eval expectEq "a map's entry inserted, then read"
  (shown entryInserted [writes (at_ "table" [.key 5]), reads (at_ "bytes" [.range "Array<u8>" 1 3])] (val := keyed))
  ([], [], some (["read bytes[3, 1]", "read bytes[3, 2]", s!"read table[3, {slot}]", s!"write table[3, {slot}]"],
    [], [], true))

/-! ## A segment -/

def segments : TypeCells T := OwnTesting.SegmentCall.table false

/-- `s = &run[1]`: the member is the one statement. The lowering has no
segment step, so its row is given here. -/
def segmentFormed : Lowered :=
  { prog := [{
      locals := [("run", "Box<Segments<u64>>", .own), ("i", "u64", .own), ("s", "Range<u64>", .ref)],
      syms := [(5, "i")],
      nodes := [
        nd [.init "run" (.leaf (lit (boxed (segmentRunOf 2 [0, 1, 2] [u 0, u 0]))))] [1],
        nd [.init "i" (.leaf (lit (u 1)))] [2],
        nd [.formRef "s" (at_ "run" [.field 0, .segment "Segments<u64>" 5])] [3],
        nd [.scopeExit [["run", "i", "s"]]] [4],
        nd [retStatus 0] []] }],
    facts := [(0, .ltLen 5 (at_ "run" [.field 0]))],
    patch := [((0, 2), fun _ =>
      let run := (Place.binding ([], 0) "run").below [0]
      .read (Place.binding ([], 0) "i") fun h => .read (run.below [Layout.bounds]) fun _ =>
        .write (Place.binding ([], 0) "s") (.range run.run [run.below [Layout.slots, OwnFixture.natOf h]] [])
          (.finish (.goto (0, 3))))] }

#eval expectEq "a segment, found by the run's boundaries"
  (shown segmentFormed [reads (B "i"), reads (at_ "run" [.field 0, .segment "Segments<u64>" 5]), writes (B "s")]
    (tc := segments) (val := fun s => if s == .at 5 then 1 else s.own) (p := (0, 2)) (q := (0, 3)))
  ([], [], some (["read i[]", "read run[0, 4]", "write s[]"],
    [[0, Layout.bounds]], [], true))

/-! ## Two members that accumulate one element of a ring -/

open Probe Probe.Concurrency in
/-- The sum of two words. -/
def addWords : Owned → Owned → Owned
  | .int _ _ x, .int _ _ y => .int 64 false (x + y)
  | v, _ => v

open Probe Probe.Concurrency in
/-- Two members each add to `w[0]`, whose slot each finds by `head` and `cap`. -/
def accumulating : Script := ⟨[
  [ fun a => .write (v a "w") (.owned (storage 3 4 1 [none, some (u 3), some (u 4), some (u 5)]))
      (.finish (.goto (0, 1))),
    fun a => .finish (.overlap [((1, 0), [("w", .ref (v a "w"))]), ((1, 0), [("w", .ref (v a "w"))])]
      [{ cell := (v a "w").below (Layout.slotPath 1), family := .op (u 0) addWords }] (0, 2)),
    fun _ => .finish (.ret [statusOwned 0]) ],
  [ fun a => .read (v a "w") fun r =>
      match r with
      | .ref w _ => .read (w.below [Layout.head]) fun h => .read (w.below [Layout.cap]) fun c =>
        let cell := w.below (Layout.slotPath (OwnFixture.natOf h % OwnFixture.natOf c))
        .read cell (writeCombined addWords cell (u 7) (.goto (1, 1)))
      | _ => .outside "not a reference to one place",
    fun _ => .finish (.ret []) ]]⟩

/-- What each member lists: `w[0]`, read as its accumulation's old value and
accumulated. -/
def accumulator : Member (RPlace T) :=
  { accesses := [{ use := .cellRead 0 true, place := some (at_ "w" [.index ring 0]) },
      { use := .opWrite 0 "add" true true, place := some (at_ "w" [.index ring 0]) }] }

/-- Judges that separate nothing and know the identity of `add`. -/
def addJudges : Judges (RPlace T) where
  separate := fun _ _ => .unproved
  obligations := fun _ => .proved
  separateWith := fun _ _ _ => .unproved
  steps := fun _ => noSteps
  basis := fun _ _ => false
  identity := fun _ r => r == "add"
  body := fun _ _ => []
  callees := []
  next := fun _ => []
  oneWord := fun _ => true
  nodes := []
  holdsHandle := fun _ => false

/-- The launch and what the members access, the site taken or run in order. -/
def accumulated (env : Env) : Option (Machine Pt × Frame Pt × List Access) := do
  let m ← stepAt accumulating env (Machine.start accumulating) (.strand [])
  let (_, f) ← rootFrame m
  let n := Probe.Concurrency.machineOf (run accumulating env)
  return (m, f, toCaller (((n.trace.toList.drop m.trace.size)).filter fun e => !e.origin.isEmpty))

-- The judgment permits the pair, whose places no derivation separates, and the
-- members taken do not race though each reads `head`, which finds the cell the
-- other's write lists.
#guard addJudges.runPermits [accumulator, accumulator]
#guard Probe.Concurrency.raceFree accumulating Probe.Concurrency.takeAll
#eval expectEq "two members that accumulate an element of a ring"
  ((accumulated Probe.Concurrency.takeAll).map (verdict cells Sym.own accumulator.accesses))
  (some (["read w[2]", "read w[1]"],
    [[Layout.head], [Layout.cap]], [], true))

/-! ## What stays uncovered -/

/-- What a use of `w[0]` of the ring covers of an access at a path of `x`. -/
def coversAt (us : List Use') (kind : AccessKind) (x : String) (path : Path) : Option Bool :=
  (ranFrom cells ReadCover.ringElement.low (0, 1) (0, 2)).map fun (m, f, _) =>
    covered cells Sym.own m f us true { kind, place := (Place.binding ([], 0) x).below path }

def element : RPlace T := at_ "w" [.index ring 0]

-- The words a use of `w[0]` finds it through are read and not written, by a
-- use that writes the element too; they are not `len`, nor another ring's.
#guard coversAt [reads element] .read "w" [Layout.head] == some true
#guard coversAt [reads element, writes element] .write "w" [Layout.head] == some false
#guard coversAt [reads element, writes element] .write "w" [Layout.cap] == some false
#guard coversAt [reads element, writes element] .read "v" [Layout.head] == some false
#guard coversAt [reads element, writes element] .read "w" [Layout.len] == some false

-- `spares` refuses a listed write of `head` beside a use of an element.
#guard ((ranFrom cells ReadCover.ringElement.low (0, 1) (0, 2)).map fun (m, f, _) =>
  spares cells Sym.own m f [reads element, writes (at_ "w" [.measure Layout.head])]) == some false

-- A member that writes the whole ring overlaps the `head` another reads to
-- find `w[0]`, and the judgment does not separate the two.
#guard judge cells (fun _ => false) (B "w") element != .disjoint

end LaunchCover
