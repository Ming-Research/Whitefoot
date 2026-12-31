module

public import Whitefoot.Rows
public import Whitefoot.Concurrency

/-!
# The rows of an overlap site's member (PAR-1, PAR-2)

A member of an overlap site that is not a call runs the rows its statements
have in the source, in an activation of its own. The construct table's row at
a point names every binding in the activation that runs it, so a binding
declared outside the member would be looked for in the wrong one. This file
moves each such name to the activation it belongs to (`MemberAt.row`) and
changes nothing else: the reads, their order, the values computed and the
controls are the source row's. A reference variable declared outside is read in
the member's own activation, where the launch put its value: what the member
reaches through it is then a place of a reference its own frame holds. One the
member declares for the statements after it, or assigns, is written there too.
The last step writes the reference back to the starter unless it names a place
in the member's own activation (`MemberAt.handBack`).

A transfer that leaves the member's region ends the member, whatever it goes
to (`MemberAt.next`); where control goes after the site is the launching
strand's to say. For the same reason a scope exit ends only the member's own
bindings: those declared outside end in the strand that launched it.
-/

@[expose] public section


namespace Kernel

namespace MemberAt

variable (w : MemberAt) (own : ActId)

/-- Whether a binding is declared outside the member. -/
def isOuter (n : String) : Bool := (w.outer.lookup n).isSome

/-- The activation a binding named by a row of the member belongs to. -/
def owner (n : String) : ActId := (w.outer.lookup n).getD own

/-- Whether the member has a reference variable declared outside it in its own
activation: the launch gave it the value, or the member binds it. -/
def keeps (n : String) : Bool := w.given.contains n || w.bound.contains n

/-- The activation whose binding a name stands for in the member's rows and
in what is read of it: its own for a reference variable the member keeps;
for any other name of a binding declared outside, in scope at the
member or not, and for what a reference parameter was passed on entry
(`entryName`), the one it was read in where the member was launched; its own
for every other. -/
def home (n : String) : ActId := if w.keeps n then own else (w.seen.lookup n).getD own

/-- The place a row of the member names. -/
def place (p : Place) : Place :=
  match p.root with
  | .binding a n => if a = own then { p with root := .binding (w.home own n) n } else p
  | _ => p

/-- A reference a row of the member forms. -/
def held : Held → Held
  | .owned v => .owned v
  | .ref p ks => .ref (w.place own p) (ks.map (w.place own))
  | .range b es ks => .range ⟨w.place own b.toPlace, b.keyed⟩ (es.map (w.place own)) (ks.map (w.place own))

def args (as : List (String × Held)) : List (String × Held) := as.map fun a => (a.1, w.held own a.2)

/-- Whether the release of a place is the launching strand's: it is of a
binding, declared outside the member, whose scope the same exit ends. -/
def leftToStarter (ends : List String) (p : Place) : Bool :=
  match p.root with
  | .binding a n => decide (a = own) && w.isOuter n && ends.contains n
  | _ => false

def releases (ends : List String) (rel : List (Place × (Owned → List ObjId))) :
    List (Place × (Owned → List ObjId)) :=
  (rel.filter fun e => !w.leftToStarter own ends e.1).map fun e => (w.place own e.1, e.2)

/-- Where a transfer of the member goes: a point of its region, or, for a
transfer out of it, the member's end. -/
def next (q : SourcePt) : SourcePt :=
  if w.region.isPrefixOf q.pos then
    match q.caller with
    | some (.launch range refs _) => { q with caller := some (.launch range refs (some w)) }
    | _ => { q with fn := w.fn, caller := some (.member w) }
  else { fn := w.fn, pos := w.region, phase := memberReturnPhase, caller := some (.member w) }

/-- A point of a member that is no call is a point of no call's. -/
theorem next_called (q : SourcePt) : (w.next q).callAct? = none := by
  unfold next
  split
  · split <;> rfl
  · rfl

def test : Test → Test
  | .read p k => .read (w.place own p) fun h => test (k h)
  | .result b => .result b
  | .outside why => .outside why

def atomic (h : Atomic) : Atomic :=
  { h with words := h.words.map (w.place own), test := fun vs => w.test own (h.test vs) }

/-- Relocating the guard keeps all objects whose handles the row read. -/
theorem atomic_held (h : Atomic) (target : ObjId) :
    (w.atomic own h).held target = h.held target := rfl

/-- A control of a row of the member. The entry of a callee is no point of the
member: the callee runs as any call does. -/
def control : Control SourcePt → Control SourcePt
  | .goto q => .goto (w.next q)
  | .call e as dests q => .call e (w.args own as) (dests.map (w.place own)) (w.next q)
  | .ret vs => .ret vs
  | .tail e as rel => .tail e (w.args own as) (rel.map fun x => (w.place own x.1, x.2))
  | .start e as dest q walk => .start e (w.args own as) (dest.map (w.place own)) (w.next q) walk
  | .join q => .join (w.next q)
  | .joinOne dest q => .joinOne (w.place own dest) (w.next q)
  | .overlap ms cells q =>
    .overlap (ms.map fun e => (w.next e.1, w.args own e.2))
      (cells.map fun c => { c with cell := w.place own c.cell }) (w.next q)
  | .create k walk v dest q => .create k walk v (w.place own dest) (w.next q)
  | .share o dest q => .share o (w.place own dest) (w.next q)
  | .close h dest q => .close (w.place own h) (w.place own dest) (w.next q)
  | .scopeExit ends rel q =>
    .scopeExit (ends.filter fun n => !w.isOuter n) (w.releases own ends rel) (w.next q)
  | .atomicBegin o h q => .atomicBegin o (w.atomic own h) (w.next q)
  | .atomicEnd q => .atomicEnd (w.next q)
  | .host fn as waits dest writes q =>
    .host fn as waits (w.place own dest) (writes.map (w.place own)) (w.next q)
  | .input dest q => .input (w.place own dest) (w.next q)
  | .endExecution fn as status dest => .endExecution fn as (w.held own status) (dest.map (w.place own))

/-- Why a member's own frame makes no self-tail transfer: it would leave the
member, as a return would, and the judgment refuses such a member. -/
def whyTail : String := "a self-tail call of an overlap site's member"

/-- The row of the member that a row of the source is, run by activation
`own`. A self-tail transfer has none [FN-10]. -/
def row : Row SourcePt → Row SourcePt
  | .read p k => .read (w.place own p) fun h => row (k h)
  | .consume p k mark => .consume (w.place own p) (fun h => row (k h)) mark
  | .write p v n => .write (w.place own p) (w.held own v) (row n)
  | .claim p u k => .claim (w.place own p) (fun h => (u h).map (w.held own)) fun h => row (k h)
  | .outside why => .outside why
  | .finish (.tail _ _ _) => .outside whyTail
  | .finish c => .finish (w.control own c)

/-- The member's private references to the bindings declared outside it, by
which its strand may reach them. -/
def inputs : List (String × Held) := w.outer.map fun x => ("%arg." ++ x.1, Held.ref (Place.binding x.2 x.1))

/-- Write the member's own copy of each of `names` to the variable it is of, and
end the member. A reference that names a place of the member's own activation is
left out: that activation ends here, and the place with it [REF-2]. -/
def handBackEach : List String → Row SourcePt
  | [] => .finish (.ret [])
  | n :: names =>
    .read (Place.binding own n) fun h =>
      if h.places.any (fun p => match p.root with
        | .binding a _ => a == own
        | _ => false)
      then handBackEach names
      else .write (Place.binding (w.owner own n) n) h (handBackEach names)

/-- The member returns after handing back the references that pass
`handBackEach`'s lifetime check. No source name is a copy's (`copyPrefix`). -/
def handBack : Row SourcePt := w.handBackEach own (w.bound.filter fun n => (Place.binding own n).outsideCopies)

end MemberAt

/-- The activation whose binding the running activation `act` names under each
name in the member it runs in, or outside any. For a reference variable that
member keeps it is `act` itself, so a member launched inside it hands back to
that member's copy. -/
def outerNames (inside : Option MemberAt) (act : ActId) (names : List String) : List (String × ActId) :=
  names.map fun n => (n, (inside.map fun w => w.home act n).getD act)

/-- The activation whose statement a site launched by activation `act` is:
the one that reached the outermost site it stands in. -/
def reaching (inside : Option MemberAt) (act : ActId) : ActId := (inside.map (·.base)).getD act

/-- The activation a name stands for in a frame of activation `act`, in the
member it stands in or outside any (`MemberAt.home`). -/
def homeIn (inside : Option MemberAt) (act : ActId) (n : String) : ActId :=
  (inside.map fun w => w.home act n).getD act

/-- The activation each of the names stands for in the running activation `act`,
in the member it runs in or outside any. -/
def seenNames (inside : Option MemberAt) (act : ActId) (names : List String) : List (String × ActId) :=
  names.map fun n => (n, homeIn inside act n)

/-- A point of the member a launch stands in, or of no member. -/
def backTo (inside : Option MemberAt) (q : SourcePt) : SourcePt :=
  match inside with
  | some w => w.next q
  | none => q

end Kernel
