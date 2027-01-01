module

public import Whitefoot.DescribeProof.RootTypes.Edges
public import Whitefoot.DescribeProof.EntryCalls

/-!
# Where a call's result goes (part L8, #2187)

A row that calls a function of the source gives the call the places its results
are written at and the point it resumes at; the edge of the same statement gives
the acts that take the result, and its target. The statement says both at once:
`Landed` gives by its form what becomes of the result (`Landing`), and at most
one thing does (`landed_same`). `stmtRow_lands` says so of the row and
`stmtEdges_lands` of the edge, so what the machine writes and what the acts
after the call declare or write are of one form.
-/

@[expose] public section


namespace Kernel.DescribeProof.CallLanding

open CallEdges EntryCalls OwedRows _root_.Kernel.DescribeProof.Formed
open RootTypes (letParts among one_among found_prod)

/-! ## What becomes of a result -/

/-- What a statement does with what its call returns, and where it goes on: it
binds it to one name (`bound`), binds each result of the function `g` to a name
of a list (`listed`), writes it back at the place an update took its argument
from (`updated`), or keeps it in slots no source name spells (`held`). -/
inductive Landing
  | bound (x root : String) (next : Option Arrival)
  | listed (g : SourceFn) (next : Option Arrival)
  | updated (param : String) (place : Tree) (next : Option Arrival)
  | held (slots : List String) (next : Option Arrival)

def Landing.next : Landing → Option Arrival
  | .bound _ _ q | .listed _ q | .updated _ _ q | .held _ q => q

/-- The name a `let` of one name binds. -/
def boundWord (s : Tree) : String :=
  match s.kids with
  | _ :: .leaf t :: _ => t.text
  | _ => ""

/-- Where the statement at `pos` goes on after a call. -/
def onward (f : SourceFn) (pos : SPos) : Option Arrival :=
  (followingWith f.body pos).map (stmtContinuation posInfo f pos)

/-- A result the statement's next row takes from its hidden slot. -/
def again (pos : SPos) : Landing := .held [hiddenName "result" pos] (some ((pos, 1), []))

/-- What the statement `s` at `pos` does with what its call returns, by its
form. -/
inductive Landed (prm : RowParams) (src : Source) (f : SourceFn) (pos : SPos) (s : Tree) : Landing → Prop
  | tuple {c : Tree} {g : SourceFn} {as : List (String × Tree)} (kind : s.prod = "let_stmt")
      (form : (formOf s).map (·.2) = some "tuple") (call : s.kids.find? (·.prod == "call") = some c)
      (calls : callOf prm src (.node "expr" [c]) = some (g, as)) : Landed prm src f pos s (.listed g (onward f pos))
  | packed {c : Tree} (kind : s.prod = "let_stmt")
      (form : (formOf s).map (·.2) = some "tuple") (call : s.kids.find? (·.prod == "call") = some c)
      (outside : callOf prm src (.node "expr" [c]) = none) : Landed prm src f pos s (again pos)
  | value {v : Tree} (kind : s.prod = "let_stmt") (form : valueForm? s = some v) :
      Landed prm src f pos s (again pos)
  | bound {rhs : Tree} (kind : s.prod = "let_stmt")
      (right : s.kids.find? (·.prod == "ordinary_let_rhs") = some rhs) :
      Landed prm src f pos s (.bound (boundWord s) (binderName (boundWord s) pos) (onward f pos))
  | passed {rhs : Tree} (kind : s.prod = "let_stmt")
      (right : s.kids.find? (·.prod == "propagate_let_rhs") = some rhs) :
      Landed prm src f pos s (again pos)
  | tested (kind : s.prod = "if_stmt" ∨ s.prod = "match_stmt" ∨ s.prod = "value_if" ∨ s.prod = "value_match") :
      Landed prm src f pos s (again pos)
  | returned (kind : s.prod = "return_stmt") : Landed prm src f pos s (again pos)
  | assigned (kind : s.prod = "set_stmt") (update : updatedBy? prm src f.name s = none) : Landed prm src f pos s (again pos)
  | updated {param : String} {place : Tree} (kind : s.prod = "set_stmt")
      (update : updatedBy? prm src f.name s = some (param, place)) :
      Landed prm src f pos s (.updated param place (onward f pos))
  | given {q : SPos} {x : String} (kind : s.prod = "give_stmt") (init : enclosingInit f.body pos = some (q, x)) :
      Landed prm src f pos s
        (.bound x (binderName x q) ((followingWith f.body q).map (stmtContinuation posInfo f pos)))
  | released {c : Tree} {rest : List Tree} {g : SourceFn} {as : List (String × Tree)} {walks}
      (kind : s.prod = "expr_stmt") (kids : s.kids = c :: rest)
      (calls : callOf prm src (.node "expr" [c]) = some (g, as))
      (walk : prm.discarded { fn := f.name, pos := pos } g = some walks) :
      Landed prm src f pos s (.held ((List.range g.results.length).map fun i => hiddenName s!"result{i}" pos)
        ((followingWith f.body pos).map fun _ => ((pos, discardPhase), [])))
  | discarded {c : Tree} {rest : List Tree} (kind : s.prod = "expr_stmt") (kids : s.kids = c :: rest)
      (outside : callOf prm src (.node "expr" [c]) = none) :
      Landed prm src f pos s (.held [hiddenName "result" pos] (some ((pos, 15), [])))
  | alone {c : Tree} {rest : List Tree} {g : SourceFn} {as : List (String × Tree)}
      (kind : s.prod = "expr_stmt") (kids : s.kids = c :: rest)
      (calls : callOf prm src (.node "expr" [c]) = some (g, as))
      (none_ : prm.discarded { fn := f.name, pos := pos } g = none) :
      Landed prm src f pos s (.held [] (onward f pos))

/-- At an atomic statement's guard the result waits in the same slot, and the
point after the call tests it. -/
def guardLanding (pos : SPos) : Landing := .held [hiddenName "result" pos] (some ((pos, guardTestPhase), []))

/-- What becomes of the result of the call at `pt`, which its row reads as one of
`s`: what the form of `s` says, or what the guard of an atomic statement does. -/
def LandedAt (prm : RowParams) (src : Source) (f : SourceFn) (pt : SourcePt) (s : Tree) (l : Landing) : Prop :=
  pt.phase ≠ guardCallPhase ∧ Landed prm src f pt.pos s l ∨ pt.phase = guardCallPhase ∧ l = guardLanding pt.pos

section Landed

variable {prm : RowParams} {src : Source} {f : SourceFn} {pos : SPos} {s : Tree}

/-- What stands in a `let` for its landing: the child its call is read from. -/
theorem Landed.side {l : Landing} (kind : s.prod = "let_stmt") (h : Landed prm src f pos s l) :
    ∃ k ∈ s.kids, letParts.contains k.prod = true ∧
      ((k.prod = "call" ∧ l = (match callOf prm src (.node "expr" [k]) with
          | some (g, _) => .listed g (onward f pos)
          | none => again pos)) ∨
        (k.prod = "ordinary_let_rhs" ∧ l = .bound (boundWord s) (binderName (boundWord s) pos) (onward f pos)) ∨
        (k.prod ≠ "call" ∧ k.prod ≠ "ordinary_let_rhs" ∧ l = again pos)) := by
  cases h with
  | @tuple c _ _ _ _ call calls =>
    have is := found_prod call
    exact ⟨c, List.mem_of_find?_eq_some call, by rw [is]; decide, .inl ⟨is, by rw [calls]⟩⟩
  | @packed c _ _ call outside =>
    have is := found_prod call
    exact ⟨c, List.mem_of_find?_eq_some call, by rw [is]; decide, .inl ⟨is, by rw [outside]⟩⟩
  | @value v _ form =>
    obtain ⟨mem, is⟩ := value_side form
    refine ⟨v, mem, ?_, .inr (.inr ⟨?_, ?_, rfl⟩)⟩ <;> rcases is with is | is <;> rw [is] <;> decide
  | @bound rhs _ right =>
    have is := found_prod right
    exact ⟨rhs, List.mem_of_find?_eq_some right, by rw [is]; decide, .inr (.inl ⟨is, rfl⟩)⟩
  | @passed rhs _ right =>
    have is := found_prod right
    exact ⟨rhs, List.mem_of_find?_eq_some right, by rw [is]; decide,
      .inr (.inr ⟨by rw [is]; decide, by rw [is]; decide, rfl⟩)⟩
  | tested other => rcases other with other | other | other | other <;> simp [kind] at other
  | returned other => simp [kind] at other
  | assigned other => simp [kind] at other
  | updated other => simp [kind] at other
  | given other => simp [kind] at other
  | discarded other => simp [kind] at other
  | released other => simp [kind] at other
  | alone other => simp [kind] at other

/-- One thing becomes of a statement's result. -/
theorem landed_same {l l' : Landing} (one : s.prod = "let_stmt" → (among letParts s.kids).length ≤ 1)
    (h : Landed prm src f pos s l) (h' : Landed prm src f pos s l') : l = l' := by
  by_cases kind : s.prod = "let_stmt"
  · obtain ⟨k, mem, side, is⟩ := h.side kind
    obtain ⟨k', mem', side', is'⟩ := h'.side kind
    obtain rfl := one_among (one kind) mem mem' side side'
    rcases is with ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨a, b, rfl⟩ <;>
      rcases is' with ⟨a', rfl⟩ | ⟨a', rfl⟩ | ⟨a', b', rfl⟩
    · rfl
    · rw [a] at a'
      exact absurd a' (by decide)
    · exact absurd a a'
    · rw [a] at a'
      exact absurd a' (by decide)
    · rfl
    · exact absurd a b'
    · exact absurd a' a
    · exact absurd a' b
    · rfl
  · cases h <;> first
      | exact absurd (by assumption) kind
      | (cases h' <;> first
          | rfl
          | exact absurd (by assumption) kind
          | (exfalso
             simp_all; done)
          | (simp_all; done))

end Landed

/-! ## The row -/

/-- The point of the function `fn` an arrival is at. -/
abbrev pointOf (fn : String) (q : Arrival) : SourcePt := { fn, pos := q.1.1, phase := q.1.2 }

/-- The places a landing has the call write its results at, for the
activation. -/
def Landing.Dests (act : ActId) (pos : SPos) (s : Tree) : Landing → List Place → Prop
  | .bound _ root _, ds => ds = [Place.binding act root]
  | .listed g _, ds => ds = (bindsAfter s).map (fun x => Place.binding act (binderName x pos)) ∧
      (bindsAfter s).length = g.results.length
  | .updated _ _ _, ds => ∃ q, ds = [q]
  | .held slots _, ds => ds = slots.map (Place.binding act)

/-- What a body or host control says of its call's result: it lands
as the statement's form has it, including a supplied function's packed result. -/
def RowLands (prm : RowParams) (src : Source) (f : SourceFn) (act : ActId) (pos : SPos) (s : Tree) :
    Control SourcePt → Prop
  | .call _ _ dests resume =>
    ∃ l, Landed prm src f pos s l ∧ l.Dests act pos s dests ∧ l.next.map (pointOf f.name) = some resume
  | .host _ _ _ dest _ resume =>
    ∃ l, Landed prm src f pos s l ∧ l.Dests act pos s [dest] ∧ l.next.map (pointOf f.name) = some resume
  | _ => True

section Row

variable {prm : RowParams} {src : Source} {pt : SourcePt} {act : ActId} {f : SourceFn} {pi : PosInfo}
  {scope : List (String × String)} {fuel : Nat} {s e : Tree} {pos : SPos}

theorem lands_callRow {l : Landing} (landed : Landed prm src f pos s l) {g : SourceFn} {as : List (String × Tree)}
    {dests : List Place} {resume : Option SourcePt} (at_ : l.Dests act pos s dests)
    (next : l.next.map (pointOf f.name) = resume) :
    RowFinishes (RowLands prm src f act pos s) (callRow (fun q _ => q) prm src act scope fuel g as dests resume) :=
  callRow_ends_at fun _ _ _ _ _ is => ⟨l, landed, at_, next.trans is⟩

theorem lands_updateRow {u : UpdateCall} (kind : s.prod = "set_stmt") (update : updateOf prm src s = some u)
    {resume : Option SourcePt} (next : (onward f pos).map (pointOf f.name) = resume) :
    RowFinishes (RowLands prm src f act pos s) (updateRow (fun q _ => q) prm src act scope fuel u resume) := by
  have ends : ∀ q args dest r, resume = some r →
      RowFinishes (RowLands prm src f act pos s) (.finish (.call q args [dest] r)) := fun q args dest r is =>
    .finish _ (⟨_, .updated (param := u.param) (place := u.place) kind (by simp [updatedBy?, update]), ⟨dest, rfl⟩, next.trans is⟩)
  cases entry : entryWith u.fn with
  | mk q ps =>
    unfold updateRow takeUpdated
    apply RowFinishes.of_withPlace
    intro p
    cases resume with
    | none =>
      dsimp only
      split
      · exact .consume _ _ fun _ => RowFinishes.of_withArgs fun _ => .outside _
      · exact .read _ _ fun _ => RowFinishes.of_withArgs fun _ => .outside _
    | some r =>
      simp only [entry]
      split
      · exact .consume _ _ fun _ => RowFinishes.of_withArgs fun _ => ends _ _ _ _ rfl
      · exact .read _ _ fun _ => RowFinishes.of_withArgs fun _ => ends _ _ _ _ rfl

theorem lands_enterTarget {l : Landing} (landed : Landed prm src f pos s l) {t : CallTarget}
    {hs : List Held} {dest : Place} {resume : Option SourcePt} (at_ : l.Dests act pos s [dest])
    (next : l.next.map (pointOf f.name) = resume) :
    RowFinishes (RowLands prm src f act pos s) (enterTarget (fun q _ => q) t hs dest resume) := by
  unfold enterTarget
  refine RowFinishes.of_withPassed fun args => ?_
  cases resume with
  | none => exact .outside _
  | some r =>
    cases kind : t.kind with
    | supplied entry => exact .finish _ ⟨l, landed, at_, next⟩
    | host fn writes ends =>
      dsimp only
      repeat' first
        | exact .outside _
        | exact .finish _ True.intro
        | exact .finish _ ⟨l, landed, at_, next⟩
        | split

theorem lands_targetRow {l : Landing} (landed : Landed prm src f pos s l) {t : CallTarget}
    {ts : List Tree} {dest : Place} {resume : Option SourcePt} (at_ : l.Dests act pos s [dest])
    (next : l.next.map (pointOf f.name) = resume) :
    RowFinishes (RowLands prm src f act pos s) (targetRow (fun q _ => q) prm src act scope fuel t ts dest resume) :=
  RowFinishes.of_withAtoms fun _ => lands_enterTarget landed at_ next

theorem lands_targetUpdateRow {u : TargetUpdate} (kind : s.prod = "set_stmt")
    (no : updateOf prm src s = none) (found : targetUpdateOf? prm src f.name s = some u)
    {resume : Option SourcePt} (next : (onward f pos).map (pointOf f.name) = resume) :
    RowFinishes (RowLands prm src f act pos s)
      (targetUpdateRow (fun q _ => q) prm src act scope fuel u resume) := by
  have put : ∀ (q : Place) (v : Held) (hs : List Held), RowFinishes (RowLands prm src f act pos s)
      (enterTarget (fun q _ => q) u.target (v :: hs) q resume) := by
    intro q v hs
    cases first : u.target.params with
    | nil =>
      simp only [enterTarget, withPassed, first, passArgs]
      exact .outside _
    | cons p ps =>
      have update : updatedBy? prm src f.name s = some (p.1, u.place) := by
        simp [updatedBy?, no, found, first]
      exact lands_enterTarget (.updated kind update) ⟨q, rfl⟩ next
  unfold targetUpdateRow takeUpdated
  refine RowFinishes.of_withPlace fun q => ?_
  split
  · exact .consume _ _ fun v => RowFinishes.of_withAtoms (put q.place v)
  · exact .read _ _ fun v => RowFinishes.of_withAtoms (put q.place v)

theorem lands_startTargetRow {t : CallTarget} {ts : List Tree} {dest : Option Place} {resume : Option SourcePt} :
    RowFinishes (RowLands prm src f act pos s)
      (startTargetRow (fun q _ => q) prm src act scope fuel t ts dest resume) := by
  unfold startTargetRow
  refine RowFinishes.of_withAtoms fun hs => RowFinishes.of_withPassed fun args => ?_
  split
  · exact .outside _
  · cases kind : t.kind with
    | supplied entry =>
      cases resume with
      | none => exact .outside _
      | some r => exact .finish _ True.intro
    | host fn writes ends => cases resume <;> exact .outside _

/-- The next point after a call, as the row maps it. -/
theorem next_point {o : Option Arrival} {fn : String} {c : Arrival → Arrival} :
    (o.map c).map (pointOf fn) = o.map (pointOf fn ∘ c) := by
  cases o <;> rfl

theorem lands_tuple {c : Tree} {g : SourceFn} {as : List (String × Tree)} {o : Option SourcePt}
    (kind : s.prod = "let_stmt") (form : (formOf s).map (·.2) = some "tuple")
    (call : s.kids.find? (·.prod == "call") = some c)
    (calls : callOf prm src (.node "expr" [c]) = some (g, as))
    (length : ¬(((bindsAfter s).map fun x => Place.binding act (binderName x pos)).length != g.results.length) = true)
    (next : (onward f pos).map (pointOf f.name) = o) :
    RowFinishes (RowLands prm src f act pos s)
      (callRow (fun q _ => q) prm src act scope fuel g as
        ((bindsAfter s).map fun x => Place.binding act (binderName x pos)) o) :=
  lands_callRow (.tuple kind form call calls) ⟨rfl, by simpa using length⟩ next

/-- The name a row reads off a `let` is the one its landing has. -/
local macro "same_word" : tactic => `(tactic| first
  | rfl
  | (simp only [boundWord, *]; done)
  | (unfold boundWord
     split
     · exact absurd (by assumption) (by assumption)
     · rfl)
  | (unfold boundWord
     split <;> simp_all; done))

theorem lands_bound {x : String} {o : Option SourcePt} {rhs : Tree} (kind : s.prod = "let_stmt")
    (right : s.kids.find? (·.prod == "ordinary_let_rhs") = some rhs) (word : x = boundWord s)
    (next : (onward f pos).map (pointOf f.name) = o) {g : SourceFn} {as : List (String × Tree)} :
    RowFinishes (RowLands prm src f act pos s)
      (callRow (fun q _ => q) prm src act scope fuel g as [Place.binding act (binderName x pos)] o) := by
  subst word
  exact lands_callRow (.bound kind right) rfl next

theorem lands_boundTarget {x : String} {o : Option SourcePt} {rhs : Tree} (kind : s.prod = "let_stmt")
    (right : s.kids.find? (·.prod == "ordinary_let_rhs") = some rhs) (word : x = boundWord s)
    (next : (onward f pos).map (pointOf f.name) = o) {t : CallTarget} {ts : List Tree} :
    RowFinishes (RowLands prm src f act pos s)
      (targetRow (fun q _ => q) prm src act scope fuel t ts (Place.binding act (binderName x pos)) o) := by
  subst word
  exact lands_targetRow (.bound kind right) rfl next

theorem lands_released {c : Tree} {rest : List Tree} {g : SourceFn} {as as' : List (String × Tree)} {walks}
    (kind : s.prod = "expr_stmt") (kids : s.kids = c :: rest)
      (calls : callOf prm src (.node "expr" [c]) = some (g, as))
    (walk : prm.discarded { fn := f.name, pos := pos } g = some walks) {o : Option SourcePt}
    (next : (followingWith f.body pos).map (fun _ => pointOf f.name ((pos, discardPhase), [])) = o) :
    RowFinishes (RowLands prm src f act pos s)
      (callRow (fun q _ => q) prm src act scope fuel g as'
        ((List.range g.results.length).map fun i => Place.binding act (hiddenName s!"result{i}" pos)) o) := by
  refine lands_callRow (.released kind kids calls walk) ?_ ?_
  · show _ = List.map _ (List.map _ _)
    rw [List.map_map]
    rfl
  · rw [← next]
    show Option.map _ (Option.map _ _) = _
    rw [Option.map_map]
    rfl

set_option maxHeartbeats 8000000 in
/-- A row of a statement that calls a function of the source, other than an atomic
statement's guard, writes the results and resumes as the statement's form has it. -/
theorem stmtRow_lands (named : pt.fn = f.name) (caller : pt.caller = none)
    (following : pi.next = followingWith f.body pt.pos) (apart : pi.stmt.prod = "atomic_stmt" → pt.phase ≠ 2) :
    RowFinishes (RowLands prm src f act pt.pos pi.stmt) (stmtRow (fun q _ => q) prm src posInfo pt act f pi) := by
  obtain ⟨name, pos, ph, own⟩ := pt
  dsimp only at named caller following apart
  subst named caller
  have jump : ∀ {est ends : List String} {first : List (Place × (Owned → List ObjId))} {ph : Nat}
      {target : Option Arrival}, RowFinishes (RowLands prm src f act pos pi.stmt)
        (edge (fun q _ => q) prm posInfo f act pos ph est target first ends) :=
    RowFinishes.of_edge (fun _ => True.intro) fun _ _ _ _ => True.intro
  have onto : (onward f pos).map (pointOf f.name) = pi.next.map
      (pointOf f.name ∘ stmtContinuation posInfo f pos) := by
    rw [following]
    exact next_point
  have givenOnto : ∀ q : SPos, ((followingWith f.body q).map (stmtContinuation posInfo f pos)).map (pointOf f.name) =
      (followingWith f.body q).map
        (pointOf f.name ∘ stmtContinuation posInfo f pos) :=
    fun _ => next_point
  simp only [stmtRow, routeReturn]
  refine RowFinishes.of_ite (fun _ => jump) (fun _ => ?_)
  repeat' first
    | exact absurd (by first | assumption | rfl) (apart (by assumption))
    | with_reducible exact .outside _
    | with_reducible exact jump
    | with_reducible apply RowFinishes.write
    | with_reducible apply RowFinishes.of_writeAll
    | (with_reducible apply RowFinishes.consume; intro)
    | (with_reducible apply RowFinishes.read; intro)
    | (with_reducible apply RowFinishes.of_withArgs; intro)
    | (with_reducible apply RowFinishes.of_withHandles; intro)
    | (with_reducible apply RowFinishes.of_withPlace; intro)
    | (with_reducible apply RowFinishes.of_withAtom; intro)
    | (with_reducible apply RowFinishes.of_withExpr; intro)
    | (with_reducible apply RowFinishes.of_withExprs; intro)
    | (with_reducible apply RowFinishes.of_takeHeld; intro)
    | (with_reducible apply RowFinishes.of_takeOne; intro)
    | (with_reducible apply RowFinishes.of_propagateCont <;> intro)
    | (with_reducible show RowFinishes _ (callRow _ _ _ _ _ _ _ _ _ _)
       first
         | exact lands_tuple (by assumption) (by simp only [*, Option.map_some]) (by assumption)
             (by assumption) (by assumption) onto
         | exact lands_callRow (.value (by assumption) (by assumption)) rfl rfl
         | exact lands_bound (by assumption) (by assumption) (by same_word) onto
         | exact lands_callRow (.passed (by assumption) (by assumption)) rfl rfl
         | exact lands_callRow (.tested (.inl (by assumption))) rfl rfl
         | exact lands_callRow (.tested (.inr (.inl (by assumption)))) rfl rfl
         | exact lands_callRow (.tested (.inr (.inr (.inl (by assumption))))) rfl rfl
         | exact lands_callRow (.assigned (by assumption) (by simp [updatedBy?, *])) rfl rfl
         | exact lands_callRow (.given (by assumption) (by assumption)) rfl (givenOnto _)
         | exact lands_released (by assumption) (by assumption) (by assumption) (by assumption) (by rw [following])
         | exact lands_callRow (.alone (by assumption) (by assumption) (by assumption) (by assumption)) rfl onto
         | exact lands_callRow (.returned (by assumption)) rfl rfl)
    | (with_reducible show RowFinishes _ (targetRow _ _ _ _ _ _ _ _ _ _)
       first
         | exact lands_targetRow (.packed (by assumption) (by simp only [*, Option.map_some])
             (by assumption) (by assumption)) rfl rfl
         | exact lands_targetRow (.value (by assumption) (by assumption)) rfl rfl
         | exact lands_boundTarget (by assumption) (by assumption) (by same_word) onto
         | exact lands_targetRow (.passed (by assumption) (by assumption)) rfl rfl
         | exact lands_targetRow (.tested (.inl (by assumption))) rfl rfl
         | exact lands_targetRow (.tested (.inr (.inl (by assumption)))) rfl rfl
         | exact lands_targetRow (.tested (.inr (.inr (.inl (by assumption))))) rfl rfl
         | exact lands_targetRow (.assigned (by assumption) (by simp [updatedBy?, *])) rfl rfl
         | exact lands_targetRow (.given (by assumption) (by assumption)) rfl (givenOnto _)
         | exact lands_targetRow (.discarded (by assumption) (by assumption) (by assumption)) rfl rfl
         | exact lands_targetRow (.returned (by assumption)) rfl rfl)
    | (with_reducible show RowFinishes _ (targetUpdateRow _ _ _ _ _ _ _ _)
       exact lands_targetUpdateRow (by assumption) (by assumption) (by assumption) onto)
    | (with_reducible show RowFinishes _ (startTargetRow _ _ _ _ _ _ _ _ _ _)
       exact lands_startTargetRow)
    | (with_reducible show RowFinishes _ (tailRow _ _ _ _ _ _ _ _ _ _)
       exact RowFinishes.of_tailRow fun _ _ => True.intro)
    | (with_reducible show RowFinishes _ (updateRow _ _ _ _ _ _ _ _)
       exact lands_updateRow (by assumption) (by assumption) onto)
    | (with_reducible show RowFinishes _ (ObjectOp.apply _ _ _ _)
       exact finishes_apply (fun _ _ _ => True.intro) fun _ => True.intro)
    | (with_reducible refine .finish _ ?_
       exact True.intro)
    | dsimp only
    | split

/-- The row of a guard's call keeps the result in the statement's slot and
resumes where it is tested. -/
def GuardLands (f : SourceFn) (act : ActId) (pos : SPos) : Control SourcePt → Prop
  | .call _ _ dests resume =>
    dests = [Place.binding act (hiddenName "result" pos)] ∧ resume = pointOf f.name ((pos, guardTestPhase), [])
  | .host _ _ _ dest _ resume =>
    dest = Place.binding act (hiddenName "result" pos) ∧ resume = pointOf f.name ((pos, guardTestPhase), [])
  | _ => True

theorem guardRow_lands (named : pt.fn = f.name) (caller : pt.caller = none) (at_ : AtGuard pt pi.stmt) :
    RowFinishes (GuardLands f act pt.pos) (stmtRow (fun q _ => q) prm src posInfo pt act f pi) := by
  obtain ⟨phase, kind⟩ := at_
  obtain ⟨name, pos, ph, own⟩ := pt
  have phase : ph = 2 := phase
  dsimp only at named caller
  subst named caller phase
  simp only [stmtRow, kind, early2, ↓reduceIte]
  split
  · split
    · exact callRow_ends_at fun _ _ _ _ _ is => by
        cases is
        exact ⟨rfl, rfl⟩
    · refine RowFinishes.of_withAtoms fun _ => ?_
      unfold enterTarget
      refine RowFinishes.of_withPassed fun args => ?_
      dsimp only
      repeat' first
        | exact .outside _
        | exact .finish _ True.intro
        | exact .finish _ ⟨rfl, rfl⟩
        | split
    · exact .outside _
  · exact .outside _

end Row

/-! ## The edge -/

section Edge

variable {σ : StateSetting}

/-- The acts that take what the call `info` returned, as a landing has them. -/
def Landing.Takes (rd : ActReads σ) (fuel : Nat) (pos : SPos) (s : Tree) (info : CallInfo σ) :
    Landing → List (Act σ) → Prop
  | .bound x root _, acts => ∃ ver, acts = [.declare x root info.result ver]
  | .listed g _, acts => ∃ (whole : String) (val new : String → String),
      acts = Act.declare (binderName "%results" pos) (binderName "%results" pos) info.result whole ::
        ((g.results.zip (bindsAfter s)).flatMap fun (r, x) =>
          [Act.read (σ := σ) (val x) (binderName "%results" pos) [.field r],
           .declare x (binderName x pos) (val x) (new x)]) ++ [.leave (binderName "%results" pos)]
  | .updated param place _, acts => ∃ dc nm result site ver before put,
      updateActs rd fuel dc param place nm result site ver = some (before, info, put) ∧ acts = [put]
  | .held _ _, acts => acts = []

/-- The second row after a part move also ends the bindings holding
the parts that the first row moved. -/
def HeldPart (f : SourceFn) (pos : SPos) (root : String) : Prop :=
  ∃ t m, stmtAt f.body pos = some t ∧ partMove? (scopeAt f pos) t.stmt = some m ∧
    ∃ name, (name, root) ∈ m.names pos

/-- What an edge with the call `c` says of its result: the edge goes where the
landing `l` does, and the acts after the call take the result as `l` has it,
before the roots the edge ends. -/
structure EdgeLands (rd : ActReads σ) (fuel : Nat) (f : SourceFn) (pt : SourcePt) (s : Tree) (l : Landing)
    (ed : SymEdge σ) (c : SymCall σ) : Prop where
  result : c.info.result = s!"{pt.pos}.0 result"
  arguments : ArgumentActs ed.acts
  continues : ed.exit = none
  goes : ∃ q, l.next = some q ∧ ed.dst = pointOf pt.fn (throughCompletion f.body pt.pos pt.phase q) ∧
    ed.passed = (throughCompletion f.body pt.pos pt.phase q).2
  takes : ∃ first gone, c.after = first ++ gone ∧
    (∀ x ∈ gone, ∃ root, x = .leave root ∧
      (root ∈ leavingRootsBy posInfo f pt.pos pt.phase ed.dst.pos ed.dst.phase [] ∨ HeldPart f pt.pos root)) ∧
    l.Takes rd fuel pt.pos s c.info first

/-- The edge's call is one of the statement's, and lands as the statement's
form has it where it enters a function of the source. A transfer's lands
nowhere here: its result is the activation's own. The call of a guard has its
own account (`stmtEdges_guarded`). -/
def LandsAs (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (rd : ActReads σ) (fuel : Nat) (f : SourceFn)
    (pt : SourcePt) (s : Tree) (es : List (SymEdge σ)) : Prop :=
  ∀ ed ∈ es, ∀ c, ed.call = some c → (pt.phase = 5 ∨ AtGuard pt s) ∨
    (s.prod = "return_stmt" ∧ ∃ e dc, s.kids.filter (·.prod == "expr") = [e] ∧
      declaredTail? prm sp src f e = some dc) ∨ ∃ dc, Making prm sp src f.name s dc ∧
    (dc.endsRow = true → ∃ l, Landed prm src f pt.pos s l ∧ EdgeLands rd fuel f pt s l ed c)

variable {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {rd : ActReads σ} {fuel : Nat} {f : SourceFn}
  {pt : SourcePt} {s e : Tree} {dc : DeclaredCall σ}

private theorem made_here {caller : String} (h : Placing prm sp src caller s dc) :
    Making prm sp src caller s dc := h.1

theorem as_nil : LandsAs prm sp src rd fuel f pt s [] := fun _ h => by cases h

theorem as_quiet {es : List (SymEdge σ)} (h : ∀ ed ∈ es, ed.call = none) : LandsAs prm sp src rd fuel f pt s es :=
  fun ed mem c is => by
    rw [h ed mem] at is
    cases is

theorem as_append {xs ys : List (SymEdge σ)} (h : LandsAs prm sp src rd fuel f pt s xs)
    (h' : LandsAs prm sp src rd fuel f pt s ys) : LandsAs prm sp src rd fuel f pt s (xs ++ ys) :=
  fun ed mem => (List.mem_append.1 mem).elim (h ed) (h' ed)

theorem as_flat {α : Type} {l : List α} {F : α → List (SymEdge σ)}
    (each : ∀ x, LandsAs prm sp src rd fuel f pt s (F x)) : LandsAs prm sp src rd fuel f pt s (l.flatMap F) := by
  intro ed mem
  obtain ⟨x, _, mem⟩ := List.mem_flatMap.1 mem
  exact each x ed mem

theorem info_result {value : String → Tree → Option (List (Act σ) × String)} {nm : String → String}
    {result site : String} {acts : List (Act σ)} {info : CallInfo σ}
    (h : callInfoBy value dc nm result site = some (acts, info)) : info.result = result := by
  unfold callInfoBy at h
  obtain ⟨_, _, eq⟩ := Option.map_eq_some_iff.1 h
  cases eq
  rfl

theorem update_result {rd : ActReads σ} {fuel : Nat} {param : String} {place : Tree} {nm : String → String}
    {result site ver : String} {acts : List (Act σ)} {info : CallInfo σ} {put : Act σ}
    (h : updateActs rd fuel dc param place nm result site ver = some (acts, info, put)) : info.result = result := by
  unfold updateActs at h
  dsimp only at h
  obtain ⟨⟨as, q⟩, _, h⟩ := Option.bind_eq_some_iff.1 h
  dsimp only at h
  split at h
  all_goals
    obtain ⟨⟨take, put'⟩, made, h⟩ := Option.bind_eq_some_iff.1 h
    cases made
  all_goals
    obtain ⟨⟨acts', info'⟩, called, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    exact info_result called

theorem as_made {est : List String} {k : Nat} {q : Option Arrival} {acts after : List (Act σ)} {info : CallInfo σ}
    {applies : Option String} {owns : List (String × String)} (made : Making prm sp src f.name s dc)
    (result : info.result = s!"{pt.pos}.0 result") (args : ArgumentActs acts) (empty : dc.endsRow = true → est = [])
    (lands : dc.endsRow = true → ∃ l, Landed prm src f pt.pos s l ∧ l.next = q ∧ l.Takes rd fuel pt.pos s info after) :
    LandsAs prm sp src rd fuel f pt s (mkEdge f pt est k q acts (some { info, after, applies }) owns) := by
  intro ed mem c is
  unfold mkEdge at mem
  obtain ⟨⟨⟨pos, phase⟩, passed⟩, there, rfl⟩ := List.mem_map.1 mem
  cases is
  refine .inr (.inr ⟨dc, made, fun enters => ?_⟩)
  obtain ⟨l, landed, next, takes⟩ := lands enters
  obtain ⟨a, at_, eq⟩ := Option.map_eq_some_iff.1 (Option.mem_toList.1 there)
  refine ⟨l, landed, result, args, rfl, ⟨a, next.trans at_, ?_, ?_⟩, _, _, rfl, fun x hx => ?_, takes⟩
  · show ({ fn := pt.fn, pos := pos, phase := phase } : SourcePt) = _
    rw [eq]
  · show passed = _
    rw [eq]
  · obtain ⟨root, mem, eq⟩ := List.mem_map.1 hx
    rw [empty enters] at mem
    exact ⟨root, eq.symm, .inl mem⟩

/-! What the dispatch of the edges leaves says how the result lands. -/

theorem land_again_tested {k : String} (kind : (testKind? s).getD s.prod = k)
    (test : k = "if_stmt" ∨ k = "match_stmt") :
    Landed prm src f pt.pos s (again pt.pos) := by
  cases form : valueForm? s with
  | some v =>
    have kind : s.prod = "let_stmt" := by
      unfold valueForm? at form
      split at form
      · rename_i is
        simpa using is
      · cases form
    exact .value kind form
  | none =>
    refine .tested ?_
    unfold testKind? at kind
    rw [form] at kind
    simp only [Option.getD_none] at kind
    split at kind
    · exact .inl (by assumption)
    · exact .inr (.inr (.inl (by assumption)))
    · exact .inr (.inl (by assumption))
    · exact .inr (.inr (.inr (by assumption)))
    · have kind : s.prod = k := kind
      exact test.elim (fun is => .inl (kind.trans is)) fun is => .inr (.inl (kind.trans is))

theorem land_passed (kind : (testKind? s).getD s.prod = "let_stmt") (pass : propagated? s = some e) :
    Landed prm src f pt.pos s (again pt.pos) := by
  unfold propagated? at pass
  obtain ⟨_, right, _⟩ := Option.bind_eq_some_iff.1 pass
  exact .passed (kind_of kind (by decide) (by decide)).1 right

theorem land_returned (kind : (testKind? s).getD s.prod = "return_stmt") : Landed prm src f pt.pos s (again pt.pos) :=
  .returned (kind_of kind (by decide) (by decide)).1

theorem land_assigned (kind : (testKind? s).getD s.prod = "set_stmt") (update : updatedBy? prm src f.name s = none) :
    Landed prm src f pt.pos s (again pt.pos) :=
  .assigned (kind_of kind (by decide) (by decide)).1 update

theorem land_bound {x : Tok} {k : Tree} {rest : List Tree} (kind : (testKind? s).getD s.prod = "let_stmt")
    (kids : s.kids = k :: .leaf x :: rest)
    (found : ((s.kids.find? (·.prod == "ordinary_let_rhs")).bind fun n => n.kids.find? (·.prod == "expr")) = some e) :
    Landed prm src f pt.pos s (.bound x.text (binderName x.text pt.pos) (onward f pt.pos)) := by
  obtain ⟨_, right, _⟩ := Option.bind_eq_some_iff.1 found
  have word : boundWord s = x.text := by simp only [boundWord, kids]
  exact word ▸ Landed.bound (prm := prm) (src := src) (f := f) (pos := pt.pos)
    (kind_of kind (by decide) (by decide)).1 right

/-- Only a source body writes a tuple to separate bindings. -/
theorem enters_called (h : declaredCall? prm sp src f.name e = some dc) (body : dc.way = .body) :
    ∃ g as, callOf prm src e = some (g, as) := by
  rcases declared_cases h with ⟨g, as, _, call, _⟩ | ⟨_, _, _, _, _, _, rfl⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩
  · exact ⟨g, as, call⟩
  · cases body
  · cases body

/-- A call statement's result, released where a walk is given for it. -/
theorem land_alone {c : Tree} {rest : List Tree} {next : Option Arrival} (named : pt.fn = f.name)
    (caller : pt.caller = none) (zero : pt.phase = 0) (kind : (testKind? s).getD s.prod = "expr_stmt")
    (kids : s.kids = c :: rest) (h : declaredCall? prm sp src f.name (.node "expr" [c]) = some dc) (enters : dc.way = .body)
    (goes : next = (((callOf prm src (.node "expr" [c])).bind fun (g, _) => (prm.discarded pt g).bind fun _ =>
      (followingWith f.body pt.pos).map fun _ => ((pt.pos, discardPhase), ([] : List Passed))).orElse
        fun _ => onward f pt.pos)) :
    ∃ l, Landed prm src f pt.pos s l ∧ l.next = next ∧ ∀ info : CallInfo σ, l.Takes rd fuel pt.pos s info [] := by
  have kind := (kind_of kind (by decide) (by decide)).1
  obtain ⟨g, as, calls⟩ := enters_called h enters
  have plain : pt = { fn := f.name, pos := pt.pos } := by
    obtain ⟨_, _, _, _⟩ := pt
    dsimp only at named caller zero
    subst named caller zero
    rfl
  rw [calls] at goes
  cases walk : prm.discarded pt g with
  | none =>
    refine ⟨_, .alone kind kids calls (by rw [← plain]; exact walk), ?_, fun _ => rfl⟩
    rw [goes]
    simp only [Option.bind_some, walk, Option.bind_none]
    rfl
  | some walks =>
    refine ⟨_, .released kind kids calls (by rw [← plain]; exact walk), ?_, fun _ => rfl⟩
    rw [goes]
    simp only [Option.bind_some, walk]
    cases at_ : followingWith f.body pt.pos with
    | some _ => simp [Landing.next]
    | none => simp [Landing.next, onward, at_]

set_option maxHeartbeats 16000000 in
/-- An edge of a statement whose call enters a function of the source takes the
result, and goes on, as the statement's form has it. -/
theorem stmtEdges_lands (named : pt.fn = f.name) (caller : pt.caller = none) :
    LandsAs prm sp src rd fuel f pt s (stmtEdges prm sp src f pt s rd fuel) := by
  unfold stmtEdges
  extract_lets nm nm0 next resume edge again expr? callEdgeWith callEdge taken onEdge branches
    armPattern armSteps held armEdges returned outcome outcomeArms succeeded resultTy failure failed
    exitValue ending returning returningCall objectEdge startEdge names list listed b site discarding alone
    form i moved fields apart values
  have resultName : nm0 "result" = s!"{pt.pos}.0 result" := by
    change (toString pt.pos ++ ".0 ") ++ "result" = toString pt.pos ++ ".0 result"
    rw [String.append_assoc, show ".0 " ++ "result" = ".0 result" by decide]
  have hEdge : ∀ (k : Nat) q acts owns, LandsAs prm sp src rd fuel f pt s (edge k q acts none owns) :=
    fun _ _ _ _ => as_quiet fun ed mem => (quiet_mk ed mem).1
  have hWith : ∀ est (k : Nat) q (dc : DeclaredCall σ) after, Making prm sp src f.name s dc →
      (dc.endsRow = true → est = []) →
      (dc.endsRow = true → ∃ l, Landed prm src f pt.pos s l ∧ l.next = q ∧
        ∀ info : CallInfo σ, info.result = nm0 "result" → l.Takes rd fuel pt.pos s info after) →
      LandsAs prm sp src rd fuel f pt s (callEdgeWith est k q dc after) := by
    intro est k q dc after made empty lands
    simp only [callEdgeWith]
    split
    · rename_i given
      refine as_made made ((info_result given).trans resultName)
        (RootTypes.info_each (P := fun a => argumentAct a = true)
        (argument_walks rd fuel).atom given) empty fun enters => ?_
      obtain ⟨l, landed, next, takes⟩ := lands enters
      exact ⟨l, landed, next, takes _ (info_result given)⟩
    · exact as_nil
  have hCall : ∀ (k : Nat) q (dc : DeclaredCall σ) after, Making prm sp src f.name s dc →
      (dc.endsRow = true → ∃ l, Landed prm src f pt.pos s l ∧ l.next = q ∧
        ∀ info : CallInfo σ, info.result = nm0 "result" → l.Takes rd fuel pt.pos s info after) →
      LandsAs prm sp src rd fuel f pt s (callEdge k q dc after) :=
    fun k q dc after made => hWith [] k q dc after made (fun _ => rfl)
  have hAgain : ∀ (k : Nat) (dc : DeclaredCall σ), Making prm sp src f.name s dc →
      Landed prm src f pt.pos s (CallLanding.again pt.pos) →
      LandsAs prm sp src rd fuel f pt s (callEdge k again dc []) :=
    fun k dc made landed => hCall k _ dc _ made fun _ => ⟨_, landed, rfl, fun _ _ => rfl⟩
  have hBranches : ∀ acts c, LandsAs prm sp src rd fuel f pt s (branches acts c) := by
    intro acts c
    simp only [branches]
    exact as_append (hEdge _ _ _ _) (hEdge _ _ _ _)
  have hArms : ∀ acts after v m, LandsAs prm sp src rd fuel f pt s (armEdges acts after v m) := by
    intro acts after v m
    simp only [armEdges]
    refine as_flat ?_
    rintro ⟨⟨_, _⟩, _⟩
    exact as_quiet fun ed mem => (quiet_mk ed mem).1
  have hEnding : ∀ (k : Nat) acts, LandsAs prm sp src rd fuel f pt s (ending k acts none) := by
    intro k acts
    refine as_quiet fun ed mem => ?_
    simp only [ending] at mem
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 mem
    rfl
  have hReturning : ∀ (k : Nat) acts, LandsAs prm sp src rd fuel f pt s (returning k acts) := by
    intro k acts
    simp only [returning]
    split
    · exact hEnding _ _
    · refine as_flat ?_
      rintro ⟨_, _⟩
      exact hEdge _ _ _ _
  have hReturningCall : ∀ (k : Nat) (dc : DeclaredCall σ) after, Making prm sp src f.name s dc →
      ¬ dc.endsRow = true → LandsAs prm sp src rd fuel f pt s (returningCall k dc after) := by
    intro k dc after made none_
    simp only [returningCall]
    split
    · split
      · intro ed mem c _
        exact .inr (.inr ⟨dc, made, fun h => absurd h none_⟩)
      · exact as_nil
    · refine as_flat ?_
      rintro ⟨_, _⟩
      exact hCall _ _ _ _ made fun h => absurd h none_
  have hTransfer : ∀ {e dc} (k : Nat) after, (testKind? s).getD s.prod = "return_stmt" →
      s.kids.filter (·.prod == "expr") = [e] → declaredTail? prm sp src f e = some dc →
      LandsAs prm sp src rd fuel f pt s (returningCall k dc after) :=
    fun _ _ kind sole made _ _ _ _ => .inr (.inl ⟨(kind_of kind (by decide) (by decide)).1, _, _, sole, made⟩)
  have hObject : ∀ q e name holder after, LandsAs prm sp src rd fuel f pt s (objectEdge q e name holder after) := by
    intro q e name holder after
    simp only [objectEdge]
    split
    · split
      · refine as_quiet fun ed mem => ?_
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 mem
        exact (quiet_mk x hx).1
      · exact as_nil
    · exact as_nil
  have hStart : ∀ q e, LandsAs prm sp src rd fuel f pt s (startEdge q e) := by
    intro q e
    simp only [startEdge]
    split
    · refine as_quiet fun ed mem => ?_
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 mem
      exact (quiet_mk x hx).1
    · exact as_nil
  have hApart : ∀ es, apart = some es → LandsAs prm sp src rd fuel f pt s es := by
    intro es h
    simp only [apart] at h
    split at h
    · cases h
      repeat' first
        | exact as_nil
        | exact hEdge _ _ _ _
        | split
        | (dsimp only)
    · cases h
  have hJoins : ∀ (k : Nat) q acts call owns, pt.phase = 5 →
      LandsAs prm sp src rd fuel f pt s (edge k q acts call owns) :=
    fun _ _ _ _ _ five _ _ _ _ => .inl (.inl five)
  have hGuard : ∀ es, pt.phase = 2 → (testKind? s).getD s.prod = "atomic_stmt" →
      LandsAs prm sp src rd fuel f pt s es :=
    fun _ phase kind _ _ _ _ => .inl (.inr ⟨phase, (kind_of kind (by decide) (by decide)).1⟩)
  have assigned : ∀ {expr dc}, (testKind? s).getD s.prod = "set_stmt" →
      declaredCall? prm sp src f.name expr = some dc →
      s.kids.find? (·.prod == "expr") = some expr → Making prm sp src f.name s dc :=
    fun kind decl side => ⟨_, call_assigned kind side, decl⟩
  have hUpdate : ∀ (k : Nat) (dc : DeclaredCall σ) (param : String) (place : Tree) acts info put owns, Making prm sp src f.name s dc →
      (testKind? s).getD s.prod = "set_stmt" → updatedBy? prm src f.name s = some (param, place) →
      updateActs rd fuel dc param place nm (nm0 "result") (nm0 "call") (nm "written") = some (acts, info, put) →
      LandsAs prm sp src rd fuel f pt s (edge k resume acts (some { info, after := [put] }) owns) :=
    fun _ _ _ _ _ _ _ _ made kind update given =>
      as_made made ((update_result given).trans resultName)
        (RootTypes.update_arguments given).1 (fun _ => rfl) fun _ =>
      ⟨_, .updated (kind_of kind (by decide) (by decide)).1 update, rfl, _, _, _, _, _, _, _, given, rfl⟩
  have tupleForm : (formOf s).any (·.2 == "tuple") = true → (formOf s).map (·.2) = some "tuple" := by
    intro tuple
    cases form : formOf s with
    | none => simp [form] at tuple
    | some x =>
      rw [form] at tuple
      exact congrArg some (eq_of_beq (show (x.2 == "tuple") = true from tuple))
  have hListed : ∀ (k : Nat) (dc : DeclaredCall σ) acts,
      (testKind? s).getD s.prod = "let_stmt" → (formOf s).any (·.2 == "tuple") = true →
      ((s.kids.find? (·.prod == "call")).bind fun c => declaredCall? prm sp src f.name (.node "expr" [c])) = some dc →
      dc.way = .body → listed = some acts →
      LandsAs prm sp src rd fuel f pt s (callEdge k resume dc acts) := by
    intro k dc acts kind tuple given body is
    refine hCall _ _ _ _ (make_tuple kind tuple given).1 fun _ => ?_
    obtain ⟨c, call, decl⟩ := Option.bind_eq_some_iff.1 given
    obtain ⟨g, as, calls⟩ := enters_called decl body
    unfold listed at is
    obtain ⟨c', call', is⟩ := Option.bind_eq_some_iff.1 is
    obtain rfl := Option.some.inj (call.symm.trans call')
    obtain ⟨results, res, is⟩ := Option.bind_eq_some_iff.1 is
    simp only [listResults, calls, Option.some.injEq] at res
    subst results
    obtain ⟨_, _, is⟩ := Option.bind_eq_some_iff.1 is
    cases is
    have form := tupleForm tuple
    exact ⟨_, .tuple (kind_of kind (by decide) (by decide)).1 form call calls, rfl, fun info is =>
      ⟨nm "results", fun x => nm s!"result {x}", fun x => nm s!"version {x}", by rw [is]⟩⟩
  have hPacked : ∀ (k : Nat) (dc : DeclaredCall σ) t,
      (testKind? s).getD s.prod = "let_stmt" → (formOf s).any (·.2 == "tuple") = true →
      ((s.kids.find? (·.prod == "call")).bind fun c => declaredCall? prm sp src f.name (.node "expr" [c])) = some dc →
      dc.way = .target t → LandsAs prm sp src rd fuel f pt s (callEdge k again dc []) := by
    intro k dc t kind tuple given target
    refine hAgain k dc (make_tuple kind tuple given).1 ?_
    obtain ⟨c, call, decl⟩ := Option.bind_eq_some_iff.1 given
    have form := tupleForm tuple
    refine .packed (kind_of kind (by decide) (by decide)).1 form call ?_
    rcases declared_cases decl with ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, no, _⟩ | ⟨_, _, _, _, no, _⟩
    · cases target
    · exact no
    · exact no
  have hAlone : ∀ (dc : DeclaredCall σ) c rest,
      pt.phase = 0 → (testKind? s).getD s.prod = "expr_stmt" → s.kids = c :: rest →
      declaredCall? prm sp src f.name (.node "expr" [c]) = some dc →
      LandsAs prm sp src rd fuel f pt s (callEdge 0 (alone dc c) dc []) := by
    intro dc c rest zero kind kids given
    refine hCall _ _ _ _ (make_alone kind kids given).1 fun ends => ?_
    simp only [alone]
    cases way : dc.way with
    | body =>
      obtain ⟨l, landed, goes, takes⟩ := land_alone (rd := rd) (fuel := fuel) (f := f) (pt := pt)
        named caller zero kind kids given way rfl
      exact ⟨l, landed, goes, fun info _ => takes info⟩
    | target t =>
      have no : callOf prm src (.node "expr" [c]) = none := by
        rcases declared_cases given with ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, no, _⟩ | ⟨_, _, _, _, no, _⟩
        · cases way
        · exact no
        · exact no
      exact ⟨_, .discarded (kind_of kind (by decide) (by decide)).1 kids no, rfl, fun _ _ => rfl⟩
    | inPlace key => simp [DeclaredCall.endsRow, DeclaredCall.applies, way] at ends
  have hBound : ∀ (k : Nat) (dc : DeclaredCall σ) q x root (ver : String), Making prm sp src f.name s dc →
      (dc.endsRow = true → Landed prm src f pt.pos s (.bound x root q)) →
      LandsAs prm sp src rd fuel f pt s (callEdge k q dc [Act.declare x root (nm0 "result") ver]) :=
    fun _ _ _ _ _ ver made landed => hCall _ _ _ _ made fun enters =>
      ⟨_, landed enters, rfl, fun info is => ⟨ver, by rw [is]⟩⟩
  clear_value callEdgeWith callEdge onEdge branches armEdges ending returning returningCall objectEdge
    startEdge edge apart site listed discarding alone
  by_cases leaving : leavePhase 0 ≤ pt.phase
  · rw [ite_eq_left leaving]
    exact hEdge _ _ _ _
  rw [ite_eq_right leaving]
  clear leaving
  split
  all_goals
    with_reducible repeat' first
      | exact hGuard _ (by assumption) (by assumption)
      | exact as_nil
      | exact hEdge _ _ _ _
      | exact hBranches _ _
      | exact hArms _ _ _ _
      | exact hEnding _ _
      | exact hReturning _ _
      | exact hObject _ _ _ _ _
      | exact hStart _ _
      | exact hApart _ rfl
      | exact hApart _ (by assumption)
      | exact hJoins _ _ _ _ _ (by assumption)
      | exact hListed _ _ _ (by assumption) (by assumption) (by assumption) (by assumption) rfl
      | exact hPacked _ _ _ (by assumption) (by assumption) (by assumption) (by assumption)
      | exact hUpdate _ _ _ _ _ _ _ _ (assigned (by assumption) (by assumption)
          (by first | assumption | with_unfolding_all assumption)) (by assumption) (by assumption) (by assumption)
      | exact hAgain _ _ (made_here (by call_placed)) (by first
          | exact land_passed (by assumption) (by assumption)
          | exact land_returned (by assumption)
          | exact land_assigned (by assumption) (by assumption)
          | exact land_again_tested (by assumption) (by decide))
      | exact hTransfer _ _ (by assumption) (by assumption) (by assumption)
      | exact hReturningCall _ _ _ (made_here (by call_placed)) (by assumption)
      | exact hCall _ _ _ _ (made_here (by call_placed)) fun h => absurd h (by assumption)
      | exact hWith _ _ _ _ _ (made_here (by call_placed)) (fun h => absurd h (by assumption)) fun h => absurd h (by assumption)
      | (refine hBound _ _ _ _ _ _ (made_here (by call_placed)) fun enters => ?_
         rw [ite_eq_left enters]
         with_unfolding_all first
           | exact land_bound (by assumption) (by assumption) (by assumption)
           | exact .given (kind_of (by assumption) (by decide) (by decide)).1 (by assumption))
      | exact hAlone _ _ _ (by assumption) (by assumption) (by assumption) (by assumption)
      | (refine as_append ?_ ?_)
      | (refine as_flat ?_
         rintro ⟨⟨_, _⟩, _⟩)
      | split
      | (dsimp only)

/-- No binding ends between the call of a guard and the test of its result. -/
theorem guard_leaves {t : Tree} {pos : SPos} (stands : stmtAt f.body pos = some t) (kind : t.stmt.prod = "atomic_stmt") :
    leavingRootsBy posInfo f pos 2 pos 3 [] = [] := by
  obtain ⟨i, info, st⟩ : ∃ i, posInfo f pos = some i ∧ i.stmt = t.stmt := by
    unfold posInfo
    rw [stands]
    exact ⟨_, rfl, rfl⟩
  have value : valueForm? i.stmt = none := by simp [valueForm?, st, kind]
  have give : i.stmt.prod ≠ "give_stmt" := by
    rw [st, kind]
    decide
  have two : pointScopeBy posInfo f pos 2 = i.header := by simp [pointScopeBy, info, leavePhase]
  have three : pointScopeBy posInfo f pos 3 = i.header := by simp [pointScopeBy, info, leavePhase]
  simp [leavingRootsBy, info, two, three, value, give, leavePhase]

/-- The edge of a guard's call keeps the result in the statement's slot, goes to
the point that tests it, and ends no binding. -/
theorem stmtEdges_guarded {t : Tree} (stands : stmtAt f.body pt.pos = some t) (at_ : AtGuard pt t.stmt) {ed : SymEdge σ}
    (mem : ed ∈ stmtEdges prm sp src f pt t.stmt rd fuel) {c : SymCall σ} (called : ed.call = some c) :
    ∃ g dc, guardCall? prm src f.name t.stmt = some g ∧ declaredCall? prm sp src f.name g = some dc ∧
      ReadBy prm src f.name (guardCallReads (prm.storage src) sp f pt.pos t.stmt rd) fuel (guardTest g) dc ed.acts c.info ∧
      EdgeLands (guardCallReads (prm.storage src) sp f pt.pos t.stmt rd) fuel f { pt with phase := 0 } (guardTest g) (guardLanding pt.pos) ed c := by
  obtain ⟨phase, is⟩ := at_
  have phase : pt.phase = 2 := phase
  have test : testKind? t.stmt = none := by simp [testKind?, valueForm?, is]
  have resultName : (toString pt.pos ++ ".0 " ++ "result" : String) = s!"{pt.pos}.0 result" := by
    change (toString pt.pos ++ ".0 ") ++ "result" = toString pt.pos ++ ".0 result"
    rw [String.append_assoc, show ".0 " ++ "result" = ".0 result" by decide]
  simp only [stmtEdges, phase, early2, test, is, Option.getD_none, ↓reduceIte] at mem
  split at mem
  · rename_i dc bound
    obtain ⟨g, call, declared⟩ := Option.bind_eq_some_iff.1 bound
    split at mem
    · rename_i acts info read
      unfold mkEdge at mem
      obtain ⟨⟨⟨_, _⟩, _⟩, there, rfl⟩ := List.mem_map.1 mem
      cases called
      obtain ⟨a, at_, eq⟩ := Option.map_eq_some_iff.1 (Option.mem_toList.1 there)
      obtain rfl := Option.some.inj at_
      rw [Formed.stays_here stands] at eq
      cases eq
      refine ⟨g, dc, call, declared, .inl ⟨fun is => absurd is (by decide), _, _, _, read⟩,
        (info_result read).trans resultName,
        RootTypes.info_each (P := fun a => argumentAct a = true) (argument_walks _ fuel).atom read, rfl,
        ⟨_, rfl, ?_, ?_⟩, [], _, rfl, fun x hx => ?_, rfl⟩
      · show _ = pointOf pt.fn (throughCompletion f.body pt.pos 0 ((pt.pos, 3), []))
        rw [Formed.stays_here stands]
      · show _ = (throughCompletion f.body pt.pos 0 ((pt.pos, 3), [])).2
        rw [Formed.stays_here stands]
      · obtain ⟨root, mem, _⟩ := List.mem_map.1 hx
        rw [phase, guard_leaves stands is] at mem
        cases mem
    · cases mem
  · cases mem

end Edge

end Kernel.DescribeProof.CallLanding
