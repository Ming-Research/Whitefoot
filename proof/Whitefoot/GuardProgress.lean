module

public import Whitefoot.ExpressionProgress
public import Whitefoot.MachineKeyProof

/-! # The test of every atomic header a source row can begin -/

@[expose] public section


namespace Kernel.RowProgress
variable {T : Type} [Journal T] {tc : TypeCells T} {x : SourceTypes T} {code : SiteCode}
  {pt : SourcePt} {act : ActId} {tape : Tape T}

theorem checked {A : Type} {w : Walk T A} (ok : Walk.sound w tape = true)
    (last : Journal.sites T = Walk.sites w tape) :
    Check w {rest := tape} (fun _ => Listed) := by
  unfold Walk.sound Walk.run at ok
  unfold Check
  cases e : (ExceptT.run w).run {rest := tape} with
  | mk res st =>
    unfold Walk.sites at last
    rw [e] at ok last
    have l : Listed st := by unfold Listed; rw [last]; exact List.prefix_refl _
    cases res with
    | ok => exact l
    | error why => cases why <;> first | exact ⟨rfl,l⟩ | cases ok

def guardResult : Held → Row Bool
  | .owned (.agg false 1 .nil) => .finish (.goto true)
  | .owned (.agg false 0 .nil) => .finish (.goto false)
  | _ => .outside "a guard that is no Bool"

variable [DecidableEq T] {R : WalkState T → List Held → Test → Prop}
abbrev Tests (R : WalkState T → List Held → Test → Prop) (t : WalkState T) (used : List Held) (k : Unit → Row Bool) :=
  R t used (rowTest (k ()))

theorem guardExpr {prm : RowParams} {src : Source}
    (sound : x.Sound tc prm src) (law : RowTypeTables x tc prm src)
    (scope : List (String × String)) (fuel : Nat) (g : Tree)
    (ok : Check (do
        let κ ← Walk.expr x tc prm src scope .start fuel g
        if κ = .value x.truth then pure () else Walk.outside "a guard that is no Bool")
        {rest := tape} (fun _ => Listed))
    (r : Rules tc act (Tests R)) (result : ∀ s used b, R s used (.result b)) :
    R {rest := tape} [] (rowTest (withExpr prm src act scope fuel g guardResult)) := by
  rw [bind] at ok
  refine expr r sound law Knows.start scope fuel g (bounded (fun _ _ h => h) (by intro; growWalk)) ok
    (fun v _ => guardResult v) ?_ [] rfl
  intro a t good v fit used _
  split at good
  · subst a
    obtain ⟨v,rfl,f⟩ := Kind.admits_value fit
    rcases sound.truth v f with rfl | rfl <;> exact result _ _ _
  · exact absurd (by decide +kernel) ((outside ..).mp good).1

theorem header (sound : x.Sound tc code.base.params code.base.source)
    (law : RowTypeTables x tc code.base.params code.base.source)
    (ok : (headerWalk x tc code pt).sound tape = true)
    (last : Journal.sites T = Walk.sites (headerWalk x tc code pt) tape)
    (r : Rules tc act (Tests R)) (result : ∀ s used b, R s used (.result b)) (seen : List Held) :
    R {rest := tape} [] ((atomicHeaderAt code.base.params code.base.source pt act).test seen) := by
  have h := checked ok last
  unfold atomicHeaderAt atomicHeaderBy
  simp only [headerWalk] at h
  split <;> try exact result _ _ _
  split <;> try exact result _ _ _
  split <;> try exact result _ _ _
  simp only [*, Option.bind_some, atomicHeader] at h ⊢
  split <;> try exact result _ _ _
  simp only [*] at h
  exact guardExpr sound law _ _ _ h r result

omit [Journal T] in
/-- Marking affects displaced assignments only. -/
private theorem marked (c : SiteCode) (a : ActId) (sc : List (String × String)) (fuel : Nat) :
    @withAtom Bool c.marking.base.params c.base.source a sc fuel = @withAtom Bool c.base.params c.base.source a sc fuel ∧
    @withRunOf Bool c.marking.base.params c.base.source a sc fuel = @withRunOf Bool c.base.params c.base.source a sc fuel ∧
    @withPlace Bool c.marking.base.params c.base.source a sc fuel = @withPlace Bool c.base.params c.base.source a sc fuel ∧
    @withSteps Bool c.marking.base.params c.base.source a sc fuel = @withSteps Bool c.base.params c.base.source a sc fuel ∧
    @withRangeStep Bool c.marking.base.params c.base.source a sc fuel = @withRangeStep Bool c.base.params c.base.source a sc fuel ∧
    @withElement Bool c.marking.base.params c.base.source a sc fuel = @withElement Bool c.base.params c.base.source a sc fuel := by
  induction fuel with
  | zero =>
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> funext <;> rfl
  | succ fuel ih =>
    obtain ⟨ha,hb,hc,hd,he,hf⟩ := ih
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · funext
      simp only [withAtom, ha,hb,hc] <;> rfl
    · funext
      simp only [withRunOf, ha,hc] <;> rfl
    · funext
      simp only [withPlace, hd] <;> rfl
    · funext p ss k; cases ss <;> simp only [withSteps, ha,hd,he,hf] <;> rfl
    · funext
      simp only [withRangeStep, ha,hf] <;> rfl
    · funext p ss k; cases ss <;> simp only [withElement, ha,hd] <;> rfl

private theorem markedExpr (c : SiteCode) (a : ActId) (sc : List (String × String)) (fuel : Nat) :
    @withExpr Bool c.marking.base.params c.base.source a sc fuel =
    @withExpr Bool c.base.params c.base.source a sc fuel := by
  have ha := (marked c a sc fuel).1
  have many : @withAtoms Bool c.marking.base.params c.base.source a sc fuel =
      @withAtoms Bool c.base.params c.base.source a sc fuel := by
    funext args k
    induction args generalizing k with
    | nil => rfl
    | cons _ _ ih => simp only [withAtoms,ha,ih]
  funext e k
  simp only [withExpr,ha,many]
  rfl

theorem guard (sound : x.Sound tc code.base.params code.base.source)
    (law : RowTypeTables x tc code.base.params code.base.source)
    (ok : (headerWalk x tc code pt).sound tape = true)
    (last : Journal.sites T = Walk.sites (headerWalk x tc code pt) tape)
    (r : Rules tc act (Tests R)) (result : ∀ s used b, R s used (.result b)) (seen : List Held) {o : ObjId} {hdr : Atomic} {n : SourcePt}
    (memberTest : ∀ (w : MemberAt) a test, R {rest := tape} [] test → R {rest := tape} [] (w.test a test))
    (may : (code.rowAt pt act).MayFinish (.atomicBegin o hdr n)) :
    R {rest := tape} [] (hdr.test seen) := by
  have same : hdr = {code.headerAt pt act with beside := hdr.beside} := may _ (code.givesHeaders pt act)
  have unmarked := header (act := act) sound law ok last r result seen
  rw [same]
  unfold SiteCode.headerAt
  split
  · rename_i w _
    apply memberTest
    change R {rest := tape} [] ((atomicHeaderAt code.marking.base.params code.base.source {pt with caller := none} act).test seen)
    have unmarked := header (act := act) (pt := {pt with caller := none}) sound law ok last r result seen
    suffices eq : (atomicHeaderAt code.marking.base.params code.base.source {pt with caller := none} act).test seen =
        (atomicHeaderAt code.base.params code.base.source {pt with caller := none} act).test seen by
      rw [eq]; exact unmarked
    unfold atomicHeaderAt atomicHeaderBy
    simp only
    have choice : atomicChoice code.marking.base.params code.base.source = atomicChoice code.base.params code.base.source := by
      funext p n
      match n with
      | 0 | 1 | _ + 2 => simp only [atomicChoice] <;> rfl
    rw [choice]
    split <;> try rfl
    split <;> try rfl
    split <;> try rfl
    simp only [atomicHeader,markedExpr]
  · exact unmarked

end Kernel.RowProgress
