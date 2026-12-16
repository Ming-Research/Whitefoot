import Whitefoot.SourceSites
import Whitefoot.OwnProofs.Store

/-!
# Controls of source rows and overlap sites

The two premises of part L12 that concern the whole code quantify over
stores a walk from the entry need never see. We prove them on the rows.
Every argument a starting row passes is a value [WAIT-3]. The only rows
that give overlap sites are the rows of `siteMembers`, which list no cells.
This also settles the premise about the cells at each machine of a run.

An ordinary call or an overlap member can still take a reference. Only the
starting row checks the result of `withArgs` for references.
-/

namespace Kernel

variable {P : Type}

/-! ## Evaluating operands and writing bindings

These builders pass on any property of the controls their continuations
can finish with, for every result of a read or consumption. -/

namespace RowFinishes

variable {Q : Control P → Prop} {prm : Params} {src : Source} {act : ActId}
  {scope : List (String × String)} {fuel : Nat}

theorem of_writeAll {writes : List (Place × Held)} {next : Row P} (h : RowFinishes Q next) :
    RowFinishes Q (writeAll writes next) := by
  induction writes with
  | nil => exact h
  | cons w _ ih =>
    obtain ⟨p, v⟩ := w
    exact .write p v _ ih

theorem of_fromResult {r : Except String Owned} {k : Held → Row P}
    (hk : ∀ h, RowFinishes Q (k h)) : RowFinishes Q (fromResult r k) := by
  cases r with
  | ok v => exact hk (.owned v)
  | error why => exact .outside why

/-- An atom may use a place, and a step of the place may use an atom.
All three calls decrease the same fuel. -/
private theorem operands (prm : Params) (src : Source) (act : ActId)
    (scope : List (String × String)) (fuel : Nat) :
    (∀ n (k : Held → Row P), (∀ h, RowFinishes Q (k h)) →
      RowFinishes Q (withAtom prm src act scope fuel n k)) ∧
    (∀ n (k : Place → Row P), (∀ q, RowFinishes Q (k q)) →
      RowFinishes Q (withPlace prm src act scope fuel n k)) ∧
    (∀ p ss (k : Place → Row P), (∀ q, RowFinishes Q (k q)) →
      RowFinishes Q (withSteps prm src act scope fuel p ss k)) := by
  induction fuel with
  | zero =>
    exact ⟨fun _ _ _ => .outside _, fun _ _ _ => .outside _, fun _ _ _ _ => .outside _⟩
  | succ fuel ih =>
    obtain ⟨atom, place, steps⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · intro n k hk
      rw [withAtom]
      split
      · split <;> first | exact hk _ | exact .outside _
      · exact place _ _ fun q => .consume q _ hk
      · exact place _ _ fun q => hk (.ref q)
      · exact place _ _ fun q => .read q _ hk
      · exact .outside _
    · intro n k hk
      rw [withPlace]
      split
      · split <;> first | exact steps _ _ _ hk | exact .outside _
      · exact .outside _
    · intro p ss k hk
      cases ss with
      | nil => exact hk p
      | cons s rest =>
        rw [withSteps]
        repeat' first
          | exact .outside _
          | exact steps _ _ _ hk
          | (refine .read _ _ ?_; intro)
          | (refine atom _ _ ?_; intro)
          | split

theorem of_withAtom {n : Tree} {k : Held → Row P} (hk : ∀ h, RowFinishes Q (k h)) :
    RowFinishes Q (withAtom prm src act scope fuel n k) :=
  (operands (Q := Q) prm src act scope fuel).1 n k hk

theorem of_withPlace {n : Tree} {k : Place → Row P} (hk : ∀ q, RowFinishes Q (k q)) :
    RowFinishes Q (withPlace prm src act scope fuel n k) :=
  (operands (Q := Q) prm src act scope fuel).2.1 n k hk

theorem of_withSteps {p : Place} {ss : List Tree} {k : Place → Row P} (hk : ∀ q, RowFinishes Q (k q)) :
    RowFinishes Q (withSteps prm src act scope fuel p ss k) :=
  (operands (Q := Q) prm src act scope fuel).2.2 p ss k hk

theorem of_withAtoms {ns : List Tree} {k : List Held → Row P} (hk : ∀ hs, RowFinishes Q (k hs)) :
    RowFinishes Q (withAtoms prm src act scope fuel ns k) := by
  induction ns generalizing k with
  | nil => exact hk []
  | cons n ns ih =>
    rw [withAtoms]
    apply of_withAtom
    intro
    apply ih
    exact fun _ => hk _

theorem of_withArgs {args : List (String × Tree)} {k : List (String × Held) → Row P}
    (hk : ∀ hs, RowFinishes Q (k hs)) : RowFinishes Q (withArgs prm src act scope fuel args k) := by
  unfold withArgs
  exact of_withAtoms fun _ => hk _

theorem of_withExpr {e : Tree} {k : Held → Row P} (hk : ∀ h, RowFinishes Q (k h)) :
    RowFinishes Q (withExpr prm src act scope fuel e k) := by
  simp only [withExpr]
  repeat' first
    | exact .outside _
    | exact hk _
    | exact of_withAtom hk
    | exact of_fromResult hk
    | exact .consume _ _ fun _ => .consume _ _ fun _ => .write _ _ _ (.write _ _ _ (hk _))
    | (apply of_withAtoms; intro)
    | split

theorem of_withExprs {es : List Tree} {k : List Held → Row P} (hk : ∀ hs, RowFinishes Q (k hs)) :
    RowFinishes Q (withExprs prm src act scope fuel es k) := by
  induction es generalizing k with
  | nil => exact hk []
  | cons e es ih =>
    rw [withExprs]
    apply of_withExpr
    intro
    apply ih
    exact fun _ => hk _

/-- The forwarding construct's dispatch (`propagateCont`, [ERR-3]) passes on
what its two continuations finish with. -/
theorem of_propagateCont {outcome : Owned → Except String (Bool × Owned)} {onOk : Owned → Row P}
    {onErr : Held → Row P} (hok : ∀ x, RowFinishes Q (onOk x)) (herr : ∀ h, RowFinishes Q (onErr h))
    (h : Held) : RowFinishes Q (propagateCont outcome onOk onErr h) := by
  cases h with
  | owned v =>
    simp only [propagateCont]
    split <;> first | exact hok _ | exact herr _ | exact .outside _
  | ref _ => exact .outside _
  | range _ _ => exact .outside _

theorem of_edge {mk : SourcePt → List Passed → P} {info : PosLookup} {f : SourceFn}
    {pos : SPos} {ph : Nat} {target : Option Arrival}
    (go : ∀ n, Q (.goto n))
    (leave : ∀ ends pt gone n, Q (.scopeExit ends (prm.release pt act gone) n)) :
    RowFinishes Q (edge mk prm info f act pos ph target) := by
  unfold edge
  repeat' first
    | exact .outside _
    | exact .finish _ (go _)
    | exact .finish _ (leave _ _ _ _)
    | dsimp only
    | split

end RowFinishes

/-! ## The construct table and the site rows -/

/-- What a source row guarantees at a start and at an overlap site. -/
def Control.Plain : Control P → Prop
  | .start _ args _ _ => ∀ a ∈ args, ∃ v, a.2 = .owned v
  | .overlap _ cells _ => cells = []
  | _ => True

private theorem ownedAll_some {args : List (String × Held)} {vs : List Owned}
    (ok : ownedAll (args.map (·.2)) = some vs) : ∀ a ∈ args, ∃ v, a.2 = .owned v := by
  induction args generalizing vs with
  | nil => simp
  | cons a args ih =>
    obtain ⟨name, h⟩ := a
    cases h with
    | ref _ | range _ _ => cases ok
    | owned v =>
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact ⟨v, rfl⟩
      · cases ht : ownedAll (args.map (·.2)) with
        | none => simp [ownedAll, ht] at ok
        | some vs' => exact ih ht a ha

/-- Besides the start and overlap properties, record where each function
carried by a control came from, before considering any particular program. -/
def Control.FromSource (prm : Params) (src : Source) (info : PosLookup)
    (pt : SourcePt) (act : ActId) : Control P → Prop
  | .atomicBegin _ h _ => h = atomicHeaderBy info prm src pt act
  | .create k w _ _ _ => ∃ path, prm.callee src path = .object (.create k w)
  | .scopeExit _ rel _ => ∃ q gone, rel = prm.release q act gone
  | .tail _ _ _ => False
  | ctl => ctl.Plain

private theorem header_eq {info : PosLookup} {prm : Params} {src : Source} {pt : SourcePt}
    {f : SourceFn} {pi : PosInfo} {x : String} {target : Tree} {ro : Bool} {act : ActId}
    (fn : src.fn? pt.fn = some f) (pos : info f pt.pos = some pi)
    (targets : atomicTargets pi.stmt = [(x, target)]) (access : prm.readOnlyTarget src pt 0 = some ro) :
    atomicHeader prm src pt act pi x ro = atomicHeaderBy info prm src pt act := by
  simp only [atomicHeaderBy, fn, pos, targets, access]

private theorem creation_source {prm : Params} {src : Source} {e : Tree} {k : ObjKind}
    {w : Owned → List ObjId} {args : List Tree}
    (ho : objectOf prm src e = some (.create k w, args)) :
    ∃ path, prm.callee src path = .object (.create k w) := by
  unfold objectOf resolveCall at ho
  repeat' split at ho
  all_goals first
    | (cases ho; done)
    | (cases ho
       rename_i he
       split at he
       · exact ⟨_, he⟩
       · cases he)

set_option maxHeartbeats 4000000 in
theorem sourceRowWith_fromSource (mk : SourcePt → List Passed → P) (prm : Params) (src : Source)
    (info : PosLookup) (pt : SourcePt) (act : ActId) :
    RowFinishes (Control.FromSource prm src info pt act) (sourceRowWith mk prm src info pt act) := by
  simp only [sourceRowWith]
  -- Follow just the row constructors, leaving the data they carry alone.
  -- At a start, splitting the test of ownedAll gives its success equation.
  -- A value initializer chooses a continuation by an if. Reduce the
  -- selected function at the value read before splitting its match.
  -- The forwarding construct dispatches by `propagateCont`, which passes on
  -- what its success and failure continuations finish with.
  repeat' first
    | exact .outside _
    | exact .finish _ True.intro
    | (apply RowFinishes.finish; apply ownedAll_some; assumption)
    | exact RowFinishes.of_edge (fun _ => True.intro) (fun _ q gone _ => ⟨q, gone, rfl⟩)
    | (apply RowFinishes.finish; exact Exists.intro _ (Exists.intro _ rfl))
    | (apply RowFinishes.finish; apply header_eq <;> assumption)
    | (apply RowFinishes.finish; apply creation_source <;> assumption)
    | (apply RowFinishes.of_propagateCont <;> intro)
    | apply RowFinishes.of_writeAll
    | apply RowFinishes.write
    | (apply RowFinishes.consume; intro)
    | (apply RowFinishes.read; intro)
    | (apply RowFinishes.of_withArgs; intro)
    | (apply RowFinishes.of_withPlace; intro)
    | (apply RowFinishes.of_withAtom; intro)
    | (apply RowFinishes.of_withExpr; intro)
    | (apply RowFinishes.of_withExprs; intro)
    | dsimp only
    | split

/-- The construct rows can start a call only through the check in
`startTo`. They produce no overlap control. This holds for any choice of
point representation and position lookup. -/
theorem sourceRowWith_finishes (mk : SourcePt → List Passed → P) (prm : Params) (src : Source)
    (info : PosLookup) (pt : SourcePt) (act : ActId) :
    RowFinishes Control.Plain (sourceRowWith mk prm src info pt act) := by
  apply (sourceRowWith_fromSource mk prm src info pt act).mono
  intro ctl h
  cases ctl <;> first | exact h | exact True.intro

theorem siteMembers_finishes (prm : Params) (src : Source) (f : SourceFn) (act : ActId)
    (next : Option SourcePt) (ps : List SPos) (ms : List (SourcePt × List (String × Held))) :
    RowFinishes Control.Plain (siteMembers prm src f act next ps ms) := by
  induction ps generalizing ms with
  | nil =>
    cases next with
    | none => exact .outside _
    | some n => exact .finish (.overlap ms.reverse [] n) rfl
  | cons p ps ih =>
    rw [siteMembers]
    repeat' first
      | exact .outside _
      | exact RowFinishes.of_withArgs fun _ => ih _
      | split

theorem siteRow_finishes (prm : Params) (src : Source) (s : Site) (act : ActId) :
    RowFinishes Control.Plain (siteRow prm src s act) := by
  unfold siteRow
  split
  · exact siteMembers_finishes _ _ _ _ _ _ _
  · exact .outside _

theorem SiteCode.rowAt_finishes (c : SiteCode) (pt : SourcePt) (act : ActId) :
    RowFinishes Control.Plain (Code.rowAt c pt act) := by
  change RowFinishes Control.Plain (c.rowAt pt act)
  unfold SiteCode.rowAt
  split
  · exact siteRow_finishes _ _ _ _
  · unfold sourceRowOf
    exact sourceRowWith_finishes _ _ _ _ _ _

/-! ## Part L12's premises -/

theorem siteCode_startArgsAreValues (c : SiteCode) : StartArgsAreValues c := by
  intro pt act r s s' accs entry args dest next h
  exact own_execRow_finishes r (c.rowAt_finishes pt act) h

theorem siteCode_cellsAccumulate (c : SiteCode) (T : Place → Owned → Prop) : CellsAccumulate c T := by
  intro env m m₀ m₁ m₂ st st₁ f g callers rest s' accs members cells next k i cl w₁ w₂ store₁ store₂
    _ _ _ _ _ hrow _ _ _ _ _ _ _ hcell
  have empty : cells = [] := own_execRow_finishes st.reach (c.rowAt_finishes f.point f.act) hrow
  simp [empty] at hcell

theorem siteCode_cellsLawfulIn (c : SiteCode) (T : Place → Owned → Prop) (env : Env)
    (m : Machine SourcePt) : CellsLawfulIn c T env m := by
  intro m₀ st f callers s' accs members cells next cl _ _ _ _ _ hrow hcell
  have empty : cells = [] := own_execRow_finishes st.reach (c.rowAt_finishes f.point f.act) hrow
  simp [empty] at hcell

end Kernel
