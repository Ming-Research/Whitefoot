module

public import Whitefoot.RowActsStatements.Forms

/-!
# What a call leaves in the slots of a returned list (#2192)

A return of several values, one of which calls or makes an object, stores each
value in a slot of its own (`listSlot`) before it packs them. Where the call of
an item enters no body, being an operation's or the host's, the parts that
prove those calls give what it wrote. The group of returns takes that as
`ListCallsFill`. It speaks of one row and of the arrival after it, and of no
edge, so its proof takes no result of the group.
-/

@[expose] public section


namespace Kernel

/-- An activation arrives at the stage after item `i` of a returned list, and
the item is a call that entered no body. Each slot before that item's holds
what it held where the row began, and the item's holds a value of the item's
type. -/
def ListCallFills (R : Reader) (src : SourceProgram) (_ : Env) (_ : EntryStart)
    (m : Machine SourcePt) (prior : List (Machine SourcePt)) : Prop :=
  ∀ s f, Ready m s f → Reader.Arrives (m :: prior) s f →
    ∀ made earlier g strand store events c,
      CallRow R src prior s f.readAct made earlier g strand store events c →
      (∀ entry given dests resume, c ≠ .call entry given dests resume) →
      ∀ fn s0 es i second e, (R.source src).fn? g.point.fn = some fn → stmtAt fn.body g.point.pos = some s0 →
        listStage? (R.params src) (R.source src) g.point.fn s0.stmt g.point.phase = some (es, i, second) →
        es[i]? = some e →
        (declaredCall? (R.params src) (R.stateParams src) (R.source src) fn.name e).isSome = true →
        f.point = { g.point with phase := afterListed es.length i } →
        (∀ j, j < i → m.store.get? (listSlot f.readAct j) = made.store.get? (listSlot f.readAct j)) ∧
          ∃ h, m.store.get? (listSlot f.readAct i) = some h ∧
            ∀ t, (R.stateParams src).exprTy fn g.point.pos e = some t → typedHeld (R.setting src) h t = true

/-- The calls among the items of a returned list that enter no body fill their
slots. It takes what the group of returns takes (`GroupReachesEdges`). -/
def ListCallsFill : Prop :=
  StepStaysCovered → AcceptedCodeFormed → SourceRootsTyped → EveryDescribed KeepsWays → ReferencesSelect →
    ReferentsTyped → ReferentsLedAlike → EveryDescribed KeepsRootKeys → EveryDescribed WritesTake →
      ExpressionsTakeActs → OthersAndAtomic →
      EveryDescribed ListCallFills

end Kernel
