module

public import Whitefoot.DescribeProof.CalleeEnds.JoinedEntry
public import Whitefoot.DescribeProof.CalleeEnds.JoinedArguments
public import Whitefoot.DescribeProof.CalleeEnds.Body

/-!
# Guarantees at a join (#2189)

The child's entry uses the launch declaration. Its result is read at
the join, whose declaration names the same function. Only the constants
need comparison across the intervening steps since all arguments are values.
-/

@[expose] public section


namespace Kernel.DescribeProof.CalleeEnds

open EntryRows ClauseReads

theorem joined_gives (joins : JoinsReachTheirStarts) (returned : ReturnedReferencesValid)
    (supplied : SuppliedReturnsReadThere)
    (entered : BeforeReads fun R src env start m _ => SuppliedEntered (R := R) src env start m)
    (closed : OfEntries ClosedStateHolds) (inPlace : OfCalls BodilessCallDescribed) :
    OfCalls fun R src _ _ m prior => JoinGives R src m prior := by
  intro writes covered formed typed others rows ways references reads R w permits src env start received pr free m prior so
    s caller readyCaller arrives made earlier g strand store events dest next row
    q before info after st inputs a1 args at_ a2 params result atEnd t under n later h rs kept
  have ret : FrameReturns R src prior t under n later h rs atEnd := kept.ends
  obtain ⟨launch, previous, parent, passed, acts, original, started, ⟨first, birth, absent, present⟩, reach,
      callee, values, _⟩ :=
    joins covered formed typed others rows ways references reads R w permits src env start received pr free m prior so
      s caller readyCaller arrives made earlier g strand store events dest next row q before info after at_.into
      t under n later h rs atEnd kept.child ret kept.alone kept.into
  have atMade := soFar_before so row.before
  have atFirst := soFar_before so (birth.trans row.before)
  have atLaunch := soFar_before atFirst (List.suffix_refl _)
  have atLast := soFar_before so ret.before
  obtain ⟨sub, f, parentStrand, initialStore, emitted, ctl, base, priorValues, a0, sent, ready, same, fresh, bound,
      handed⟩ := joined_entry pr free covered so ret kept.alone row.before started birth absent present
    (rows covered formed typed others R w permits src env start received pr free launch previous atLaunch).calls
  obtain ⟨v₀, hv₀, cov₀⟩ := handed.covers
  obtain ⟨actual, given, listed⟩ := handed.arguments hv₀ cov₀
  have names := launch_names pr.accepts pr.reads pr.laws started given listed
  obtain ⟨⟨v, hv, argsAt⟩, mem, plain, agree⟩ := joined_arguments covered pr.accepts pr.reads pr.laws pr.sound
    (atMade.calls made List.mem_cons_self) row at_ kept.given started reach values names
  have formedCall := continuation_formed (formed R src pr.accepts pr.reads) at_.into at_.state
  have initial := argument_constants pr.reads (newest_reached atFirst.execution) (newest_reached atMade.execution)
    at_.taken hv
  by_cases inside : R.InSource src f.point
  · obtain ⟨fn, point, source⟩ := handed.source pr.declarations inside
    obtain ⟨sig, entrySig, _⟩ := pr.reads.entry fn source.mem
    obtain ⟨name, inFn, initialEntry⟩ := source_entry pr free covered so ret sub ready same fresh source.mem point
    obtain ⟨ordinary, own, ends⟩ := source_end pr free so ret inFn
      (rows covered formed typed others R w permits src env start received pr free n later atLast).toFormsTake
      (inPlace writes covered formed typed others rows ways references reads R w permits src env start received
        pr free n later atLast).1
    rw [same] at bound
    exact source_result covered pr.accepts pr.reads pr.laws pr.counted
      (returned covered formed typed others rows ways references R w permits src env start received pr free m prior so)
      ret ordinary source.mem name entrySig at_.into (callee.symm.trans source.callee) formedCall argsAt kept.named
      kept.returned kept.atEntry mem bound (newest_reached atFirst.execution) initialEntry own ends
      (fun e he _ ref => False.elim (plain e he ref)) (counts_of_plain argsAt plain) initial kept.same.2.2.2 (fun e he => agree e he _ _)
      (fun e he ref => False.elim (plain e he ref)) kept.reads
  have gives := rowsPassArguments covered formed typed others rows R w permits src env start received pr free launch
    previous atLaunch (atFirst.before _ (List.suffix_refl _)) s parent parentStrand handed.ready handed.found base acts
    original priorValues handed.state handed.owed handed.traced initialStore emitted ctl f.point passed handed.ran
    handed.enters a0 sent handed.taken
  obtain ⟨offset, target, top, sig, ty, written, found, _, name, signed, _, began⟩ :=
    supplied_entry pr free atFirst.execution
      (references covered formed ways R w permits src env start received pr free launch previous atLaunch)
      (entryArgumentsApart rowsPassArguments covered formed typed others rows ways references R w permits src env start
        received pr free first (launch :: previous) atFirst) bound handed gives ready fresh inside
  have run := library_end pr free covered so ret sub ready same fresh inside began
  rw [callee] at run name
  obtain ⟨sig', ty', written', d, decl, declared, agrees⟩ := pr.declarations _ _ _ found
  rw [name] at decl declared
  cases decl.symm.trans run.declared
  obtain ⟨d', actualDecl, contract, ctx, resultTy⟩ := continuation_declared pr.reads at_.into
  cases Option.some.inj (actualDecl.symm.trans declared)
  have signature : EntryFrame.Entered sig info := by
    refine ⟨agrees.formed, ?_, ?_, ?_, fun x c hx => ?_⟩
    · rw [ctx, agrees.types]
    · rw [contract, agrees.contract]
      rfl
    · rw [contract, agrees.contract]
      rfl
    · rw [ctx]
      exact (agrees.context _).1 hx
  have own := Others.read_ready (pr.lands free atFirst.execution) ready
  have arrived := joined_arrived (s := t) bound own signature (fun p hp => (signed.plain p hp).1) argsAt mem plain
  have ending := argument_constants pr.reads (newest_reached atLast.execution) (newest_reached atMade.execution)
    at_.taken hv
  have valid := (supplied rowsPassArguments entryArgumentsApart (fun _ _ => entered) covered formed typed others rows
    ways references R w permits src env start received pr free m prior so).2
  exact library_result pr.base pr.laws pr.reads valid
    (closed covered formed typed others rows ways references reads R w permits src env start received pr free m prior so)
    ret agrees contract ctx resultTy (fun closing => ⟨_, _, _, found, name, closing⟩) run at_.into signature
    formedCall argsAt kept.named kept.returned arrived own (fun p hp => (signed.plain p hp).1) kept.atEntry (counts_of_plain argsAt plain) initial
    (final_constants ret ending kept.same) ending (fun e he => agree e he _ _)
    (fun e he ref => False.elim (plain e he ref)) kept.reads

end Kernel.DescribeProof.CalleeEnds
