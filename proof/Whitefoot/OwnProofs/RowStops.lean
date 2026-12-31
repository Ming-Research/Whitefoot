module

public import Whitefoot.OwnProofs.RunStops
public import Whitefoot.OwnProofs.FirstAccess
public import Whitefoot.OwnProofs.GuardReads
public import Whitefoot.OwnProofs.LaterAccesses
public import Whitefoot.OwnProofs.PartBoundaries
public import Whitefoot.OwnProofs.ReleaseStops
public import Whitefoot.OwnProofs.RowPart
public import Whitefoot.OwnProofs.Stops

/-!
# The rows' group of chapter 7's stuck reasons (part L4)

A row is stuck at an access, or for a reason it gives itself. The access is
its node's next (`RowPart.next`), so it is the first access of an event or a
later one. The first is defined given
what the store holds before the event (`RowPart.first_at_boundary`). The three
statements of `OwnProofs/RowPart.lean` give the rest, and a guard's reads, so
together they give `RowStopsExcluded` (`rowStopsExcluded_of`). All three are
proved: what the store holds (`partBoundariesHold`), the later accesses
(`laterAccessesDefined`) and a guard's reads (`guardReadsDefined`). So is `rowStopsExcluded`, and with the other
groups' exclusions it gives `ownershipStepsProgress`: no strand is stuck for a
reason of chapter 7's.
-/

@[expose] public section


namespace Kernel
namespace RowStops

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-- Wherever a row is cut, what it does next is defined, given the two
statements on rows. -/
theorem part_goes (boundaries : PartBoundariesHold) (later : LaterAccessesDefined)
    (d : RowPart C P Ty) (headers : d.R.HeadersMatchTheirStatements)
    (named : programPlacesNamed d.R.tc d.R.pr d.R.prog = true)
    (states : readOnlyStatesKept d.R.tc d.R.pr d.R.prog = true)
    (role : d.node.Ordinary ∨ Row.Prepared d.st.reach d.m.store (Code.rowAt d.R.code d.f.point d.f.act)) :
    d.row.StartsDefined d.st.reach d.store := by
  rcases role with ordinary | prepared
  case inr => exact prepared.starts d.path
  rcases Nat.eq_zero_or_pos d.made with none_ | _
  · exact d.start_defined ordinary named none_
  have hold := boundaries C P Ty d named
  cases starts : d.row.attempt d.st.reach with
  | finish => simp only [Row.StartsDefined, starts]
  | outside why => simpa only [Row.StartsDefined, starts] using d.outside starts
  | access acc value =>
    obtain ⟨_, sa, index, _⟩ := d.next starts
    obtain ⟨pre, e, post, left, right, split, inside, count⟩ := nodeAccesses_at d.widths d.context d.node.evs 0 d.input _ _ index
    rw [Nat.zero_add] at inside
    change d.made = (nodeAccesses d.widths d.context d.input pre).length + left.length at count
    cases left with
    | nil =>
      have at_ : d.At pre := ⟨⟨_, split.symm⟩, by simpa using count⟩
      refine d.first_at_boundary ordinary named split at_ ?_ (hold pre e post split _ _ _ d.path at_)
      intro none_
      rw [show evAccesses d.widths d.context (d.after pre) pre.length e = _ from inside] at none_
      cases none_
    | cons x left =>
      refine later C P Ty d pre post e headers named states hold split ?_ ?_
      · rw [count, List.length_cons]
        omega
      · rw [count]
        unfold nodeAccesses
        rw [nodeAccessesFrom_append, List.length_append, Nat.zero_add]
        simp only [nodeAccessesFrom, List.append_nil]
        rw [inside]
        simp only [List.length_append, List.length_cons]
        omega

end RowStops

open RowStops Stops

/-- The rows' group follows from its three statements: what the store
holds between a row's events, an event's later accesses, and a guard's
reads. -/
theorem rowStopsExcluded_of (boundaries : PartBoundariesHold) (later : LaterAccessesDefined)
    (guard : GuardReadsDefined) : SeqRun.RowStopsExcluded := by
  intro C P Ty _ _ R m s why premises attempt headers named states prepared ⟨step, owned, site, hsite, hgroup⟩
  have reach := SeqRun.reached_of_premises premises
  obtain ⟨live, st, hs, hc, hx⟩ := stuck_at step
  have found : st ∈ m.strands := List.mem_of_find?_eq_some hs
  have shape := (reached_strands reach.1 reach.2.2.1).2.2 st found
  simp only [stepStrand, live, hs, hc, hx, Bool.false_eq_true, ↓reduceIte] at step
  simp only [siteAt, hs] at hsite
  cases hp : st.pending with
  | cons p rest =>
    simp only [hp] at hsite
    cases p with
    | release =>
      cases hsite
      simp only [siteGroup] at hgroup
      split at hgroup <;> cases hgroup
    | drop a =>
      dsimp only at hsite
      split at hsite <;> cases hsite <;> cases hgroup
    | endOfLife o r =>
      cases hsite
      simp only [siteGroup] at hgroup
      split at hgroup <;> cases hgroup
  | nil =>
    simp only [hp] at hsite step
    rcases shape.mode with hm | ⟨g, _, ids, next, _, hm, _⟩ | ⟨g, callers, o, h, seen, next, hf, hm, _, wait⟩ |
      waits
    · obtain hf | ⟨f, callers, hf⟩ : st.frames = [] ∨ ∃ f callers, st.frames = f :: callers := by
        cases st.frames with
        | nil => exact .inl rfl
        | cons f callers => exact .inr ⟨f, callers, rfl⟩
      · simp [hm, hf] at hsite
      · simp only [hm, hf] at hsite
        simp only [hm, rowStep, hf] at step
        have busy : R.idle f.point = false := by
          cases idle : R.idle f.point with
          | false => rfl
          | true =>
            simp only [reach.2.2.1.idles.row f.point f.act idle, execRow] at step
            cases step
            exact absurd owned (by decide +kernel)
        have run : R.Running m s st f := ⟨⟨reach.2.2.1, busy, reach.2.2.1.calm hx⟩, live, hs, hp, hm, callers, hf⟩
        obtain ⟨fn, j, b, node, input, point, body, atNode, state⟩ := RowPart.node_of reach run
        have role := prepared m s st f fn j _ _ node run point
          (RowPart.ofPrefix reach attempt run point body atNode state .entry).nodeAtRow
        have goes : ∀ row u acc, RowPrefix st.reach (Code.rowAt R.code f.point f.act) m.store row u acc →
            row.StartsDefined st.reach u := fun row u acc path =>
          part_goes boundaries later
            (RowPart.ofPrefix reach attempt run point body atNode state path) headers named states role
        cases hr : execRow st.reach (Code.rowAt R.code f.point f.act) m.store [] with
        | stuck w =>
          have same : w = why := by
            simp only [Strand.reach] at hr step
            rw [hr] at step
            cases step
            rfl
          exact Row.not_stuck goes _ _ _ .entry _ (same ▸ hr) owned
        | ok store evs ctl =>
          simp only [hr] at hsite
          cases ctl <;> simp only [controlSite] at hsite <;> cases hsite <;> simp only [siteGroup] at hgroup <;>
            first
              | (cases hgroup; done)
              | (split at hgroup <;> cases hgroup)
    · simp only [hm, List.isEmpty_nil, ↓reduceIte] at hsite
      cases hsite
      cases hgroup
    · simp only [hm, atomicStep] at step
      cases words : h.words[seen.length]? with
      | some p =>
        simp only [words] at step
        split at step
        · cases step
        · cases step
          exact absurd owned (by decide +kernel)
      | none =>
        simp only [words] at step
        cases others : (h.held o).any (fun i => m.strands.any fun x => x.id != st.id && x.holding.contains i) with
        | true =>
          simp only [others, ↓reduceIte] at step
          cases step
        | false =>
          simp only [others, Bool.false_eq_true, ↓reduceIte] at step
          obtain ⟨fn, j, b, node, input, point, body, atNode, state⟩ :
              ∃ fn j b node input, R.nodeOf g.point = some (fn, j) ∧ R.prog[fn]? = some b ∧
                b.nodes[j]? = some node ∧ R.stateAt fn j = some input := by
            have all := (allAgree_of_agreeing returnAgrees R m reach).agree.2 live s st hs
            rw [hf] at all
            obtain ⟨⟨fn, j, b, a, point, body, state, _⟩, _⟩ := all
            obtain ⟨fn', j', b', node, point', body', atNode, _⟩ := wait
            rw [point] at point'
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj point')
            rw [body] at body'
            obtain rfl := Option.some.inj body'
            exact ⟨fn, j, b, node, a, point, body, atNode, state⟩
          have header := headers m s st g callers o h seen next fn j (ctxAt R.tc (R.pr fn) b j) input node reach.2.2.1
            (reach.2.2.1.calm hx) live hs hp hm words others hf point
            (by simp [nodeAt?, body, Realized.ins_of_stateAt body state, atNode, ctxAt])
          have reads := guard C P Ty R m s st g callers o h seen next reach headers named live (reach.2.2.1.calm hx) hs hp hm words
            others hf
          split at step
          · rename_i why' bad
            cases step
            exact Test.not_stuck (fun why acc own => by simpa [guardRealizes] using own) _ _ _ header.2 reads _ bad owned
          · cases step
          · split at step <;> cases step
    · obtain ⟨_, _, _, _, _, _, _, hm⟩ := waits
      simp only [hm] at hsite
      cases hsite
      cases hgroup

/-- No row is stuck for a reason of chapter 7's. -/
theorem SeqRun.rowStopsExcluded : SeqRun.RowStopsExcluded :=
  rowStopsExcluded_of partBoundariesHold laterAccessesDefined guardReadsDefined

/-- No strand of a realized run is stuck for a reason of chapter 7's. -/
theorem SeqRun.ownershipStepsProgress : SeqRun.OwnershipStepsProgress :=
  SeqRun.ownershipStepsProgress_of SeqRun.rowStopsExcluded

end Kernel
