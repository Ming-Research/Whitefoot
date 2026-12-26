import Whitefoot.OwnProofs.AttemptsRealized
import Whitefoot.OwnProofs.ExitBinderSet

/-!
# What a row leaves of a cell's word

A row changes the word of a one-word cell only by a claim [SHARE-3]. The claim
finds a value there and leaves one that holds no handle (`Written.leaves`), so
the object keeps a value and the store's handles stay what they were
(`row_words`).
-/

namespace Kernel
namespace WordsKept

/-- Store `t` has of the word of the cell `o` what `s` has, or, where `s` has
a value of it, one that holds no handle. -/
def Kept (o : ObjId) (s t : Store) : Prop :=
  RootKept.Same (.word o) s t ∨
    ((s.root? (.word o)).isSome = true ∧ ∃ v, t.root? (.word o) = some (.owned v) ∧ v.handles = [])

theorem Kept.present {o : ObjId} {s t : Store} (h : Kept o s t) (there : (t.root? (.word o)).isSome = true) :
    (s.root? (.word o)).isSome = true := by
  rcases h with same | ⟨was, _⟩
  · have same : t.root? (.word o) = s.root? (.word o) := same
    rw [← same]
    exact there
  · exact was

/-- A claim finds a value where it writes. -/
theorem claim_found {P : Type} {r : StrandReach} {row next : Row P} {s t : Store} {a : Access} {added : List RowEvent}
    (move : RowAdvance r row s a added next t) (claim : a.claim = true) : ∃ old, s.get? a.place = some old := by
  cases move with
  | read ha => rw [ha] at claim; cases claim
  | consume ha => rw [ha] at claim; cases claim
  | write ha => rw [ha] at claim; cases claim
  | claim _ _ hg => exact ⟨_, hg⟩

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-- A write of a cell's word is a claim: it finds a value and leaves one that
holds no handle. -/
theorem claim_leaves {d : RowWhole C P Ty} (x : RowAccess d.toRowRun) (nr : x.access.kind ≠ .read) {o : ObjId}
    (root : x.access.place.root = .word o) :
    (x.before.root? (.word o)).isSome = true ∧
      ∃ v, x.after.root? (.word o) = some (.owned v) ∧ v.handles = [] := by
  obtain ⟨pre, e, post, left, sa, right, hevs, hacc, count, hmatch, hheld⟩ := x.matched
  have word : sa.isWord = true := by
    cases plain : sa.isWord with
    | true => rfl
    | false =>
      rcases RowRoots.root_class_of x nr hevs hacc hmatch hheld plain with ⟨_, _, y, place, _⟩ | typed
      · rw [place] at root
        cases root
      · refine absurd ?_ typed
        rw [root]
        simp [Realized.rootTy, stackRootTy]
  obtain ⟨_, at_, kind⟩ := matched_word hmatch word
  have claim : x.access.claim = true := by
    cases c : x.access.claim with
    | true => rfl
    | false => exact (nr (by rw [kind, c]; rfl)).elim
  obtain ⟨o', place⟩ := Access.word_of at_
  have same : o' = o := by
    rw [place] at root
    exact Root.word.inj root
  subst same
  constructor
  · obtain ⟨old, found⟩ := claim_found x.advance claim
    rw [place, Store.get?_root] at found
    rw [found]
    rfl
  · have positions := d.toRowRun.capturePositions pre
    have written := (d.toRowRun.event_writes hevs).2
    have write : sa.kind = .write := by
      rw [← (matched_kind hmatch).1, kind, claim]
      rfl
    have index : (evAccesses d.widths d.context (d.captures pre).input (d.captures pre).index e)[left.length]? =
        some sa := by
      rw [positions.1, positions.2.2.1]
      have eq : evAccesses d.widths d.context (pre.foldl (fun st e => (evStep d.context st e).1) d.input) pre.length e =
          left ++ sa :: right := hacc
      rw [eq, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      rfl
    obtain ⟨w, entry, leaves⟩ := AttemptsRealized.held_entry _ _ left.length _ written index write
    have here : (d.captures pre).accesses + left.length = (RowEvent.accesses x.prior).length := by
      rw [positions.2.1]
      exact count.symm
    rw [here, x.left] at leaves
    obtain ⟨h, marked, rfl, eq⟩ := word_event (List.mem_of_getElem? index) word
    have mem := AttemptsRealized.entry_mem _ _ _ entry
    cases marked with
    | false =>
      rw [eq] at write
      cases write
    | true =>
      obtain rfl : w = .word (d.context.body.wordTy d.context.tc h) := by simpa [evWrites] using mem
      rw [place, Store.get?_root] at leaves
      cases held : x.after.root? (.word o') with
      | none =>
        rw [held] at leaves
        simp [Written.leaves] at leaves
      | some v =>
        rw [held] at leaves
        cases v with
        | owned v =>
          simp only [Written.leaves, Bool.and_eq_true, Bool.not_eq_true'] at leaves
          exact ⟨v, rfl, HandleCount.no_handles leaves.2⟩
        | _ => simp [Written.leaves] at leaves

/-- A completed row leaves of a cell's word what was there, or what a claim
leaves. -/
theorem whole_words (d : RowWhole C P Ty) (o : ObjId) : Kept o d.m.store d.store := by
  refine execRow_induction d.st.reach d.start d.m.store
    d.store d.events d.ctl d.result (fun s _ => Kept o d.m.store s) (.inl (RootKept.Same.refl _ _)) ?_
  intro row s acc a added next t pre move run ih
  rcases move.storeEffect with ⟨rfl, _⟩ | ⟨v, hput, nr, _⟩
  · exact ih
  · by_cases root : a.place.root = .word o
    · let x : RowAccess d.toRowRun := ⟨row, s, acc, a, added, next, t, pre, move, run⟩
      obtain ⟨was, now⟩ := claim_leaves x nr root
      exact .inr ⟨ih.present was, now⟩
    · have same : t.root? (.word o) = s.root? (.word o) := RootKept.put_same hput root
      rcases ih with kept | ⟨was, v, now, bare⟩
      · exact .inl (RootKept.Same.trans kept same)
      · exact .inr ⟨was, v, same.trans now, bare⟩

variable {R : Realized C P Ty} {m : Machine P} {s : StrandId} {st : Strand P} {f : Frame P}

/-- `whole_words` of a running frame's row. A self-tail transfer's writes its
own activation's bindings. -/
theorem row_words {u : Store} {es : List RowEvent} {ctl : Control P} {fn j : Nat} {b : Body Ty}
    {node : Node Ty} {K : Machine P → Prop} (reach : R.ReachedWith K m) (run : RunningFrame R.code R.env m s st f)
    (res : R.result m st f = .ok u es ctl)
    (point : R.nodeOf f.point = some (fn, j)) (body : R.prog[fn]? = some b)
    (hn : b.nodes[j]? = some node) (o : ObjId) : Kept o m.store u := by
  cases tr : node.transfers with
  | true => exact .inl (BinderSet.transfer_keeps reach run res point body hn tr fun _ eq => nomatch eq)
  | false =>
    obtain ⟨fn', j', point', hz⟩ := realizes_at reach.1 run
    obtain ⟨h1, h2⟩ := Prod.mk.inj (Option.some.inj (point.symm.trans point'))
    rw [← h1, ← h2] at hz
    have exec := res
    unfold Realized.result at exec
    rw [exec] at hz
    obtain ⟨c, a0, node', hat, _, _⟩ := stepRealizes_ok hz
    obtain ⟨b', body', hi, _, _⟩ := nodeAt?_some hat
    obtain rfl : b = b' := Option.some.inj (body.symm.trans body')
    obtain ⟨_, pass⟩ := Joins.final_pass reach.1.1 reach.1.2.1 body
    have lt := (List.getElem?_eq_some_iff.mp hn).1
    exact whole_words (StepRow.whole
      { R, m, strand := s, st, f, fn, j, b, node, input := a0, output := _
        store := u, events := es, ctl, runs := reach.bare, running := run, point, body
        atNode := hn, ordinary := tr, state := Realized.stateAt_of body hi
        out := Realized.outAt_of (R := R) body (pass.atNode lt).after, result := res }) o

end WordsKept
end Kernel
