module

public import Whitefoot.ReferenceCapture

/-! # Numbers retained across formations and loop headers -/

@[expose] public section


namespace Kernel.ReferenceSelection

def numbers (ns : List Nat) : Valuation
  | .at i => ns[i]?.getD 0
  | _ => 0

theorem offsets_some (ns : List Nat) : offsetValues (ns.map some) = some (numbers ns) := by
  have eq : (ns.map some).mapM (m := Option) id = some ns := by
    induction ns with
    | nil => rfl
    | cons n ns ih => simp [List.mapM_cons, ih]
  unfold offsetValues
  rw [eq]
  rfl

/-- The u64 values read by this row alone. A prefix already evaluated
contains only literals when the ledger counts the whole path. -/
def operandNumber (st : Store) (f : Frame SourcePt) : SiteOffset → Option Nat
  | .lit i => some i
  | .value r _ => countIn st f r
  | _ => none

variable {L L' : Ledger} {a a' : ActId} {r : String} {q : TargetPlace} {ns : List Nat}
  {st : Store} {f : Frame SourcePt} {e : LastBound}

theorem operand_value {n : Int} (read : st.get? (memberBinding f r) = some (.owned (.int 64 false n)))
    (pos : SPos) : operandNumber st f (.value r pos) = some n.toNat := by
  simp [operandNumber, countIn, read]

theorem counted_suffix {old fresh : List Nat} {suffix : List SiteOffset}
    (split : q.offsets = old.map SiteOffset.lit ++ suffix)
    (read : suffix.mapM (operandNumber st f) = some fresh) :
    q.counted st f = some { q with offsets := (old ++ fresh).map SiteOffset.lit } := by
  have kept : (old.map SiteOffset.lit).mapM (operandNumber st f) = some old := by
    clear split
    induction old with
    | nil => rfl
    | cons n xs ih =>
      simp only [List.map_cons, List.mapM_cons, ih]
      rfl
  change (q.offsets.mapM (operandNumber st f)).map _ = _
  rw [split, List.mapM_append, kept]
  simp [read]

/-- This is the result of the real binding operation. In particular
the prefix is read from the previous whole path, never from its variables. -/
theorem bound_whole {w : RefFlow} {node : FlowNode} {now : String → LastBound} {t : Formation}
    {written : ResolvedPlace} {old fresh : List Nat} {suffix : List SiteOffset}
    (form : (w.reads.stepAt w.names node).forms.lookup r = some t)
    (path : w.reads.selection node.1 r t
      (((t.base?.bind (through? w.reads.f node.1)).map (w.leaves node now)).bind (·.whole)) = some written)
    (split : written.offsets = old.map SiteOffset.lit ++ suffix)
    (read : suffix.mapM (operandNumber st f) = some fresh) :
    (w.binds node st f now r).whole =
      some { written.toTargetPlace with offsets := (old ++ fresh).map SiteOffset.lit } := by
  simp only [RefFlow.binds, form, path, Option.bind_some]
  exact counted_suffix split read

theorem bound_values {w : RefFlow} {node : FlowNode} {now : String → LastBound} {t : Formation}
    {written : ResolvedPlace} {base : Option LastBound} {old : List (Option Nat)} {suffix : List SiteOffset}
    (form : (w.reads.stepAt w.names node).forms.lookup r = some t)
    (through : (t.base?.bind (through? w.reads.f node.1)).map (w.leaves node now) = base)
    (kept : (base.map (·.values)).getD [] = old)
    (path : w.reads.selection node.1 r t (base.bind (·.target.place)) = some written)
    (split : written.offsets.drop old.length = suffix) :
    (w.binds node st f now r).values = old ++ suffix.map (operandNumber st f) := by
  simp only [RefFlow.binds, form, through, kept, path, Option.map_some, Option.getD_some, split]
  rfl

theorem captured_number {root : String} {pos : SPos} {i : Nat} {n : Nat}
    (held : L.refs a r = some e) (place : e.target.place = some q)
    (first : (q.offsets.findIdx? fun
      | .captured x p _ => x == root && p == pos
      | _ => false) = some i) (value : e.values[i]? = some (some n)) :
    launchOffset L a (.captured root pos r) = some n := by
  simp only [launchOffset, held, Option.bind_some, LastBound.offset, place]
  exact (congrArg (fun j : Option Nat => j.bind fun k => e.values[k]?.join) first).trans
    (congrArg Option.join value)

/-- A known prefix at a loop head retains exactly the leading numbers.
The unread tail of a cover does not supply the suffix's indices. -/
theorem header_numbers {loop : SPos} {k : Nat}
    (saved : L.headers a (targetName loop r) = some e) (place : e.target.place = some q)
    (bound : k ≤ e.values.length) :
    ((List.range k).map (SiteOffset.header loop r q.place.root ·)).map (launchOffset L a) =
      e.values.take k := by
  apply List.ext_getElem
  · simp [Nat.min_eq_left bound]
  · intro i hi _
    have lt : i < k := by simpa using hi
    have ix := Nat.lt_of_lt_of_le lt bound
    simp [launchOffset, saved, place, List.getElem?_eq_getElem ix]

theorem saved_at_header {w : RefFlow} {key : String}
    (arrival : w.arrives (w.nodeAt f.point) (L.now w.reads f.act) key = some e) :
    (L.leave w f).headers f.act key = some e := by
  simp [Ledger.leave, arrival]

theorem saved_again {w : RefFlow} {key : String}
    (prior : L.headers f.act key = some e)
    (repeat_ : w.arrives (w.nodeAt f.point) (L.now w.reads f.act) key = none) :
    (L.leave w f).headers f.act key = some e := by
  simp [Ledger.leave, repeat_, prior]

/-- A cover with no projections yet reads the saved whole path. Its own
prefix still needs all its numbers, even though it is not used as a base. -/
theorem crossed_cover {loop : SPos} {whole : TargetPlace} {known : RPlace String}
    {os : List SiteOffset} {vs : List Nat}
    (saved : L.headers a (targetName loop r) = some e)
    (path : e.whole = some whole) (root : whole.place.root = known.root) (lits : whole.offsets = ns.map SiteOffset.lit)
    (prefixValues : os.map (launchOffset L a) = vs.map some) :
    capture L a ⟨known, os, some ⟨loop, r, []⟩⟩ =
      some ⟨whole.place.root, numbered (numbers ns) whole.place.steps⟩ := by
  have all : whole.offsets.map (launchOffset L a) = ns.map some := by
    rw [lits, List.map_map]
    rfl
  simp [capture, prefixValues, offsets_some, saved, path, root, guard, all, numbered]

theorem crossed_path {os : List SiteOffset}
    (old : q.current = none) (was : q.offsets.map (launchOffset L a) = ns.map some)
    (now : os.map (launchOffset L' a') = ns.map some) :
    capture L' a' { q with offsets := os } = capture L a q := by
  simp [capture, old, was, now]

/-- Copy only the header records and numbers that this target uses. -/
theorem capture_transferred
    (offsets : ∀ o ∈ q.offsets, launchOffset L' a' o = launchOffset L a o)
    (headers : ∀ t, q.current = some t →
      L'.headers a' (targetName t.loop t.holder) = L.headers a (targetName t.loop t.holder))
    (whole : ∀ t, q.current = some t → ∀ entry, L.headers a (targetName t.loop t.holder) = some entry →
      ∀ b, entry.whole = some b → ∀ o ∈ b.offsets, launchOffset L' a' o = launchOffset L a o) :
    capture L' a' q = capture L a q := by
  have eq : q.offsets.map (launchOffset L' a') = q.offsets.map (launchOffset L a) :=
    List.map_congr_left offsets
  unfold capture
  rw [eq]
  cases cur : q.current with
  | none => rfl
  | some t =>
    simp only [headers t cur]
    cases entry : L.headers a (targetName t.loop t.holder) with
    | none => rfl
    | some b =>
      simp only [Option.bind_eq_bind, Option.bind_some]
      cases path : b.whole with
      | none => rfl
      | some p =>
        simp only [Option.bind_some, List.map_congr_left (whole t cur b entry p path)]

end Kernel.ReferenceSelection
