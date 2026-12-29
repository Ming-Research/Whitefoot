import Whitefoot.DescribeProof.DeclaredCalls
import Whitefoot.DescribeProof.Forms.ListDelivery
import Whitefoot.DescribeProof.Forms.Hidden

/-!
# Earlier slots through operand evaluation (#2122, #2192)

A consumption can empty a source place. It cannot reach any of the
reserved list slots. Keep the plain values too, so the host destinations
can be checked against those slots after passing the arguments.
-/

namespace Kernel.FormsProof.ListStage

open DescribeProof SourceCopies

theorem open_separate {p : Place} (hp : p.Open) (act : ActId) (j : Nat) :
    p.overlaps (listSlot act j) = false := by
  have reserved : ¬ OpenName s!"#list{j}" := fun h =>
    h.apart "#list" (List.mem_cons_of_mem _ (by decide +kernel)) (by
      show "#list".toList <+: ("#list" ++ toString j).toList
      rw [String.toList_append]
      exact List.prefix_append _ _)
  have apart : p.root ≠ .binding act s!"#list{j}" := open_root reserved hp
  simp [listSlot, Place.binding, Place.overlaps, Place.covers]
  exact ⟨fun eq => (apart eq.symm).elim, apart⟩

variable {r : StrandReach} {act : ActId} {u t : Store} {acc events : List RowEvent} {ctl : Control SourcePt}

/-- Stop the comparison at the actual continuation, before any writes
or control effects it may perform. -/
theorem operand_keeps (act : ActId) {post : Row SourcePt → Prop} {row : Row SourcePt}
    (path : OperandPrefix post row) (straight : r.redirect = []) (plain : StorePlain u)
    (ran : execRow r row u acc = .ok t events ctl) :
    ∃ next v more, post next ∧ StorePlain v ∧ execRow r next v more = .ok t events ctl ∧
      ∀ j, v.get? (listSlot act j) = u.get? (listSlot act j) := by
  induction path generalizing u acc with
  | done h => exact ⟨_, _, _, h, plain, ran, fun _ => rfl⟩
  | outside => rw [execRow] at ran; cases ran
  | read _ _ ih =>
    rw [execRow] at ran
    dsimp only at ran
    split at ran
    · rename_i h _ get
      exact ih h (plain.get get) plain ran
    · cases ran
  | consume hp _ ih =>
    rw [execRow] at ran
    dsimp only at ran
    split at ran
    · rename_i h v _ get put
      obtain ⟨next, w, more, ok, clean, rest, same⟩ :=
        ih h (plain.get get) (plain.put put (by intro x e; cases e)) ran
      rw [straight] at put
      exact ⟨next, w, more, ok, clean, rest, fun j =>
        (same j).trans (StateProof.get?_put_apart put (open_separate hp act j))⟩
    · cases ran

/-- Every value that reaches the continuation selects only open places. -/
theorem arguments_plain {prm : RowParams} {src : Source} {scope : List (String × String)}
    {fuel : Nat} {args : List Tree} {k : List Held → Row SourcePt}
    (sc : ScopePlain scope) (straight : r.redirect = []) (plain : StorePlain u)
    (ran : execRow r (withAtoms prm src act scope fuel args k) u acc = .ok t events ctl) :
    ∃ hs v more, (∀ h ∈ hs, h.Plain) ∧ StorePlain v ∧ execRow r (k hs) v more = .ok t events ctl ∧
      ∀ j, v.get? (listSlot act j) = u.get? (listSlot act j) := by
  induction args generalizing k u acc with
  | nil =>
    rw [withAtoms] at ran
    exact ⟨[], u, acc, by simp, plain, ran, fun _ => rfl⟩
  | cons a tail ih =>
    let next := fun h => withAtoms prm src act scope fuel tail fun vs => k (h :: vs)
    rw [withAtoms] at ran
    obtain ⟨_, v, more, ⟨h, safe, rfl⟩, clean, rest, same⟩ := operand_keeps act
      (atom_prefix (prm := prm) (src := src) (act := act) (fuel := fuel) (n := a) (k := next)
        (post := fun row => ∃ h : Held, h.Plain ∧ row = next h) sc (fun h hh => ⟨h, hh, rfl⟩)) straight plain ran
    obtain ⟨hs, w, last, all, safe', run, kept⟩ := ih (k := fun vs => k (h :: vs)) clean rest
    refine ⟨h :: hs, w, last, ?_, safe', run, fun j => (kept j).trans (same j)⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | mem
    · exact safe
    · exact all x mem

/-- A successful host row ends immediately after passing the arguments.
Each host write is selected by one of those plain values. -/
theorem host_slots {prm : RowParams} {src : Source} {scope : List (String × String)}
    {fuel : Nat} {args : List Tree} {mk : SourcePt → List Passed → SourcePt} {target : CallTarget}
    {dest : Place} {resume : Option SourcePt} {fn : HostFn} {vs : List Owned} {waits : Bool}
    {d : Place} {writes : List Place} {next : SourcePt}
    (names : ∀ p ∈ target.params, PlainName p.1)
    (sc : ScopePlain scope) (straight : r.redirect = []) (plain : StorePlain u)
    (ran : execRow r (targetRow mk prm src act scope fuel target args dest resume) u acc =
      .ok t events (.host fn vs waits d writes next)) :
    d = dest ∧ resume = some next ∧ (∃ names, target.kind = .host fn names false) ∧
    (∀ j, t.get? (listSlot act j) = u.get? (listSlot act j)) ∧
    ∀ j, ∀ p ∈ writes, p.overlaps (listSlot act j) = false := by
  unfold targetRow at ran
  obtain ⟨hs, v, more, safe, _, rest, same⟩ := arguments_plain sc straight plain ran
  unfold enterTarget withPassed at rest
  cases passed : passArgs target.params hs with
  | error why => simp [passed, execRow] at rest
  | ok params =>
    have clean := passArgs_plain passed names safe
    rw [passed] at rest
    cases resume with
    | none => cases rest
    | some q =>
      cases kind : target.kind with
      | supplied entry => rw [kind] at rest; cases rest
      | host hostFn written ends =>
        rw [kind] at rest
        cases ends with
        | true =>
          simp only [↓reduceIte] at rest
          split at rest <;> cases rest
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, execRow] at rest
          cases rest
          refine ⟨rfl, rfl, ⟨written, kind⟩, same, ?_⟩
          intro j p mem
          obtain ⟨x, _, hp⟩ := List.mem_flatMap.mp mem
          have all := boundArgs_plain (refs := referencesOf target.params) clean
          cases found : (boundArgs (referencesOf target.params) params).lookup x with
          | none => simp [found] at hp
          | some h =>
            rw [found] at hp
            obtain ⟨a, ha, rfl⟩ := SourceNames.lookup_mem found
            exact open_separate ((all a ha).2 p (List.mem_append_left _ hp)) act j

/-- Stop the operation walk immediately after the result is computed.
Only the operand prefix can have touched storage at that point. -/
theorem operation_slots {prm : RowParams} {src : Source} {scope : List (String × String)}
    {fuel : Nat} {e : Tree} {σ : StateSetting} {sp : SourceStateParams σ} {caller : String}
    {dc : DeclaredCall σ} {v : Owned}
    (sc : ScopePlain scope) (straight : r.redirect = []) (plain : StorePlain u)
    (decl : declaredCall? prm sp src caller e = some dc) (here : dc.endsRow = false)
    (walk : Walks (Q := SourcePt) r u (withExpr prm src act scope fuel e) (.gives t events (.owned v))) :
    ∀ j, t.get? (listSlot act j) = u.get? (listSlot act j) := by
  rcases declared_cases decl with ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩ |
    ⟨ck, row, _, _, _, _, kids, _, resolves, _⟩
  · cases here
  · cases here
  have ran := walk (fun _ => .finish (.ret [])) []
  simp only [withExpr, kids, resolves, execRow, List.nil_append] at ran
  obtain ⟨hs, _, _, _, _, rest, same⟩ := arguments_plain sc straight plain ran
  unfold fromResult at rest
  split at rest
  · split at rest <;> cases rest
    exact same
  · cases rest

end Kernel.FormsProof.ListStage
