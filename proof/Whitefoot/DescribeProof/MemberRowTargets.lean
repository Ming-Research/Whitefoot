module

public import Whitefoot.DescribeProof.MemberWrites
public import Whitefoot.DescribeProof.LoopRows
public import Whitefoot.DescribeProof.RowStatements

/-!
# What a row of any frame makes a new reference refer to (part L8, #2350)

`RowTargets` speaks of the row the source has at a point. The code with sites
has others: a member runs the source's row with its names moved to where they
live, hands back its copies, or is a call run in the activation that launched
it, and a counted loop that is a site has rows of its own. Each keeps
`StoreOnly` for a set of roots that holds of the new references of the source's
row, moved as the member moves them (`member_forms`, `plain_forms`,
`handed_only`).
-/

@[expose] public section


namespace Kernel.DescribeProof.RowTargets

variable {w : MemberAt} {own : ActId} {S : ActId → String → Prop} {N : String → Prop}

/-- The roots a source's row may name: those of the store, and the new
references' own. -/
def With (S : ActId → String → Prop) (own : ActId) (N : String → Prop) (a : ActId) (n : String) : Prop :=
  S a n ∨ a = own ∧ N n

private theorem place_binding {p : Place} {a : ActId} {n : String} (root : p.root = .binding a n) :
    (w.place own p).root = .binding (if a = own then w.home own n else a) n := by
  unfold MemberAt.place
  rw [root]
  dsimp only
  by_cases same : a = own
  · rw [ite_eq_left same, ite_eq_left same] <;> rfl
  · rw [ite_eq_right same, ite_eq_right same]
    exact root

private theorem place_from {p : Place} {a : ActId} {n : String} (is : (w.place own p).root = .binding a n) :
    ∃ b, p.root = .binding b n := by
  unfold MemberAt.place at is
  split at is
  · rename_i b i eq
    split at is
    · exact ⟨b, eq.trans (congrArg (Root.binding b) (Root.binding.inj is).2)⟩
    · exact ⟨a, is⟩
  · exact ⟨a, is⟩

private theorem place_readable (member : own ≠ ([], 0)) {p : Place} (free : RootFree p) :
    RootFree (w.place own p) := by
  intro a n is
  obtain ⟨b, root⟩ := place_from is
  rw [place_binding root] at is
  obtain ⟨eq, _⟩ := Root.binding.inj is
  by_cases same : b = own
  · rw [ite_eq_left same] at eq
    exact .inr ((free b n root).resolve_left fun e => member (same.symm.trans e))
  · rw [ite_eq_right same] at eq
    rw [← eq]
    exact free b n root

private theorem moved_only (member : own ≠ ([], 0)) (up : ∀ n, S own n → S (w.home own n) n)
    (new : ∀ n, N n → S (w.home own n) n) {v : Held} (only : Only (With S own N) v) :
    Only S (w.held own v) := by
  intro p hp a n is
  obtain ⟨q, hq, rfl⟩ := w.held_places own hp
  have old := only q hq
  refine ⟨place_readable member (RootOk.free old) a n is, ?_⟩
  obtain ⟨b, root⟩ := place_from is
  rw [place_binding root] at is
  obtain ⟨eq, _⟩ := Root.binding.inj is
  by_cases same : b = own
  · rw [ite_eq_left same] at eq
    rw [← eq]
    rcases (old b n root).2 with was | ⟨_, fresh⟩
    · exact up n (same ▸ was)
    · exact new n fresh
  · rw [ite_eq_right same] at eq
    rw [← eq]
    exact (old b n root).2.resolve_right fun h => same h.1

/-- A member's row passes on and writes only moved values. -/
theorem member_forms (member : own ≠ ([], 0)) (up : ∀ n, S own n → S (w.home own n) n)
    (new : ∀ n, N n → S (w.home own n) n) {row : Row SourcePt} (forms : Forms (With S own N) row) :
    Forms S (w.row own row) := by
  have wide : ∀ {h : Held}, Only S h → Only (With S own N) h := fun only => only.mono fun _ _ => .inl
  induction forms with
  | outside why => exact .outside why
  | read free _ ih => exact .read (place_readable member free) fun h only => ih h (wide only)
  | any _ ih => exact .any ih
  | consume free _ ih => exact .consume (place_readable member free) fun h only => ih h (wide only)
  | write only _ ih => exact .write (moved_only member up new only) ih
  | @finish c passes =>
    have done : Forms S (.finish (w.control own c)) := .finish fun v hv => by
      obtain ⟨u, hu, rfl⟩ := w.passes_moved own c v hv
      exact moved_only member up new (passes u hu)
    cases c <;> first
      | exact done
      | exact .outside _

/-! ## The rows of a counted loop that is a site -/

theorem reads_forms {R : ActId → String → Prop} {home : String → ActId} {names : List String}
    {args : List (String × Held)} {k : List (String × Held) → Row SourcePt} (hk : ∀ xs, Forms R (k xs)) :
    Forms R (readRefs home names args k) := by
  induction names generalizing args with
  | nil => exact hk args
  | cons n ns ih => exact .any fun _ => ih

theorem header_forms {R : ActId → String → Prop} {f : SourceFn} {pt : SourcePt} {act : ActId} :
    Forms R (loopHeaderRow f pt act) := by
  unfold loopHeaderRow
  split
  · exact .outside _
  · refine .any fun _ => .any fun _ => ?_
    split
    · split
      · exact reads_forms fun _ => .finish no_values
      · exact .finish no_values
    · exact .outside _

theorem update_forms {R : ActId → String → Prop} {f : SourceFn} {pt : SourcePt} {act : ActId} :
    Forms R (loopEndRow f pt act) := by
  unfold loopEndRow
  split
  · exact .outside _
  · refine .any fun _ => ?_
    split
    · exact .write (owned_only _) (.finish no_values)
    · exact .outside _

variable {R : ActId → String → Prop} {c : SiteCode} {pt : SourcePt} {act : ActId}

theorem unknown_forms (none_ : c.base.source.fn? pt.fn = none) {prm : RowParams} :
    Forms R (sourceRowOf prm c.base.source posInfo pt act) := by
  unfold sourceRowOf sourceRowWith
  split
  · exact .outside _
  · exact .outside _
  · rename_i found
    rw [none_] at found
    cases found

/-- The row at a point outside any member. -/
theorem plain_forms (fits : pt.caller = none → ∀ f, c.base.source.fn? pt.fn = some f →
      ∀ pi, posInfo f pt.pos = some pi → PointFits c.base.params c.base.source (R act) pt pi) :
    Forms R (c.plainRow pt act) := by
  unfold SiteCode.plainRow
  split
  · rename_i none_
    exact unknown_forms none_
  · rename_i f fn
    repeat' first
      | exact header_forms
      | exact update_forms
      | exact edge_forms
      | exact source_forms (fun plain _ pi info => fits plain f fn pi info) fn
      | split

/-- The code a member runs differs in what an assignment displaces alone. -/
theorem marking_fits {pi : PosInfo} {q : SourcePt} (fits : PointFits c.base.params c.base.source N q pi) :
    PointFits c.marking.base.params c.base.source N q pi :=
  ⟨fits.free, fits.whole, fits.held, fits.second, fun ph es i second stage e he =>
    ⟨(fits.listed ph es i second stage e he).whole, (fits.listed ph es i second stage e he).held,
      (fits.listed ph es i second stage e he).second⟩⟩

/-- A call that is a member evaluates its arguments in the launcher. -/
theorem callee_forms {caller : ActId} (fits : ∀ f, c.base.source.fn? pt.fn = some f → ∀ pi,
      posInfo f pt.pos = some pi → PointFits c.base.params c.base.source (R caller) pt pi) :
    Forms R (memberCallRow c.base.params c.base.source pt caller) := by
  unfold memberCallRow
  split
  · exact .outside _
  · rename_i pi found
    obtain ⟨f, fn, info⟩ := Option.bind_eq_some_iff.mp found
    have here := fits f fn pi info
    split
    · rename_i kind
      split
      · exact .outside _
      · rename_i moves
        split
        · rename_i g args call
          obtain ⟨t, head, at_⟩ := Option.bind_eq_some_iff.mp call
          cases kids : pi.stmt.kids with
          | nil => rw [kids] at head; cases head
          | cons t' rest =>
            rw [kids] at head
            cases head
            exact call_forms here.free
              (KnownReferents.call_args ((here.whole moves).alone (eq_of_beq kind) t rest kids) at_)
        · exact .outside _
    · exact .outside _

/-! ## Handing back -/

/-- A copy goes back to the variable it is of, whose slot is no more private
than the copy's. -/
theorem handed_only {ns : List String} {s t : Store} (outer : ∀ n, w.owner own n ≠ ([], 0))
    (h : Loop.Handed w own ns s t) (only : StoreOnly S s) : StoreOnly S t := by
  induction h with
  | done => exact only
  | skip _ _ _ ih => exact ih only
  | @put n ns s t v got _ _ ih =>
    refine ih fun r x found free => ?_
    by_cases eq : r = .binding (w.owner own n) n
    · subst r
      rw [Store.root?_setRoot_self] at found
      cases found
      have plain := (free _ _ rfl).resolve_left (outer n)
      exact only.get (p := Place.binding own n) (fun a m is => by cases is; exact .inr plain) got
    · rw [Store.root?_setRoot_other _ _ eq] at found
      exact only r x found free

#print axioms member_forms
#print axioms plain_forms
#print axioms callee_forms
#print axioms handed_only

end Kernel.DescribeProof.RowTargets
