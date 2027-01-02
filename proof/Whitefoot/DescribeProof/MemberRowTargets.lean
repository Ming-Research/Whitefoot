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

variable {w : MemberAt} {own : ActId} {S : ActId → String → Prop} {N : String → Prop} {Y : SourcePt → Prop}
  {W : Place → Prop}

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
    have old := free b n root
    exact ⟨.inr (old.input.resolve_left fun e => member (same.symm.trans e)), old.opened⟩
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

private theorem place_unopened {p : Place} (h : p.Unopened) : (w.place own p).Unopened := by
  intro a n is
  obtain ⟨b, root⟩ := place_from is
  exact h b n root

private theorem names_moved {as : List (String × Held)} (h : ∀ a ∈ as, namesOpened a.1 = false) :
    ∀ a ∈ w.args own as, namesOpened a.1 = false := by
  intro a ha
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
  exact h b hb

private theorem places_moved {ps : List Place} (h : ∀ p ∈ ps, p.Unopened) :
    ∀ p ∈ ps.map (w.place own), p.Unopened := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  exact place_unopened (h q hq)

/-- A member moves the places a control writes and keeps the names it gives. -/
private theorem control_unopened {c : Control SourcePt} (h : c.Unopened Y) : (w.control own c).Unopened Y := by
  cases c with
  | call e as dests q => exact ⟨h.1.imp names_moved id, places_moved h.2⟩
  | tail e as rel => exact names_moved h
  | start e as dest q walk =>
    refine ⟨h.1.imp names_moved id, fun d is => ?_⟩
    obtain ⟨b, was, rfl⟩ := Option.map_eq_some_iff.mp is
    exact place_unopened (h.2 b was)
  | overlap ms cells q =>
    refine ⟨fun e he => ?_, fun x hx => ?_⟩
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp he
      exact names_moved (h.1 b hb)
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
      exact place_unopened (h.2 b hb)
  | create k walk v dest q => exact place_unopened h
  | share o dest q => exact place_unopened h
  | close k dest q => exact place_unopened h
  | input dest q => exact place_unopened h
  | host fn as waits dest writes q => exact ⟨place_unopened h.1, places_moved h.2⟩
  | _ => exact True.intro

/-- A member's row passes on and writes only moved values. -/
theorem member_forms (member : own ≠ ([], 0)) (up : ∀ n, S own n → S (w.home own n) n)
    (new : ∀ n, N n → S (w.home own n) n) {row : Row SourcePt} (forms : Forms Y (With S own N) W row) :
    Forms Y S (fun _ => True) (w.row own row) := by
  have wide : ∀ {h : Held}, Only S h → Only (With S own N) h := fun only => only.mono fun _ _ => .inl
  induction forms with
  | outside why => exact .outside why
  | read free _ ih => exact .read (place_readable member free) fun h only => ih h (wide only)
  | any _ ih => exact .any ih
  | consume free _ ih => exact .consume (place_readable member free) fun h only => ih h (wide only)
  | write named _ only _ ih => exact .write (place_unopened named) True.intro (moved_only member up new only) ih
  | @finish c good passes =>
    have done : Forms Y S (fun _ => True) (.finish (w.control own c)) := .finish (control_unopened good) fun v hv => by
      obtain ⟨u, hu, rfl⟩ := w.passes_moved own c v hv
      exact moved_only member up new (passes u hu)
    cases c <;> first
      | exact done
      | exact .outside _

/-! ## The rows of a counted loop that is a site -/

theorem reads_forms {R : ActId → String → Prop} {home : String → ActId} {names : List String}
    {args : List (String × Held)} {k : List (String × Held) → Row SourcePt} (hk : ∀ xs, Forms Y R W (k xs)) :
    Forms Y R W (readRefs home names args k) := by
  induction names generalizing args with
  | nil => exact hk args
  | cons n ns ih => exact .any fun _ => ih

theorem header_forms {R : ActId → String → Prop} {f : SourceFn} {pt : SourcePt} {act : ActId} :
    Forms Y R W (loopHeaderRow f pt act) := by
  unfold loopHeaderRow
  split
  · exact .outside _
  · refine .any fun _ => .any fun _ => ?_
    split
    · split
      · exact reads_forms fun _ => .finish True.intro no_values
      · exact .finish True.intro no_values
    · exact .outside _

theorem update_forms {R : ActId → String → Prop} {f : SourceFn} {pt : SourcePt} {act : ActId}
    (puts : Puts W act R) : Forms Y R W (loopEndRow f pt act) := by
  unfold loopEndRow
  split
  · exact .outside _
  · refine .any fun _ => ?_
    split
    · exact .write (binding_unopened (binder_unopened _ _)) (puts.made _ (.binder _ _)) (owned_only _)
        (.finish True.intro no_values)
    · exact .outside _

variable {R : ActId → String → Prop} {c : SiteCode} {pt : SourcePt} {act : ActId}

theorem unknown_forms (none_ : c.base.source.fn? pt.fn = none) {prm : RowParams} :
    Forms Y R W (sourceRowOf prm c.base.source posInfo pt act) := by
  unfold sourceRowOf sourceRowWith
  split
  · exact .outside _
  · exact .outside _
  · rename_i found
    rw [none_] at found
    cases found

/-- The row at a point outside any member. -/
theorem plain_forms (lib : Supplies (fun q _ => q) c.base.params Y) (fns : SourceNames.Fns c.base.source)
    (puts : Puts W act R)
    (sets : ∀ f, c.base.source.fn? pt.fn = some f → ∀ pi, posInfo f pt.pos = some pi →
      PointPuts c.base.params c.base.source W act R pt pi)
    (fits : pt.caller = none → ∀ f, c.base.source.fn? pt.fn = some f → ∀ pi, posInfo f pt.pos = some pi →
      PointFits c.base.params c.base.source (R act) pt pi) :
    Forms Y R W (c.plainRow pt act) := by
  unfold SiteCode.plainRow
  split
  · rename_i none_
    exact unknown_forms none_
  · rename_i f fn
    repeat' first
      | exact header_forms
      | exact update_forms puts
      | exact edge_forms
      | exact source_forms lib fns puts (sets f) (fun plain _ pi info => fits plain f fn pi info) fn
      | split

/-- The code a member runs differs in what an assignment displaces alone. -/
theorem marking_fits {pi : PosInfo} {q : SourcePt} (fits : PointFits c.base.params c.base.source N q pi) :
    PointFits c.marking.base.params c.base.source N q pi :=
  ⟨fits.free, fits.whole, fits.held, fits.second, fun ph es i second stage e he =>
    ⟨(fits.listed ph es i second stage e he).whole, (fits.listed ph es i second stage e he).held,
      (fits.listed ph es i second stage e he).second⟩⟩

/-- A call that is a member evaluates its arguments in the launcher. -/
theorem callee_forms {caller : ActId}
    (fns : SourceNames.Fns c.base.source) (fits : ∀ f, c.base.source.fn? pt.fn = some f → ∀ pi,
      posInfo f pt.pos = some pi → PointFits c.base.params c.base.source (R caller) pt pi) :
    Forms Y R W (memberCallRow c.base.params c.base.source pt caller) := by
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
            have tidy := (SourceNames.posInfo_plain (SourceNames.fnOf fns fn) info).stmt
            exact call_forms here.free
              (KnownReferents.call_args ((here.whole (statementMove_none moves _ _ _)).alone (eq_of_beq kind) t rest kids) at_)
              (SourceNames.call_open fns at_ (SourceNames.single (SourceNames.first tidy kids))) fun _ no => nomatch no
        · exact .outside _
    · exact .outside _

/-! ## A wider condition on the owned bindings -/

section Wider

variable {prm : RowParams} {src : Source} {N' : String → Prop} {scope : List (String × String)}

theorem PlaceOk.mono {p : Tree} (h : PlaceOk scope N p) (sub : ∀ n, N n → N' n) : PlaceOk scope N' p :=
  fun n base => sub n (h n base)

theorem AtomOk.mono {a : Tree} (h : AtomOk prm src scope N a) (sub : ∀ n, N n → N' n) :
    AtomOk prm src scope N' a := by
  intro w p kids
  obtain ⟨kind, place, sets⟩ := h w p kids
  exact ⟨kind, place.mono sub, fun m set chosen => (sets m set chosen).mono sub⟩

private theorem args_mono {A B : Tree → Prop} {e : Tree} (h : KnownReferents.Args A e) (sub : ∀ a, A a → B a) :
    KnownReferents.Args B e := fun a mem => sub a (h a mem)

private theorem fits_mono {A B : Tree → Prop} {s : Tree} (h : Fits A s) (sub : ∀ a, A a → B a) : Fits B s where
  expr e found kind := args_mono (h.expr e found kind) sub
  exprs kind e mem := args_mono (h.exprs kind e mem) sub
  alone kind c l kids := args_mono (h.alone kind c l kids) sub
  tuple kind c found := args_mono (h.tuple kind c found) sub
  value v e form found := args_mono (h.value v e form found) sub
  right kind r e rhs found := args_mono (h.right kind r e rhs found) sub
  counted := h.counted

/-- The condition on a point's row under a weaker one on the bindings a
reference starts at. -/
theorem PointFits.mono {pi : PosInfo} {q : SourcePt} (h : PointFits prm src N q pi) (sub : ∀ n, N n → N' n) :
    PointFits prm src N' q pi where
  free := h.free
  whole moves := fits_mono (h.whole moves) fun _ ok => ok.mono sub
  held m moves a mem := (h.held m moves a mem).mono sub
  second m moves := ⟨(h.second m moves).1, fits_mono (h.second m moves).2 fun _ ok => ok.mono sub⟩
  listed ph es i second stage e mem :=
    let one := h.listed ph es i second stage e mem
    { whole := args_mono one.whole fun _ ok => ok.mono sub
      held := fun m moves a mem => (one.held m moves a mem).mono sub
      second := fun j m moves => ⟨(one.second j m moves).1, args_mono (one.second j m moves).2 fun _ ok => ok.mono sub⟩ }

end Wider

/-! ## Handing back -/

/-- A copy goes back to the variable it is of, which is no launch's private
argument. -/
theorem handed_only {ns : List String} {s t : Store} (names : ∀ n ∈ ns, ArgFree n)
    (h : Loop.Handed w own ns s t) (only : StoreOnly S s) : StoreOnly S t := by
  induction h with
  | done => exact only
  | skip _ _ _ ih => exact ih (fun n mem => names n (List.mem_cons_of_mem _ mem)) only
  | @put n ns s t v got _ _ ih =>
    refine ih (fun n mem => names n (List.mem_cons_of_mem _ mem)) fun r x found free => ?_
    by_cases eq : r = .binding (w.owner own n) n
    · subst r
      rw [Store.root?_setRoot_self] at found
      cases found
      exact only.get (p := Place.binding own n)
        (fun a m is => by cases is; exact (names n List.mem_cons_self).readable) got
    · rw [Store.root?_setRoot_other _ _ eq] at found
      exact only r x found free

/-- So a hand-back makes no slot under an opened state's name. -/
theorem handed_slots {ns : List String} {s t : Store} (names : ∀ n ∈ ns, ArgFree n)
    (h : Loop.Handed w own ns s t) {X : ActId → Prop} (only : SlotsUnopened X s) : SlotsUnopened X t := by
  induction h with
  | done => exact only
  | skip _ _ _ ih => exact ih (fun n mem => names n (List.mem_cons_of_mem _ mem)) only
  | @put n ns s t v got _ _ ih =>
    refine ih (fun n mem => names n (List.mem_cons_of_mem _ mem)) (only.setRoot _ _ fun _ a m is => ?_)
    cases is
    exact (names n List.mem_cons_self).opened

#print axioms member_forms
#print axioms plain_forms
#print axioms callee_forms
#print axioms handed_only

end Kernel.DescribeProof.RowTargets
