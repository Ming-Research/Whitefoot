module

public import Whitefoot.MemberSteps
public import Whitefoot.OwnProofs.MemberRows
public import Whitefoot.OwnProofs.NamedStep
public import Whitefoot.Realizes
public import Whitefoot.RowPoints
public import Whitefoot.StatementFrames

/-!
# A member's row as the step of the projected source

`RowsAlong.lean` compares a member's row, and a called function's, with the
source's row at the same point. The projected run executes the source's row with
its controls turned to its own points (`InOrder.row`). Here that comparison
becomes the step of `NamedStep.lean`: the two controls are one control under the
names `g` (`Beside`), and what is left to give is how the stack is read after it
(`Stacks`).
-/

@[expose] public section


namespace Kernel.NamedSteps

variable {P : Type} {g : Root → Root}

/-! ## One control under two namings -/

/-- The second control is the first under the names `g`, and `L` relates the
points the two go on at. -/
inductive Beside (g : Root → Root) (L : P → P → Prop) : Control P → Control P → Prop
  | goto {q q' : P} (on : L q q') : Beside g L (.goto q) (.goto q')
  | call (e : P) (args : List (String × Held)) (dests : List Place) {q q' : P}
      (on : L q q') :
      Beside g L (.call e args dests q)
        (.call e (args.map fun x => (x.1, x.2.renamed g)) (dests.map (Place.renamed g)) q')
  | ret (vs : List Owned) : Beside g L (.ret vs) (.ret vs)
  | tail (e : P) (args : List (String × Held)) (rel : List (Place × (Owned → List ObjId))) :
      Beside g L (.tail e args rel)
        (.tail e (args.map fun x => (x.1, x.2.renamed g)) (rel.map fun x => (x.1.renamed g, x.2)))
  | start (e : P) (args : List (String × Held)) (dest : Option Place)
      (walk : Option (Owned → List ObjId)) {q q' : P} (on : L q q') :
      Beside g L (.start e args dest q walk)
        (.start e (args.map fun x => (x.1, x.2.renamed g)) (dest.map (Place.renamed g)) q' walk)
  | join {q q' : P} (on : L q q') : Beside g L (.join q) (.join q')
  | joinOne (dest : Place) {q q' : P} (on : L q q') :
      Beside g L (.joinOne dest q) (.joinOne (dest.renamed g) q')
  | create (kind : ObjKind) (walk : Owned → List ObjId) (v : Owned) (dest : Place) {q q' : P}
      (on : L q q') :
      Beside g L (.create kind walk v dest q) (.create kind walk v (dest.renamed g) q')
  | share (o : ObjId) (dest : Place) {q q' : P} (on : L q q') :
      Beside g L (.share o dest q) (.share o (dest.renamed g) q')
  | scopeExit (ends : List String) (rel : List (Place × (Owned → List ObjId))) {q q' : P} (on : L q q') :
      Beside g L (.scopeExit ends rel q) (.scopeExit ends (rel.map fun x => (x.1.renamed g, x.2)) q')
  | atomicBegin (o : ObjId) {header header' : Atomic} {q q' : P} (on : L q q')
      (same : header' = namedHeader g header'.test header) :
      Beside g L (.atomicBegin o header q) (.atomicBegin o header' q')
  | atomicEnd {q q' : P} (on : L q q') : Beside g L (.atomicEnd q) (.atomicEnd q')
  | host (fn : HostFn) (vs : List Owned) (waits : Bool) (dest : Place) (writes : List Place)
      {q q' : P} (on : L q q') :
      Beside g L (.host fn vs waits dest writes q)
        (.host fn vs waits (dest.renamed g) (writes.map (Place.renamed g)) q')
  | endExecution (fn : HostFn) (vs : List Owned) (status : Held) (dest dest' : Option Place) :
      Beside g L (.endExecution fn vs status dest) (.endExecution fn vs status dest')

/-- A called function's control, in the function's own activation. -/
theorem beside_plain {L : P → P → Prop} {c c' : Control P} (along : RowsAlong.ControlAlong g c c')
    (goes : ∀ q ∈ c'.continuations, L q q) : Beside g L c c' := by
  cases along with
  | goto q => exact .goto (goes q List.mem_cons_self)
  | call e args dests q => exact .call e args dests (goes q List.mem_cons_self)
  | ret vs => exact .ret vs
  | tail e args rel => exact .tail e args rel
  | start e args dest q walk => exact .start e args dest walk (goes q List.mem_cons_self)
  | join q => exact .join (goes q List.mem_cons_self)
  | joinOne dest q => exact .joinOne dest (goes q List.mem_cons_self)
  | create kind walk v dest q => exact .create kind walk v dest (goes q List.mem_cons_self)
  | share o dest q => exact .share o dest (goes q List.mem_cons_self)
  | scopeExit ends rel q => exact .scopeExit ends rel (goes q List.mem_cons_self)
  | @atomicBegin o header header' q head =>
    refine .atomicBegin o (goes q List.mem_cons_self) ?_
    obtain ⟨only, words, test, beside⟩ := header
    obtain ⟨only', words', test', beside'⟩ := header'
    obtain ⟨b, r, w, _⟩ := head
    change beside' = beside at b
    change only' = only at r
    change words' = words.map (Place.renamed g) at w
    subst b r w
    rfl
  | atomicEnd q => exact .atomicEnd (goes q List.mem_cons_self)
  | host fn vs waits dest writes q => exact .host fn vs waits dest writes (goes q List.mem_cons_self)
  | endExecution fn vs v dest => exact .endExecution fn vs (.owned v) dest _

section Member

variable (w : MemberAt) (own : ActId)

/-- The controls a member's own statement can end with: it returns to no caller
and has no contexts of its own to start or to join [PAR-1, PAR-2]. -/
def staysInside : Control P → Bool
  | .ret _ | .tail .. | .start .. | .join _ | .joinOne .. => false
  | _ => true

private theorem args_named {g f : Root → Root} (names : w.Reads own g f) (args : List (String × Held)) :
    (w.args own args).map (fun x => (x.1, x.2.renamed g)) = RowsAlong.argsRenamed f args := by
  unfold MemberAt.args RowsAlong.argsRenamed
  rw [List.map_map]
  exact List.map_congr_left fun x _ => congrArg (Prod.mk x.1) (w.held_renamed own names.place x.2)

private theorem places_named {g f : Root → Root} (names : w.Reads own g f) (ps : List Place) :
    (ps.map (w.place own)).map (Place.renamed g) = ps.map (Place.renamed f) := by
  rw [List.map_map]
  exact List.map_congr_left fun p _ => names.place p

/-! In the activation that reached the site a member names its places as the
source does. -/

private theorem site_place (p : Place) : w.atSite.place w.base p = p := by
  obtain ⟨r, path⟩ := p
  cases r with
  | binding a x =>
    have home : w.atSite.home w.base x = w.base := by
      simp [MemberAt.home, MemberAt.keeps, MemberAt.atSite, MemberAt.whole]
    by_cases same : a = w.base
    · subst same
      simp [MemberAt.place, home]
    · simp [MemberAt.place, same]
  | _ => rfl

private theorem site_places (ps : List Place) : ps.map (w.atSite.place w.base) = ps := by
  rw [show w.atSite.place w.base = id from funext (site_place w)]
  exact List.map_id ps

private theorem site_held (v : Held) : w.atSite.held w.base v = v := by
  cases v with
  | owned _ => rfl
  | ref p ks =>
    change Held.ref (w.atSite.place w.base p) (ks.map (w.atSite.place w.base)) = .ref p ks
    rw [site_places, site_place]
  | range b es ks =>
    change Held.range ⟨w.atSite.place w.base b.toPlace, b.start⟩ (es.map (w.atSite.place w.base))
      (ks.map (w.atSite.place w.base)) = .range b es ks
    rw [site_places, site_places, site_place]

private theorem site_args (args : List (String × Held)) : w.atSite.args w.base args = args := by
  unfold MemberAt.args
  rw [show (fun a : String × Held => (a.1, w.atSite.held w.base a.2)) = id from
    funext fun a => congrArg (Prod.mk a.1) (site_held w a.2)]
  exact List.map_id args

private theorem lookup_keys (b : ActId) (x : String) : ∀ xs : List (String × ActId),
    ((xs.map fun e => (e.1, b)).lookup x).isSome = (xs.lookup x).isSome
  | [] => rfl
  | (y, a) :: xs => by
    rw [List.map_cons, List.lookup_cons, List.lookup_cons]
    cases x == y with
    | true => rfl
    | false => exact lookup_keys b x xs

private theorem site_outer (x : String) : w.atSite.isOuter x = w.isOuter x := lookup_keys w.base x w.outer

/-- A release left to the starting strand is left to it under either name, where
the row names what was declared outside in the member's own activation. -/
private theorem left_named {f : Root → Root} (map : RootMap f)
    (to : ∀ x, f (.binding own x) = .binding w.base x) {ends : List String} {p : Place}
    (mine : ∀ a x, p.root = .binding a x → w.isOuter x = true → ends.contains x = true → a = own) :
    w.atSite.leftToStarter w.base ends (p.renamed f) = w.leftToStarter own ends p := by
  obtain ⟨r, path⟩ := p
  cases r with
  | binding a x =>
    by_cases same : a = own
    · subst same
      show (match f (.binding a x) with
        | .binding b y => decide (b = w.base) && w.atSite.isOuter y && ends.contains y
        | _ => false) = (decide (a = a) && w.isOuter x && ends.contains x)
      rw [to x]
      show (decide (w.base = w.base) && w.atSite.isOuter x && ends.contains x) = _
      rw [site_outer, decide_eq_true rfl, decide_eq_true rfl]
    · obtain ⟨b, e⟩ := map.binding a x
      show (match f (.binding a x) with
        | .binding b y => decide (b = w.base) && w.atSite.isOuter y && ends.contains y
        | _ => false) = (decide (a = own) && w.isOuter x && ends.contains x)
      rw [e]
      show (decide (b = w.base) && w.atSite.isOuter x && ends.contains x) = _
      rw [site_outer, decide_eq_false same]
      cases outer : w.isOuter x with
      | false => rw [Bool.and_false, Bool.and_false]
      | true =>
        cases gone : ends.contains x with
        | false => rw [Bool.and_false, Bool.and_false]
        | true => exact absurd (mine a x rfl outer gone) same
  | state o => simp only [MemberAt.leftToStarter, Place.renamed, map.state]
  | constant x => simp only [MemberAt.leftToStarter, Place.renamed, map.constant]
  | frozen o => simp only [MemberAt.leftToStarter, Place.renamed, map.frozen]
  | word o => simp only [MemberAt.leftToStarter, Place.renamed, map.word]

private theorem releases_named {g f : Root → Root} (names : w.Reads own g f) (map : RootMap f)
    (to : ∀ x, f (.binding own x) = .binding w.base x) {ends : List String}
    {rel : List (Place × (Owned → List ObjId))}
    (mine : ∀ e ∈ rel, ∀ a x, e.1.root = .binding a x → w.isOuter x = true → ends.contains x = true →
      a = own) :
    w.atSite.releases w.base ends (RowsAlong.releasesRenamed f rel) =
      (w.releases own ends rel).map fun x => (x.1.renamed g, x.2) := by
  unfold MemberAt.releases RowsAlong.releasesRenamed
  rw [show (fun e : Place × (Owned → List ObjId) => (w.atSite.place w.base e.1, e.2)) = id from
    funext fun e => congrArg (·, e.2) (site_place w e.1), List.map_id, List.filter_map, List.map_map]
  have same : rel.filter ((fun e => !w.atSite.leftToStarter w.base ends e.1) ∘ fun e => (e.1.renamed f, e.2)) =
      rel.filter fun e => !w.leftToStarter own ends e.1 :=
    List.filter_congr fun e mem => congrArg (!·) (left_named w own map to (mine e mem))
  rw [same]
  exact List.map_congr_left fun x _ => congrArg (·, x.2) (names.place x.1).symm

/-- A member's control and its statement's in the activation that reached the
site. Both leave to the starting strand the bindings declared outside the
member. -/
theorem beside_member {L : SourcePt → SourcePt → Prop} {g f : Root → Root} (names : w.Reads own g f)
    (map : RootMap f) (to : ∀ x, f (.binding own x) = .binding w.base x) {c c' : Control SourcePt}
    (along : RowsAlong.ControlAlong f c c') (stays : staysInside c = true)
    (goes : ∀ q ∈ c'.continuations, L (w.next q) (w.atSite.next q))
    (mine : ∀ ends rel q, c = .scopeExit ends rel q → ∀ e ∈ rel, ∀ a x, e.1.root = .binding a x →
      w.isOuter x = true → ends.contains x = true → a = own) :
    Beside g L (w.control own c) (w.atSite.control w.base c') := by
  cases along with
  | goto q => exact .goto (goes q List.mem_cons_self)
  | call e args dests q =>
    show Beside g L _ (.call e (w.atSite.args w.base (RowsAlong.argsRenamed f args))
      ((dests.map (Place.renamed f)).map (w.atSite.place w.base)) (w.atSite.next q))
    rw [site_args, site_places, ← args_named w own names, ← places_named w own names]
    exact .call e _ _ (goes q List.mem_cons_self)
  | ret vs => cases stays
  | tail e args rel => cases stays
  | start e args dest q walk => cases stays
  | join q => cases stays
  | joinOne dest q => cases stays
  | create kind walk v dest q =>
    show Beside g L _ (.create kind walk v (w.atSite.place w.base (dest.renamed f)) (w.atSite.next q))
    rw [site_place, ← names.place]
    exact .create kind walk v _ (goes q List.mem_cons_self)
  | share o dest q =>
    show Beside g L _ (.share o (w.atSite.place w.base (dest.renamed f)) (w.atSite.next q))
    rw [site_place, ← names.place]
    exact .share o _ (goes q List.mem_cons_self)
  | scopeExit ends rel q =>
    show Beside g L _ (.scopeExit (ends.filter fun x => !w.atSite.isOuter x)
      (w.atSite.releases w.base ends (RowsAlong.releasesRenamed f rel)) (w.atSite.next q))
    rw [releases_named w own names map to (mine ends rel q rfl),
      show (fun x => !w.atSite.isOuter x) = fun x => !w.isOuter x from funext fun x => congrArg (!·) (site_outer w x)]
    exact .scopeExit _ _ (goes q List.mem_cons_self)
  | @atomicBegin o header header' q head =>
    refine .atomicBegin o (goes q List.mem_cons_self) ?_
    have words := head.words
    rw [← places_named w own names] at words
    have b := head.beside
    have r := head.readOnly
    show ({ header' with
        words := header'.words.map (w.atSite.place w.base)
        test := fun vs => w.atSite.test w.base (header'.test vs) } : Atomic) =
      { header with
        words := (header.words.map (w.place own)).map (Place.renamed g)
        test := fun vs => w.atSite.test w.base (header'.test vs) }
    rw [site_places, words, b, r]
  | atomicEnd q => exact .atomicEnd (goes q List.mem_cons_self)
  | host fn vs waits dest writes q =>
    show Beside g L _ (.host fn vs waits (w.atSite.place w.base (dest.renamed f))
      ((writes.map (Place.renamed f)).map (w.atSite.place w.base)) (w.atSite.next q))
    rw [site_place, site_places, ← names.place, ← places_named w own names]
    exact .host fn vs waits _ _ (goes q List.mem_cons_self)
  | endExecution fn vs v dest => exact .endExecution fn vs (.owned v) _ _

private theorem row_plain {c : Control SourcePt} (plain : c.isTail = false) :
    w.row own (.finish c) = .finish (w.control own c) := by
  cases c <;> first | rfl | cases plain

/-- The rows of a member and of its statement in the activation that reached the
site make the same accesses, where the source's rows do and transfer nowhere.
The source's rows may ask of each value read what holds of the member's. -/
theorem rows_atSite {g f : Root → Root} (names : w.Reads own g f) {C : Control SourcePt → Control SourcePt → Prop}
    (plain : ∀ d d', C d d' → d.isTail = false ∧ d'.isTail = false) {ok : Held → Prop}
    (accept : ∀ v, MemberAt.Sound g f v → ok v) {r r' : Row SourcePt}
    (along : RowAlong f ok (fun _ _ => False) C r r') :
    RowAlong g (MemberAt.Sound g f) (fun _ _ => False)
      (fun c c' => ∃ d d', c = w.control own d ∧ c' = w.atSite.control w.base d' ∧ C d d')
      (w.row own r) (w.atSite.row w.base r') := by
  have to := names.place
  have into := w.held_renamed own to
  have sound : ∀ h, MemberAt.Sound g f (w.held own h) := fun h =>
    (into h).trans (w.held_renamed own names.again h).symm
  induction along with
  | @read p k l h ih =>
    show RowAlong g _ _ _ (.read (w.place own p) fun v => w.row own (k v))
      (.read (w.atSite.place w.base (p.renamed f)) fun v => w.atSite.row w.base (l v))
    rw [site_place, ← to p]
    exact .read _ fun v hv => by rw [hv]; exact ih v (accept v hv)
  | @consume p mark k l h ih =>
    show RowAlong g _ _ _ (.consume (w.place own p) (fun v => w.row own (k v)) mark)
      (.consume (w.atSite.place w.base (p.renamed f)) (fun v => w.atSite.row w.base (l v)) mark)
    rw [site_place, ← to p]
    exact .consume _ mark fun v hv => by rw [hv]; exact ih v (accept v hv)
  | @write p v n n' hv h ih =>
    show RowAlong g _ _ _ (.write (w.place own p) (w.held own v) (w.row own n))
      (.write (w.atSite.place w.base (p.renamed f)) (w.atSite.held w.base (v.renamed f)) (w.atSite.row w.base n'))
    rw [site_place, site_held, ← to p, ← into v]
    exact .write _ _ (sound v) ih
  | @claim p u u' k l hu ho h ih =>
    show RowAlong g _ _ _ (.claim (w.place own p) (fun v => (u v).map (w.held own)) fun v => w.row own (k v))
      (.claim (w.atSite.place w.base (p.renamed f)) (fun v => (u' v).map (w.atSite.held w.base))
        fun v => w.atSite.row w.base (l v))
    rw [site_place, ← to p]
    refine .claim _ (fun v hv => ?_) (fun v x _ e => ?_) fun v hv => by rw [hv]; exact ih v (accept v hv)
    · show (u' (v.renamed g)).map (w.atSite.held w.base) = ((u v).map (w.held own)).map (Held.renamed g)
      rw [hv, hu v (accept v hv)]
      cases u v with
      | none => rfl
      | some x => exact congrArg some ((site_held w _).trans (into x).symm)
    · obtain ⟨y, _, rfl⟩ := Option.map_eq_some_iff.mp e
      exact sound y
  | outside why => exact .outside why
  | refused h => exact h.elim
  | @finish c c' h =>
    rw [row_plain w own (plain c c' h).1, row_plain w.atSite w.base (plain c c' h).2]
    exact .finish ⟨c, c', rfl, rfl, h⟩

end Member

/-- What holds of each end of the first row may be used where the two rows'
ends are compared. -/
theorem along_ends {g : Root → Root} {ok : Held → Prop} {D : String → Control P → Prop}
    {C : Control P → Control P → Prop} {Q : Control P → Prop} {r r' : Row P} (along : RowAlong g ok D C r r') :
    RowFinishes Q r → RowAlong g ok D (fun c c' => C c c' ∧ Q c) r r' := by
  induction along with
  | read p _ ih =>
    intro ends
    cases ends with
    | read _ _ goes => exact .read p fun v hv => ih v hv (goes v)
  | consume p mark _ ih =>
    intro ends
    cases ends with
    | consume _ _ goes => exact .consume p mark fun v hv => ih v hv (goes v)
  | write p v hv _ ih =>
    intro ends
    cases ends with
    | write _ _ _ goes => exact .write p v hv (ih goes)
  | claim p hu ho _ ih =>
    intro ends
    cases ends with
    | claim _ _ _ goes => exact .claim p hu ho fun v hv => ih v hv (goes v)
  | outside why => exact fun _ => .outside why
  | refused h => exact fun _ => .refused h
  | finish h =>
    intro ends
    cases ends with
    | finish _ goes => exact .finish ⟨h, goes⟩

/-! ## The stack after the control -/

/-- How `k` reads the stack after a control that goes on at `q` where the
source's goes on at `q'`, or that enters a function at `e`. Only a frame that runs
a function's own code returns, transfers, starts contexts or joins them, and
only for it does the source's frame have the same results and contexts to wait
for (`alone`). -/
structure Stacks (g : Root → Root) (L : P → P → Prop) (E : P → Prop) (p : P → InOrder.Point P)
    (k : List (Frame P) → List (Frame (InOrder.Point P))) (counts : StrandId → Counts) (a : Frame P)
    (as : List (Frame P)) (b : Frame (InOrder.Point P)) (bs : List (Frame (InOrder.Point P))) : Prop where
  point : ∀ q q', L q q' → p q = .own q'
  here : ∀ q q', L q q' → k ({ a with point := q } :: as) = { b with point := .own q' } :: bs
  calls : ∀ q q', L q q' → ∀ e, E e → ∀ dests,
    k ({ point := e, act := (a.origin, (counts a.origin).acts), dests, origin := a.origin } ::
        { a with point := q } :: as) =
      { point := .own e, act := (a.origin, (counts a.origin).acts), dests := dests.map (Place.renamed g),
        origin := a.origin } :: { b with point := .own q' } :: bs

/-- What the stack of a frame of a function's own code has besides. -/
structure Alone (g : Root → Root) (L : P → P → Prop) (E : P → Prop)
    (k : List (Frame P) → List (Frame (InOrder.Point P))) (counts : StrandId → Counts) (a : Frame P)
    (as : List (Frame P)) (b : Frame (InOrder.Point P)) (bs : List (Frame (InOrder.Point P))) : Prop where
  act : b.act = a.act
  dests : b.dests = a.dests.map (Place.renamed g)
  children : b.children = a.children
  below : k as = bs
  fixed : Fixed g a.act
  waits : ∀ ch, k ({ a with children := ch } :: as) = { b with children := ch } :: bs
  onward : ∀ q q', L q q' → ∀ ch,
    k ({ a with point := q, children := ch } :: as) = { b with point := .own q', children := ch } :: bs
  first : ∀ e, E e → ∀ child, k [contextFrame e child] = [contextFrame (.own e) child]
  again : ∀ e, E e →
    k ({ point := e, act := (a.origin, (counts a.origin).acts), dests := a.dests, origin := a.origin } :: as) =
      { point := .own e, act := (a.origin, (counts a.origin).acts), dests := b.dests, origin := a.origin } :: bs

/-- The two controls lead on alike: the step theorem's condition. -/
theorem Beside.onward {L : P → P → Prop} {E : P → Prop} {p : P → InOrder.Point P}
    {k : List (Frame P) → List (Frame (InOrder.Point P))} {test : List Held → Test} {env env' : Env}
    {counts : StrandId → Counts} {a : Frame P} {as : List (Frame P)} {b : Frame (InOrder.Point P)}
    {bs : List (Frame (InOrder.Point P))} {ctl ctl' : Control P} {pt : P} (beside : Beside g L ctl ctl')
    (S : Stacks g L E p k counts a as b bs) (A : staysInside ctl' = false → Alone g L E k counts a as b bs)
    (enters : ∀ e ∈ ctl'.entries, E e) (empty : ∀ fs, (k fs).isEmpty = fs.isEmpty)
    (fix : Fixed g (a.origin, (counts a.origin).acts))
    (fresh : Fixed g (a.origin ++ [(counts a.origin).started], 0))
    (tested : ∀ o header q, ctl' = .atomicBegin o header q → test = header.test)
    (gives : ∀ fn vs dest writes q, ctl = .host fn vs false dest writes q →
      Delivers g env env' a.origin (counts a.origin).hostCalls writes.length) :
    Onward g p k test env env' counts a as b bs ctl (InOrder.control pt none ctl') := by
  cases beside with
  | goto on => exact .goto (S.here _ _ on)
  | call e args ds on => exact .call fix (S.calls _ _ on e (enters e List.mem_cons_self) ds)
  | ret vs =>
    have alone := A rfl
    have same : b.children.isEmpty = a.children.isEmpty := by rw [alone.children]
    cases as with
    | nil =>
      have none_ : bs = [] := by
        rw [← alone.below]
        exact List.isEmpty_iff.mp (empty [])
      exact .lastRet rfl none_ alone.act alone.fixed same
    | cons c cs =>
      cases bs with
      | nil =>
        have no := empty (c :: cs)
        rw [alone.below] at no
        cases no
      | cons d ds => exact .ret rfl rfl alone.act alone.fixed same alone.dests alone.below
  | tail e args rel =>
    have alone := A rfl
    exact .tail alone.act (by rw [alone.children]) fix (alone.again e (enters e List.mem_cons_self))
  | start e args dest walk on =>
    have alone := A rfl
    refine .start fresh (alone.first e (enters e List.mem_cons_self) _) ?_
    rw [alone.children]
    exact alone.onward _ _ on _
  | @join q q' on =>
    have alone := A rfl
    have made : Onward g p k test env env' counts a as b bs (.join q) (.join (p q)) :=
      .join alone.children (alone.waits [])
    rw [S.point q q' on] at made
    exact made
  | @joinOne dest q q' on =>
    have alone := A rfl
    have made : Onward g p k test env env' counts a as b bs (.joinOne dest q) (.joinOne (dest.renamed g) (p q)) :=
      .joinOne alone.children fun i => alone.waits _
    rw [S.point q q' on] at made
    exact made
  | create kind walk v dest on => exact .create (S.here _ _ on)
  | share o dest on => exact .share (S.here _ _ on)
  | scopeExit ends rel on => exact .scopeExit (S.here _ _ on)
  | @atomicBegin o header header' q q' on head =>
    have made : Onward g p k test env env' counts a as b bs (.atomicBegin o header q)
        (.atomicBegin o (namedHeader g test header) (p q)) := .atomicBegin
    rw [S.point q q' on, tested o header' q' rfl, ← head] at made
    rw [tested o header' q' rfl]
    exact made
  | atomicEnd on => exact .atomicEnd (S.here _ _ on)
  | @host fn vs waits dest writes q q' on =>
    have here := S.here _ _ on
    cases waits with
    | false => exact .host (gives _ _ _ _ _ rfl) here
    | true =>
      have made : Onward g p k test env env' counts a as b bs (.host fn vs true dest writes q)
          (.host fn vs true (dest.renamed g) (writes.map (Place.renamed g)) (p q)) :=
        .hostWaits (by rw [S.point q q' on]; exact here)
      rw [S.point q q' on] at made
      exact made
  | endExecution fn vs status dest dest' => exact .endExecution

/-! ## The row -/

/-- The row the projected run executes from the renamed store, where the source's
row follows the machine's: the same accesses, and the source's control turned to
the projected points. -/
theorem Reading.mappedRow {Q : Type} {k : List (Frame P) → List (Frame Q)} {f : Strand P → Strand Q}
    {m : Machine P} {n : Machine Q} (h : Reading g f m n) (R : Names g) (F : StrandMap g k f) {ok : Held → Prop}
    (owned : ∀ v, ok (.owned v)) {D : String → Control P → Prop} {C : Control P → Control P → Prop}
    {st : Strand P} (straight : st.redirect = []) (held : ∀ r v, m.store.root? r = some v → ok v) {row row' : Row P}
    (along : RowAlong g ok D C row row') {t : Store} {es : List RowEvent} {ctl : Control P} {pt : P}
    (ran : execRow st.reach row m.store [] = .ok t es ctl) :
    ∃ ctl', C ctl ctl' ∧ execRow st.reach (InOrder.row (InOrder.control pt none) row') n.store [] =
      .ok (t.renamed g) (es.map (RowEvent.renamed g)) (InOrder.control pt none ctl') := by
  obtain ⟨ctl', same, ends, _⟩ := h.row R F owned straight held along ran
  rw [F.reach] at same
  refine ⟨ctl', ends, ?_⟩
  rw [InOrder.exec, same]
  rfl

#print axioms beside_plain
#print axioms beside_member
#print axioms rows_atSite
#print axioms Beside.onward
#print axioms Reading.mappedRow

end Kernel.NamedSteps
