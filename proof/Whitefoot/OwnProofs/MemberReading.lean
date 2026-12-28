import Whitefoot.OwnProofs.MemberStanding

/-!
# The frames chapter 7 reads on a strand

The induction shows one frame for each activation of a strand (`stack`), at
points of its own. A definition of the relation reads the same frames at
points of the code (`readFrames`), and the frame of the execution that speaks
for each (`speakers`). Here the three agree on a stack that stands, and what
the relation asks of a control reads it apart from its points (`shape`).
-/

namespace Kernel

section
variable {P Ty : Type} [PointReading P]

/-- Frame `f` above frames already read. A member takes the place of the
frame of the activation it is a statement of, at its own point or, where it has
ended, at the point of the frame its return exposes. -/
def readOver (n : NodeMap P Ty) (f : Frame P) : List (Frame P) → List (Frame P)
  | [] => [f]
  | g :: rest =>
    if f.act != f.readAct && f.readAct == g.act then
      { g with point := if (n.memberEnd f.point).isSome then g.point else f.point, origin := f.origin } :: rest
    else f :: g :: rest

/-- A strand's frames with its members read as statements of the activation
that reached their group: one frame for each activation, at the point whose
input state its bindings have. -/
def readFrames (n : NodeMap P Ty) (fs : List (Frame P)) : List (Frame P) := fs.foldr (readOver n) []

/-- The frames of a strand that speak for the activations they are read in:
of those read in one, the topmost. -/
def speakers (fs : List (Frame P)) : List (Frame P) :=
  fs.foldr (fun f gs =>
    match gs with
    | [] => [f]
    | g :: rest => if f.act != f.readAct && f.readAct == g.readAct then f :: rest else f :: g :: rest) []

omit [PointReading P] in
private theorem first_of (gs : List (Frame P)) : gs = [] ∨ ∃ g rest, gs = g :: rest := by
  cases gs with
  | nil => exact .inl rfl
  | cons g rest => exact .inr ⟨g, rest, rfl⟩

theorem readFrames_own (n : NodeMap P Ty) {f : Frame P} {rest : List (Frame P)} (here : f.readAct = f.act) :
    readFrames n (f :: rest) = f :: readFrames n rest := by
  change readOver n f (readFrames n rest) = _
  rcases first_of (readFrames n rest) with e | ⟨g, gs, e⟩ <;> rw [e] <;> simp [readOver, here]

theorem speakers_own {f : Frame P} {rest : List (Frame P)} (here : f.readAct = f.act) :
    speakers (f :: rest) = f :: speakers rest := by
  have unfold_ : speakers (f :: rest) = match speakers rest with
    | [] => [f]
    | g :: gs => if f.act != f.readAct && f.readAct == g.readAct then f :: gs else f :: g :: gs := rfl
  rw [unfold_]
  rcases first_of (speakers rest) with e | ⟨g, gs, e⟩ <;> rw [e] <;> simp [here]

/-- Where every frame reads its own activation the frames are read as they
are. -/
theorem readFrames_plain (n : NodeMap P Ty) {fs : List (Frame P)} (plain : ∀ f ∈ fs, f.readAct = f.act) :
    readFrames n fs = fs := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    rw [readFrames_own n (plain f List.mem_cons_self), ih fun g mem => plain g (List.mem_cons_of_mem _ mem)]

theorem speakers_plain {fs : List (Frame P)} (plain : ∀ f ∈ fs, f.readAct = f.act) : speakers fs = fs := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    rw [speakers_own (plain f List.mem_cons_self), ih fun g mem => plain g (List.mem_cons_of_mem _ mem)]

end

/-! ## A control apart from its points -/

/-- A control without its points. A launch goes on at its first member. -/
def Control.shape {P : Type} : Control P → Control Unit
  | .goto _ => .goto ()
  | .call _ args dests _ => .call () args dests ()
  | .ret rs => .ret rs
  | .tail _ args rel => .tail () args rel
  | .start _ args dest _ walk => .start () args dest () walk
  | .join _ => .join ()
  | .joinOne dest _ => .joinOne dest ()
  | .overlap _ _ _ => .goto ()
  | .create kind walk val dest _ => .create kind walk val dest ()
  | .share o dest _ => .share o dest ()
  | .close handle dest _ => .close handle dest ()
  | .scopeExit ends rel _ => .scopeExit ends rel ()
  | .atomicBegin o header _ => .atomicBegin o header ()
  | .atomicEnd _ => .atomicEnd ()
  | .host name args waits dest writes _ => .host name args waits dest writes ()
  | .input dest _ => .input dest ()
  | .endExecution name args status dest => .endExecution name args status dest

section
variable {P Q Ty : Type} (ctl : Control P)

theorem pendingDest_shape : ctl.shape.pendingDest = ctl.pendingDest := by cases ctl <;> rfl

theorem carriedHandles_shape : ctl.shape.carriedHandles = ctl.carriedHandles := by cases ctl <;> rfl

theorem exitReleases_shape : ctl.shape.exitReleases = ctl.exitReleases := by cases ctl <;> rfl

theorem hostHandles_shape (env : Env) (o : StrandId) (cs : Counts) (s : Store) :
    ctl.shape.hostHandles env o cs s = ctl.hostHandles env o cs s := by cases ctl <;> rfl

variable [DecidableEq Ty]

omit [DecidableEq Ty] in
theorem retFits_shape (c : Ctx Ty) : retFits c ctl.shape = retFits c ctl := by cases ctl <;> rfl

theorem callArgsMatch_shape (c : Ctx Ty) (prog : OwnProgram Ty) (val : Valuation) (store : Store) (act : ActId)
    (st0 : AState Ty) (evs : List (Ev Ty)) (rows : List RowEvent) :
    callArgsMatch c prog val store act st0 evs rows ctl.shape =
      callArgsMatch c prog val store act st0 evs rows ctl := by
  unfold callArgsMatch
  cases ctl <;> rcases evs.getLast? with _ | e <;>
    first | rfl | (cases e <;> first | rfl | (rename_i tail; cases tail <;> rfl))

theorem tailValuesMatch_shape (kw : ReadWidths) (c : Ctx Ty) (before : Nat → Option Store) (accs : List Access)
    (st0 : AState Ty) (evs : List (Ev Ty)) :
    tailValuesMatch kw c before accs st0 evs ctl.shape = tailValuesMatch kw c before accs st0 evs ctl := by
  cases ctl <;> rfl

theorem writesMatchSourcesFrom_shape (kw : ReadWidths) (c : Ctx Ty) (before : Nat → Option Store)
    (accs : List Access) (k n : Nat) (st : AState Ty) (evs : List (Ev Ty)) :
    writesMatchSourcesFrom kw c before accs ctl.shape k n st evs =
      writesMatchSourcesFrom kw c before accs ctl k n st evs := by
  induction evs generalizing k n st with
  | nil => rfl
  | cons e es ih =>
    unfold writesMatchSourcesFrom
    rw [ih]
    cases e <;> first | rfl | (cases ctl <;> rfl)

theorem stepLeaves_shape (c : Ctx Ty) (prog : OwnProgram Ty) (val : Valuation) (st : Store) (act : ActId)
    (before : Nat → Option Store) (st0 : AState Ty) (node : Node Ty) (store : Store) (evs : List RowEvent) :
    stepLeaves c prog val st act before st0 node store evs ctl.shape =
      stepLeaves c prog val st act before st0 node store evs ctl := by
  unfold stepLeaves writesMatchSources
  rw [callArgsMatch_shape, tailValuesMatch_shape, pendingDest_shape, retFits_shape, writesMatchSourcesFrom_shape]

omit [DecidableEq Ty] in
theorem openStateFit_shape (c : Ctx Ty) (entry after : Store) (act : ActId) (node : Node Ty) :
    openStateFit c entry after act node ctl.shape = openStateFit c entry after act node ctl := by
  unfold openStateFit
  cases ctl with
  | call _ _ ds _ =>
    rcases ds with _ | ⟨d, _ | ⟨d', ds⟩⟩ <;> rcases node.evs.getLast? with _ | e <;>
      first | rfl | (cases e <;> rfl)
  | _ => rcases node.evs.getLast? with _ | e <;> first | rfl | (cases e <;> rfl)

theorem handlesHandedOn_shape (kw : ReadWidths) (c : Ctx Ty) (prog : OwnProgram Ty) (st : AState Ty)
    (before : Nat → Option Store) (accs : List Access) (k n : Nat) (e : Ev Ty) :
    handlesHandedOn kw c prog st before accs ctl.shape k n e = handlesHandedOn kw c prog st before accs ctl k n e := by
  unfold handlesHandedOn
  cases e with
  | init _ s | assign _ s | share _ s _ => cases s <;> cases ctl <;> rfl
  | call _ _ _ _ tail => cases tail <;> cases ctl <;> rfl
  | _ => cases ctl <;> rfl

theorem handleTypesKept_shape (kw : ReadWidths) (c : Ctx Ty) (prog : OwnProgram Ty) (before : Nat → Option Store)
    (accs : List Access) (k n : Nat) (st : AState Ty) (evs : List (Ev Ty)) :
    handleTypesKeptFrom kw c prog before accs ctl.shape k n st evs =
      handleTypesKeptFrom kw c prog before accs ctl k n st evs := by
  induction evs generalizing k n st with
  | nil => rfl
  | cons e es ih =>
    unfold handleTypesKeptFrom
    rw [ih, handlesHandedOn_shape]

end

namespace InOrder

section
variable {P Ty : Type}

/-- The reading of a control changes its points alone. -/
theorem control_shape (pt : P) (k : Option (ActId × List (Frame P))) (ctl : Control P) :
    (control pt k ctl).shape = ctl.shape := by
  cases ctl with
  | overlap ms =>
    cases ms with
    | nil => rfl
    | cons x xs => cases x; rfl
  | _ => rfl

/-- So does the source's own. -/
theorem read_shape [PointReading P] {b : Body Ty} {fn k : Nat} {n : NodeMap P Ty} {f : Frame P}
    {rest : List (Frame P)} {node : Node Ty} {ctl seen : Control P}
    (ok : MemberControl.read b fn n f rest k node ctl = some seen) : seen.shape = ctl.shape := by
  by_cases here : f.readAct = f.act
  · cases ctl with
    | overlap ms cells next =>
      cases ms with
      | nil => cases ok
      | cons x xs =>
        obtain ⟨p, args⟩ := x
        simp only [MemberControl.read] at ok
        split at ok <;> cases ok
        rfl
    | _ =>
      simp only [MemberControl.read, here, beq_self_eq_true, ↓reduceIte] at ok
      cases ok
      rfl
  · have different : (f.readAct == f.act) = false := beq_eq_false_iff_ne.mpr here
    cases ctl with
    | overlap ms cells next =>
      cases ms with
      | nil => cases ok
      | cons x xs =>
        obtain ⟨p, args⟩ := x
        simp only [MemberControl.read] at ok
        split at ok <;> cases ok
        rfl
    | call entry args dests resume =>
      cases dests with
      | cons => simp [MemberControl.read, different] at ok
      | nil =>
        cases rest with
        | nil => simp [MemberControl.read, different] at ok
        | cons g gs =>
          simp only [MemberControl.read, different, Bool.false_eq_true, ↓reduceIte] at ok
          split at ok <;> cases ok
          rfl
    | _ => simp [MemberControl.read, different] at ok

end

/-! ## The frames read agree -/

/-- The activation and the node a frame is read at. -/
def key {P Ty : Type} (n : NodeMap P Ty) (f : Frame P) : ActId × Option (Nat × Nat) := (f.act, n f.point)

section
variable {C P Ty : Type} [Code C P] [PointReading P] {n : NodeMap P Ty} {prog : OwnProgram Ty} {s : StrandId}
  (code : C)

include code in
theorem standing_keys {fs : List (Frame P)} (h : Standing n prog s fs) :
    (readFrames n fs).map (key n) = (stack n fs).map (key (nodes n)) := by
  induction h with
  | nil => rfl
  | @own f rest here _ _ ih =>
    rw [readFrames_own n here, show stack n (f :: rest) = push n f (stack n rest) from rfl, own_push n f _ here,
      List.map_cons, List.map_cons, ih]
    rfl
  | @member f below tail diff same ds cs _ _ goes _ here rest _ ih =>
    obtain ⟨k, ks, shape, _, act, at_, _⟩ := speaking_head code (rest.speaks code goes)
    have reads := same.trans act.symm
    rw [shape] at ih
    change (readFrames n (below :: tail)).map (key n) = _ at ih
    cases read : readFrames n (below :: tail) with
    | nil => rw [read] at ih; cases ih
    | cons h hs =>
      rw [read, List.map_cons, List.map_cons] at ih
      obtain ⟨first, later⟩ := List.cons.inj ih
      have acts : h.act = k.act := congrArg Prod.fst first
      have node : n h.point = nodes n k.point := congrArg Prod.snd first
      have test : (f.act != f.readAct && f.readAct == h.act) = true := by
        rw [Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
        exact ⟨diff, reads.trans acts.symm⟩
      rw [show readFrames n (f :: below :: tail) = readOver n f (readFrames n (below :: tail)) from rfl, read,
        show stack n (f :: below :: tail) = push n f (stack n (below :: tail)) from rfl, shape,
        member_push n f k ks diff reads ds cs]
      simp only [readOver, test, ↓reduceIte, List.map_cons, later]
      refine congrArg (· :: ks.map (key (nodes n))) (Prod.ext (acts.trans reads.symm) ?_)
      cases ended : n.memberEnd f.point with
      | none =>
        simp only [key, represent, ended, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
        rfl
      | some p =>
        rcases here with none_ | ends
        · rw [ended] at none_
          cases none_
        · simp only [key, represent, ended, Option.isSome_some, ↓reduceIte]
          exact (node.trans at_).trans (resume_node ends).1.symm

include code in
theorem standing_speakers {fs : List (Frame P)} (h : Standing n prog s fs) :
    speakers fs = (stack n fs).map original := by
  induction h with
  | nil => rfl
  | @own f rest here _ _ ih =>
    rw [speakers_own here, show stack n (f :: rest) = push n f (stack n rest) from rfl, own_push n f _ here,
      List.map_cons, ih]
    rfl
  | @member f below tail diff same ds cs _ _ goes _ _ rest _ ih =>
    obtain ⟨k, ks, shape, orig, act, _⟩ := speaking_head code (rest.speaks code goes)
    have reads := same.trans act.symm
    rw [shape, List.map_cons, orig] at ih
    have test : (f.act != f.readAct && f.readAct == below.readAct) = true := by
      rw [Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
      exact ⟨diff, same⟩
    have unfold_ : speakers (f :: below :: tail) = match speakers (below :: tail) with
      | [] => [f]
      | g :: gs => if f.act != f.readAct && f.readAct == g.readAct then f :: gs else f :: g :: gs := rfl
    rw [unfold_, ih, show stack n (f :: below :: tail) = push n f (stack n (below :: tail)) from rfl, shape,
      member_push n f k ks diff reads ds cs, List.map_cons]
    dsimp only
    rw [ite_eq_left test]
    exact congrArg (· :: ks.map original) (List.cons.inj (expand_represent n f k ds cs)).1.symm

include code in
/-- A frame of the induction is read in the activation, and at the node whose
state holds, that the frame speaking for it is read at. -/
theorem standing_original {fs : List (Frame P)} (h : Standing n prog s fs) :
    ∀ g ∈ stack n fs, g.act = (original g).readAct ∧
      ∀ p, nodes n g.point = some p → n.stateNode (original g).point = some p := by
  induction h with
  | nil => exact fun _ mem => by cases mem
  | @own f rest here _ _ ih =>
    intro g mem
    change g ∈ push n f (stack n rest) at mem
    rw [own_push n f _ here] at mem
    rcases List.mem_cons.mp mem with rfl | mem
    · refine ⟨here.symm, fun p at_ => ?_⟩
      have at_ : n f.point = some p := at_
      show n.stateNode f.point = some p
      simp [NodeMap.stateNode, at_]
    · exact ih g mem
  | @member f below tail diff same ds cs _ _ goes _ here rest _ ih =>
    obtain ⟨k, ks, shape, _, act, _⟩ := speaking_head code (rest.speaks code goes)
    have reads := same.trans act.symm
    intro g mem
    change g ∈ push n f (stack n (below :: tail)) at mem
    rw [shape, member_push n f k ks diff reads ds cs] at mem
    rcases List.mem_cons.mp mem with rfl | mem
    · rw [(List.cons.inj (expand_represent n f k ds cs)).1]
      refine ⟨rfl, fun p at_ => ?_⟩
      cases ended : n.memberEnd f.point with
      | none =>
        simp only [represent, ended, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at at_
        have at_ : n f.point = some p := at_
        simp [NodeMap.stateNode, at_]
      | some q =>
        simp only [represent, ended, Option.isSome_some, ↓reduceIte] at at_
        have at_ : n.memberEnd f.point = some p := at_
        rcases here with none_ | ends
        · rw [ended] at none_
          cases none_
        · simp [NodeMap.stateNode, (resume_node ends).2.1, at_]
    · exact ih g (by rw [shape]; exact List.mem_cons_of_mem _ mem)

end

/-! ## What reads a strand's frames -/

section
variable {P Q Ty : Type} [DecidableEq Ty] {n : NodeMap P Ty} {n' : NodeMap Q Ty} {fs : List (Frame P)}
  {gs : List (Frame Q)}

private def typed (prog : OwnProgram Ty) (caller : String → Option Ty) (ks : List (ActId × Option (Nat × Nat)))
    (store : Store) : Root → Option Ty
  | .binding a x =>
    match ks.find? (·.1 == a) with
    | some h =>
      match (h.2.bind fun (fn, _) => prog[fn]?).bind fun b => b.decl? x with
      | some (t, .own) => some t
      | _ => none
    | none => if a = ([], 0) then caller x else none
  | .state o =>
    ks.findSome? fun h =>
      (h.2.bind fun (fn, _) => prog[fn]?).bind fun b =>
        (b.atomicBinders.find? fun x => store.root? (.binding h.1 x) == some (.ref ⟨.state o, []⟩)).bind
          fun x =>
            match b.decl? x with
            | some (t, .ref) => some t
            | _ => none
  | .constant x => prog.findSome? fun b => (b.consts.find? (·.1 == x)).map Prod.snd
  | .word _ | .frozen _ => none

omit [DecidableEq Ty] in
private theorem typed_eq (prog : OwnProgram Ty) (store : Store) (n : NodeMap P Ty) (fs : List (Frame P)) :
    stackRootTy prog n fs store = typed prog n.caller (fs.map (key n)) store := by
  funext r
  cases r with
  | binding a x =>
    simp only [stackRootTy, typed, List.find?_map]
    rw [show ((fun k : ActId × Option (Nat × Nat) => k.1 == a) ∘ key n) = fun f : Frame P => f.act == a from rfl]
    cases fs.find? (fun f => f.act == a) <;> rfl
  | state o =>
    simp only [stackRootTy, typed, List.findSome?_map]
    rfl
  | _ => rfl

omit [DecidableEq Ty] in
theorem stackRootTy_keys (prog : OwnProgram Ty) (store : Store) (caller : n.caller = n'.caller)
    (same : fs.map (key n) = gs.map (key n')) : stackRootTy prog n fs store = stackRootTy prog n' gs store := by
  rw [typed_eq, typed_eq, caller, same]

omit [DecidableEq Ty] in
theorem callersOutside_keys (nodesAt : Nat → Nat → Option (Ctx Ty × AState Ty × Node Ty)) (store : Store)
    (same : fs.map (key n) = gs.map (key n')) :
    callersOutsideState nodesAt n fs store = callersOutsideState nodesAt n' gs store := by
  have over : ∀ {A : Type} (m : NodeMap A Ty) (xs : List (Frame A)), callersOutsideState nodesAt m xs store =
      (xs.map (key m)).all fun k => match k.2.bind fun (fn, j) => nodesAt fn j with
        | some (c, a, _) => c.body.refsOutsideState k.1 a store
        | none => false := by
    intro A m xs
    rw [List.all_map]
    rfl
  rw [over, over, same]

/-- What a begin asks of the declarations of a strand's frames. -/
theorem beginFrames_keys (prog : OwnProgram Ty) (store : Store) (o : ObjId) (t : Ty)
    (same : fs.map (key n) = gs.map (key n')) :
    (fs.all fun g => ((n g.point).bind fun (fn, _) => prog[fn]?).all fun body =>
      body.atomicBinders.all fun y =>
        boundState store g.act y != some ⟨.state o, []⟩ || body.decl? y == some (t, .ref)) =
    gs.all fun g => ((n' g.point).bind fun (fn, _) => prog[fn]?).all fun body =>
      body.atomicBinders.all fun y =>
        boundState store g.act y != some ⟨.state o, []⟩ || body.decl? y == some (t, .ref) := by
  have over : ∀ {A : Type} (m : NodeMap A Ty) (xs : List (Frame A)),
      (xs.all fun g => ((m g.point).bind fun (fn, _) => prog[fn]?).all fun body =>
        body.atomicBinders.all fun y =>
          boundState store g.act y != some ⟨.state o, []⟩ || body.decl? y == some (t, .ref)) =
      (xs.map (key m)).all fun k => (k.2.bind fun (fn, _) => prog[fn]?).all fun body =>
        body.atomicBinders.all fun y =>
          boundState store k.1 y != some ⟨.state o, []⟩ || body.decl? y == some (t, .ref) := by
    intro A m xs
    rw [List.all_map]
    rfl
  rw [over, over, same]

end

end InOrder

end Kernel
