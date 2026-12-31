module

public import Whitefoot.DescribeProof.Forms.AsideParts
public import Whitefoot.DescribeProof.Forms.Binding
public import Whitefoot.DescribeProof.Forms.PlaceMatched

/-!
# A match on a value the row holds (part L8, #2122)

The scrutinee is no place: an expression gave the row its value, or a call
returned it. The row dispatches on the value and writes the payloads the arm
binds. The acts say what the arm's pattern says of the value and, where the arm
binds, put the value into a binding of their own, `%scrutinee`, read the payloads
there, declare the binders and let that binding leave (`value_dispatched`).
-/

@[expose] public section


namespace Kernel

namespace FormsProof

open DescribeProof DescribeProof.Formed StateProof.Extend StateProof.ValueActs

/-- Binders declared under other names give no root the name `z`. -/
theorem binds_apart {σ : StateSetting} {z : String} : ∀ (ys : List PartBinding) {st : State σ}, (∀ y ∈ ys, y.root ≠ z) →
    (∀ r ∈ st.roots, r.1 ≠ z) → ∀ r ∈ (st.applyAll (ys.map PartBinding.act)).roots, r.1 ≠ z
  | [], _, _, off => off
  | y :: ys, st, apart, off => by
    refine binds_apart ys (st := st.perform y.act) (fun x mem => apart x (List.mem_cons_of_mem _ mem)) fun r mem => ?_
    rcases declare_roots st y.source y.root y.name y.ver r mem with new | old
    · rw [new]
      exact apart y List.mem_cons_self
    · exact off r old

/-- Resolve field names in the declaration's order. The binder list
determines the read order, which need not be the declaration order. -/
theorem payload_index {fields : List String} {field : String} (mem : field ∈ fields) :
    ∃ i, fields.findIdx? (· == field) = some i := by
  cases found : fields.findIdx? (· == field) with
  | some i => exact ⟨i, rfl⟩
  | none =>
    have no := List.findIdx?_eq_none_iff.1 found _ mem
    rw [BEq.rfl] at no
    cases no

theorem payload_step {σ : StateSetting} {ty : σ.Ty} {heap : Bool} {tag n : Nat}
    {parts : Parts} {fields names : List String} {variant field : String}
    (variants : σ.variants ty = some names) (index : indexIn variant names = some tag)
    (read : VariantRead σ ty variant n fields) (mem : field ∈ fields) :
    StepsTo σ ty (.agg heap tag parts) (.payload variant field) ((fields.findIdx? (· == field)).getD 0) := by
  obtain ⟨i, at_⟩ := payload_index mem
  refine ⟨?_, ?_⟩
  · rw [variants]
    exact index
  · rw [at_]
    exact read.2 i _ (named_at at_)

/-- The binding arm selected by the row and its symbolic edge use the
same variant and field table. This does not depend on where evaluation
of the scrutinee began. -/
theorem ArmAdds.payloads {σ : StateSetting} {prm : RowParams} {src : Source} {ty : σ.Ty}
    {stmt arm : Tree} {pos : SPos} {nm : String → String} {v : String} {m : Option (Matched σ)}
    {pats : List ArmPattern} {k : Nat} {hold drop : List (Act σ)} {zs : List ((String × String) × Act σ × Act σ)}
    {added : List (Act σ) × List String} {w : Owned} {pat : ArmPattern}
    (add : ArmAdds stmt pos nm [] v m pats arm k hold drop zs added)
    (arms : ArmsRead σ prm src (armsOf stmt) ty) (atArm : (armsOf stmt)[k]? = some arm)
    (atPat : pats[k]? = some pat) (patOf : patternOf prm src arm = some pat)
    (says : PatternSays σ ty w true pat)
    (known : ∀ name, pat = .variant name → ∃ x, prm.arm src arm = some x) (bare : zs ≠ []) :
    ∃ (matched : Matched σ) (t : Tok), ∃ rest n fields names tag,
      m = some matched ∧ arm.kids = .leaf t :: rest ∧ prm.arm src arm = some (n, fields) ∧
      VariantRead σ ty t.text n fields ∧ (∀ z ∈ zs, z.1.1 ∈ fields) ∧
      pats[k]? = some (.variant t.text) ∧ σ.variants ty = some names ∧
      indexIn t.text names = some tag ∧ tagOf w = some tag ∧
      hold = matched.hold ∧ drop = matched.drop ∧
      ∀ z ∈ zs, BindsPayload matched (fun name => nm s!"arm {k} {name}") (pos ++ [k]) t.text z := by
  obtain ⟨m', t', rest_, isMatched, kids', isHold, isDrop, each⟩ := add.binds bare
  obtain ⟨t1, rest1, tag', fields, kids, upper, arm_, variant, names⟩ :=
    arms.entered (List.mem_of_getElem? atArm) patOf known (by rw [add.binders]; intro nil; exact bare (List.map_eq_nil_iff.1 nil))
  cases kids.symm.trans kids'
  have isVariant : pat = .variant t'.text := by
    unfold patternOf at patOf
    rw [kids] at patOf
    simp only [upper, BEq.rfl, ↓reduceIte, Option.some.injEq] at patOf
    exact patOf.symm
  rw [isVariant] at says atPat
  obtain ⟨variantNames, i, tg, variants, index_, tagged, is⟩ := says
  obtain rfl := eq_of_beq is
  exact ⟨m', t', _, tag', fields, variantNames, _, isMatched, kids, arm_, variant,
    fun z mem => names z.1 (by rw [add.binders]; exact List.mem_map_of_mem mem),
    atPat, variants, index_, tagged, isHold, isDrop, each⟩

/-- Pair each read with the binder for that field, in source order.
The very same value justifies the machine write and symbolic declaration. -/
theorem payload_writes {σ : StateSetting} {prm : RowParams} {src : Source}
    {arm : Tree} {t : Tok} {rest : List Tree} {tag k : Nat} {fields : List String}
    {w : Owned} {pos : SPos} {act : ActId} {st : State σ} {b : ArrivalAt σ}
    {out : SValuation → Prop} {zs : List ((String × String) × Act σ × Act σ)}
    {part : (String × String) × Act σ × Act σ → PartTaken σ}
    {binder : (String × String) × Act σ × Act σ → PartBinding}
    (kids : arm.kids = .leaf t :: rest) (table : prm.arm src arm = some (tag, fields))
    (binders : armBinders arm = zs.map Prod.fst)
    (pair : ∀ z ∈ zs, z.1.1 ∈ fields ∧ (part z).index = (fields.findIdx? (· == z.1.1)).getD 0 ∧
      (binder z).root = binderName z.1.2 (pos ++ [k]) ∧ (binder z).name = (part z).name ∧
      (binder z).value = .owned ((((partsOf w)[(part z).index]?).bind id).getD w))
    (values : ∀ y ∈ zs.map part, ∃ u, (partsOf w)[y.index]? = some (some u) ∧
      ∀ v, out v → CoversUnder σ st b v →
        contentIn (evalAll σ v st) (st.canon y.name) = some (.owned u) ∧ ValueTyped st v y.name) :
    armWrites prm src act pos k (some arm) none w = (zs.map binder).map (PartBinding.write act) ∧
      ∀ y ∈ zs.map binder, ∀ v, out v → CoversUnder σ st b v →
        contentIn (evalAll σ v st) (st.canon y.name) = some y.value ∧ ValueTyped st v y.name := by
  constructor
  · rw [armWrites_held kids table, binders, List.filterMap_map, List.map_map]
    refine filterMap_map fun z mem => ?_
    obtain ⟨member, index, root, _, value⟩ := pair z mem
    obtain ⟨i, at_⟩ := payload_index member
    obtain ⟨u, has, _⟩ := values _ (List.mem_map_of_mem mem)
    rw [index, at_, Option.getD_some] at has
    simp only [Function.comp_apply, PartBinding.write, root, value, index, at_, Option.getD_some,
      has, Option.bind_some, Option.map_some, id_eq]
  · intro y mem
    obtain ⟨z, there, rfl⟩ := List.mem_map.1 mem
    obtain ⟨_, _, _, name, value⟩ := pair z there
    obtain ⟨u, has, says⟩ := values _ (List.mem_map_of_mem there)
    rw [name, value, has]
    exact says

section Dispatch

variable {R : Reader} {src : SourceProgram} {env : Env} {entryStart : EntryStart} {received : entryStart.Formed}
  {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {st0 : State (R.setting src)} {inputs held : SValuation → Prop}
  {a : ArrivalAt (R.setting src)} {strand : Strand SourcePt} {fn : SourceFn} {pi : PosInfo}
  {rd : ActReads (R.setting src)} {fuel : Nat} {written : Tree → Tree} {name : String} {pos : SPos} {phase : Nat}
  {caller : Option SiteCaller} {acc : List RowEvent} {done : List (Act (R.setting src))}

/-- The binding only the acts have that holds the value of a match. -/
abbrev scrutineeName (pos : SPos) : String := binderName "%scrutinee" pos

set_option maxHeartbeats 1000000 in
/-- **A match that has its value goes on by the edge of the arm it enters.** The
acts `done` gave the value `w` the name `v`, and the row holds it. The row's store
`t` differs from the arrival's at most at the bindings `aside`, the slot the value
was taken from.

- `binds`: an arm that binds reads its payloads in `%scrutinee`, to which no
  reference of the state goes where the value has a tag (`spares`).
- `whole`: the value is one of its type.
- `apart`, `fresh`: no root of the state is one of `aside`, and no binder is one of
  these or `%scrutinee`. -/
theorem value_dispatched
    (row : AtRow R src env entryStart m prior s f st0 strand fn ⟨name, pos, phase, caller⟩ pi rd fuel written)
    (history : ReadsTrace (R.setting src) (R.history src))
    (self : pi.stmt.stmt = pi.stmt) (loops : pi.stmt.prod ≠ "for_stmt") (holds : pi.stmt.prod ≠ "atomic_stmt")
    {taken : List String} {nm : String → String} {v : String} {matched : Option (Matched (R.setting src))}
    (edges : stmtEdges (R.params src) (R.stateParams src) (R.source src) fn ⟨name, pos, phase, caller⟩ pi.stmt rd fuel =
      armedEdges fn ⟨name, pos, phase, caller⟩ pi.stmt taken pi.next done
        (armedSteps (R.params src) (R.source src) pi.stmt pos nm [] v matched))
    (rootless : Rootless done) (edge : OnEdge R src f st0 done)
    (along : Along R src m prior s f st0 inputs done a held) {aside : List String} {t : Store} {w : Owned}
    (path : RowPrefix strand.reach (Code.rowAt (R.code src) f.point f.act) m.store
      (dispatched (R.params src) (R.source src) f.readAct fn ⟨name, pos, phase, caller⟩ pi.stmt taken pi.next none
        (.owned w)) t acc)
    (beside : Beside f.readAct aside a.store t) (valid : ValidAs m s f.readAct acc (st0.applyAll done) a)
    (binds : ∀ m', matched = some m' → m' = .value (scrutineeName pos) v ∨ tagOf w = none)
    {ty : (R.setting src).Ty} (typed : (st0.applyAll done).tyOf ((st0.applyAll done).canon v) = some ty)
    (value : ∀ u, held u → CoversUnder (R.setting src) (st0.applyAll done) a u →
      contentIn (evalAll (R.setting src) u (st0.applyAll done)) ((st0.applyAll done).canon v) = some (.owned w))
    (whole : typedHeld (R.setting src) (.owned w) ty = true)
    (fits : SelectsArm (R.setting src) (R.params src) (R.source src) (armsOf pi.stmt) ty w)
    (arms : ArmsRead (R.setting src) (R.params src) (R.source src) (armsOf pi.stmt) ty)
    (full : ∀ heap tag parts, w = .agg heap tag parts → ∀ step i, StepsTo (R.setting src) ty w step i →
      ∃ u, (partsOf w)[i]? = some (some u))
    (spares : tagOf w ≠ none → Spares (st0.applyAll done) f.readAct a (scrutineeName pos))
    (apart : ∀ z ∈ aside, z ≠ scrutineeName pos ∧ ¬ OpenName z ∧ ∀ r ∈ (st0.applyAll done).roots, r.1 ≠ z)
    (fresh : ∀ z ∈ scrutineeName pos :: aside, ∀ (k : Nat) (a : Tree), (armsOf pi.stmt)[k]? = some a →
      ∀ x ∈ armBinders a, binderName x.2 (pos ++ [k]) ≠ z)
    (stays : ∀ k, leavesAtomic fn.body pos pos (leavePhase k) = false)
    (quiet : ∀ k, leavingRootsBy posInfo fn pos phase pos (leavePhase k)
      ((boundIn pi.stmt k (pos ++ [k])).map (·.2)) = []) :
    Does strand.reach
      (Went R src m prior s f st0 inputs strand.reach
        (stmtEdges (R.params src) (R.stateParams src) (R.source src) fn ⟨name, pos, phase, caller⟩ pi.stmt rd fuel))
      (R.SiteReached src)
      (dispatched (R.params src) (R.source src) f.readAct fn ⟨name, pos, phase, caller⟩ pi.stmt taken pi.next none
        (.owned w)) t acc := by
  obtain ⟨armed, isArmed⟩ : ∃ armed, armed = armedSteps (R.params src) (R.source src) pi.stmt pos nm [] v matched :=
    ⟨_, rfl⟩
  rw [← isArmed] at edges
  have some_ : armed ≠ [] := fun nil => row.some_ (by rw [edges, nil]; rfl)
  rw [isArmed] at some_
  obtain ⟨pats, patterns, has, adds⟩ := armed_at self loops holds some_
  rw [← isArmed] at has adds
  cases sel : selectArm (R.params src) (R.source src) (armsOf pi.stmt) w with
  | error why =>
    have stops : dispatched (R.params src) (R.source src) f.readAct fn ⟨name, pos, phase, caller⟩ pi.stmt taken pi.next
        none (.owned w) = .outside why := by
      unfold dispatched
      simp only [sel]
    rw [stops]
    exact does_outside fun owner => absurd owner (selected_error sel)
  | ok k =>
  obtain ⟨arm, pat, atArm, atPat, patOf, says, before, known⟩ := selected_says patterns fits sel
  obtain ⟨⟨added, established⟩, atAdded⟩ := has k arm atArm
  obtain ⟨arm', hold, drop, zs, atArm', add⟩ := adds k _ atAdded
  cases atArm.symm.trans atArm'
  have steps := add.steps
  have est := add.established
  dsimp only at steps est
  have member : ∀ e ∈ mkEdge fn ⟨name, pos, phase, caller⟩ established k
      (testTarget posInfo fn pos phase (established ++ taken) pi.stmt k (testEdge fn.body pos pi.stmt pi.next k))
      (done ++ added) none [],
      e ∈ stmtEdges (R.params src) (R.stateParams src) (R.source src) fn ⟨name, pos, phase, caller⟩ pi.stmt rd
        fuel := by
    intro e mem
    rw [edges]
    exact List.mem_flatMap.2 ⟨((added, established), k), List.mem_zipIdx_iff_getElem?.2 atAdded, mem⟩
  have onward : dispatched (R.params src) (R.source src) f.readAct fn ⟨name, pos, phase, caller⟩ pi.stmt taken pi.next
      none (.owned w) = writeAll (armWrites (R.params src) (R.source src) f.readAct pos k (some arm) none w)
        (goOn ⟨name, pos, phase, caller⟩ (testTarget posInfo fn pos phase (established ++ taken) pi.stmt k
          (testEdge fn.body pos pi.stmt pi.next k))) := dispatched_arm sel atArm est
  rw [onward] at path ⊢
  by_cases nowhere : testTarget posInfo fn pos phase (established ++ taken) pi.stmt k
      (testEdge fn.body pos pi.stmt pi.next k) = none
  · rw [nowhere]
    exact does_writes_nowhere (fun t acc => does_outside fun owner => absurd owner normalExit_apart) _ t acc
  have some1 : ∀ acts, mkEdge (σ := R.setting src) fn ⟨name, pos, phase, caller⟩ established k
      (testTarget posInfo fn pos phase (established ++ taken) pi.stmt k (testEdge fn.body pos pi.stmt pi.next k))
      acts none [] ≠ [] := by
    intro acts nil
    unfold mkEdge at nil
    have nil := List.map_eq_nil_iff.1 nil
    cases target : testTarget posInfo fn pos phase (established ++ taken) pi.stmt k
        (testEdge fn.body pos pi.stmt pi.next k) with
    | none => exact nowhere target
    | some q =>
      rw [target] at nil
      cases nil
  have quietE : leavingRootsBy posInfo fn pos phase pos (leavePhase k) established = [] := by
    rw [est]
    exact quiet k
  have places0 := row.places along edge rootless
  have along_ : ∀ {xs ys : List (Act (R.setting src))}, OnEdge R src f st0 (xs ++ ys) →
      (st0.applyAll xs).WellFormed = true ∧ (st0.applyAll xs).actsFormed ys = true := by
    intro xs ys on
    obtain ⟨after, mem⟩ := on
    have formed := row.formed _ after mem
    rw [actsFormed_append, Bool.and_eq_true] at formed
    exact ⟨acts_wellFormed row.laws row.wellFormed formed.1, formed.2⟩
  obtain ⟨said, isSaid⟩ : ∃ said : Act (R.setting src), said = .arm v pats k (nm s!"arm {k}") := ⟨_, rfl⟩
  have rootlessS : Rootless [said] := rootless_one (by rw [isSaid]; rfl)
  rw [← isSaid] at steps
  by_cases bare : zs = []
  · -- The arm binds nothing: its fact is all the acts add.
    obtain ⟨rfl, rfl⟩ := add.bare bare
    have only : added = [said] := by rw [steps, bare]; rfl
    rw [only] at member
    have plainS : DescribeProof.Formed.Plain (done ++ [said]) := (rootless_append rootless rootlessS).plain
    have edgeS : OnEdge R src f st0 (done ++ [said]) :=
      onEdge_of_made (fun e mem => row.listed e (member e mem)) (some1 _) plainS
    obtain ⟨wellV, formedS⟩ := along_ edgeS
    have isVal : (st0.applyAll done).isVal ((st0.applyAll done).canon v) = true := by
      rw [isSaid] at formedS
      simp only [State.actsFormed, Act.formedIn, Bool.and_eq_true] at formedS
      exact formedS.1.1
    have armedTaken := taken_selected (site := nm s!"arm {k}") wellV atPat isVal typed value says before
    rw [← isSaid] at armedTaken
    have roots : ∀ r ∈ (st0.applyAll (done ++ [said])).roots, ∃ r' ∈ (st0.applyAll done).roots, r'.1 = r.1 := by
      rw [State.applyAll_append]
      exact rootless_roots rootlessS _
    have none_ : armWrites (R.params src) (R.source src) f.readAct pos k (some arm) none w = [] :=
      armWrites_bare (by rw [add.binders, bare]; rfl)
    rw [none_] at path ⊢
    refine does_goOn_with (P := ⟨name, pos, phase, caller⟩) (extra := []) (aside := aside) (k := k) (owns := [])
      (stays k) quietE (rootless_append rootless rootlessS).within places0 (along.step armedTaken fun _ => rfl)
      (fun _ h => nomatch h) (fun _ h => nomatch h) ⟨?_, beside, ?_, fun _ _ h => nomatch h⟩ fun e mem => member e ?_
    · rw [List.append_nil]
      intro r mem
      obtain ⟨r', mem', is⟩ := roots r mem
      rw [← is]
      exact valid r' mem'
    · intro z mem
      obtain ⟨_, reserved, off⟩ := apart z mem
      refine .inr ⟨reserved, fun r there => ?_⟩
      obtain ⟨r', mem', is⟩ := roots r there
      rw [← is]
      exact off r' mem'
    · rw [List.map_nil, List.append_nil (done ++ [said])] at mem
      exact mem
  -- The arm binds: the value has the variant the arm names.
  obtain ⟨m', t', rest_, tag', fields, variantNames, tg, isMatched, kids, arm_, variant,
      memberField, pattern, variants, index_, tagged, isHold, isDrop, each⟩ :=
    add.payloads arms atArm atPat patOf says known bare
  have isValue : m' = .value (scrutineeName pos) v := by
    rcases binds m' isMatched with is | none_
    · exact is
    · rw [none_] at tagged
      cases tagged
  subst isValue
  obtain ⟨heap, parts, rfl⟩ : ∃ heap parts, w = .agg heap tg parts := by
    cases w with
    | agg heap tag parts =>
      cases tagged
      exact ⟨heap, parts, rfl⟩
    | _ => cases tagged
  obtain ⟨payName, isPay⟩ : ∃ payName : (String × String) × Act (R.setting src) × Act (R.setting src) → String,
      payName = fun z => nm s!"arm {k} {s!"payload {z.1.2}"}" := ⟨_, rfl⟩
  obtain ⟨verName, isVer⟩ : ∃ verName : (String × String) × Act (R.setting src) × Act (R.setting src) → String,
      verName = fun z => nm s!"arm {k} {s!"version {z.1.2}"}" := ⟨_, rfl⟩
  have readOf : ∀ z ∈ zs, z.2.1 = .read (payName z) (scrutineeName pos) [.payload t'.text z.1.1] ∧
      z.2.2 = .declare z.1.2 (binderName z.1.2 (pos ++ [k])) (payName z) (verName z) := by
    intro z mem
    obtain ⟨read, decl⟩ := each z mem
    rw [isPay, isVer]
    exact ⟨(Option.some.inj read).symm, decl⟩
  obtain ⟨part, isPart⟩ : ∃ part : (String × String) × Act (R.setting src) × Act (R.setting src) →
      PartTaken (R.setting src), part = fun z =>
        ⟨.payload t'.text z.1.1, (fields.findIdx? (· == z.1.1)).getD 0, payName z, z.2.1⟩ := ⟨_, rfl⟩
  obtain ⟨binder, isBinder⟩ : ∃ binder : (String × String) × Act (R.setting src) × Act (R.setting src) → PartBinding,
      binder = fun z => ⟨z.1.2, binderName z.1.2 (pos ++ [k]), payName z, verName z,
        .owned ((((partsOf (.agg heap tg parts))[(fields.findIdx? (· == z.1.1)).getD 0]?).bind id).getD (.agg heap tg parts))⟩ :=
    ⟨_, rfl⟩
  have readsAre : (zs.map part).map PartTaken.act = zs.map (·.2.1) := by
    rw [List.map_map, isPart]
    rfl
  have declares : (zs.map binder).map PartBinding.act = zs.map (·.2.2) := by
    rw [List.map_map]
    refine List.map_congr_left fun z mem => ?_
    rw [(readOf z mem).2, isBinder]
    rfl
  obtain ⟨holds_, isHolds⟩ : ∃ holds_ : Act (R.setting src),
      holds_ = .declare (scrutineeName pos) (scrutineeName pos) v s!"{v} held" := ⟨_, rfl⟩
  have regroup : done ++ added = done ++ [said] ++ [holds_] ++ (zs.map part).map PartTaken.act ++
      (zs.map binder).map PartBinding.act ++ [.leave (scrutineeName pos)] := by
    rw [steps, readsAre, declares, isHold, isDrop, isHolds]
    simp [Matched.value]
  rw [regroup] at member
  have rootlessX : Rootless ((zs.map part).map PartTaken.act) := fun act mem => by
    rw [readsAre] at mem
    obtain ⟨z, there, eq⟩ := List.mem_map.1 mem
    rw [← eq, (readOf z there).1]
    rfl
  have crossH : Within [holds_] ∧ DescribeProof.Formed.Plain [holds_] := by
    rw [isHolds]
    exact ⟨within_one rfl, plain_cons rfl plain_nil⟩
  have crossD : Within ((zs.map binder).map (PartBinding.act (σ := R.setting src))) ∧
      DescribeProof.Formed.Plain ((zs.map binder).map (PartBinding.act (σ := R.setting src))) := by
    constructor <;>
    · intro act mem
      obtain ⟨y, _, eq⟩ := List.mem_map.1 mem
      rw [← eq]
      rfl
  have plain_ : DescribeProof.Formed.Plain (done ++ [said] ++ [holds_] ++ (zs.map part).map PartTaken.act ++
      (zs.map binder).map PartBinding.act) :=
    plain_append (plain_append (plain_append (rootless_append rootless rootlessS).plain crossH.2) rootlessX.plain)
      crossD.2
  have within_ : Within (done ++ [said] ++ [holds_] ++ (zs.map part).map PartTaken.act ++
      (zs.map binder).map PartBinding.act) :=
    within_append (within_append (within_append (rootless_append rootless rootlessS).within crossH.1) rootlessX.within)
      crossD.1
  have edgeD := onEdge_upto (fun e mem => row.listed e (member e mem)) (some1 _) plain_
  have at_ : a.place (scrutineeName pos) = some (Place.binding f.readAct (scrutineeName pos)) :=
    (places0 _).trans (reading_place (binder_own _ _))
  -- The acts put the value into their own binding.
  have edgeX := edgeD.before
  rw [isSaid, isHolds] at edgeX
  obtain ⟨b, last, alongX, placed, store, aside2, values⟩ :=
    outcome_parts_from (fun _ on => by
      obtain ⟨after, there⟩ := on
      exact row.formed _ after there) row.laws row.wellFormed row.writes row.ready row.at_ history
      (zs.map part) edgeX along pattern typed variants index_ value whole (binder_own _ _) at_
      (spares (by rw [tagged]; exact Option.some_ne_none _)) valid (full _ _ _ rfl)
      fun y mem => by
        obtain ⟨z, there, eq⟩ := List.mem_map.1 mem
        rw [← eq, isPart]
        dsimp only
        exact ⟨⟨_, _, rfl⟩, (readOf z there).1, payload_step variants index_ variant (memberField z there)⟩
  rw [← isSaid, ← isHolds] at alongX aside2 values
  -- The row writes the binders, each with the payload of its field.
  obtain ⟨written_, typedBinds⟩ := payload_writes (act := f.readAct) (pos := pos) (k := k)
    (binder := binder) (part := part) kids arm_ add.binders (fun z mem => by
      rw [isBinder, isPart]
      exact ⟨memberField z mem, rfl, rfl, rfl, rfl⟩) values
  rw [written_] at path ⊢
  -- No root of the state is one of the bindings the row's store differs at.
  have away : ∀ z ∈ aside, ∀ r ∈ (st0.applyAll (done ++ [said] ++ [holds_] ++ (zs.map part).map PartTaken.act)).roots,
      r.1 ≠ z := by
    intro z mem r there
    obtain ⟨ne, _, off⟩ := apart z mem
    rw [State.applyAll_append] at there
    obtain ⟨r1, there, is1⟩ := rootless_roots rootlessX _ r there
    rw [← is1]
    rw [State.applyAll_append, isHolds] at there
    rcases declare_roots _ _ _ _ _ r1 there with new | old
    · rw [new]
      exact ne.symm
    · rw [State.applyAll_append] at old
      obtain ⟨r2, there, is2⟩ := rootless_roots rootlessS _ r1 old
      rw [← is2]
      exact off r2 there
  have vacant : ∀ z ∈ scrutineeName pos :: aside,
      (∀ r ∈ (st0.applyAll (done ++ [said] ++ [holds_] ++ (zs.map part).map PartTaken.act)).roots, r.1 ≠ z) ∨
        ∀ h, b.store.root? (.binding f.readAct z) = some h → h.targets.isNone = true := by
    intro z mem
    rcases List.mem_cons.1 mem with rfl | mem
    · refine .inr fun h got => ?_
      rw [aside2.root] at got
      cases got
      rfl
    · exact .inl (away z mem)
  refine does_binds_beside row.atReads (aside := scrutineeName pos :: aside) (zs.map binder) alongX edgeD
    (fun r => (congrFun placed r).trans (places0 r)) (fun y mem => ?_) typedBinds path ?_ vacant aside2.valid
    fun c final t' acc' along2 places2 _ beside2 valid2 kept => ?_
  · obtain ⟨z, there, eq⟩ := List.mem_map.1 mem
    rw [← eq, isBinder]
    refine ⟨binder_own _ _, fun inside => ?_⟩
    exact fresh _ inside k arm atArm z.1 (by rw [add.binders]; exact List.mem_map_of_mem there) rfl
  · rw [store]
    refine ⟨fun r off => ?_, fun n x off => ?_⟩
    · rw [Store.root?_setRoot_other _ _ (off _ List.mem_cons_self)]
      exact beside.root r fun x mem => off x (List.mem_cons_of_mem _ mem)
    · have acts : (a.store.setRoot (.binding f.readAct (scrutineeName pos))
          (some (.owned (.agg heap tg parts)))).acts = a.store.acts := rfl
      rw [acts]
      exact beside.act n x fun y mem => off y (List.mem_cons_of_mem _ mem)
  · refine does_goOn_with (P := ⟨name, pos, phase, caller⟩) (extra := [scrutineeName pos])
      (aside := scrutineeName pos :: aside) (k := k) (owns := []) (stays k) quietE within_ places2 along2
      (fun x mem => ?_) (fun x mem => ?_) ⟨?_, beside2, ?_, ?_⟩ fun e mem => member e mem
    · rw [List.mem_singleton.1 mem]
      exact ⟨pos, .inl rfl⟩
    · rw [List.mem_singleton.1 mem]
      exact binder_own _ _
    · rw [List.append_nil]
      exact valid2
    · intro z mem
      rcases List.mem_cons.1 mem with rfl | mem
      · exact .inl ⟨⟨pos, .inl rfl⟩, List.mem_singleton.2 rfl⟩
      · obtain ⟨ne, reserved, off⟩ := apart z mem
        refine .inr ⟨reserved, ?_⟩
        rw [State.applyAll_append]
        refine binds_apart _ (fun y there => ?_) fun r there => ?_
        · obtain ⟨x, inside, eq⟩ := List.mem_map.1 there
          rw [← eq, isBinder]
          exact fresh z (List.mem_cons_of_mem _ mem) k arm atArm x.1
            (by rw [add.binders]; exact List.mem_map_of_mem inside)
        · exact away z mem r there
    · intro z _ mem h got
      rw [List.mem_singleton.1 mem] at got
      rw [kept _ List.mem_cons_self, aside2.root] at got
      cases got
      rfl

/-- The acts before what the arms add are on an edge of the match's point. -/
theorem armed_onEdge (row : AtRow R src env entryStart m prior s f st0 strand fn ⟨name, pos, phase, caller⟩ pi rd fuel written)
    {taken : List String} {next : Option Arrival} {steps : List (List (Act (R.setting src)) × List String)}
    (edges : stmtEdges (R.params src) (R.stateParams src) (R.source src) fn ⟨name, pos, phase, caller⟩ pi.stmt rd fuel =
      armedEdges fn ⟨name, pos, phase, caller⟩ pi.stmt taken next done steps)
    (plain : DescribeProof.Formed.Plain done) : OnEdge R src f st0 done := by
  obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ row.some_
  have listed := row.listed
  rw [edges] at he listed
  obtain ⟨⟨x, k⟩, inIdx, he⟩ := List.mem_flatMap.1 he
  exact onEdge_upto (fun e mem => listed e (List.mem_flatMap.2 ⟨_, inIdx, mem⟩)) (List.ne_nil_of_mem he) plain

/-- A match on an expression that is no place goes on by the edge of its arm. So
does one on a place whose value has no tag, as a measure's, also where the place
is read through a reference (`dispatchedExpr`).

- `noMove`, `noPlace`: the scrutinee moves no binding, and is a place only where
  its value has no tag.
- `spares`: as for `value_dispatched`. -/
theorem value_match_takes
    (row : AtRow R src env entryStart m prior s f st0 strand fn ⟨name, pos, 0, caller⟩ pi rd fuel written)
    (history : ReadsTrace (R.setting src) (R.history src))
    (self : pi.stmt.stmt = pi.stmt) (loops : pi.stmt.prod ≠ "for_stmt") (holds : pi.stmt.prod ≠ "atomic_stmt")
    (test : (testKind? pi.stmt).getD pi.stmt.prod = "match_stmt") {c : Tree}
    (expr : ((valueForm? pi.stmt).getD pi.stmt).kids.find? (·.prod == "expr") = some c)
    (declared : declaredCall? (R.params src) (R.stateParams src) (R.source src) fn.name c = none)
    (steps : stmtRow (fun q _ => q) (R.params src) (R.source src) posInfo ⟨name, pos, 0, caller⟩ f.readAct fn pi =
      withExpr (R.params src) (R.source src) f.readAct pi.scope pi.fuel (dispatchedExpr c)
        (dispatched (R.params src) (R.source src) f.readAct fn ⟨name, pos, 0, caller⟩ pi.stmt [] pi.next none))
    (noMove : ∀ w pl, (dispatchedExpr c).kids ≠ [.node "atom" [.leaf w, pl]])
    (inside : (f.point.pos, written (dispatchedExpr c)) ∈ typedExprs fn) {ty : (R.setting src).Ty}
    (type : rd.exprTy (dispatchedExpr c) = some ty)
    (noPlace : (∀ pl, (dispatchedExpr c).kids = [.node "atom" [pl]] → pl.prod ≠ "place") ∨
      ∀ v, (R.setting src).typed v ty = true → tagOf v = none)
    (fits : ∀ v, (R.setting src).typed v ty = true →
      SelectsArm (R.setting src) (R.params src) (R.source src) (armsOf pi.stmt) ty v)
    (arms : ArmsRead (R.setting src) (R.params src) (R.source src) (armsOf pi.stmt) ty)
    (full : ∀ v, (R.setting src).typed v ty = true → ∀ heap tag parts, v = .agg heap tag parts →
      ∀ step i, StepsTo (R.setting src) ty v step i → ∃ u, (partsOf v)[i]? = some (some u))
    (spares : ∀ acts v acc b out w, exprActs (R.params src) (R.stateParams src) (R.source src) rd (R.setting src).truth fuel
        s!"{pos}.{0} {"scrutinee"}" (dispatchedExpr c) = some (acts, v) → OnEdge R src f st0 acts →
      Along R src m prior s f st0 inputs acts b out →
      (∃ next, RowPrefix strand.reach (Code.rowAt (R.code src) f.point f.act) m.store next b.store acc) →
      (∀ u, out u → CoversUnder (R.setting src) (st0.applyAll acts) b u →
        contentIn (evalAll (R.setting src) u (st0.applyAll acts)) ((st0.applyAll acts).canon v) = some (.owned w)) →
      tagOf w ≠ none → Spares (st0.applyAll acts) f.readAct b (scrutineeName pos))
    (fresh : ∀ (k : Nat) (a : Tree), (armsOf pi.stmt)[k]? = some a →
      ∀ x ∈ armBinders a, binderName x.2 (pos ++ [k]) ≠ scrutineeName pos)
    (stays : ∀ k, leavesAtomic fn.body pos pos (leavePhase k) = false)
    (quiet : ∀ k, leavingRootsBy posInfo fn pos 0 pos (leavePhase k)
      ((boundIn pi.stmt k (pos ++ [k])).map (·.2)) = [])
    (begun : Begun R src m prior s f st0 inputs strand fn ⟨name, pos, 0, caller⟩ pi acc a held) :
    Takes R src m prior s f st0 inputs strand fn ⟨name, pos, 0, caller⟩ pi rd fuel a.store acc := by
  rcases matched_edges (prm := R.params src) (sp := R.stateParams src) (src := R.source src) (fn := fn) (name := name)
    (pos := pos) (caller := caller) (rd := rd) (fuel := fuel) test expr declared with none_ | ⟨acts, v, gives, all_⟩
  · exact absurd none_ row.some_
  have next : pi.next = followingWith fn.body pos := row.next
  obtain ⟨pre, act, shape, still⟩ := RootTypes.expr_ends gives noMove
  have last : [] = (acts.drop (acts.length - 1)).filter RootTypes.writesRoot := by
    have one : (pre ++ [act]).drop ((pre ++ [act]).length - 1) = [act] := by simp
    rw [shape, one]
    simp [still]
  have edges := all_ [] last
  rw [show acts.take (acts.length - ([] : List (Act (R.setting src))).length) = acts from List.take_length,
    ← next] at edges
  have rootless := expr_rootless gives
  have edge := armed_onEdge row edges rootless.plain
  have stood := begun.stood
  unfold Takes
  rw [steps, row.scope, row.fuels] at stood ⊢
  refine does_borrow (rd := rd) stood.path
    (fun _ _ _ _ _ _ => .inr (does_outside fun owner => absurd owner (by decide +kernel))) fun present => ?_
  have origin : RowOrigin R src f fn rd f.point.pos written (dispatchedExpr c) := by
    rw [row.whole rfl]
    exact .plain
  refine does_expr_typed row.expressions row.ready row.at_ row.fn_ row.reads inside origin gives begun.along edge stood present
    fun h b out acc' along _ stood' says => ?_
  have typed := (row.expressions.values s f strand row.ready row.at_ fn row.fn_ _ _ _ _ _ row.reads (dispatchedExpr c) inside origin _ acts v
    gives _ _ _ _ (begun.along.inRow begun.stood.valid.validWith edge)).1 ty type
  have edge' : OnEdge R src f st0 ([] ++ acts) := edge
  cases h with
  | ref target => exact does_outside fun owner => absurd owner (by decide +kernel)
  | range base elems selectors => exact does_outside fun owner => absurd owner (by decide +kernel)
  | owned w =>
    have whole : typedHeld (R.setting src) (.owned w) ty = true := by
      obtain ⟨after, mem⟩ := edge
      have formed := row.formed _ after mem
      obtain ⟨_, u, there, covers⟩ := acts_covered row.laws along.taken row.wellFormed formed (Along.admits along)
      exact (says u there covers).2 ty type
    have fitting : (R.setting src).typed w ty = true := by
      have both := whole
      unfold typedHeld at both
      exact (Bool.and_eq_true_iff.1 both).2
    refine value_dispatched row history self loops holds edges rootless edge along (aside := [])
      stood'.path (.refl _) stood'.valid (fun m' from_ => ?_) typed (fun u there covers => (says u there covers).1) whole
      (fits w fitting) arms (full w fitting)
      (spares acts v acc' b out w gives edge along ⟨_, stood'.path⟩ fun u there covers => (says u there covers).1)
      (fun _ mem => nomatch mem)
      (fun z mem => by rw [List.mem_singleton.1 mem]; exact fresh) stays quiet
    rcases noPlace with noPlace | none_
    · rcases RootTypes.matched_from from_ with ⟨is, _, _⟩ | ⟨pl, _, _, ⟨w, kids⟩ | ⟨kids, place⟩, _⟩
      · exact .inl is
      · exact absurd kids (noMove w pl)
      · exact absurd place (noPlace pl kids)
    · exact .inr (none_ w fitting)

end Dispatch

end FormsProof

end Kernel
