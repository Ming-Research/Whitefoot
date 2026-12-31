module

public import Whitefoot.OwnProofs.EventPlaces
public import Whitefoot.KeyTapes
public import Whitefoot.ViewsProof.Positions

/-! # The reads of computed offsets in later arguments -/

@[expose] public section

namespace Kernel
variable {T : Type}

namespace EventCut
variable [DecidableEq T] {c : Ctx T} {a : AState T} {p : RPlace T} {f : Nat}
  {args : List (Arg T)} {ws : List (RPlace T)}

theorem target_inputs_apart (J : EventJudged c a (.update p f args ws))
    (take : targetConsumed c p = true) {x : Arg T} (hx : x ∈ args)
    {q : RPlace T} (hq : FirstEvent.argPlace x = some q) (kw : ReadWidths) :
    ∀ s ∈ resolveInputs kw c a q, ∀ l ∈ resolve a p, ∀ r ∈ s.locs,
      overlapsLoc c.tc c.proves l r = false := by
  have one := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (laterArgumentChecks take J.later).2).1 x hx
  intro s hs l hl r hr
  obtain ⟨t, ht, _, locs, _⟩ := resolveInputs_listed kw c a q s hs
  have checks : (resolveInputs oneRead c a q).all (fun b =>
      (resolve a p).all fun u => b.locs.all fun v => !overlapsLoc c.tc c.proves u v) = true := by
    cases x with
    | ref w =>
      simp [FirstEvent.argPlace] at hq
      subst w
      exact (Bool.and_eq_true_iff.mp one).2
    | own v =>
      cases v <;> simp [FirstEvent.argPlace, FirstEvent.leafPlace] at hq
      subst q
      exact (Bool.and_eq_true_iff.mp one).2
  simpa using List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp checks t ht) l hl)
    r (locs.symm ▸ hr)

end EventCut
/-- A descriptor in the concatenated trace is either an explicit
offset value or a position read of the operand supplying it. -/
theorem ViewsProof.inputs_position_at {T : Type} {kw : ReadWidths} {c : Ctx T}
    {st : AState T} {ps : List (RPlace T)} {a : SAccess T} {k w : Nat} {q : RPlace T}
    (atIndex : (ps.flatMap (resolveInputs kw c st))[k]? = some a)
    (word : a.place = some (q.extend [.measure w])) (other : w ≠ Layout.len) :
    ∃ p ∈ ps, ∃ r, (r = p ∨ r ∈ computedInputs c.body c.body.inlineOffsets p) ∧
      (a ∈ valueRead kw c st r ∨
        ∃ base, (base = r ∨ ∃ i, (i,base) ∈ c.body.directKeys) ∧
          ∀ l ∈ a.locs, ∃ parent ∈ resolve st base, l ∈ parent.positionReads c.tc) := by
  obtain ⟨p, hp, mem⟩ := List.mem_flatMap.mp (List.mem_of_getElem? atIndex)
  refine ⟨p,hp,?_⟩
  rcases resolveInputs_cases mem with h | ⟨r,hr,h | h⟩
  · exact ⟨p,.inl rfl,.inr (origin_position h word other)⟩
  · exact ⟨r,.inr hr,.inr (origin_position h word other)⟩
  · exact ⟨r,.inr hr,.inl h⟩

end Kernel

namespace Kernel.RowPart

open PlaceReads FirstAccess
variable {C P T : Type} [Code C P] [DecidableEq T] {d : RowPart C P T}

/-- When the literal slice of an owned array supplies the first read,
the byte itself is the attempted access. The slice has no holder. -/
theorem direct_first_advance {pre : List (Ev T)} (ready : d.Ready (d.after pre))
    {p : RPlace T} {i : Sym} (defn : (i,p) ∈ d.b.directKeys)
    (fit : Fit d.context (d.after pre) p) (through : holderOf d.context p = none)
    {acc : Access} {v : Option Held} {n : Nat} {ls : List (Loc T)} {prior : List RowEvent}
    (starts : d.row.attempt d.st.reach = .access acc v) (plain : acc.claim = false)
    (kind : acc.kind = .read)
    (held : accessHeld d.context (d.R.val d.m d.f) d.m.store d.store
      (d.R.rootTy d.st.frames d.store) d.f.act prior acc
      ⟨.read,ls,false,none,some (.key ⟨none,i,some n⟩)⟩ = true) :
    ∃ added next t, RowAdvance d.st.reach d.row d.store acc added next t := by
  have law : LawfulCells d.R.tc := d.reached.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have order := callsTyped_origins d.reached.1.2.2.2.1 d.body
  have nonempty : p.steps ≠ [] := by
    have key := direct_forms_range order defn
    intro empty
    simp [RPlace.formsRange, empty] at key
  have decl : ∀ x t, d.R.rootTy d.st.frames d.store (.binding d.f.act x) = some t →
      d.b.decl? x = some (t,.own) := by
    intro x t ty
    obtain ⟨rest, stack⟩ := d.running.2.2.2.2.2
    rw [stack] at ty
    exact decl_of_type d.point d.body ty
  have ground : Ground d.context d.store (d.R.rootTy d.st.frames d.store) d.f.act
      (boundSoFar d.f.act prior) [] acc.place p := by
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · intro x t _ ty
      simp [context, ctxAt, Body.isOwn, decl x t ty]
    · intro x own
      exact root_good rfl fun t ty => ⟨binding_there ready.active _,
        live_fit ready.live (fit.ready.2 x own nonempty) (decl x t ty)⟩
    · intro x _
      exact root_good rfl fun t ty => ⟨rfl, d.constant_fit ty⟩
    · simp [through]
    · simp [through]
    · intro e he j hj y hy
      refine ⟨binding_there ready.active _,?_⟩
      rcases Bool.or_eq_true_iff.mp (fit.syms e he j hj y hy) with live | valid
      · have mem := List.contains_iff_mem.mp live
        obtain ⟨_,own⟩ := own_decl (ready.own y.2 mem)
        exact holds_of_holdsFitExcept_nil (live_fit ready.live mem own)
      · obtain ⟨g,find,ok⟩ := any_witness valid
        obtain ⟨w,atRoot⟩ := Option.isSome_iff_exists.mp (ready.held _ ⟨g,find,Option.isNone_iff_eq_none.mp ok⟩)
        simp [Store.holds, Store.get?, Place.binding, atRoot]
  have sibs : SibsO (RowOperands.startSel d.context
      (formationStore d.m.store d.store d.f.act p.root) d.f.act (boundSoFar d.f.act prior) p) := by
    rcases fit.root with ⟨x,h⟩ | ⟨x,h⟩ <;> simp [RowOperands.startSel, through, h, rootSel, SibsO]
  obtain ⟨origin,exist,full⟩ := direct_key_there law order defn sibs ground (by simp) fit.parts fit.root held
  refine goes_on starts plain exist (fun _ => full) (by simp [kind]) ?_
  rcases origin with ⟨x,h⟩ | ⟨x,_,h⟩ | ⟨x,_,hx,_⟩
  · exact .inl ⟨_,_,h⟩
  · exact .inr ⟨x,h,kind⟩
  · simp [through] at hx

end Kernel.RowPart
