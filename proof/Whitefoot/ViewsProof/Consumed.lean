module

public import Whitefoot.ExchangeOf
public import Whitefoot.ViewsProof.Arguments

/-!
# A call's consumed arguments, from chapter 9's judgments

EFF-5's judgment of a call with a row that reads each reference parameter
whole (`wholeCallOk`) gives `programArgsApart`'s part on arguments; OP-11's
judgment of each exchange gives its part on exchanges (`programOp11`).
-/

@[expose] public section


namespace Kernel
namespace ViewsProof

/-! ## Reading and rebuilding the premise -/

/-- Two elements of a filtered list come from two elements of the list. -/
theorem picked_two {α β : Type} {f : α → Option β} : ∀ {l : List α} {i j : Nat} {x y : β}, i ≠ j →
    (l.filterMap f)[i]? = some x → (l.filterMap f)[j]? = some y →
    ∃ (i' j' : Nat) (a b : α), i' ≠ j' ∧ l[i']? = some a ∧ f a = some x ∧ l[j']? = some b ∧ f b = some y
  | [], i, j, x, y, _, hx, _ => by simp at hx
  | a :: l, i, j, x, y, ne, hx, hy => by
    have tail : ∀ {k : Nat} {z : β}, (l.filterMap f)[k]? = some z → ∃ (k' : Nat) (c : α), l[k']? = some c ∧ f c = some z := by
      intro k z hz
      obtain ⟨c, hc, eq⟩ := List.mem_filterMap.mp (List.mem_of_getElem? hz)
      obtain ⟨k', hk⟩ := List.mem_iff_getElem?.mp hc
      exact ⟨k', c, hk, eq⟩
    cases h : f a with
    | none =>
      rw [List.filterMap_cons_none h] at hx hy
      obtain ⟨i', j', c, d, ne', hc, fc, hd, fd⟩ := picked_two ne hx hy
      exact ⟨i' + 1, j' + 1, c, d, by omega, hc, fc, hd, fd⟩
    | some z =>
      rw [List.filterMap_cons_some h] at hx hy
      cases i with
      | zero =>
        cases j with
        | zero => exact absurd rfl ne
        | succ j =>
          obtain ⟨k, c, hk, eq⟩ := tail (k := j) hy
          cases hx
          exact ⟨0, k + 1, a, c, by omega, rfl, h, hk, eq⟩
      | succ i =>
        cases j with
        | zero =>
          obtain ⟨k, c, hk, eq⟩ := tail (k := i) hx
          cases hy
          exact ⟨k + 1, 0, c, a, by omega, hk, eq, rfl, h⟩
        | succ j =>
          obtain ⟨i', j', c, d, ne', hc, fc, hd, fd⟩ := picked_two (i := i) (j := j) (by omega) hx hy
          exact ⟨i' + 1, j' + 1, c, d, by omega, hc, fc, hd, fd⟩

variable {T K : Type} [DecidableEq T] {tc : TypeCells T} {pr : Nat → Nat → Query T → Bool} {bodies : OwnProgram T}

theorem fold_nodeArgs (c : Ctx T) : ∀ (evs : List (Ev T)) (a : Bool) (st : AState T),
    (evs.foldl (fun (acc : Bool × AState T) e => (acc.1 && argumentsApart c acc.2 e, (evStep c acc.2 e).1))
      (a, st)).1 = (a && nodeArgsApart c st evs)
  | [], a, st => by simp [nodeArgsApart]
  | e :: evs, a, st => by
    rw [List.foldl_cons, fold_nodeArgs c evs]
    simp only [nodeArgsApart, Bool.and_assoc]

/-- `programArgsApart` is its judgment of each event. -/
theorem argsApart_of_events (h : programEvsAll tc pr bodies (fun _ _ c st e => argumentsApart c st e) = true) :
    programArgsApart tc pr bodies = true := by
  rw [evsAll_iff] at h
  unfold programArgsApart
  refine List.all_eq_true.mpr fun fn _ => ?_
  split
  · rfl
  · rename_i b hb
    refine List.all_eq_true.mpr fun j _ => ?_
    split
    · rename_i st node hs hn
      have one := h fn b j node st hb hn hs
      rw [fold_nodeArgs, Bool.true_and] at one
      exact one
    · rfl

/-- Whether an event starts a strand, whose arguments chapter 7 compares with
nothing: each is owned. -/
def _root_.Kernel.Ev.isStart : Ev T → Bool
  | .start .. => true
  | _ => false

/-- What an argument is among a call's places (`Ev.argPlaces`). -/
def placeOf : Arg T → Option (Bool × RPlace T)
  | .own (.use q sp) => some (sp == .move, q)
  | .ref q => some (false, q)
  | .own (.lit _) => none

omit [DecidableEq T] in
/-- An event has the places of the arguments of the call it makes, or none. -/
theorem argPlaces_made (c : Ctx T) (e : Ev T) :
    e.argPlaces c = [] ∨ ∃ g args off, e.madeCall c = some (g, args, off) ∧ e.argPlaces c = args.filterMap placeOf ∧
      e.isStart = false := by
  have same : ∀ args : List (Arg T), (args.filterMap fun (a : Arg T) => match a with
      | .own (.use q sp) => some (sp == Spell.move, q)
      | .ref q => some (false, q)
      | .own (.lit _) => none) = args.filterMap placeOf := by
    intro args
    refine congrArg (List.filterMap · args) (funext fun a => ?_)
    cases a with
    | ref q => rfl
    | own l => cases l <;> rfl
  cases e with
  | call f args ws dest tail => exact .inr ⟨f, args, 0, rfl, same args, rfl⟩
  | update p f args ws =>
    refine .inr ⟨f, _, 1, rfl, ?_, rfl⟩
    have head : placeOf (.own (.use p (if targetConsumed c p then .move else .bare))) = some (targetConsumed c p, p) := by
      cases targetConsumed c p <;> rfl
    rw [List.filterMap_cons_some head, ← same args]
    rfl
  | _ => exact .inl rfl

/-! ## The arguments -/

variable [TypeSys T] [ContractReads K] {prog : Prog T K} {states : String → Nat → OverlapAt T} {vm : ViewMap}

/-- The callee's parameter where chapter 7's event passes a reference. -/
theorem ref_param (va : ViewsAgree tc pr bodies prog states vm) (typed : callsTyped tc bodies = true)
    {fn j : Nat} {b : Body T} {node : Node T} {e : Ev T} (hb : bodies[fn]? = some b)
    (hn : b.nodes[j]? = some node) (he : e ∈ node.evs) {c : Ctx T} {st : AState T} {g off : Nat}
    {args : List (Arg T)} (hm : e.madeCall c = some (g, args, off)) (ordinary : e.isStart = false) {f : Fn T K}
    {v : BodyView T} {n : Nat} {o : OverlapAt T} {site : CallSite} {callee : Boundary T K}
    {caller : Body T} (ca : CallAt tc bodies prog states vm fn j st e args off f v n o site callee caller) {i : Nat} {q : RPlace T}
    (hi : args[i]? = some (.ref q)) :
    (callee.params.map (·.name)).Nodup ∧ ∃ p, callee.params[i]? = some p ∧ p.mode ≠ .owned := by
  have cl := clauses va.program
  have node' := same_node cl.nodes hb hn he ca.view
  have hs := ca.makes
  have typed' := (callsTyped_at typed hb (List.mem_of_getElem? hn) he).1
  -- the callee's body and the mode of the parameter there
  obtain ⟨cb, hcb, name, x, tk, hp⟩ : ∃ cb, bodies[g]? = some cb ∧ site.callee = vm.name g ∧
      ∃ x tk, cb.params[i]? = some (x, tk, .ref) := by
    have param : ∀ {cb : Body T} {as : List (Arg T)} {k : Nat} {i : Nat}, argsTyped tc b cb as k = true →
        as[i]? = some (.ref q) → ∃ x tk, cb.params[i + k]? = some (x, tk, .ref) := by
      intro cb as k i ok hi
      unfold argsTyped at ok
      have one := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 i
        (List.mem_range.mpr (List.getElem?_eq_some_iff.mp hi).1)
      try dsimp only at one
      rw [hi] at one
      cases hp : cb.params[i + k]? with
      | none => rw [hp] at one; cases one
      | some r =>
        obtain ⟨x, tk, mode⟩ := r
        rw [hp] at one
        cases mode with
        | own => cases one
        | ref => exact ⟨x, tk, rfl⟩
    have callee' : ∀ {f' : Nat}, (∀ s, (v.node n).callSite? = some s → s.callee = vm.name f') →
        site.callee = vm.name f' := fun h => h site hs
    cases e with
    | call f' as ws dest tail =>
      cases hm
      unfold evTyped at typed'
      dsimp only at typed'
      cases hcb : bodies[g]? with
      | none => rw [hcb] at typed'; cases typed'
      | some cb =>
        rw [hcb] at typed'
        dsimp only at typed'
        have ok := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp typed').1).1
        refine ⟨cb, rfl, callee' fun s hs' => ?_, param ok hi⟩
        cases hx : v.node n with
        | call s' dests =>
          rw [hx] at node' hs'
          cases hs'
          simp only [sameNode, Bool.and_eq_true, beq_iff_eq] at node'
          exact node'.1.1.2
        | tail s' facts =>
          rw [hx] at node' hs'
          cases hs'
          simp only [sameNode, Bool.and_eq_true, beq_iff_eq] at node'
          exact node'.1.1.2
        | _ => rw [hx] at hs'; cases hs'
    | update p f' as ws =>
      cases hm
      unfold evTyped at typed'
      dsimp only at typed'
      cases hcb : bodies[g]? with
      | none => rw [hcb] at typed'; cases typed'
      | some cb =>
        cases hpt : b.placeTy tc p with
        | none => rw [hcb, hpt] at typed'; cases typed'
        | some tp =>
          rw [hcb, hpt] at typed'
          dsimp only at typed'
          have ok := (Bool.and_eq_true_iff.mp typed').2
          refine ⟨cb, rfl, callee' fun s hs' => ?_, ?_⟩
          · cases hx : v.node n with
            | call s' dests =>
              rw [hx] at node' hs'
              cases hs'
              simp only [sameNode, Bool.and_eq_true, beq_iff_eq] at node'
              exact node'.1
            | tail s' facts => rw [hx] at node'; cases node'
            | _ => rw [hx] at hs'; cases hs'
          · cases i with
            | zero => cases hi
            | succ i => exact param ok hi
    | start f' as dest => cases ordinary
    | _ => cases hm
  -- chapter 9's boundary of the same function
  have hc := ca.calls
  rw [name] at hc
  unfold boundaryOf at hc
  cases hf : prog.fn? (vm.name g) with
  | none => rw [hf] at hc; cases hc
  | some f' =>
    rw [hf] at hc
    cases hc
    have sig := functionsAll_at cl.signatures hcb hf
    simp only [Bool.and_eq_true, decide_eq_true_eq] at sig
    obtain ⟨⟨names, params⟩, _⟩ := sig
    refine ⟨names, ?_⟩
    rw [params] at hp
    unfold Boundary.bodyParams at hp
    rw [List.getElem?_map] at hp
    cases hq : f'.boundary.params[i]? with
    | none => rw [hq] at hp; cases hp
    | some p =>
      rw [hq] at hp
      refine ⟨p, rfl, fun owned => ?_⟩
      have eq := Option.some.inj hp
      simp only [owned, beq_self_eq_true, ↓reduceIte, Prod.mk.injEq, reduceCtorEq, and_false] at eq

/-- The take at position zero is compared with every scalar offset
of a later by-value argument at the supplying argument's own position. -/
theorem values_apart (va : ViewsAgree tc pr bodies prog states vm) (limit : coarseCallsOk prog states = true)
    {fn j : Nat} {b : Body T} {node : Node T} {e : Ev T} {st : AState T}
    (hb : bodies[fn]? = some b) (hn : b.nodes[j]? = some node)
    (arg : argumentsAt tc bodies prog states vm fn (ctxAt tc (pr fn) b j) st e = true) :
    updateValuesApart (ctxAt tc (pr fn) b j) st e = true := by
  cases e with
  | update p g args ws =>
    by_cases take : targetConsumed (ctxAt tc (pr fn) b j) p = true
    · simp only [updateValuesApart, take, ↓reduceIte]
      have made : (Ev.update p g args ws).madeCall (ctxAt tc (pr fn) b j) =
          some (g, .own (.use p .move) :: args, 1) := by simp [Ev.madeCall, take]
      obtain ⟨f, v, n, o, site, callee, ca, offsets⟩ := call_at arg made
      have at' := node_at va hb hn ca.view
      have whole := (coarse_at limit at'.listed at'.body at'.bound ca.makes ca.calls).2
      rw [← at'.answers] at whole
      unfold wholeCallOk accessesApart at whole
      have plain : ∀ a ∈ callPaths callee site, (o.resolve a).any (Loc.plain o.tc) = true := by
        intro a ha
        rw [at'.cells]
        exact (ca.paths a ha).2
      obtain ⟨x, hx, same⟩ := ca.same 0 (.own (.use p .move)) rfl
      obtain ⟨place, os, val, rfl, names⟩ := moved_arg same rfl
      refine List.all_eq_true.mpr fun a ha => ?_
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp ha
      have later : (Arg.own (.use p .move) :: args)[i+1]? = some a := hi
      obtain ⟨y, hy, same'⟩ := ca.same (i+1) a later
      have off := offsets (i+1) a y later hy
      cases a with
      | ref => rfl
      | own leaf =>
        cases leaf with
        | lit => rfl
        | use q sp =>
          cases y with
          | ref => cases same'
          | byValue mv place' os' val' =>
            unfold OverlapAt.sameOffsets at off
            refine List.all_eq_true.mpr fun u hu => List.all_eq_true.mpr fun l hl =>
              List.all_eq_true.mpr fun m hm => ?_
            obtain ⟨w, hw, rw'⟩ := names l hl
            have src := List.all_eq_true.mp (Bool.and_eq_true_iff.mp off).1 u (List.mem_filter.mp hu).1
            obtain ⟨z, hz, rz⟩ := List.any_eq_true.mp (List.all_eq_true.mp src m hm)
            have d := effects_apart whole (place_accesses hx hw) (offset_accesses hy hz)
              (by simp) rfl (plain w (value_path hx (List.mem_append_left _ hw)))
              (plain z (value_path hy (List.mem_append_right _ hz)))
            have apart := locations_apart (o := o.withRow f.boundary) d rw' (beq_iff_eq.mp rz)
            have cells : (o.withRow f.boundary).tc = tc := at'.cells
            rw [cells] at apart
            rw [Bool.not_eq_true', show (ctxAt tc (pr fn) b j).proves = (o.withRow f.boundary).pr from at'.proves]
            exact apart
    · simp [updateValuesApart, take]
  | _ => rfl

/-- An argument that consumes its place is apart from every other argument's
place and target. -/
theorem arguments_apart (va : ViewsAgree tc pr bodies prog states vm) (limit : coarseCallsOk prog states = true)
    (typed : callsTyped tc bodies = true) {fn j : Nat} {b : Body T} {node : Node T} {e : Ev T} {st : AState T}
    (hb : bodies[fn]? = some b) (hn : b.nodes[j]? = some node) (he : e ∈ node.evs)
    (arg : argumentsAt tc bodies prog states vm fn (ctxAt tc (pr fn) b j) st e = true)
    (exchange : exchangeKept (ctxAt tc (pr fn) b j) st e = true) :
    argumentsApart (ctxAt tc (pr fn) b j) st e = true := by
  unfold argumentsApart
  dsimp only
  refine Bool.and_eq_true_iff.mpr ⟨?_, Bool.and_eq_true_iff.mpr ⟨exchange, values_apart va limit hb hn arg⟩⟩
  refine List.all_eq_true.mpr fun i _ => List.all_eq_true.mpr fun k _ => ?_
  by_cases ne : i = k
  · rw [ne, beq_self_eq_true, Bool.true_or]
  refine Bool.or_eq_true_iff.mpr (.inr ?_)
  split
  · rename_i ls _ ms hi hk
    rw [List.getElem?_map, Option.map_eq_some_iff] at hi hk
    obtain ⟨⟨mv, p⟩, hi, eqi⟩ := hi
    obtain ⟨⟨_, q⟩, hk, eqk⟩ := hk
    simp only [Prod.mk.injEq] at eqi eqk
    obtain ⟨rfl, rfl⟩ := eqi
    obtain ⟨_, rfl⟩ := eqk
    rcases argPlaces_made (ctxAt tc (pr fn) b j) e with none | ⟨g, args, off, hm, places, ordinary⟩
    · rw [none] at hi; simp at hi
    rw [places] at hi hk
    obtain ⟨i', k', a, a', ne', ha, fa, ha', fa'⟩ := picked_two ne hi hk
    obtain ⟨f, v, n, o, site, callee, ca, _⟩ := call_at arg hm
    have at' := node_at va hb hn ca.view
    have whole := (coarse_at limit at'.listed at'.body at'.bound ca.makes ca.calls).2
    rw [← at'.answers] at whole
    unfold wholeCallOk accessesApart at whole
    have plain : ∀ a ∈ callPaths callee site, (o.resolve a).any (Loc.plain o.tc) = true := by
      intro a ha
      rw [at'.cells]
      exact (ca.paths a ha).2
    refine List.all_eq_true.mpr fun l hl => List.all_eq_true.mpr fun m hm' => ?_
    rw [Bool.not_eq_true']
    -- the consumed argument
    obtain ⟨sp, rfl, moved⟩ : ∃ sp, a = .own (.use p sp) ∧ (sp == .move) = true := by
      cases a with
      | ref q => cases fa
      | own leaf =>
        cases leaf with
        | lit _ => cases fa
        | use q sp =>
          have pair := Option.some.inj fa
          simp only [Prod.mk.injEq] at pair
          obtain ⟨moved, rfl⟩ := pair
          exact ⟨sp, rfl, moved⟩
    obtain ⟨x, hx, same⟩ := ca.same i' _ ha
    obtain ⟨place, offsets, val, rfl, names⟩ := moved_arg same moved
    obtain ⟨w, hw, resw⟩ := names l hl
    have consumes := place_accesses (callee := callee.wholeRefs) hx hw
    -- the other
    obtain ⟨y, hy, argy, memy, resy⟩ : ∃ y ∈ callAccesses callee.wholeRefs site.args, y.arg = k' ∧
        y.access.path ∈ callPaths callee site ∧ o.resolve y.access.path = some m := by
      obtain ⟨z, hz, same'⟩ := ca.same k' _ ha'
      cases a' with
      | ref q' =>
        have eq := Option.some.inj fa'
        simp only [Prod.mk.injEq] at eq
        obtain ⟨_, rfl⟩ := eq
        obtain ⟨paths, rfl, names', _⟩ := ref_arg same'
        obtain ⟨u, hu, resu⟩ := names' m hm'
        obtain ⟨nodup, p', hp', mode⟩ := ref_param va typed hb hn he hm ordinary ca ha'
        obtain ⟨y, hy, argy, pathy⟩ := whole_accesses nodup hp' mode hz hu
        exact ⟨y, hy, argy, by rw [pathy]; exact ref_path hz hu, by rw [pathy]; exact resu⟩
      | own leaf =>
        cases leaf with
        | lit _ => cases fa'
        | use q' sp' =>
          have eq := Option.some.inj fa'
          simp only [Prod.mk.injEq] at eq
          obtain ⟨_, rfl⟩ := eq
          cases z with
          | ref paths => cases same'
          | byValue mv' place' offsets' val' =>
            unfold OverlapAt.sameArg at same'
            have all := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp same').1).2
            obtain ⟨u, hu, resu⟩ := List.any_eq_true.mp (List.all_eq_true.mp all m hm')
            have resu : o.resolve u = some m := beq_iff_eq.mp resu
            rcases List.mem_append.mp hu with inPlace | inOffsets
            · exact ⟨_, place_accesses hz inPlace, rfl, value_path hz (List.mem_append_left _ inPlace), resu⟩
            · have inOffsets : u ∈ offsets' := by
                cases mv' with
                | true => cases inOffsets
                | false => exact inOffsets
              exact ⟨_, offset_accesses hz inOffsets, rfl, value_path hz (List.mem_append_right _ inOffsets), resu⟩
    have d := effects_apart whole consumes hy (by rw [argy]; exact ne') rfl
      (plain w (value_path hx (List.mem_append_left _ hw))) (plain _ memy)
    have apart := locations_apart (o := o.withRow f.boundary) d resw resy
    have cells : (o.withRow f.boundary).tc = tc := at'.cells
    rw [cells] at apart
    rw [show (ctxAt tc (pr fn) b j).proves = (o.withRow f.boundary).pr from at'.proves]
    exact apart
  · rfl

/-! ## The exchanges -/

omit [TypeSys T] [ContractReads K] in
private theorem fold_exchange [Repr T] (c : Ctx T) (copy : Nat → Bool) : ∀ (evs : List (Ev T)) (k : Nat) (a : Bool)
    (st : AState T), a = true → (∀ x ∈ nodeOp11 c copy k st evs, x.2.accepts = true) →
    (evs.foldl (fun (acc : Bool × AState T) e => (acc.1 && exchangeKept c acc.2 e, (evStep c acc.2 e).1))
      (a, st)).1 = true
  | [], _, _, _, start, _ => start
  | e :: evs, k, a, st, start, all => by
    rw [List.foldl_cons]
    refine fold_exchange c copy evs (k + 1) _ _ ?_ fun x hx => all x (List.mem_append_right _ hx)
    refine Bool.and_eq_true_iff.mpr ⟨start, ?_⟩
    cases e with
    | swap p q =>
      exact (judgeOp11_accepts.mp (all (k, judgeOp11 (exchangeOf c (copy k) st p q))
        (List.mem_append_left _ (List.mem_singleton.mpr rfl)))).2
    | _ => rfl

omit [TypeSys T] [ContractReads K] in
/-- Where OP-11 admits every exchange of a program, each keeps its targets
equal or disjoint. -/
theorem exchanges_kept [Repr T] {copyAt : Nat → Nat → Nat → Bool}
    (all : ∀ x ∈ programOp11 tc pr copyAt bodies, x.2.accepts = true) :
    programEvsAll tc pr bodies (fun _ _ c st e => exchangeKept c st e) = true := by
  rw [evsAll_iff]
  intro fn b j node st hb hn hs
  refine fold_exchange _ (copyAt fn j) node.evs 0 true st rfl fun x hx => all ((fn, j, x.1), x.2) ?_
  refine List.mem_flatMap.mpr ⟨fn, List.mem_range.mpr (List.getElem?_eq_some_iff.mp hb).1, ?_⟩
  simp only [hb]
  refine List.mem_flatMap.mpr ⟨j, List.mem_range.mpr (List.getElem?_eq_some_iff.mp hn).1, ?_⟩
  simp only [hs, hn]
  exact List.mem_map.mpr ⟨x, hx, rfl⟩

/-- EFF-5's judgment of chapter 9's view, with each reference parameter read
whole, and OP-11's of each exchange give chapter 7's premise on a node's
arguments and exchanges. -/
theorem programArgs_of_views [Repr T] {copyAt : Nat → Nat → Nat → Bool} (va : ViewsAgree tc pr bodies prog states vm)
    (limit : coarseCallsOk prog states = true) (typed : callsTyped tc bodies = true)
    (exchanges : ∀ x ∈ programOp11 tc pr copyAt bodies, x.2.accepts = true) :
    programArgsApart tc pr bodies = true := by
  refine argsApart_of_events (evsAll_mono (evsAll_and (clauses va.program).arguments (exchanges_kept exchanges)) ?_)
  intro fn b j node st e hb hn he both
  obtain ⟨arg, exchange⟩ := Bool.and_eq_true_iff.mp both
  exact arguments_apart va limit typed hb hn he arg exchange

end ViewsProof
end Kernel
