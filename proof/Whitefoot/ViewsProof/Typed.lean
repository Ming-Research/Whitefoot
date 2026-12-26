import Whitefoot.TypeProof.Storage
import Whitefoot.TypeProof.TypingState
import Whitefoot.ViewsProof.Program
import Whitefoot.ViewsTyped

/-!
# A program's events typed, from the judgments of its calls

Where each call of chapter 7's program is a written one that [GRAM-8],
[TYPE-5], [OP-12] and [WAIT-3] accept (`CallsRead`), and chapter 9 accepts the
program, its returns [FN-1] and its marked transfers [FN-10] included,
`callsTyped` holds as far as it speaks of calls and returns.
-/

namespace Kernel
namespace ViewsProof

variable {T K : Type} [DecidableEq T] {tc : TypeCells T}

/-! ## One argument -/

/-- Whether an argument has a parameter's mode and a type it takes. -/
def ArgFits (tc : TypeCells T) (b : Body T) (a : Arg T) (t : T) (mode : BindMode) : Prop :=
  match a, mode with
  | .ref p, .ref => ∃ u, b.placeTy tc p = some u ∧ tyAgrees tc p u t = true
  | .own l, .own => ∀ p sp u, l = .use p sp → b.placeTy tc p = some u → u = t
  | _, _ => False

theorem agreed_fits {ty : Ty → T} (cells : RunCells tc ty) {b : Body T} {m n : MT} (same : m.agrees n = true) {t : T}
    {mode : BindMode} (formal : m.declares ty t mode) {a : Arg T} (actual : n.passes ty tc b a) :
    ArgFits tc b a t mode := by
  obtain ⟨readM, formal⟩ := formal
  obtain ⟨readN, actual⟩ := actual
  unfold MT.agrees at same
  rw [readM, readN] at same
  simp only [Bool.not_true, Bool.false_or] at same
  cases m with
  | unread _ => cases mode <;> exact formal.elim
  | owned u =>
    cases n with
    | unread _ => cases same
    | ref _ => cases same
    | owned v =>
      have e : u = v := (Ty.beq_iff u v).mp same
      subst e
      cases mode with
      | ref => exact formal.elim
      | own =>
        cases a with
        | ref _ => exact actual.elim
        | own l =>
          have formal : t = ty u := formal
          intro p sp w use place
          exact (actual p sp w use place).trans formal.symm
  | ref k =>
    cases n with
    | unread _ => cases same
    | owned _ => cases same
    | ref k' =>
      cases mode with
      | own => cases k <;> exact formal.elim
      | ref =>
        cases k with
        | one u =>
          cases k' with
          | run _ _ => cases same
          | one v =>
            have e : u = v := (Ty.beq_iff u v).mp same
            subst e
            cases a with
            | own _ => exact actual.elim
            | ref p =>
              have formal : t = ty u := formal
              obtain ⟨whole, place⟩ := actual
              refine ⟨ty u, place, ?_⟩
              unfold tyAgrees
              rw [whole, formal]
              simp
        | run paged u =>
          cases k' with
          | one _ => cases same
          | run paged' v =>
            have both : (paged == paged' && u == v) = true := same
            obtain ⟨e₁, e₂⟩ := Bool.and_eq_true_iff.mp both
            have e₁ : paged = paged' := beq_iff_eq.mp e₁
            have e₂ : u = v := (Ty.beq_iff u v).mp e₂
            subst e₁
            subst e₂
            cases a with
            | own _ => exact actual.elim
            | ref p =>
              have formal : t = ty (.run paged u) := formal
              have actual : if p.formsRange then ∃ t, b.placeTy tc p = some t ∧ tc.elem t = some (ty u)
                else b.placeTy tc p = some (ty (.run paged u)) := actual
              cases range : p.formsRange with
              | false =>
                rw [range] at actual
                have actual : b.placeTy tc p = some (ty (.run paged u)) := actual
                refine ⟨_, actual, ?_⟩
                unfold tyAgrees
                rw [range, formal]
                simp
              | true =>
                rw [range] at actual
                have actual : ∃ t, b.placeTy tc p = some t ∧ tc.elem t = some (ty u) := actual
                obtain ⟨w, place, elem⟩ := actual
                refine ⟨w, place, ?_⟩
                unfold tyAgrees
                rw [range, formal, cells.entry, cells.element, elem]
                simp

/-! ## A call's arguments -/

theorem named_count {names : List String} {count : Nat} (h : NamedCall names count) : count = names.length := by
  obtain ⟨ctx, kids, head, isHead, declared, len, formed⟩ := h
  unfold namesFailures at formed
  simp only [beq_self_eq_true, ↓reduceIte, isHead, declared] at formed
  split at formed
  · cases formed
  · rename_i same
    have same : (callArgs kids).map (·.1) = names.map some := by simpa using same
    have := congrArg List.length same
    simp only [List.length_map] at this
    omega

theorem typed_call {ty : Ty → T} (cells : RunCells tc ty) {b : Body T} {params : List (String × T × BindMode)}
    {args : List (Arg T)} (h : TypedCall ty tc b params args) :
    args.length = params.length ∧
      ∀ (i : Nat) (a : Arg T) (p : String × T × BindMode), args[i]? = some a → params[i]? = some p →
        ArgFits tc b a p.2.1 p.2.2 := by
  obtain ⟨cx, pt, formals, row, written, s, named, clean, lenP, lenA, formal, actual⟩ := h
  have count := named_count named
  rw [List.length_map] at count
  refine ⟨by omega, ?_⟩
  intro i a p ha hp
  obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.mp ha
  have hx : formals[i]? = some (formals[i]'(by omega)) := List.getElem?_eq_getElem (by omega)
  have hw : written[i]? = some (written[i]'(by omega)) := List.getElem?_eq_getElem (by omega)
  obtain ⟨m, read, passes⟩ := actual i _ a hw ha
  have mem : (formals[i]'(by omega), written[i]'(by omega)) ∈ formals.zip written := by
    refine List.mem_of_getElem? (i := i) ?_
    rw [List.getElem?_zip_eq_some]
    exact ⟨hx, hw⟩
  exact agreed_fits cells (TypingState.checkArgs_agrees clean _ mem m read) (formal i _ p hx hp) passes

theorem args_typed {b cb : Body T} {args : List (Arg T)} {off : Nat} (len : args.length + off = cb.params.length)
    (fits : ∀ (i : Nat) (a : Arg T) (p : String × T × BindMode), args[i]? = some a → cb.params[i + off]? = some p →
      ArgFits tc b a p.2.1 p.2.2)
    (formed : args.all (Arg.formed tc b) = true) : argsTyped tc b cb args off = true := by
  unfold argsTyped
  refine Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr len, List.all_eq_true.mpr fun i hi => ?_⟩
  have hi := List.mem_range.mp hi
  have ha : args[i]? = some args[i] := List.getElem?_eq_getElem hi
  have hp : cb.params[i + off]? = some (cb.params[i + off]'(by omega)) := List.getElem?_eq_getElem (by omega)
  have fit := fits i _ _ ha hp
  have good := List.all_eq_true.mp formed _ (List.mem_of_getElem? ha)
  rw [ha, hp]
  generalize args[i] = a at fit good
  generalize cb.params[i + off]'(by omega) = p at fit
  obtain ⟨name, t, mode⟩ := p
  cases a with
  | own l => cases mode with
    | own => rfl
    | ref => exact fit.elim
  | ref q => cases mode with
    | own => exact fit.elim
    | ref =>
      obtain ⟨u, place, agree⟩ := fit
      have good : (argumentReferentTyped b q && stepsTyped tc b q && argumentMeasuresTyped tc b q &&
        argumentLayoutTyped tc b q) = true := good
      dsimp only
      rw [good, place]
      exact agree

/-! ## A call's result -/

omit [DecidableEq T] in
theorem bound_result {ty : Ty → T} {b : Body T} {d : String} {r : T} (h : BoundResult ty b d r) :
    b.decl? d = some (r, .own) := by
  obtain ⟨m, t, mode, ⟨_, made⟩, decl, ⟨_, bound⟩⟩ := h
  cases m with
  | unread _ => exact made.elim
  | ref k => cases k <;> exact made.elim
  | owned u =>
    cases mode with
    | ref => exact bound.elim
    | own =>
      have made : r = ty u := made
      have bound : t = ty u := bound
      rw [decl, bound, made]

theorem bound_results {ty : Ty → T} {b : Body T} {ds : List String} {results : List T}
    (h : BoundResults ty b ds results) : resultsTyped b ds results = true := by
  obtain ⟨distinct, length, all⟩ := h
  refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true distinct, decide_eq_true (List.ext_getElem? fun i => ?_)⟩
  rw [List.getElem?_map, List.getElem?_map]
  cases hd : ds[i]? with
  | none =>
    have past : results.length ≤ i := by rw [← length]; exact List.getElem?_eq_none_iff.mp hd
    rw [List.getElem?_eq_none_iff.mpr past]
    rfl
  | some d =>
    have lt : i < results.length := by rw [← length]; exact (List.getElem?_eq_some_iff.mp hd).1
    have hr : results[i]? = some results[i] := List.getElem?_eq_getElem lt
    rw [hr, Option.map_some, Option.map_some, bound_result (all i d _ hd hr)]

omit [DecidableEq T] in
theorem updated_result {ty : Ty → T} {b : Body T} {p : RPlace T} {result : List T}
    (h : UpdatesInPlace ty tc b p result) : ∃ t, b.placeTy tc p = some t ∧ result = [t] := by
  obtain ⟨single, u, exits, place, results⟩ := h
  refine ⟨_, place, ?_⟩
  unfold InPlace.noFailureExit at exits
  obtain ⟨both, _⟩ := Bool.and_eq_true_iff.mp exits
  obtain ⟨some', all⟩ := Bool.and_eq_true_iff.mp both
  cases hr : u.results with
  | nil => rw [hr] at some'; cases some'
  | cons r rest =>
    rw [hr] at all results
    have first : r = u.ty := (Ty.beq_iff r u.ty).mp (List.all_eq_true.mp all r (.head _))
    obtain ⟨t, rfl⟩ := List.length_eq_one_iff.mp single
    have same : ty r :: rest.map ty = [t] := results
    rw [← first, (List.cons.inj same).1]

omit [DecidableEq T] in
theorem discarded_drops {results : List T} (h : StartsStrand tc none results) {r : T} (hr : r ∈ results) :
    tc.drop r = true := by
  obtain ⟨_, s, accepted, place, drops⟩ := h
  rw [← drops r hr]
  cases hd : s.resultDrops with
  | true => rfl
  | false =>
    exfalso
    unfold startingCall at accepted
    rw [place rfl, hd] at accepted
    dsimp only at accepted
    repeat' split at accepted
    all_goals first
      | (rename_i no; exact absurd (by decide) no)
      | cases accepted

/-! ## The function an event stands in -/

variable [TypeSys T] [ContractReads K] {pr : Nat → Nat → Query T → Bool} {bodies : OwnProgram T} {prog : Prog T K}
  {states : String → Nat → OverlapAt T} {vm : ViewMap}

omit [DecidableEq T] [TypeSys T] [ContractReads K] in
theorem name_inj (h : functionsAgree bodies prog vm = true) {f g : Nat} (hf : f < bodies.length)
    (hg : g < bodies.length) (same : vm.name f = vm.name g) : f = g := by
  unfold functionsAgree at h
  simp only [Bool.and_eq_true] at h
  have nodup := of_decide_eq_true h.1.1
  have at' : ∀ k < bodies.length, ((List.range bodies.length).map vm.name)[k]? = some (vm.name k) := by
    intro k hk
    rw [List.getElem?_map, List.getElem?_range hk]
    rfl
  have lt : f < ((List.range bodies.length).map vm.name).length := by
    rw [List.length_map, List.length_range]
    exact hf
  exact (List.Nodup.getElem?_inj lt nodup).mp (by rw [at' f hf, at' g hg, same])

omit [DecidableEq T] [TypeSys T] [ContractReads K] in
/-- Each node of chapter 7's program is one of chapter 9's. -/
theorem view_exists (functions : functionsAgree bodies prog vm = true)
    (numbered : bodiesAgree bodies prog states vm = true) {fn j : Nat} {b : Body T} {node : Node T}
    (hb : bodies[fn]? = some b) (hn : b.nodes[j]? = some node) :
    ∃ f v, prog.fn? (vm.name fn) = some f ∧ f.body = some v ∧ vm.node fn j < v.nodes.length := by
  obtain ⟨hfn, _⟩ := List.getElem?_eq_some_iff.mp hb
  obtain ⟨hj, _⟩ := List.getElem?_eq_some_iff.mp hn
  unfold functionsAgree at functions
  simp only [Bool.and_eq_true] at functions
  have there := List.all_eq_true.mp functions.1.2 fn (List.mem_range.mpr hfn)
  obtain ⟨f, hf⟩ := Option.isSome_iff_exists.mp there
  have num := functionsAll_at numbered hb hf
  try dsimp only at num
  cases hv : f.body with
  | none =>
    rw [hv] at num
    have none' : b.nodes = [] := List.isEmpty_iff.mp num
    rw [none'] at hj
    exact absurd hj (Nat.not_lt_zero _)
  | some v =>
    rw [hv] at num
    have here := List.all_eq_true.mp (Bool.and_eq_true_iff.mp num).2 j (List.mem_range.mpr hj)
    exact ⟨f, v, hf, hv, of_decide_eq_true (Bool.and_eq_true_iff.mp here).1⟩

/-- The conditions of `evTyped` on a call and a return, from the judgments of
the written calls [GRAM-8, TYPE-5, OP-12, WAIT-3] and chapter 9's of returns
[FN-1] and marked transfers [FN-10]. -/
theorem callsTyped_of_views (va : ViewsAgree tc pr bodies prog states vm) (accepts : Accepted prog states)
    (read : CallsRead tc bodies) (other : otherEventsTyped tc bodies = true) : callsTyped tc bodies = true := by
  have views := va.program
  unfold viewsAgree at views
  simp only [Bool.and_eq_true] at views
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨functions, signatures⟩, numbered⟩, _⟩, nodes⟩, _⟩, _⟩, _⟩, _⟩ := views
  obtain ⟨ty, cells, read⟩ := read
  unfold callsTyped
  refine List.all_eq_true.mpr fun fn hfn => ?_
  have other := List.all_eq_true.mp other fn hfn
  have hfn := List.mem_range.mp hfn
  cases hb : bodies[fn]? with
  | none => rfl
  | some b =>
    rw [hb] at other
    refine List.all_eq_true.mpr fun node hnode => List.all_eq_true.mpr fun e he => ?_
    have mine := List.all_eq_true.mp (List.all_eq_true.mp other node hnode) e he
    simp only [Bool.and_eq_true] at mine ⊢
    obtain ⟨⟨⟨typed, steps⟩, layout⟩, keys⟩ := mine
    refine ⟨⟨⟨?_, steps⟩, layout⟩, keys⟩
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hnode
    obtain ⟨f, v, hf, hv, bound⟩ := view_exists functions numbered hb hj
    have stands := functionsAll_at nodes hb hf
    try dsimp only at stands
    rw [hv] at stands
    have stands := List.all_eq_true.mp stands j (List.mem_range.mpr (List.getElem?_eq_some_iff.mp hj).1)
    try dsimp only at stands
    rw [hj] at stands
    obtain ⟨same, callee⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp stands e he)
    obtain ⟨listed, name⟩ := fn_name hf
    have judged := (accepted_function accepts listed hv).1 _ bound
    have reads := read b (List.mem_of_getElem? hb) node hnode e he
    have self : ∀ g site facts, v.node (vm.node fn j) = .tail site facts → site.callee = vm.name g →
        g < bodies.length → (!facts.directSelf || site.callee == vm.name fn) = true → g = fn := by
      intro g site facts tail to hg direct
      have fn10 := accepted_call accepts listed hv bound tail
      unfold fn10Check at fn10
      split at fn10
      · cases fn10
      · rename_i alone
        have direct' : facts.directSelf = true := by
          cases hd : facts.directSelf with
          | true => rfl
          | false => exact absurd (by rw [hd, Bool.and_false]; rfl) alone
        rw [direct', Bool.not_true, Bool.false_or] at direct
        exact name_inj functions hg hfn (to.symm.trans (beq_iff_eq.mp direct))
    cases e with
    | call g args ws dest tail =>
      have hg : g < bodies.length := by simpa [Ev.callee?] using callee
      have hcb : bodies[g]? = some bodies[g] := List.getElem?_eq_getElem hg
      obtain ⟨args', dest'⟩ := reads g _ rfl hcb
      obtain ⟨len, fits⟩ := typed_call cells args'
      have one := args_typed (off := 0) len fits typed
      unfold evTyped
      dsimp only
      rw [hcb]
      dsimp only
      rw [one, Bool.true_and]
      unfold sameNode at same
      dsimp only at same
      refine Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩
      · cases tail with
        | false => rfl
        | true =>
          cases hx : v.node (vm.node fn j) with
          | tail site facts =>
            rw [hx] at same
            simp only [Bool.and_eq_true] at same
            exact beq_iff_eq.mpr (self g site facts hx (beq_iff_eq.mp same.1.1.2) hg same.1.2)
          | call site dests => rw [hx] at same; cases same
          | _ => rw [hx] at same; cases same
      · cases dest with
        | nil => rfl
        | cons d ds =>
          cases tail with
          | true =>
            cases hx : v.node (vm.node fn j) with
            | tail site facts =>
              rw [hx] at same
              simp only [Bool.and_eq_true] at same
              exact absurd same.2 (by simp)
            | call site dests => rw [hx] at same; cases same
            | _ => rw [hx] at same; cases same
          | false =>
            rw [bound_results (dest' (List.cons_ne_nil _ _))]
            rfl
    | update p g args ws =>
      have hg : g < bodies.length := by simpa [Ev.callee?] using callee
      have hcb : bodies[g]? = some bodies[g] := List.getElem?_eq_getElem hg
      obtain ⟨inPlace, sp, args'⟩ := reads g _ rfl hcb
      obtain ⟨t, place, isResult⟩ := updated_result inPlace
      obtain ⟨len, fits⟩ := typed_call cells args'
      obtain ⟨targetLayout, formed⟩ := Bool.and_eq_true_iff.mp typed
      have one := args_typed (b := b) (off := 1) (args := args) len
        (fun i a q ha hq => fits (i + 1) a q (by rw [List.getElem?_cons_succ]; exact ha) hq) formed
      have pos : 0 < bodies[g].params.length := by rw [← len]; exact Nat.succ_pos _
      have first : bodies[g].params[0]? = some bodies[g].params[0] := List.getElem?_eq_getElem pos
      have fit := fits 0 _ _ rfl first
      have sameTy : bodies[g].params[0].2.1 = t := by
        revert fit
        cases bodies[g].params[0].2.2 with
        | ref => exact fun no => no.elim
        | own => exact fun fit => (fit p sp t rfl place).symm
      unfold evTyped
      dsimp only
      rw [hcb, place]
      dsimp only
      rw [one, targetLayout, isResult, first, Option.map_some, sameTy]
      simp
    | start g args dest =>
      have hg : g < bodies.length := by simpa [Ev.callee?] using callee
      have hcb : bodies[g]? = some bodies[g] := List.getElem?_eq_getElem hg
      obtain ⟨args', dest', starts⟩ := reads g _ rfl hcb
      obtain ⟨len, fits⟩ := typed_call cells args'
      rw [List.length_map] at len
      unfold evTyped
      dsimp only
      rw [hcb]
      dsimp only
      refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr len, ?_⟩, ?_⟩
      · refine List.all_eq_true.mpr fun q hq => ?_
        obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hq
        obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp hi
        have ha : (args.map Arg.own)[i]? = some (.own (args[i]'(by omega))) := by
          rw [List.getElem?_map, List.getElem?_eq_getElem (by omega)]
          rfl
        have fit := fits i _ q ha hi
        revert fit
        cases q.2.2 with
        | own => exact fun _ => rfl
        | ref => exact fun no => no.elim
      · cases dest with
        | some d =>
          obtain ⟨r, isResult, bound⟩ := dest' d rfl
          rw [isResult]
          dsimp only
          rw [bound_result bound]
          simp
        | none =>
          have few := starts.1
          match hr : bodies[g].results with
          | [] => rfl
          | [r] => exact discarded_drops starts (by rw [hr]; exact List.mem_singleton_self r)
          | _ :: _ :: _ => rw [hr] at few; simp at few
    | transfer g n =>
      have hg : g < bodies.length := by simpa [Ev.callee?] using callee
      have hcb : bodies[g]? = some bodies[g] := List.getElem?_eq_getElem hg
      have count := named_count (reads g _ rfl hcb)
      rw [List.length_map] at count
      unfold sameNode at same
      dsimp only at same
      cases hx : v.node (vm.node fn j) with
      | tail site facts =>
        rw [hx] at same
        simp only [Bool.and_eq_true] at same
        have eq := self g site facts hx (beq_iff_eq.mp same.1.1) hg same.1.2
        have body : bodies[g] = b := by
          subst eq
          exact Option.some.inj (hcb.symm.trans hb)
        unfold evTyped
        dsimp only
        rw [count, body, eq]
        simp
      | _ => rw [hx] at same; cases same
    | ret ss r =>
      have sig := functionsAll_at signatures hb hf
      try dsimp only at sig
      have results : f.boundary.results = b.results :=
        of_decide_eq_true (Bool.and_eq_true_iff.mp sig).2
      have values : ((ss.zip b.results).all fun (s, t) => srcTyped tc b t s) = true := typed
      unfold sameNode at same
      dsimp only at same
      unfold evTyped
      dsimp only
      rw [values, Bool.and_true]
      cases hx : v.node (vm.node fn j) with
      | ret written =>
        rw [hx] at same judged
        have fn1 : returnCheck (vm.node fn j) f.boundary.results written = none := by
          unfold nodeCheck at judged
          exact Option.map_eq_none_iff.mp judged
        have count : written.length = b.results.length := by
          unfold returnCheck at fn1
          split at fn1
          · cases fn1
          · rename_i len
            rw [results] at len
            simpa using len
        rcases Bool.or_eq_true_iff.mp same with none_ | len
        · obtain ⟨empty, few⟩ := Bool.and_eq_true_iff.mp none_
          rw [List.isEmpty_iff.mp empty] at count
          rw [List.length_eq_zero_iff.mp count.symm, few]
          rfl
        · rw [← count, len, Bool.or_true]
      | propagate mode t =>
        rw [hx] at same judged
        have err3 : err3Check f.boundary mode t = none := by
          unfold nodeCheck at judged
          exact Option.map_eq_none_iff.mp judged
        have one : b.results.length = 1 := by
          rw [← results]
          unfold err3Check at err3
          cases hr : f.boundary.results with
          | nil =>
            rw [hr] at err3
            rcases hp : TypeSys.resultParts t with _ | ⟨_, _⟩ <;> cases mode <;> simp [hp] at err3
          | cons _ rest =>
            cases rest with
            | nil => rfl
            | cons _ _ =>
              rw [hr] at err3
              rcases hp : TypeSys.resultParts t with _ | ⟨_, _⟩ <;> cases mode <;> simp [hp] at err3
        have same : (ss.length == 1) = true := same
        rw [one, same, Bool.or_true]
      | _ => rw [hx] at same; cases same
    | _ => exact typed

end ViewsProof
end Kernel
