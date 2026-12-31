module

public import Whitefoot.ReadRecords.LiteralsProof

/-!
# Const values meet the source format (CONST-2)
-/

@[expose] public section


namespace Kernel.ReadRecords

open DeliveryProof Ebnf
open Modules (FileId RecordView Site WTok TyW CVTok)
open L3.SourceRecord (token covered roleCovered tokensCovered typePath items)

theorem literal_ident {t : Tok} (h : satisfies t .literal = true) : satisfies t .ident = false := by
  cases hi : satisfies t .ident with
  | false => rfl
  | true =>
    simp only [satisfies, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hi
    have h : (literalShape? t).isSome = true := h
    unfold literalShape? at h
    rw [hi.1] at h
    dsimp only at h
    split at h
    · rename_i e
      have e : t.text = "unit" := by simpa using e
      have no := hi.2
      rw [e] at no
      exact absurd no (by decide +kernel)
    · cases h

theorem string_ident {t : Tok} (h : satisfies t .string = true) : satisfies t .ident = false := by
  simp only [satisfies, Bool.and_eq_true, beq_iff_eq] at h
  simp [satisfies, h.1]

/-- A spelling none of a derivation's terminals has. -/
theorem silent_of {e : Ebnf} {ks : List Tree} (h : Shapes e ks) (shaped : ∀ t, Tree.leaf t ∈ ks → t.shaped = true)
    (s : String) (t : ((termsE e).all fun y => !token [y] s) = true) : (toksOf ks).any (·.text == s) = false := by
  cases hw : (toksOf ks).any (·.text == s) with
  | false => rfl
  | true =>
    obtain ⟨tok, m, eq⟩ := List.any_eq_true.mp hw
    have m := mem_toksOf.mp m
    rcases kid_of h _ m with ⟨tok', y, e', my, s'⟩ | ⟨_, _, no, _⟩
    · cases e'
      have no := List.all_eq_true.mp t y my
      exact absurd (by simpa using eq) (Word.ne ⟨shaped _ m, s'⟩ (by simpa using no))
    · cases no

theorem writes_node (p : String) (ks : List Tree) (s : String) :
    writes (.node p ks) s = (toksOf ks).any (·.text == s) := rfl

/-! ## Names and values of a construction in step -/

/-- As many IDENTs as values. -/
def Paired (ks : List Tree) : Prop :=
  ((toksOf ks).filter (satisfies · .ident)).length = (ks.filter (·.prod == "cvalue")).length

theorem paired_append {a b : List Tree} (ha : Paired a) (hb : Paired b) : Paired (a ++ b) := by
  unfold Paired at ha hb ⊢
  rw [toksOf_append, List.filter_append, List.filter_append, List.length_append, List.length_append, ha, hb]

theorem paired_flatten : ∀ {ps : List (List Tree)}, (∀ p ∈ ps, Paired p) → Paired ps.flatten
  | [], _ => rfl
  | p :: ps, h => by
    rw [List.flatten_cons]
    exact paired_append (h p (by simp)) (paired_flatten fun q hq => h q (List.mem_cons_of_mem _ hq))

theorem paired_leaf {t : Tok} (h : satisfies t .ident = false) : Paired [.leaf t] := by
  simp [Paired, h, Tree.prod]

theorem paired_node {q : String} {ls : List Tree} (h : (q == "cvalue") = false) : Paired [.node q ls] := by
  simp [Paired, h, Tree.prod]

theorem paired_field {x c : Tok} {ls : List Tree} (hx : satisfies x .ident = true) (hc : satisfies c .ident = false) :
    Paired [.leaf x, .leaf c, .node "cvalue" ls] := by
  simp [Paired, hx, hc, Tree.prod]

/-! ## The reader -/

structure ValueOk (f : FileId) (res : Got (List CVTok)) : Prop where
  fine : Fine f res.2
  one : OneValue res.1
  covers : ∀ r, Within r res.2 → ∀ q xs v fs, CVTok.construct q xs v fs ∈ res.1 →
    tokensCovered f r (.name q xs.length :: xs.flatten) = true

theorem value_plain {f : FileId} {v : CVTok} (one : OneValue [v]) (no : ∀ q xs y fs, v ≠ .construct q xs y fs) :
    ValueOk f ([v], {}) :=
  ⟨fine_empty f, one, fun _ _ q xs y fs m => absurd (List.mem_singleton.mp m).symm (no q xs y fs)⟩

theorem values_below {f : FileId} {rs : List (Got (List CVTok))} (each : ∀ x ∈ rs, ValueOk f x) (m : Nat)
    (rest : List CVTok) :
    L3.SourceRecord.values (m + rs.length) ((rs.map (·.1)).flatten ++ rest) = L3.SourceRecord.values m rest := by
  have := values_flatten (xs := rs.map (·.1)) (fun x hx => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact (each y hy).one) m rest
  rwa [List.length_map] at this

theorem fine_below {f : FileId} {rs : List (Got (List CVTok))} (each : ∀ x ∈ rs, ValueOk f x) :
    Fine f (Met.join (rs.map (·.2))) :=
  fine_join fun m hm => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hm
    exact (each y hy).fine

theorem covers_below {f : FileId} {rs : List (Got (List CVTok))} (each : ∀ x ∈ rs, ValueOk f x) {r : RecordView}
    (hr : Within r (Met.join (rs.map (·.2)))) {q : Modules.Path} {xs : List TyW} {v : Option String}
    {fs : List String} (m : CVTok.construct q xs v fs ∈ (rs.map (·.1)).flatten) :
    tokensCovered f r (.name q xs.length :: xs.flatten) = true := by
  obtain ⟨l, hl, m⟩ := List.mem_flatten.mp m
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hl
  exact (each y hy).covers r (within_join.mp hr _ (List.mem_map.mpr ⟨y, hy, rfl⟩)) q xs v fs m

theorem list_ok {f : FileId} {rs : List (Got (List CVTok))} (each : ∀ x ∈ rs, ValueOk f x) (ne : rs ≠ []) :
    ValueOk f (.list rs.length :: (rs.map (·.1)).flatten, Met.join (rs.map (·.2))) := by
  refine ⟨fine_below each, fun m rest => ?_, fun r hr q xs v fs mem => ?_⟩
  · have pos : (rs.length != 0) = true := by
      cases rs with
      | nil => exact absurd rfl ne
      | cons => rfl
    rw [List.cons_append, L3.SourceRecord.values]
    simp only [pos, Bool.true_and]
    exact values_below each m rest
  · rcases List.mem_cons.mp mem with e | mem
    · cases e
    · exact covers_below each hr mem

theorem construct_ok {f : FileId} {rs : List (Got (List CVTok))} {q : Modules.Path} {args : Got (List (List Spelled))}
    {use : Met} {v : Option String} {fs : List String} {roots : List TypeRoot} (each : ∀ x ∈ rs, ValueOk f x)
    (hq : typePath q = true) (fu : Fine f use) (cu : ∀ r, Within r use → covered f r .typeName q = true)
    (ha : TypedAll f args) (hv : v.all (token [.typeid]) = true) (hf : fs.all (token [.ident]) = true)
    (len : fs.length = rs.length) :
    ValueOk f (.construct q (args.1.map spelledToks) v fs :: (rs.map (·.1)).flatten,
      use ++ args.2 ++ { roots := roots } ++ Met.join (rs.map (·.2))) := by
  refine ⟨((fu.append ha.fine).append (fine_roots f roots)).append (fine_below each), fun m rest => ?_,
    fun r hr q' xs v' fs' mem => ?_⟩
  · rw [List.cons_append, L3.SourceRecord.values]
    simp only [hq, hv, hf, fills_items ha.fills, Bool.true_and]
    rw [len]
    exact values_below each m rest
  · obtain ⟨hr, hb⟩ := within_append.mp hr
    obtain ⟨hr, _⟩ := within_append.mp hr
    obtain ⟨hu, ht⟩ := within_append.mp hr
    rcases List.mem_cons.mp mem with e | mem
    · cases e
      exact covers_name (cu r hu) (covers_flatten (ha.covers r ht))
    · exact covers_below each hb mem

theorem valueAt_ok : ∀ (fuel : Nat) (w : Where) (n : Tree), Good n → n.prod = "cvalue" → n.size ≤ fuel →
    ValueOk w.file (valueAt fuel w n)
  | 0, w, n, _, _, sz => by
    have := size_pos' n
    omega
  | fuel + 1, w, n, h, hq, sz => by
    have each : ∀ x ∈ (children n "cvalue").map (valueAt fuel w), ValueOk w.file x := by
      intro x hx
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
      have f := h.childIn hc
      have := f.size
      exact valueAt_ok fuel w c f.good f.prod (by omega)
    obtain ⟨ks, rfl, s⟩ := h.open hq (e := .alt [.term .literal, .term .string, .term .ident,
      .seq [k "[", r "cvalue", .star (.seq [k ",", r "cvalue"]), k "]"],
      .seq [.alt [.term .typeid, r "type_path"], .opt (r "targs"), .opt (.seq [k "::", .term .typeid]), k "(",
        .opt (.seq [.term .ident, k ":", r "cvalue", .star (.seq [k ",", .term .ident, k ":", r "cvalue"])]), k ")"]])
      (by decide +kernel)
    have shaped : ∀ t, Tree.leaf t ∈ ks → t.shaped = true := fun t m => h.leaf m
    -- a value written as one token
    have single : ∀ {t : Tok} {y : Terminal}, ks = [.leaf t] → satisfies t y = true → token [y] "[" = false →
        token [y] "(" = false →
        valueAt (fuel + 1) w (.node "cvalue" ks) =
          (if satisfies t .ident then ([.ident t.text], {})
           else match literalValue t, stringText t with
            | some v, _ => ([v], {})
            | none, some s => ([.str s], {})
            | none, none => ([], unreadNode w (.node "cvalue" ks))) := by
      intro t y e st a b
      subst e
      have ha : writes (.node "cvalue" [.leaf t]) "[" = false := by
        have := Word.ne ⟨shaped t (by simp), st⟩ a
        simp [writes_node, this]
      have hb : writes (.node "cvalue" [.leaf t]) "(" = false := by
        have := Word.ne ⟨shaped t (by simp), st⟩ b
        simp [writes_node, this]
      rw [valueAt]
      dsimp only
      rw [ite_eq_right (by rw [ha]; exact Bool.false_ne_true), ite_eq_right (by rw [hb]; exact Bool.false_ne_true)]
      rfl
    obtain ⟨x, hx, hs⟩ := inv_alt s
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · obtain ⟨t, e, st⟩ := inv_term hs
      rw [single e st (by decide +kernel) (by decide +kernel),
        ite_eq_right (by rw [literal_ident st]; exact Bool.false_ne_true)]
      obtain ⟨v, hv, one, no⟩ := literal_value st
      rw [hv]
      exact value_plain one no
    · obtain ⟨t, e, st⟩ := inv_term hs
      rw [single e st (by decide +kernel) (by decide +kernel),
        ite_eq_right (by rw [string_ident st]; exact Bool.false_ne_true)]
      obtain ⟨none', v, hv⟩ := string_text st
      rw [none', hv]
      refine value_plain (fun m rest => ?_) (by simp)
      rw [List.cons_append, L3.SourceRecord.values, List.nil_append]
    · obtain ⟨t, e, st⟩ := inv_term hs
      rw [single e st (by decide +kernel) (by decide +kernel), ite_eq_left st]
      have tk : token [.ident] t.text = true := token_of ⟨shaped t (by rw [e]; simp), st⟩ (by simp)
      refine value_plain (fun m rest => ?_) (by simp)
      rw [List.cons_append, L3.SourceRecord.values, List.nil_append, tk, Bool.true_and]
    · obtain ⟨t, b, e, ht, hb⟩ := seq_term hs
      obtain ⟨ls, b', e', _⟩ := seq_ref hb
      have hw : writes (.node "cvalue" ks) "[" = true := by
        rw [writes_node, e]
        simp [text_of_fixed ht]
      rw [valueAt]
      dsimp only
      rw [ite_eq_left hw]
      refine list_ok each fun no => ?_
      have : Tree.node "cvalue" ls ∈ children (.node "cvalue" ks) "cvalue" :=
        List.mem_filter.mpr ⟨by simp [Tree.kids, e, e'], by simp [Tree.prod]⟩
      rw [List.map_eq_nil_iff.mp no] at this
      cases this
    · have quiet := silent_of hs shaped "[" (by decide +kernel)
      obtain ⟨hd, b1, e1, hhd, hb1⟩ := inv_seqCons hs
      obtain ⟨ta, b2, e2, hta, hb2⟩ := inv_seqCons hb1
      obtain ⟨va, b3, e3, hva, hb3⟩ := inv_seqCons hb2
      obtain ⟨o, b4, e4, ho, hb4⟩ := seq_term hb3
      obtain ⟨fd, b5, e5, hfd, hb5⟩ := inv_seqCons hb4
      obtain ⟨c, b6, e6, hc, hb6⟩ := seq_term hb5
      cases inv_seqNil hb6
      have eks : ks = hd ++ (ta ++ (va ++ (.leaf o :: (fd ++ [.leaf c])))) := by rw [e1, e2, e3, e4, e5, e6]
      have op : writes (.node "cvalue" ks) "(" = true := by
        rw [writes_node, eks]
        simp [text_of_fixed ho]
      have fixedNo : ∀ {t : Tok} {s : String}, Tree.leaf t ∈ ks → satisfies t (.fixed s) = true →
          token [.ident] s = false → satisfies t .ident = false :=
        fun m st no => unsat (shaped _ m) (text_of_fixed st) no
      -- the names of the fields stand one before each value
      have paired : Paired ks := by
        rw [eks]
        refine paired_append ?_ (paired_append ?_ (paired_append ?_ (paired_append (a := [.leaf o])
          (paired_leaf (fixedNo (by rw [eks]; simp) ho (by decide +kernel))) (paired_append ?_
          (paired_leaf (fixedNo (by rw [eks]; simp) hc (by decide +kernel)))))))
        · obtain ⟨y, hy, hh⟩ := inv_alt hhd
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl
          · obtain ⟨t, rfl, st⟩ := inv_term hh
            exact paired_leaf (typeid_ident st)
          · obtain ⟨_, ls, rfl, _, _⟩ := inv_ref hh
            exact paired_node (by decide)
        · rcases inv_opt hta with rfl | hh
          · rfl
          · obtain ⟨_, ls, rfl, _, _⟩ := inv_ref hh
            exact paired_node (by decide)
        · rcases inv_opt hva with rfl | hh
          · rfl
          · obtain ⟨t, a1, ea, st, ha1⟩ := seq_term hh
            obtain ⟨u, a2, ea', su, ha2⟩ := seq_term ha1
            cases inv_seqNil ha2
            rw [ea, ea']
            exact paired_append (a := [.leaf t])
              (paired_leaf (fixedNo (by rw [eks, ea]; simp) st (by decide +kernel))) (paired_leaf (typeid_ident su))
        · rcases inv_opt hfd with rfl | hh
          · rfl
          · obtain ⟨x, a1, ea, sx, ha1⟩ := seq_term hh
            obtain ⟨co, a2, ea', sc, ha2⟩ := seq_term ha1
            obtain ⟨ls, a3, ea3, ha3⟩ := seq_ref ha2
            obtain ⟨a4, a5, ea4, ha4, ha5⟩ := inv_seqCons ha3
            cases inv_seqNil ha5
            obtain ⟨ps, eps, all⟩ := star_parts ha4
            have efd : fd = [.leaf x, .leaf co, .node "cvalue" ls] ++ ps.flatten := by
              rw [ea, ea', ea3, ea4, eps]; simp
            have inKs : ∀ k ∈ fd, k ∈ ks := by
              intro k hk
              rw [eks]
              simp [hk]
            rw [efd]
            refine paired_append (paired_field sx (fixedNo (inKs _ (by rw [efd]; simp)) sc (by decide +kernel)))
              (paired_flatten fun p hp => ?_)
            obtain ⟨cm, p1, ep, scm, hp1⟩ := seq_term (all p hp)
            obtain ⟨y, p2, ep2, sy, hp2⟩ := seq_term hp1
            obtain ⟨co', p3, ep3, sco, hp3⟩ := seq_term hp2
            obtain ⟨ls', p4, ep4, hp4⟩ := seq_ref hp3
            cases inv_seqNil hp4
            have ep' : p = [.leaf cm] ++ [.leaf y, .leaf co', .node "cvalue" ls'] := by
              rw [ep, ep2, ep3, ep4]; rfl
            have inFd : ∀ k ∈ p, k ∈ fd := by
              intro k hk
              rw [efd]
              exact List.mem_append_right _ (List.mem_flatten.mpr ⟨p, hp, hk⟩)
            rw [ep']
            exact paired_append
              (paired_leaf (fixedNo (inKs _ (inFd _ (by rw [ep']; simp))) scm (by decide +kernel)))
              (paired_field sy (fixedNo (inKs _ (inFd _ (by rw [ep']; simp))) sco (by decide +kernel)))
      have len : (fieldNames (.node "cvalue" ks)).length =
          ((children (.node "cvalue" ks) "cvalue").map (valueAt fuel w)).length := by
        rw [List.length_map]
        unfold fieldNames
        rw [List.length_map]
        exact paired
      have fields : (fieldNames (.node "cvalue" ks)).all (token [.ident]) = true := by
        rw [List.all_eq_true]
        intro s hs
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
        exact token_of (h.wordIn ht) (by simp)
      have own : ∀ t ∈ (leaves (.node "cvalue" ks)).filter (satisfies · .typeid), token [.typeid] t.text = true :=
        fun t ht => token_of (h.wordIn ht) (by simp)
      rw [valueAt]
      dsimp only
      rw [ite_eq_right (by rw [writes_node, quiet]; exact Bool.false_ne_true), ite_eq_left op]
      cases hp : child? (.node "cvalue" ks) "type_path" with
      | some p =>
        obtain ⟨pre, y, nm, front, wy⟩ := type_path_names (h.child hp).good (h.child hp).prod
        dsimp only
        rw [nm]
        refine construct_ok each (front_type front wy) (pathUse_fine w _ _ rfl) (fun r hr => pathUse_covered rfl hr)
          (targsOf_ok h) ?_ fields len
        cases ho : ((leaves (.node "cvalue" ks)).filter (satisfies · .typeid)).head? with
        | none => rfl
        | some t => exact own t (List.mem_of_head? ho)
      | none =>
        obtain ⟨y, hy, hh⟩ := inv_alt hhd
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl
        · obtain ⟨t, et, st⟩ := inv_term hh
          have wt : Word t .typeid := ⟨shaped t (by rw [eks, et]; simp), st⟩
          have first : ((leaves (.node "cvalue" ks)).filter (satisfies · .typeid)).take 1 = [t] := by
            rw [leaves_node, eks, et]
            simp [st]
          dsimp only
          rw [first]
          refine construct_ok (use := {}) each (front_type (pre := []) trivial wt) (fine_empty _)
            (fun r _ => covered_single rfl) (targsOf_ok h) ?_ fields len
          cases ho : ((leaves (.node "cvalue" ks)).filter (satisfies · .typeid))[1]? with
          | none => rfl
          | some t => exact own t (List.mem_of_getElem? ho)
        · obtain ⟨_, ls, et, _, _⟩ := inv_ref hh
          rw [eks, et] at hp
          simp [child?, Tree.kids, Tree.prod] at hp

theorem readValue_ok {w : Where} {n : Tree} (h : Good n) (hq : n.prod = "cvalue") :
    ValueOk w.file (readValue w n) :=
  valueAt_ok _ w n h hq (by unfold steps; omega)

end Kernel.ReadRecords
