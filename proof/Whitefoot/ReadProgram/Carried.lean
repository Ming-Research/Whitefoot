module

public import Whitefoot.ReadProgram.InvariantSites
public import Whitefoot.ReadProgram.InvariantStruct
public import Whitefoot.ReadProgram.InvariantRanges

/-! The carrying table uses the first nominal piece at each site. Compare
all pieces at that site to the same original declaration, then transfer
success from the first one to each occurrence. -/

@[expose] public section

namespace Kernel.ReadProgram.Declarations.Transfer
open ReadRecords DeliveryProof

def atSite (trees : List (Modules.FileId × Tree)) (s : Modules.Site) :=
  (trees.lookup s.file).bind fun t => (t.kids.flatMap Tree.kids).find? fun n =>
    n.prod != "" && nodeSpan s.file n == s

theorem locate {trees : List (Modules.FileId × Tree)} {f : Modules.FileId} {d : Modules.DeclView} {n : Tree}
    (h : declarationNode trees f d = some n) : atSite trees d.site = some n := by
  obtain ⟨_,_,found⟩ := Option.bind_eq_some_iff.mp h
  have sat := List.find?_some found
  have e : nodeSpan f n = d.site := eq_of_beq (Bool.and_eq_true_iff.mp sat).2
  have file : d.site.file = f := by rw [← e];rfl
  unfold atSite
  rw [file]
  exact h

theorem canonWords {xs ys : List Tok} (h : xs.map Header.token = ys.map Header.token) :
    xs.map canon = ys.map canon := by
  let read : ReadProgram.Word → Tok := fun w => canon ⟨w.1,w.2,0,0⟩
  have eq := congrArg (List.map read) h
  rw [List.map_map,List.map_map] at eq
  exact eq

theorem marked {n : Tree} {xs : List Tree} (h : form n = form (.node "struct_decl" xs)) :
    n.kids.map mark = xs.map mark := by
  let prune : Tree → Tree := fun t => if live.contains t.prod then t else .node t.prod []
  have eq : mark = prune ∘ form := by funext x; simp [mark,prune,prod]
  have kids : forms n.kids = forms xs := by
    cases n with
    | leaf => cases h
    | node q ks =>
      have p : q = "struct_decl" := (prod _).symm.trans ((congrArg Tree.prod h).trans (prod _))
      subst q
      exact (Tree.node.inj h).2
  rw [eq,← List.map_map,← List.map_map,← forms_map,← forms_map,kids]

theorem fromUnit {g : Given} {p : SourceProgram} (ok : unreadData g p = [])
    {piece : Piece} {t : Tree} (mem : (piece,some t) ∈ (builtOf g p).units) (plain : piece.inst = none) :
    ∃ n, atSite (builtOf g p).parts.trees piece.site = some n ∧ t.prod = n.prod ∧
      (n.prod = "enum_decl" ∨ (n.prod = "struct_decl" ∧ t.kids.map mark = n.kids.map mark)) := by
  let b := builtOf g p
  have valid := (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp ok).1).2
  have clear : piece.out.unread = [] := (List.append_eq_nil_iff.mp (List.flatMap_eq_nil_iff.mp valid _ mem)).1
  change (piece,some t) ∈ builtUnits b.spread (unitsOf b.parts) at mem
  obtain ⟨⟨k,u⟩,hk,e⟩ := List.mem_map.mp mem
  obtain ⟨rfl,tree⟩ := Prod.mk.inj e
  have inside : u ∈ unitsOf b.parts :=
    indexed_second (unitsOf b.parts) ▸ List.mem_map.mpr ⟨(k,u),hk,rfl⟩
  obtain ⟨pr,_,readable,_⟩ := piece_tree tree
  have tokens := canonWords (pieceWords tree)
  rcases List.mem_append.mp inside with nom | funs
  · unfold nominalUnits at nom
    split at nom
    · obtain ⟨m,_,h⟩ := List.mem_flatMap.mp nom
      obtain ⟨⟨file,d⟩,hd,h⟩ := List.mem_filterMap.mp h
      have record : d ∈ ((ReadRecords.readProgram p).view file).decls := by
        obtain ⟨f,_,h⟩ := List.mem_flatMap.mp hd
        obtain ⟨_,hx,e⟩ := List.mem_map.mp h
        cases e; exact hx
      obtain ⟨n,orig,good,struct,enum,_⟩ := recordOrigin record
      change declarationNode b.parts.trees file d = some n at orig
      dsimp only at h
      split at h
      · rename_i kind
        rw [orig] at h
        have eu := (Option.some.inj h).symm
        rw [eu] at pr clear tokens ⊢
        change t.prod = n.prod at pr
        refine ⟨n,locate orig,pr,?_⟩
        rcases Bool.or_eq_true_iff.mp kind with hs | he
        · have st : d.kind = .struct := by cases e : d.kind <;> rw [e] at hs <;> first | rfl | cases hs
          have sn := struct st
          refine .inr ⟨sn,?_⟩
          obtain ⟨_,ks,en,_,_⟩ := inv_ref good.shapes
          rw [sn] at en
          have e := List.singleton_inj.mp en
          subst n
          let sc := NameScope.of b.parts.given.modules b.parts.given.types b.parts.raw m file d
          let env : Nominal := ⟨{scope := sc, name := b.parts.name},rfl,fun _ => rfl⟩
          let name := nominalName (DeclId.ofRef b.parts.raw.stdRoot (.decl m d.name))
          obtain ⟨ys,eq,sh,keys⟩ := structNamed env name good clear
          have stree := readable.shapes
          rw [pr] at stree
          exact (marked (unique stree readable.tokens sh (tokens.trans eq))).trans keys.symm
        · apply Or.inl
          apply enum
          cases e : d.kind <;> rw [e] at he <;> first | rfl | cases he
      · cases h
    · cases nom
  · obtain ⟨i,_,hi⟩ := List.mem_filterMap.mp funs
    rw [(function_inst hi).1] at plain
    cases plain

theorem filterMarks (xs : List Tree) :
    (xs.map mark).filter (·.prod == "type_invariant") = forms (xs.filter (·.prod == "type_invariant")) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have p : (mark x).prod = x.prod := by unfold mark; split; exact prod _; rfl
    by_cases h : x.prod = "type_invariant"
    · have e : mark x = form x := ite_eq_left (by rw [h];decide +kernel)
      simp only [List.map_cons,List.filter_cons,prod,h,beq_self_eq_true,↓reduceIte,ih,e,forms]
    · simp [p,h,ih]

theorem allInvariants {g : Given} {p : SourceProgram} (ok : unreadData g p = [])
    (t : Tree) (mem : t ∈ (builtOf g p).source.decls) : (writtenInvariants t).isSome = true := by
  rcases invariantSite ok mem with h | ⟨a,b,u,ma,mb,pa,pb,site,_,first⟩
  · exact h
  obtain ⟨n,hn,pr,nom⟩ := fromUnit ok ma pa
  obtain ⟨r,hr,_,nom'⟩ := fromUnit ok mb pb
  rw [site,hr] at hn
  cases hn
  have readable := source_readable (g := g) (src := p) _ mem
  rcases nom with en | ⟨st,eq⟩
  · rw [absent readable (.inr (pr.trans en))]; rfl
  rcases nom' with en | ⟨_,eq'⟩
  · rw [en] at st; contradiction
  have shape := readable.shapes
  rw [pr,st] at shape
  have good : Sound t := by
    obtain ⟨_,ks,e,_,_⟩ := inv_ref shape
    have same := List.singleton_inj.mp e
    rw [same] at shape ⊢
    exact Sound.ofNode shape (by decide +kernel)
  have paired : Alike (u.kids.filter (·.prod == "type_invariant")) (t.kids.filter (·.prod == "type_invariant")) :=
    ⟨by rw [← filterMarks,← filterMarks,eq,eq'],fun _ h => good.kids _ (List.mem_filter.mp h).1⟩
  have once : ∀ xs : List Tree, (xs.filter (·.prod == "type_invariant")).filter (·.prod == "type_invariant") =
      xs.filter (·.prod == "type_invariant") :=
    fun _ => List.filter_eq_self.mpr fun _ h => (List.mem_filter.mp h).2
  unfold writtenInvariants at first ⊢
  rw [← once] at first ⊢
  exact collect paired _ _ _ (fun _ _ h q _ => invariantOK h q) first

end Kernel.ReadProgram.Declarations.Transfer

namespace Kernel.ReadProgram.Declarations

theorem carried (g : Given) (p : SourceProgram) (ok : unreadData g p = []) :
    let b := builtOf g p
    let o := outerOf b
    let prm := rowInputs b o (selectedOf b)
    let I := chapterInput b o prm
    (∀ d ∈ b.source.decls, (writtenInvariants d).isSome = true) ∧
      ((∀ d ∈ b.source.decls, writtenInvariants d = some []) → ∀ t : I.chapterSetting.Ty, I.chapterSetting.carries t = []) :=
  ⟨Transfer.allInvariants ok,noInvariants g p _⟩

end Kernel.ReadProgram.Declarations
