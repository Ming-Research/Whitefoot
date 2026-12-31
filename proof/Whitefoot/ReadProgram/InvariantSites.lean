module

public import Whitefoot.ReadProgram.InvariantLaws
public import Whitefoot.ReadProgram.RecordOrigins

@[expose] public section


namespace Kernel.ReadProgram.Declarations
open Modules (Site)
open ReadRecords (onRhs)
open DeliveryProof (refsE)

/-- The grammar allows a declaration to carry a clause only on a struct. -/
theorem absent {t : Tree} (h : t.Readable) (kind : t.prod = "fn_decl" ∨ t.prod = "enum_decl") :
    writtenInvariants t = some [] := by
  obtain ⟨p,ks,eq,hp,hs⟩ := DeliveryProof.inv_ref h.shapes
  have no : onRhs t.prod (fun e => !(refsE e).contains "type_invariant") = true := by
    rcases kind with e | e <;> rw [e] <;> decide +kernel
  have out : "type_invariant" ∉ refsE p.rhs := by
    intro mem
    have bad := ReadRecords.onRhs_of no hp
    simp [mem] at bad
  have kids : t.kids = ks := by
    have same := List.singleton_inj.mp eq
    rw [same]
    rfl
  unfold writtenInvariants
  rw [kids,List.filter_eq_nil_iff.mpr]
  · rfl
  intro k hk
  rcases ReadRecords.kid_of hs k hk with ⟨_,_,rfl,_⟩ | ⟨q,_,rfl,hq,_⟩
  · simp [Tree.prod]
  · have ne : q ≠ "type_invariant" := by rintro rfl; exact out hq
    simp [Tree.prod,ne]

theorem invariantAt {g : Given} {p : SourceProgram} (ok : unreadData g p = [])
    {u : Modules.BoundUnit} (unit : Modules.boundUnit (builtOf g p).parts.raw = .ok u)
    {m : Modules.ModId} (mod : m ∈ u.modules) {file : Modules.FileId} {d : Modules.DeclView}
    (mem : (file,d) ∈ moduleDecls (builtOf g p).parts.raw m) (kind : d.kind = .struct)
    {t : Tree} (first : ((builtOf g p).units.find? fun x => x.1.inst.isNone && x.1.site == d.site).bind
      (·.2) = some t) : (writtenInvariants t).isSome = true := by
  let b := builtOf g p
  let sc := NameScope.of b.parts.given.modules b.parts.given.types b.parts.raw m file d
  let id := DeclId.ofRef b.parts.raw.stdRoot (.decl m d.name)
  have entry : (d.site,id,declaredInvariantsOf sc d t) ∈ b.structInvariants := by
    unfold Built.structInvariants
    rw [unit]
    refine List.mem_flatMap.mpr ⟨m,mod,List.mem_filterMap.mpr ⟨(file,d),mem,?_⟩⟩
    dsimp only
    rw [first,kind]
    rfl
  have clear : b.unreadInvariants = [] := by
    simp only [unreadData, Built.unread, List.append_eq_nil_iff] at ok
    exact ok.2.1.1.1.2
  have h := List.filterMap_eq_nil_iff.mp clear _ entry
  dsimp only at h
  cases e : writtenInvariants t with
  | some => rfl
  | none => simp [declaredInvariantsOf,e] at h

private theorem builtTree {g : Given} {p : SourceProgram} (ok : unreadData g p = [])
    {u : Piece × Option Tree} (mem : u ∈ (builtOf g p).units) : ∃ t, u.2 = some t := by
  have valid := (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp ok).1).2
  obtain ⟨piece,tr⟩ := u
  have clear := List.flatMap_eq_nil_iff.mp valid _ mem
  cases tr with
  | some => exact ⟨_,rfl⟩
  | none =>
    obtain ⟨a,b⟩ := List.append_eq_nil_iff.mp clear
    simp [a] at b

/-- A failed invariant read in a complete program would need two different
source trees at one nominal declaration site. The first one reads. -/
theorem invariantSite {g : Given} {p : SourceProgram} (ok : unreadData g p = [])
    {t : Tree} (mem : t ∈ (builtOf g p).source.decls) :
    (writtenInvariants t).isSome = true ∨
    ∃ a b n, (a, some t) ∈ (builtOf g p).units ∧ (b, some n) ∈ (builtOf g p).units ∧
      a.inst = none ∧ b.inst = none ∧ a.site = b.site ∧ t ≠ n ∧ (writtenInvariants n).isSome = true := by
  let z := builtOf g p
  by_cases current : (writtenInvariants t).isSome = true
  · exact .inl current
  right
  have ds : z.source.decls = z.units.filterMap (·.2) := assemble_decls built_nodes
  have readable := source_readable (g := g) (src := p) _ mem
  have bad : ¬ (t.prod = "fn_decl" ∨ t.prod = "enum_decl") := by
    intro h
    apply current
    rw [absent readable h]; rfl
  rw [ds] at mem
  obtain ⟨⟨a,tr⟩,ha,eq⟩ := List.mem_filterMap.mp mem
  change tr = some t at eq
  subst tr
  have unit := ha
  change (a,some t) ∈ builtUnits z.spread (unitsOf z.parts) at unit
  obtain ⟨⟨k,piece⟩,hk,e⟩ := List.mem_map.mp unit
  obtain ⟨rfl,tree⟩ := Prod.mk.inj e
  have inside : piece ∈ unitsOf z.parts :=
    indexed_second (unitsOf z.parts) ▸ List.mem_map.mpr ⟨(k,piece),hk,rfl⟩
  obtain ⟨prod,_,_,inst,_⟩ := piece_tree tree
  rcases List.mem_append.mp inside with nom | funs
  · have plain := nominal_inst _ nom
    unfold nominalUnits at nom
    split at nom
    · rename_i u unit
      obtain ⟨m,hm,h⟩ := List.mem_flatMap.mp nom
      obtain ⟨⟨file,d⟩,hd,h⟩ := List.mem_filterMap.mp h
      have record : d ∈ ((ReadRecords.readProgram p).view file).decls := by
        obtain ⟨f,_,h⟩ := List.mem_flatMap.mp hd
        obtain ⟨_,hx,e⟩ := List.mem_map.mp h
        cases e; exact hx
      obtain ⟨n,orig,_,_,enum,_⟩ := recordOrigin record
      change declarationNode z.parts.trees file d = some n at orig
      dsimp only at h
      split at h
      · rename_i kind
        rw [orig] at h
        have site : piece.site = d.site := congrArg Piece.site (Option.some.inj h).symm
        have struct : d.kind = .struct := by
          rcases Bool.or_eq_true_iff.mp kind with hs | he
          · cases e : d.kind <;> rw [e] at hs <;> first | rfl | cases hs
          have same : piece.production = n.prod := congrArg Piece.production (Option.some.inj h).symm
          have isEnum : d.kind = .enum := by
            cases e : d.kind <;> rw [e] at he <;> first | rfl | cases he
          exact False.elim (bad (.inr (prod.trans (same.trans (enum isEnum)))))
        cases found : z.units.find? (fun x => x.1.inst.isNone && x.1.site == d.site) with
        | none => have no := List.find?_eq_none.mp found _ ha; simp [plain,site] at no
        | some y =>
          have sat := List.find?_some found
          have hy := List.mem_of_find?_eq_some found
          obtain ⟨other,got⟩ := builtTree ok hy
          have first := invariantAt ok unit hm hd struct (t := other) (by rw [found]; exact got)
          obtain ⟨b,tr⟩ := y
          change tr = some other at got
          subst tr
          obtain ⟨none_,equal⟩ := Bool.and_eq_true_iff.mp sat
          refine ⟨piece,b,other,ha,hy,plain,Option.isNone_iff_eq_none.mp none_,
            site.trans (eq_of_beq equal).symm,?_,first⟩
          rintro rfl
          exact current first
      · cases h
    · cases nom
  · obtain ⟨i,_,hi⟩ := List.mem_filterMap.mp funs
    rw [(function_inst hi).1] at inst
    exact False.elim (bad (.inl (prod.trans (eq_of_beq inst.symm))))

end Kernel.ReadProgram.Declarations
