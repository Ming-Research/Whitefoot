module

public import Whitefoot.ReadProgram.ViewBounds
public import Whitefoot.OwnProofs.RowOperands
public import Whitefoot.ObligationProblem.KeptProof

@[expose] public section


namespace Kernel.ReadProgram
attribute [local irreducible] project
local instance : DecidableEq Ty := Ty.decEq

private theorem sibling_root (c : Ctx Ty) (x : String) (t : Ty) (pre ss : List (StepR Ty)) :
    ∀ a ∈ siblingReleases.go c x t pre ss, ∃ path, a.1 = .path ⟨.binding x,path⟩ := by
  induction ss generalizing t pre with
  | nil => simp [siblingReleases.go]
  | cons s ss ih =>
    intro a h
    have deeper (w : Ty) := ih w (pre ++ [s]) a
    cases hw : stepTy c.tc t s <;> cases s <;>
      simp only [siblingReleases.go, hw, mem_sibling_walk, List.not_mem_nil, false_or] at h
    all_goals try exact deeper _ h
    all_goals try
      refine Or.elim h ?_ (deeper _)
      clear h
      intro h
    all_goals
      obtain ⟨k,_,hk⟩ := List.mem_filterMap.mp h
      split at hk
      · contradiction
      obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp hk
      exact ⟨_,rfl⟩

private theorem remaining_declared {c : Ctx Ty} {l : Leaf Ty} {a : Loc Ty × Ty}
    (mem : a ∈ leafSiblings c l) :
    ∃ x path, a.1 = .path ⟨.binding x,path⟩ ∧ (c.body.decl? x).isSome = true := by
  unfold leafSiblings at mem
  split at mem
  · rename_i p
    unfold siblingReleases at mem
    split at mem
    · rename_i x _ _ _
      split at mem
      · contradiction
      split at mem
      · rename_i t _ decl
        have loc : ∃ path, a.1 = .path ⟨.binding x,path⟩ := by
          rcases List.mem_append.mp mem with siblings | whole
          · exact sibling_root c x t [] p.steps a siblings
          · rw [List.mem_singleton.mp whole]
            exact ⟨[],rfl⟩
        obtain ⟨path,eq⟩ := loc
        exact ⟨x,path,eq,by rw [decl]; rfl⟩
      · contradiction
    · contradiction
  · contradiction

theorem remaining {g : Given} {std : Modules.DirId} {p : SourceProgram}
    (ok : (reader g std).Accepts p)
    (names : namesFormed (project g p).calls.points.bodies.prog = true)
    {pt : SourcePt} {act : ActId} {gone : List String} {rest}
    (read : ((reader g std).params p).remaining pt act gone = some rest)
    (e) (mem : e ∈ rest) : e.1.outsideCopies = true := by
  rw [(release_remaining ok).2] at read
  obtain ⟨⟨part,js⟩,nodes,walk⟩ := Option.bind_eq_some_iff.mp read
  unfold ReadBodies.ReadBodies.nodesOf at nodes
  obtain ⟨⟨n,opt⟩,found,nodes⟩ := Option.bind_eq_some_iff.mp nodes
  obtain ⟨b,someB,nodes⟩ := Option.bind_eq_some_iff.mp nodes
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp nodes
  cases eq
  rw [someB] at found
  obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp (List.mem_of_find?_eq_some found)
  have body := part_body (functions_read (calls_read ok)).2.1 hit
  obtain ⟨a,member,value⟩ := ObligationProblem.mapM_mem walk e mem
  obtain ⟨j,_,member⟩ := List.mem_flatMap.mp member
  obtain ⟨ev,_,member⟩ := List.mem_flatMap.mp member
  split at member
  · obtain ⟨l,_,hl⟩ := List.mem_flatMap.mp member
    obtain ⟨x,path,loc,hx⟩ := remaining_declared hl
    obtain ⟨_,decl⟩ := Option.isSome_iff_exists.mp hx
    have plain := RowOperands.declared_name names (List.mem_of_getElem? body) decl
    rcases a with ⟨l,t⟩
    dsimp only at loc
    subst l
    obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp value
    change (!x.startsWith copyPrefix) = true
    cases yes : x.startsWith copyPrefix with
    | false => rfl
    | true =>
      have percent : x.startsWith "%" = true :=
        String.startsWith_string_iff.mpr (List.IsPrefix.trans (by decide) (String.startsWith_string_iff.mp yes))
      simp [machineName,percent] at plain
  · contradiction

end Kernel.ReadProgram
