module

public import Whitefoot.ReadProgram.CallableLaws
public import Whitefoot.ReadProgram.RecordOrigins
public import Whitefoot.ReadProgram.BindingNames
public import Whitefoot.TypeProof.Calls
public import Whitefoot.DescribeProof.Forms.Params

@[expose] public section


namespace Kernel.ReadProgram.Declarations
open Header

theorem pieceWords {s : Spread} {k : Nat} {u : Piece} {d : Tree} (h : u.tree s k = some d) :
    d.tokens.map token = u.out.toks.map token := by
  unfold Piece.tree at h
  split at h
  · rename_i known got
    split at h
    · cases h
      rw [((recognitionExact _ _).1 known _ got).2]
      conv => rhs; rw [← indexed_second u.out.toks]
      rw [List.map_map,List.map_map]
      rfl
    · cases h
  · cases h

private theorem fromPiece {b : Parts} {i : Modules.Inst} {m : Modules.ModId} {file : Modules.FileId}
    {d : Modules.DeclView} {s : Spread} {k : Nat} {t : Tree} {ks : List Tree}
    (node : declarationNode b.trees file d = some (.node "fn_decl" ks))
    (sh : Shapes (.ref "fn_decl") [.node "fn_decl" ks])
    (tree : (pieceOf b i m file d).tree s k = some t) :
    ∃ mode cut, (∀ k : Tree, k.prod ≠ "contract_block" → cut k = k) ∧ (∀ k : Tree, (cut k).prod = k.prod) ∧
      stream (some mode) (.node "fn_decl" (ks.map cut)) = stream none t := by
  have valid := (piece_tree tree).2.1
  rw [(piece_tree tree).1] at valid
  have eq := pieceWords tree
  unfold pieceOf at valid eq
  dsimp only at valid eq
  split at valid
  · rename_i n σ ρ φ found args fns
    have same := Option.some.inj (found.symm.trans node)
    subst n
    rw [node,args,fns] at eq
    obtain ⟨a,b',gs,l,ps,r,ar,rs,es,tail,rfl,ha,hb,_⟩ := openFn sh
    obtain ⟨after,whole⟩ : ∃ after, after = gs ++ .leaf l :: (ps ++ .leaf r :: .leaf ar ::
        (rs ++ .node "effects" es :: tail)) := ⟨_, rfl⟩
    rw [← whole] at eq ⊢
    have witness : ∃ (mode : Header.Mode) (starts : List Nat), t.tokens.map token =
        (named mode.setting (.node "fn_decl" ((.leaf a :: .leaf b' :: after).map (withoutClauses starts)))
          .ident (.lower,b.name i)).toks.map token := by
      exact ⟨⟨_, b, rfl, rfl⟩, _, eq⟩
    obtain ⟨mode,starts,out⟩ := witness
    have plain : ∀ x : Tok, withoutClauses starts (.leaf x) = .leaf x := fun x =>
      withoutClauses_other starts _ (by change "" ≠ "contract_block"; decide)
    refine ⟨mode,withoutClauses starts,withoutClauses_other starts,withoutClauses_prod starts,?_⟩
    rw [List.map_cons,List.map_cons,plain,plain] at out ⊢
    rw [stream,stream,out]
    rw [namedStream mode a b' _ _ ha hb,namedStream mode a b' _ _ ha hb]
  · exact absurd rfl valid

theorem names {g : Given} {p : SourceProgram} (t : Tree) (mem : t ∈ (builtOf g p).source.decls)
    (fn : t.prod = "fn_decl") (c : Callable) (found : (builtOf g p).callable? (readFn t).name = some c) :
    c.params.map Prod.fst = (readFn t).params ∧ c.results.map Prod.fst = (readFn t).results := by
  obtain ⟨c',hc,_,_,_,m,file,d,k,defn,tree,ps,rs⟩ := callable mem fn
  cases Option.some.inj (hc.symm.trans found)
  have info : d ∈ ((ReadRecords.readProgram p).view file).decls ∧ d.kind = .func := by
    cases e : c.inst.fn with
    | prel => rw [e] at defn; contradiction
    | decl =>
      rw [e] at defn
      obtain ⟨_,_,hd,_,kind,_⟩ := L3.definitionRecord defn
      exact ⟨hd,kind⟩
  obtain ⟨n,origin,good,_,_,data⟩ := recordOrigin info.1
  obtain ⟨prod,w,outer,params,results⟩ := data info.2
  obtain ⟨ks,rfl⟩ := FormsProof.node_of_prod (by decide) prod
  obtain ⟨ls,rfl⟩ := FormsProof.node_of_prod (by decide) fn
  obtain ⟨mode,cut,same,keeps,eq⟩ := fromPiece (b := (builtOf g p).parts) origin good.shapes tree
  have valid : Valid (.node "fn_decl" ks) := fun t ht => Bool.or_eq_true_iff.mpr (.inl (good.tokens t ht))
  obtain ⟨start,_,input⟩ := analyzeCut (some mode) w cut same keeps valid good.shapes (by intro h; cases h)
  have ready := derived g p _ mem
  obtain ⟨_,_,output⟩ := analyze none w ready.tokens ready.shapes (by rw [← eq]; exact fun _ => start)
  rw [eq,output] at input
  have equal := separate _ _ _ _ input.symm
  have projection := (analyze (some mode) w valid good.shapes (by intro h; cases h)).2.1
  rw [ps,rs,params,results]
  exact ⟨(congrArg Prod.fst projection).trans equal.1,(congrArg Prod.snd projection).trans equal.2⟩

end Kernel.ReadProgram.Declarations
