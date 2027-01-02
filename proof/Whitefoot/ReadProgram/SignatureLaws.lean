module

public import Whitefoot.ReadProgram.ContextLaws
public import Whitefoot.ReadProgram.SignatureNames
public import Whitefoot.ReadProgram.ContractBlockLaws

@[expose] public section


namespace Kernel.ReadProgram.Declarations

variable {g : Given} {p : SourceProgram}
local notation "B" => (builtOf g p)
local notation "O" => (outerOf B)
local notation "P" => (rowInputs B O (selectedOf B))
local notation "I" => (chapterInput B O P)
local notation "S" => (stateParams B O P I)
local notation "Σ₀" => (ChapterInput.chapterSetting I)

theorem declaredOfContract {b : Built} {o : Outer} {prm : RowParams} {J : ChapterInput}
    {c : Callable} {x : String} {a : Contract}
    (found : b.callable? x = some c)
    (read : c.contract b.parts J.chapterSetting.toRelSetting some = some a) :
    ∃ d, (stateParams b o prm J).declared x = some d ∧ d.contract = a ∧ d.resultTy = (c.result b.parts).2 := by
  change ∃ d, (match b.callable? x with
    | some c => declaredOf b o J.chapterSetting some c
    | none => (o.app? x).bind fun (a,s) => suppliedOf J.chapterSetting some a s) = some d ∧ _
  rw [found]
  dsimp only
  unfold declaredOf
  erw [allParams J,read]
  exact ⟨_,rfl,rfl,rfl⟩

section
variable {b : Built} {o : Outer} {prm : RowParams} {J : ChapterInput} {c : Callable}
local notation "A" => (stateParams b o prm J)

theorem declaredCore {f : SourceFn} (hc : b.callable? f.name = some c)
    (names : c.params.map Prod.fst = f.params) {d : DeclaredFn J.chapterSetting}
    (hd : (A).declared f.name = some d) : ∃ sig, (A).entry f = some sig ∧
    d.params = f.params ∧ d.contract = sig.contract ∧
    d.ctx.params = sig.params.map (fun (x, ty, _) => (x, ty)) ∧ d.ctx.results.map (·.2) = [d.resultTy] := by
  obtain ⟨ctx,res,_,_,_,ps,s,hs,_,con,_,par⟩ := declaration (f := f) hc hd
  exact ⟨s,hs,ps.trans names,con.symm,ctx.trans par.symm,res⟩

theorem contractCore {t : Tree} (hc : b.callable? (readFn t).name = some c)
    (tree : c.tree = some t) (ps : c.params.map Prod.fst = (readFn t).params)
    (rs : c.results.map Prod.fst = writtenResultNames t)
    {block : ContractBlock} (read : writtenBlock t = some block) (len : (readFn t).results.length = 1) :
    ((A).entry (readFn t)).map (·.contract) = readContract A t ∧ (writtenContract t).isSome = true ∧
      ((A).declared (readFn t).name).isSome = true := by
  have given : (readFn t).results = slotNames (c.results.map Prod.fst) := by rw [rs]; rfl
  rw [given,slotNames_length,List.length_map] at len
  obtain ⟨⟨x,u⟩,one⟩ := List.length_eq_one_iff.mp len
  have result : (readFn t).results = [x] := by rw [given,one]; rfl
  have written := blockWritten result read
  have con := singleContract (b := b.parts) J tree one read
  obtain ⟨d, hd, dc, ty⟩ := declaredOfContract (o := o) (prm := prm) (J := J) hc con
  obtain ⟨_,_,_,_,_,_,s,hs,_,sc,_,par⟩ := declaration (f := readFn t) hc hd
  rw [Callable.result,one] at ty
  unfold readContract
  rw [hs,hd,written]
  simp only [Option.map_some,Option.bind_some,sc,dc,ps,par,ty]
  exact ⟨trivial,rfl,rfl⟩

end

theorem declared : ∀ f ∈ (B).source.fns, ∀ d, (S).declared f.name = some d → ∃ sig, (S).entry f = some sig ∧
    d.params = f.params ∧ d.contract = sig.contract ∧
    d.ctx.params = sig.params.map (fun (x, ty, _) => (x, ty)) ∧ d.ctx.results.map (·.2) = [d.resultTy] := by
  intro f hf d hd
  obtain ⟨t,ht,fn,rfl⟩ := functions g p f hf
  obtain ⟨c,hc,_⟩ := callable ht fn
  have equal := names (g := g) (p := p) t ht fn c hc
  exact declaredCore (f := readFn t) hc equal.1 hd

theorem contract (ok : unreadData g p = []) :
    ∀ t ∈ (B).source.decls, t.prod = "fn_decl" → (readFn t).results.length = 1 →
    ((S).entry (readFn t)).map (·.contract) = readContract S t ∧ (writtenContract t).isSome = true ∧
      ((S).declared (readFn t).name).isSome = true := by
  intro t ht fn len
  obtain ⟨c,hc,_,tree,_⟩ := callable ht fn
  obtain ⟨ps,rs⟩ := names (g := g) (p := p) t ht fn c hc
  obtain ⟨block,read⟩ := blockRead ok hc tree
  exact contractCore (o := O) (prm := P) (J := I) hc tree ps rs read len

end Kernel.ReadProgram.Declarations
