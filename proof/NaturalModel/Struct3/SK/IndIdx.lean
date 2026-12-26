import MetaleanExt.StructSemantics.IndIdx
import NaturalModel.Struct3.SK.IndCase

import NaturalModel.Struct3.SK.IndCase
import MetaleanExt.StructSemantics.IndCase

/-!
# Indices of a block as valuations of the index telescope

`IdxOK x`: the index values of `x` form, with the parameter values, a valuation of
`params ++ indices x.1`. The target indices of a constructor at field values (`tgt_idxOK`) and the
indices of a recursive field at a valuation of its telescope (`srcIdx_idxOK`) are valid, by
soundness in the environment of the block.
-/


namespace NaturalModel.Struct3.SK

open Metalean Metalean.StructSemantics

universe w

theorem Inductive.paramVars_typed' {ζ : Sigs} {E : Env ζ} {ι : IndSig} {I : Inductive ζ ι}
    {k : Nat} {Δ : Ctx ζ ι.nlevels ι.nparams (ι.nparams + k)} (hΓ : E[I.params] ⊢ ok)
    (p : Fin ι.nparams) :
    E[I.params ++ Δ] ⊢ (.var ⟨p.val, by omega⟩ : Expr ζ ι.nlevels (ι.nparams + k)) :
      I.paramType Level.param (fun q => .var ⟨q.val, by omega⟩) p := by
  have h : E[I.params] ⊢ Expr.var p : I.paramType Level.param Expr.var p := by
    rw [← Inductive.paramType_eq_get_subst]
    simpa [show (Expr.var : Subst ζ ι.nlevels ι.nparams ι.nparams) = Subst.id from rfl] using
      hΓ.var p
  simpa [Fin.castAdd, Fin.castLE] using h.wkN (Δ := Δ)

theorem Inductive.paramArgs_wkN' {ζ : Sigs} {E : Env ζ} {ι : IndSig} {I : Inductive ζ ι}
    {ℓ n k : Nat} {Γ : Ctx ζ ℓ 0 n} {Δ : Ctx ζ ℓ n (n + k)} {ls : Fin ι.nlevels → Level ℓ}
    {σ : Fin ι.nparams → Expr ζ ℓ n}
    (h : ∀ p, E[Γ] ⊢ σ p : I.paramType ls σ p) (p : Fin ι.nparams) :
    E[Γ ++ Δ] ⊢ (σ p).wkN k : I.paramType ls (fun q => (σ q).wkN k) p := by
  simpa using (h p).wkN (Δ := Δ)

namespace Block

open Metalean.StructSemantics.Block

variable {ζ : Sigs} (E : Env ζ) (M : StructModel.{w}) (H : HeadSem ζ M) {ι : IndSig}
  (I : Inductive ζ ι) (us : Fin ι.nlevels → Nat) (pv : Fin ι.nparams → M.Obj)

-- (S-free declaration of Metalean used directly)

variable {E M H I us pv}

/-- **The target indices of a constructor are valid.** -/
theorem tgt_idxOK (hE : EnvWF E) (hI : InductiveWF E I) (HS : HeadSound E M H us)
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {fv : Fin (ι.ctors s c).nfields → M.Obj}
    (hF : FieldsOK E M H I us pv s c fv) :
    IdxOK E M H I us pv ⟨s, tgt E M H I us pv s c fv⟩ := by
  have hpar : E[I.params] ⊢ ok := by
    simpa using TeleWF.appendCtxWF (Γ := .nil) hI.params .nil
  have hctx : E[I.params ++ (I.ctors s c).ordinaryTele] ⊢ ok :=
    TeleWF.appendCtxWF ((hI.ctors s c).ordinaryTeleAux _ _) hpar
  have hΘ : E[I.params ++ I.indices s] ⊢ ok := TeleWF.appendCtxWF (hI.indices s) hpar
  have hσ := Inductive.indexSubstEq (Inductive.paramVars_typed' hpar)
    (fun i => (hI.ctors s c).targetIndices i)
  rw [Ctx.instL_param] at hσ
  have h := ctxVal_subst hE hctx (Fin.append pv fv) _ hΘ hσ
    (fun v => (soundness_env M H us hE HS (hσ v) hctx _ hF).2)
  unfold IdxOK
  convert h using 1
  funext v
  cases v using Fin.addCases with
  | left p =>
    rw [Fin.append_left, Fin.append_left]
    rw [den_var]
    rw [show (⟨p.val, _⟩ : Fin (ι.nparams + (ι.ctors s c).nfields)) = Fin.castAdd _ p from rfl,
      Fin.append_left]
  | right i =>
    rw [Fin.append_right, Fin.append_right]
    rfl

/-- **The indices of a recursive field are valid.** -/
theorem srcIdx_idxOK (hE : EnvWF E) (hI : InductiveWF E I) (HS : HeadSound E M H us)
    {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} (fv : Fin (ι.ctors s c).nfields → M.Obj)
    (f : Fin (ι.ctors s c).nrecFields) (tv : Fin ((ι.ctors s c).recursiveArity f) → M.Obj)
    (htv : CtxVal E M H us (I.params ++ (I.ctors s c).ordinaryTele ++ ((I.ctors s c).recursive f).tele)
      (Fin.append (Fin.append pv fv) tv)) :
    IdxOK E M H I us pv (srcIdx E M H I us pv s c fv f tv) := by
  have hpar : E[I.params] ⊢ ok := by
    simpa using TeleWF.appendCtxWF (Γ := .nil) hI.params .nil
  have hctx : E[I.params ++ (I.ctors s c).ordinaryTele] ⊢ ok :=
    TeleWF.appendCtxWF ((hI.ctors s c).ordinaryTeleAux _ _) hpar
  have hctxt := TeleWF.appendCtxWF ((hI.ctors s c).recursive f).tele hctx
  have hΘ : E[I.params ++ I.indices ((ι.ctors s c).recursiveTarget f)] ⊢ ok :=
    TeleWF.appendCtxWF (hI.indices _) hpar
  have hps : ∀ p, E[I.params ++ (I.ctors s c).ordinaryTele ++ ((I.ctors s c).recursive f).tele] ⊢
      (.var ⟨p.val, by omega⟩ : Expr ζ ι.nlevels _) :
        I.paramType Level.param (fun q => .var ⟨q.val, by omega⟩) p := fun p => by
    simpa using Inductive.paramArgs_wkN' (Δ := ((I.ctors s c).recursive f).tele)
      (Inductive.paramVars_typed' hpar) p
  have hσ := Inductive.indexSubstEq hps (fun i => ((hI.ctors s c).recursive f).indices i)
  rw [Ctx.instL_param] at hσ
  have h := ctxVal_subst hE hctxt (Fin.append (Fin.append pv fv) tv) _ hΘ hσ
    (fun v => (soundness_env M H us hE HS (hσ v) hctxt _ htv).2)
  unfold IdxOK srcIdx
  convert h using 1
  funext v
  cases v using Fin.addCases with
  | left p =>
    rw [Fin.append_left, Fin.append_left, den_var]
    rw [show (⟨p.val, _⟩ : Fin (ι.nparams + (ι.ctors s c).nfields + (ι.ctors s c).recursiveArity f)) =
      Fin.castAdd _ (Fin.castAdd _ p) from rfl, Fin.append_left, Fin.append_left]
  | right i =>
    rw [Fin.append_right, Fin.append_right]

end Block

/-! ## The motives at valid indices -/

section block

variable {ζ : Sigs} {E : Env ζ} {M : StructModel.{w}} {H : HeadSem ζ M} {ℓ : Nat}
  {ν : Param ℓ → Nat} {ι : IndSig}
variable {S : SmallModelK M} {R : RecrSem M} {ζ₀ : Sigs} {E₀ : Env ζ₀} {H₀ : HeadSem ζ₀ M}
  {I₀ : Inductive ζ₀ ι} (pre : (E₀.snoc (.inductive I₀)).as ⟶ E.as)
  (hX : (H₀.snoc (sig := .inductive ι) (blockSem S R E₀ H₀ I₀)).ExtendsP pre.sigs H)
  (hE : EnvWF E) (hE₀ : EnvWF (E₀.snoc (.inductive I₀)))
include hX hE hE₀

/-- **A motive at valid indices and a member of the type former is a type of the motive level.** -/
theorem motive_app_tyVal (HS : ∀ {ℓ : Nat} (ν : Param ℓ → Nat), HeadSound E₀ M H₀ ν)
    {n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) {ls : Fin ι.nlevels → Level ℓ} {l : Level ℓ}
    {ps : Fin ι.nparams → Expr ζ ℓ n}
    (hps : ∀ p, E[Γ] ⊢ ps p : (E.get (Head.here.map pre.sigs)).block.paramType ls ps p)
    (ihps : ∀ p, Sound E M H ν Γ (ps p) (ps p)
      ((E.get (Head.here.map pre.sigs)).block.paramType ls ps p))
    {s : Fin ι.nsorts} {m : Expr ζ ℓ n}
    (hm : E[Γ] ⊢ m : (E.get (Head.here.map pre.sigs)).block.motiveType
      (Head.here.map pre.sigs) ls ps l s)
    (ihm : Sound E M H ν Γ m m ((E.get (Head.here.map pre.sigs)).block.motiveType
      (Head.here.map pre.sigs) ls ps l s))
    {γ : Fin n → M.Obj} (hγ : CtxVal E M H ν Γ γ) {iv : Fin (ι.nindices s) → M.Obj}
    (hiv : Block.IdxOK E₀ M H₀ I₀ (fun i => (ls i).eval ν) (fun p => den E M H ν Γ (ps p) γ)
      ⟨s, iv⟩)
    {o : M.Obj} (ho : M.Mem o (M.decode (Block.indVal E₀ M H₀ I₀ (fun i => (ls i).eval ν)
      (fun p => den E M H ν Γ (ps p) γ) S s iv))) :
    ∃ c, M.app (appChain (den E M H ν Γ m γ) iv) o = M.tyVal ⟨l.eval ν, c⟩ := by
  have hI₀ := inductiveWF_of_snoc hE₀
  have hE₀' : EnvWF E₀ := envWF_of_snoc hE₀
  have hpar₀ : E₀[I₀.params] ⊢ ok := by
    simpa using TeleWF.appendCtxWF (Γ := .nil) hI₀.params .nil
  have hidx₀ : E₀[I₀.params ++ I₀.indices s] ⊢ ok := TeleWF.appendCtxWF (hI₀.indices s) hpar₀
  have hB := (hE.entryWF (Head.here.map pre.sigs)).block
  have hpar : E[(E.get (Head.here.map pre.sigs)).block.params] ⊢ ok := by
    simpa using TeleWF.appendCtxWF (Γ := .nil) hB.params .nil
  have hparls := CtxWF.instLevel ls hpar
  have hσ : E[Γ] ⊢ ps ⊣ (E.get (Head.here.map pre.sigs)).block.params{ls} :=
    Inductive.paramSubstEq hps
  have hσval : ∀ γ', CtxVal E M H ν Γ γ' →
      CtxVal E M H ν ((E.get (Head.here.map pre.sigs)).block.params{ls})
        (fun v => den E M H ν Γ (ps v) γ') := fun γ' hγ' =>
    ctxVal_subst hE hΓ γ' _ hparls hσ fun v => by
      have h := (ihps v γ' hγ').2
      rw [← Ctx.get_instL]
      rwa [← Inductive.paramType_eq_get_subst] at h
  have hidxls := TeleWF.instLevel (Q := fun _ => True) ls (fun _ => trivial) (hB.indices s)
  -- the typing of the motive type
  obtain ⟨lm, hlm⟩ := Defeq.regular hm
  obtain ⟨hΓΔ, uT, hT⟩ := Ctx.pi_isType_inv
    ((E.get (Head.here.map pre.sigs)).block.motiveTele (Head.here.map pre.sigs) ls ps s) hΓ hlm
  have hΓΔ0 := hΓΔ
  change E[Γ ++ ((E.get (Head.here.map pre.sigs)).block.indexTele ls s ps).snoc _] ⊢ ok at hΓΔ0
  obtain ⟨hΓI, lA, hA⟩ : E[Γ ++ (E.get (Head.here.map pre.sigs)).block.indexTele ls s ps] ⊢ ok ∧
      ∃ lA, E[Γ ++ (E.get (Head.here.map pre.sigs)).block.indexTele ls s ps] ⊢
        Expr.ind (Head.here.map pre.sigs) s ls (fun i => (ps i).wkN (ι.nindices s))
          (fun index => .var ⟨n + index.val, by omega⟩) : .sort lA := by
    rw [Tele.append_snoc] at hΓΔ0
    cases hΓΔ0 with
    | snoc h1 h2 => exact ⟨h1, h2⟩
  -- the semantic typing of the index telescope
  have hsemB : SemTele E M H (Level.eval ν ∘ ls) (E.get (Head.here.map pre.sigs)).block.params
      ((E.get (Head.here.map pre.sigs)).block.indices s) := by
    have h0 := semTele_of_sound (ν := Level.eval ν ∘ ls) hE₀' (HS _) hpar₀ (hI₀.indices s)
    have h1 := semTele_map (stepE E₀ (.inductive I₀))
      (HeadSem.ExtendsP.step (HeadSem.ExtendsP.refl H₀)
        (H₀.extends_snoc (sig := .inductive ι) (blockSem S R E₀ H₀ I₀))) hE₀ hpar₀
      (hI₀.indices s) h0
    have h2 := semTele_map pre hX hE (CtxWF.map (stepE E₀ (.inductive I₀)) hpar₀)
      (TeleWF.map (stepE E₀ (.inductive I₀)) (hI₀.indices s)) h1
    rw [block_of_pre pre]
    exact h2
  have hsemI := semTele_substN hE hparls hσ hσval _ hidxls hΓI
    (semTele_instLevel hE ls ν hpar (hB.indices s) hsemB)
  have hlev : lA.eval ν = I₀.level.eval (fun i => (ls i).eval ν) := by
    obtain ⟨_, _, _, _, hty⟩ := Defeq.ind_inv hA
    rw [TypeEq.sort_inj hE hΓI hty, Level.eval_inst, block_level_of_pre pre]
    rfl
  have hsem : SemTele E M H ν Γ ((E.get (Head.here.map pre.sigs)).block.motiveTele
      (Head.here.map pre.sigs) ls ps s) := by
    refine ⟨hsemI, lA, hA, fun δ _ => ?_⟩
    rw [den_ind, hX.ind Head.here, hlev]
    exact Block.indVal_eq (S := S) fun k hk => small_tree_of_wf S hE₀' hI₀ (HS _) hk _ _
  -- the valuation of the motive telescope
  have hvalI : CtxVal E M H ν (Γ ++ (E.get (Head.here.map pre.sigs)).block.indexTele ls s ps)
      (Fin.append γ iv) := by
    refine (ctxVal_substN hE hparls hσ hγ (hσval γ hγ) _ hidxls hΓI iv).2 ?_
    have hidxE : E[(E.get (Head.here.map pre.sigs)).block.params ++
        (E.get (Head.here.map pre.sigs)).block.indices s] ⊢ ok :=
      TeleWF.appendCtxWF (hB.indices s) hpar
    rw [← Ctx.instL_append, ctxVal_instLevel hE ls ν hidxE, block_of_pre pre]
    change CtxVal E M H (Level.eval ν ∘ ls)
      (Ctx.map pre.sigs (Ctx.map (stepP (sig := .inductive ι)) I₀.params) ++
        Ctx.map pre.sigs (Ctx.map (stepP (sig := .inductive ι)) (I₀.indices s))) _
    rw [← Ctx.map_append, ← Ctx.map_append]
    exact (ctxVal_block pre hX hE hE₀ hidx₀ _).2 hiv
  have hdenind : den E M H ν (Γ ++ (E.get (Head.here.map pre.sigs)).block.indexTele ls s ps)
      (Expr.ind (Head.here.map pre.sigs) s ls (fun i => (ps i).wkN (ι.nindices s))
        (fun index => .var ⟨n + index.val, by omega⟩)) (Fin.append γ iv) =
      Block.indVal E₀ M H₀ I₀ (fun i => (ls i).eval ν) (fun p => den E M H ν Γ (ps p) γ) S s iv := by
    rw [den_ind, hX.ind Head.here]
    have e1 : (fun p => den E M H ν (Γ ++ (E.get (Head.here.map pre.sigs)).block.indexTele ls s ps)
        ((ps p).wkN (ι.nindices s)) (Fin.append γ iv)) = fun p => den E M H ν Γ (ps p) γ :=
      funext fun p => den_wkN hE (hps p) γ _ hΓI iv
    have e2 : (fun index : Fin (ι.nindices s) => den E M H ν
        (Γ ++ (E.get (Head.here.map pre.sigs)).block.indexTele ls s ps)
        (.var ⟨n + index.val, by omega⟩) (Fin.append γ iv)) = iv := by
      funext i
      rw [den_var, show (⟨n + i.val, _⟩ : Fin (n + ι.nindices s)) = Fin.natAdd n i from rfl,
        Fin.append_right]
    rw [e1, e2]
    rfl
  have hval : CtxVal E M H ν (Γ ++ (E.get (Head.here.map pre.sigs)).block.motiveTele
      (Head.here.map pre.sigs) ls ps s)
      (Fin.append (m := n) (n := ι.nindices s + 1) γ
        (Fin.snoc (n := ι.nindices s) (α := fun _ => M.Obj) iv o)) := by
    rw [Fin.append_snoc]
    refine ⟨?_, ?_⟩
    · rw [Fin.init_snoc]; exact hvalI
    rw [Fin.init_snoc]
    rw [show Fin.snoc (α := fun _ => M.Obj) (Fin.append γ iv) o (Fin.last _) = o from
      Fin.snoc_last (α := fun _ => M.Obj) _ _]
    change M.Mem o (M.decode (den E M H ν (Γ ++ (E.get (Head.here.map pre.sigs)).block.indexTele ls s ps)
      (Expr.ind (Head.here.map pre.sigs) s ls (fun i => (ps i).wkN (ι.nindices s))
        (fun index => .var ⟨n + index.val, by omega⟩)) (Fin.append γ iv)))
    rw [hdenind]
    exact ho
  have huT : uT = l.succ := level_uniq hE hΓΔ hT .sortDF
  subst huT
  have hsortsem : ∀ δ, CtxVal E M H ν (Γ ++ (E.get (Head.here.map pre.sigs)).block.motiveTele
      (Head.here.map pre.sigs) ls ps s) δ →
      ∃ c, den E M H ν (Γ ++ (E.get (Head.here.map pre.sigs)).block.motiveTele
        (Head.here.map pre.sigs) ls ps s) (.sort l) δ = M.tyVal ⟨(l.succ).eval ν, c⟩ := by
    intro δ _
    rw [den_sort, sortVal]
    rw [Level.eval_succ]
    exact ⟨_, rfl⟩
  have hm' := mem_appChain_pi (k := ι.nindices s + 1) hE
    ((E.get (Head.here.map pre.sigs)).block.motiveTele (Head.here.map pre.sigs) ls ps s) hΓΔ hsem hT
    hsortsem (ihm γ hγ).2 _ hval
  rw [den_sort] at hm'
  obtain ⟨c, hc⟩ := mem_sortVal_iff.1 hm'
  refine ⟨c, ?_⟩
  rw [← hc]
  change _ = M.app (appChain _ (Fin.init (Fin.snoc (α := fun _ => M.Obj) iv o)))
    (Fin.snoc (α := fun _ => M.Obj) iv o (Fin.last _))
  rw [Fin.init_snoc, Fin.snoc_last]

end block

end NaturalModel.Struct3.SK
