import EraseProof.BErase.Main
import MetaleanExt.Compat.Typing.Inversion
import EraseProof.BErase.CtorInv

/-!
# First-order values and their constructor skeletons

`FirstOrderValue.mfop`: the translation of a Lean first-order value is a Metalean first-order
value with erasable leaves (`MFOP`): constructor nodes go to `.ctor` terms of blocks at relevant
levels (the declared sort is never zero), the leaves are erasable terms (type formers and
proofs). Such a value is a first-order value in the sense of `CtorInv` (`MFOP.mfo`). A value of
`E'` in this sense is one of `E` (`MFOP.transfer`), so the value computed in `P'` (translated in
`E'`) is a first-order value of `E`.

`berase_correct_fo`: `berase_correct_defeq` with, in addition, equal constructor skeletons
(`CtorInv.skel`) of the two values.
-/

open Lean Erasure Metalean

namespace EraseProof

variable {ζ : Sigs}

/-- Metalean first-order values with erasable leaves (`IsErasable`: type formers and proofs), the
form in which the translation of a Lean first-order value is one (`FirstOrderValue.mfop`). Unlike
the leaf condition of `CtorInv.MFO`, erasability is a positive property, so it transfers from
`E'` to `E` (`MFOP.transfer`). -/
inductive MFOP (E : Env ζ) {ℓ n : Nat} (Δ : Ctx ζ ℓ 0 n) : Metalean.Expr ζ ℓ n → Prop
  | ctor {ι : IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
      {ls : Fin ι.nlevels → Metalean.Level ℓ} {ps : Fin ι.nparams → Metalean.Expr ζ ℓ n}
      {fds : Fin (ι.ctors s c).nfields → Metalean.Expr ζ ℓ n}
      {recFds : Fin (ι.ctors s c).nrecFields → Metalean.Expr ζ ℓ n} :
      Metalean.Level.rel (E.get η).block.level{ls} = true →
      (∀ p, MFOP E Δ (ps p)) → (∀ f, MFOP E Δ (fds f)) → (∀ f, MFOP E Δ (recFds f)) →
      MFOP E Δ (.ctor η s c ls ps fds recFds)
  | leaf {t : Metalean.Expr ζ ℓ n} : IsErasable E Δ t → MFOP E Δ t

/-- A first-order value with erasable leaves is a first-order value in the sense of `CtorInv`:
an erasable leaf has no inductive type at a relevant level (`IsErasable.ind_level_zero`). -/
theorem MFOP.mfo {E : Env ζ} {ℓ n : Nat} {Δ : Ctx ζ ℓ 0 n} (hE : EnvWF E) (hΔ : E[Δ] ⊢ ok)
    {t : Metalean.Expr ζ ℓ n} (h : MFOP E Δ t) : CtorInv.MFO E Δ t := by
  induction h with
  | ctor hrel _ _ _ ihp ihf ihr => exact .ctor hrel ihp ihf ihr
  | leaf hl =>
    refine .leaf ?_
    intro T ι η s ls ps is ht hT
    rw [IsErasable.ind_level_zero hE hΔ hl ht hT]
    simp

/-- Type equalities of `E'` are type equalities of `E`. -/
theorem BodiesAgree.transferTy {E E' : Env ζ} (hb : BodiesAgree E E') {ℓ n : Nat}
    {Δ : Ctx ζ ℓ 0 n} {A A' : Metalean.Expr ζ ℓ n} (h : E'[Δ] ⊢ A ≡ A' typ) : E[Δ] ⊢ A ≡ A' typ := by
  induction h using Relation.TransGen.trans_induction_on with
  | single h =>
    obtain ⟨l, hd⟩ := h
    exact .single ⟨l, hb.transfer hd⟩
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- First-order values of `E'` are first-order values of `E` (`BodiesAgree.transfer`). -/
theorem MFOP.transfer {E E' : Env ζ} (hb : BodiesAgree E E') {ℓ n : Nat} {Δ : Ctx ζ ℓ 0 n}
    {t : Metalean.Expr ζ ℓ n} (h : MFOP E' Δ t) : MFOP E Δ t := by
  induction h with
  | ctor hrel _ _ _ ihp ihf ihr =>
    refine .ctor ?_ ihp ihf ihr
    rw [← hb.block]
    exact hrel
  | leaf hl =>
    obtain ⟨T, ht, hA⟩ := hl
    refine .leaf ⟨T, hb.transfer ht, ?_⟩
    rcases hA with ⟨k, Θ, u, hT⟩ | hA
    · exact .inl ⟨k, Θ, u, hb.transferTy hT⟩
    · exact .inr (hb.transfer hA)

/-- The typed translation of a first-order value is a Metalean first-order value. -/
theorem FirstOrderValue.mfop {P : List ConstantInfo} {E : Env ζ} {B : Binds ζ} {σ : EvalEnv}
    (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P)
    {v : Lean.Expr} (hv : FirstOrderValue σ v) :
    ∀ {tv T : Metalean.Expr ζ 0 0}, TrM0 E B v tv → E[.nil] ⊢ tv : T → MFOP E .nil tv := by
  induction hv with
  | @ctor c us as cv iv n u hc hiv har hnz hlen _ ih =>
    intro tv T htr htv
    obtain ⟨ι, η, s, k, o, hB, -, hnp, hnf, -, hI⟩ :=
      henv.lookup_ctor (SrcDefeq.findDecl_sub hsub hc)
    obtain ⟨bs', hlen', htrs, hsat⟩ := TrM.special_inv hB rfl htr
    have hargs : ∀ (i : Nat) (a' A : Metalean.Expr ζ 0 0), bs'[i]? = some a' →
        E[.nil] ⊢ a' : A → MFOP E .nil a' := by
      intro i a' A ha' hA
      have hi : i < as.length := by
        rw [hlen']
        exact (List.getElem?_eq_some_iff.mp ha').1
      exact ih _ (List.getElem_mem hi) (htrs i _ _ (List.getElem?_eq_getElem hi) ha') hA
    cases hsat with
    | ctorSat ps fs rest fds recFds hls _ _ hord =>
      simp only [List.length_append, List.length_ofFn] at hlen'
      have hr : rest = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hr
      obtain ⟨ps₁, fds₁, rfs₁, hps, hf, hrf, -, -⟩ := Defeq.ctor_inv htv
      have hP := SrcDefeq.findDecl_sub hsub hiv
      have hname : iv.name = cv.induct := (findDecl_eq_some hP).2
      rw [← hname] at hI hP
      obtain ⟨a, hk, ha, -, hL⟩ := SrcProof.ind_level henv hE hP hI har
      have hrelAll : ∀ L : Fin ι.nlevels → Metalean.Level 0,
          Metalean.Level.rel ((E.get η).block.level{L}) = true := by
        intro L
        simp only [Metalean.Level.rel, decide_eq_true_eq]
        rw [hL]
        intro h0
        have h1 := congrArg (Metalean.Level.eval (fun _ => 0)) h0
        rw [Metalean.Level.eval_inst, Metalean.Level.eval_zero] at h1
        have := SimInd.isNeverZero_tr hnz ha (Metalean.Level.eval (fun _ => 0) ∘
          (fun i : Fin iv.levelParams.length => L (i.cast hk.symm)))
        omega
      refine .ctor (hrelAll _) (fun p => hargs p.val _ _ ?_ (hps p).right) (fun f => ?_)
        (fun f => ?_)
      · rw [List.append_nil, List.getElem?_append_left (by simp)]
        simp
      · obtain ⟨j, a', -, hfj, he⟩ := hord (Fin.castAdd _ f)
        rw [Fin.append_left] at he
        have hft := (hf f).right
        rw [he] at hft ⊢
        exact hargs (ι.nparams + j) a' _ (by
          rw [List.append_nil, List.getElem?_append_right (by simp)]
          simpa using hfj) hft
      · obtain ⟨j, a', -, hfj, he⟩ := hord (Fin.natAdd _ f)
        rw [Fin.append_right] at he
        have hft := (hrf f).right
        rw [he] at hft ⊢
        exact hargs (ι.nparams + j) a' _ (by
          rw [List.append_nil, List.getElem?_append_right (by simp)]
          simpa using hfj) hft
    | ctorEta _ hlt _ => omega
  | @proof c us as cv hc hp hlen =>
    intro tv T htr htv
    obtain ⟨ι, η, s, k, o, hB, -, hnp, hnf, -, hI⟩ :=
      henv.lookup_ctor (SrcDefeq.findDecl_sub hsub hc)
    obtain ⟨bs', hlen', -, hsat⟩ := TrM.special_inv hB rfl htr
    cases hsat with
    | ctorSat ps fs rest fds recFds _ _ _ _ =>
      simp only [List.length_append, List.length_ofFn] at hlen'
      have hr : rest = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hr
      obtain ⟨ι', η', s', hB', hz⟩ := PropInductive.of_propInd henv hE hsub hp
      rw [hI] at hB'
      cases hB'
      obtain ⟨_, _, _, _, _, _, hind, hT⟩ := Defeq.ctor_inv htv
      have hprop := hind.left
      rw [hz] at hprop
      exact .leaf ⟨_, hT.conv htv, .inr (by simpa using hprop)⟩
    | ctorEta _ hlt _ => omega
  | atom hsp =>
    intro tv T htr htv
    exact .leaf (IsErasable.atom henv hE hsub hsp htr htv)

/-- First-order values of the rewritten program: under the hypotheses of
`berase_correct_defeq`, if the value `v` computed in `P` is also a first-order value, the
translations of `v` and `v'` are definitionally equal in `E` and have the same
constructor skeleton (`CtorInv.skel`: the same constructors at the same positions, down to the
leaves). -/
theorem berase_correct_fo {P P' decls : List ConstantInfo} {E E' : Env ζ} {B : Binds ζ}
    {view view' : EnvView} {cfg : ErasureConfig} {e v v' : Lean.Expr} {t T : Metalean.Expr ζ 0 0}
    {p : Program} {inl : List Kername}
    (henv : ProgEnv P ζ E B) (hwf : EnvWF E) (hview : ViewAgrees view P)
    (henv' : ProgEnv P' ζ E' B) (hwf' : EnvWF E') (hview' : ViewAgrees view' P')
    (hpre' : PreDefsOK E' B view' cfg P')
    (hbodies : BodiesAgree E E')
    (he : TrM0 E B e t) (hty : E[.nil] ⊢ t : T)
    (he' : TrM0 E' B e t) (hty' : E'[.nil] ⊢ t : T)
    (hfrag' : collectDeps view' cfg e = .ok decls) (hrun' : eraseEntry view' cfg e = pure (p, inl))
    (hev : SrcEval0 (evalEnvOf view cfg P) E B e v)
    (hev' : SrcEval0 (evalEnvOf view' cfg P') E' B e v')
    (hfo : FirstOrderValue (evalEnvOf view cfg P) v)
    (hfo' : FirstOrderValue (evalEnvOf view' cfg P') v') :
    ∃ lenv tb, p = .untyped lenv (some tb) ∧
      LBEval defaultFlags lenv tb (foErase (evalEnvOf view' cfg P') v' List.nil) ∧
      ∃ tv tv' : Metalean.Expr ζ 0 0, TrM0 E B v tv ∧ TrM0 E' B v' tv' ∧
        E[.nil] ⊢ tv ≡ tv' : T ∧ CtorInv.skel E tv = CtorInv.skel E tv' := by
  obtain ⟨lenv, tb, hp, hlb⟩ := erase_correct_firstorder henv' hwf' hview' hpre' he' ⟨T, hty'⟩
    hfrag' hrun' hev' hfo'
  obtain ⟨tv, tv', htv, htv', hd, hd', hm⟩ :=
    berase_defeq henv hwf hview henv' hwf' hview' hbodies he hty he' hty' hev hev'
  have hM := (FirstOrderValue.mfop henv hwf (fun _ => CollectSub.findDecl_of_view hview) hfo htv
    hd.right).mfo hwf (SrcDefeq.nil_ok (lps := []))
  have hM' := ((FirstOrderValue.mfop henv' hwf' (fun _ => CollectSub.findDecl_of_view hview') hfo'
    htv' hd'.right).transfer hbodies).mfo hwf (SrcDefeq.nil_ok (lps := []))
  exact ⟨lenv, tb, hp, hlb, tv, tv', htv, htv', hm,
    hM.skel_eq hwf (SrcDefeq.nil_ok (lps := [])) hM' hm⟩

end EraseProof
