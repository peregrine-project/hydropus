import EraseProof.BErase.Transfer

/-!
# `#erase` on the rewritten environment computes the value of the original one

`P` is the program as elaborated (the Lean form of `E`), `P'` the program after
`erase.reduceInstances` / `erase.ifsAsCases` (the Lean form of `E'`, `BodiesAgree E E'`). The
eraser runs on `P'` (`hfrag'`, `hrun'`). If the input evaluates to `v` in `P` and to `v'` in `P'`,
then the λ□ program evaluates to an erasure of `v'` (`erase_correct` on `P'`), and the
translations of `v` and `v'` are definitionally equal in `E` (`berase_defeq`): both are
definitionally equal to the translation `t` of the input, in `E` and in `E'` respectively
(`SrcEval.defeq`), and every judgement of `E'` is one of `E` (`BodiesAgree.transfer`).
-/

open Lean Erasure Metalean

namespace EraseProof

variable {ζ : Sigs}

/-- Steps (a) and (c): the values computed in `P` and `P'` are Lean forms of terms definitionally
equal in `E` (hence of equal denotation in every set model of `E`). -/
theorem berase_defeq {P P' : List ConstantInfo} {E E' : Env ζ} {B : Binds ζ}
    {view view' : EnvView} {cfg : ErasureConfig} {e v v' : Lean.Expr} {t T : Metalean.Expr ζ 0 0}
    (henv : ProgEnv P ζ E B) (hwf : EnvWF E) (hview : ViewAgrees view P)
    (henv' : ProgEnv P' ζ E' B) (hwf' : EnvWF E') (hview' : ViewAgrees view' P')
    (hbodies : BodiesAgree E E')
    (he : TrM0 E B e t) (hty : E[.nil] ⊢ t : T)
    (he' : TrM0 E' B e t) (hty' : E'[.nil] ⊢ t : T)
    (hev : SrcEval0 (evalEnvOf view cfg P) E B e v)
    (hev' : SrcEval0 (evalEnvOf view' cfg P') E' B e v') :
    ∃ tv tv' : Metalean.Expr ζ 0 0, TrM0 E B v tv ∧ TrM0 E' B v' tv' ∧
      E[.nil] ⊢ t ≡ tv : T ∧ E'[.nil] ⊢ t ≡ tv' : T ∧ E[.nil] ⊢ tv ≡ tv' : T := by
  obtain ⟨tv, htv, hd⟩ :=
    SrcEval.defeq henv hwf (fun _ => CollectSub.findDecl_of_view hview) he hty hev
  obtain ⟨tv', htv', hd'⟩ :=
    SrcEval.defeq henv' hwf' (fun _ => CollectSub.findDecl_of_view hview') he' hty' hev'
  exact ⟨tv, tv', htv, htv', hd, hd', hd.symm.trans (hbodies.transfer hd')⟩

/-- Steps (a), (c) and (e) without (d): under the hypotheses of `erase_correct` for `P'`, the
λ□ program `#erase` emits from `P'` evaluates to the structural erasure of the value `v'` computed
in `P'`, and `v'` is the Lean form of a term definitionally equal in `E` to (a Lean form of) the
value `v` computed in `P`. -/
theorem berase_correct_defeq {P P' decls : List ConstantInfo} {E E' : Env ζ} {B : Binds ζ}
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
    (hfo' : FirstOrderValue (evalEnvOf view' cfg P') v') :
    ∃ lenv tb, p = .untyped lenv (some tb) ∧
      LBEval defaultFlags lenv tb (foErase (evalEnvOf view' cfg P') v' List.nil) ∧
      ∃ tv tv' : Metalean.Expr ζ 0 0, TrM0 E B v tv ∧ TrM0 E' B v' tv' ∧
        E[.nil] ⊢ tv ≡ tv' : T := by
  obtain ⟨lenv, tb, hp, hlb⟩ := erase_correct_firstorder henv' hwf' hview' hpre' he' ⟨T, hty'⟩
    hfrag' hrun' hev' hfo'
  obtain ⟨tv, tv', htv, htv', -, -, hm⟩ :=
    berase_defeq henv hwf hview henv' hwf' hview' hbodies he hty he' hty' hev hev'
  exact ⟨lenv, tb, hp, hlb, tv, tv', htv, htv', hm⟩

end EraseProof
