import EraseProof.Machine.Iface7.ResCases

/-!
# `noLimbsProg` of the eraser's output from `CoreEnvM`

`noLimbsProg_of_core`: the output of the eraser has no λ named `limbs`, neither in the main term nor
in a stored body, at every closure with `CoreEnvM`, machine `Nat`s and no removal of irrelevant
constructor arguments: `noLimbsProg_of_erase` with its side conditions from `CoreEnvM` (a
constructor of the closure is not `@[extern]` under `preferAxiom`, from `phase`; the blocks of
the closure's inductives have no duplicate, from `prog` and `sub`), as in `Trav/M/LenvZ.lean`.

Counterpart: none (λ□ has no limb encodings in MetaRocq or CertiRocq).
-/

open Lean Erasure EraseProof AsmNat Middle.LBoxNat
open Pipeline.Spec

namespace EraseProof.Machine.Iface7

open EraseProof.Machine EraseProof.Machine.Trav EraseProof.Machine.Trav.M

/-- **`noLimbsProg` of the eraser's output from `CoreEnvM`**, without a literal bound.
Counterpart: none. -/
theorem noLimbsProg_of_core {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ}
    {P decls : List ConstantInfo} {view : EnvView} {cfg : ErasureConfig} {e : Lean.Expr}
    (hG : CoreEnvM E B P decls view cfg) (hm : cfg.nat = .machine)
    (hirr : cfg.remove_irrel_constr_args = false)
    {lenv : GlobalDeclarations} {tb : LBTerm} {inl : List Kername}
    (hrun : erasePureD view cfg decls e = .ok (.untyped lenv (some tb), inl)) :
    noLimbsProg (lenv, tb) = true := by
  have hext : ∀ cn cv, findDecl decls cn = some (.ctorInfo cv) → cfg.1 = .preferAxiom →
      view.isExtern cn = false := fun cn cv hc hcfg => by
    have hph := hG.phase _ (findDecl_eq_some hc).1
    have := hph.2 hcfg
    have hn : cv.name = cn := (findDecl_eq_some hc).2
    rwa [hn] at this
  have hnd : ∀ n iv, findConst decls n = some (.inductInfo iv) → iv.all.Nodup := fun n iv h =>
    (RegisterInd.ProgEnv.ind_all hG.prog (Extend.findDecl_sub hG.sub h)).1
  exact noLimbsProg_of_erase hm hirr hext hnd lenv tb inl hrun

end EraseProof.Machine.Iface7
