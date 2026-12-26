import EraseProof.Machine.Trav.Lenv
import Middle.SatLBInst.EtaSim

/-!
# `MachineLenv` of `erasePureD`'s output on the fragment

`MachineLenv.rgood` and `WfLB.rgood` from `AxResOK` by
`Middle.SatLBInst.rgoodS_of_axResOK`; `MachineLenv.resDeps` from the shapes of the realizer's
results (`resDeps_res`) and the state invariant (`StateOK.body_deps`: every stored body has
erased dependencies); `erasePureD_machineLenv_plain`: the whole `MachineLenv` (the λ□ part of
the conclusion of `erasePureD_erasesM_statement'`) on the fragment of `erasePureD_erasesM_plain`.

Counterpart: none (MetaRocq's λ□ has no realised axioms).
-/

open Lean Erasure EraseProof AsmNat
open LcnfProof.PassB.N
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.Machine.Trav

/-- **`RGoodS` for `erasePureD`'s output** on the plain fragment. -/
theorem erasePureD_rgood_plain {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ}
    {P decls : List ConstantInfo} {lps : List Name} {e : Lean.Expr}
    {view : EnvView} {cfg : ErasureConfig} {lenv : GlobalDeclarations} {tb : Option LBTerm}
    {inl : List Kername}
    (henv : ProgEnv P ζ E B) (hwf : EnvWF E) (hview : ViewAgrees view P)
    (hpre : PreDefsOK E B view cfg P) {t : Metalean.Expr ζ lps.length 0}
    (he : TrM E B lps .nil List.nil e t) (hty : ∃ T, E[.nil] ⊢ t : T)
    (hcol : collectDeps view cfg e = .ok decls) (hm : cfg.nat = .machine)
    (hpa : cfg.extern = .preferAxiom) (hax : AxDeclOK E B (evalEnvOf view cfg decls))
    (hbool : ∃ iv, findDecl decls ``Bool = some (.inductInfo iv))
    (hbd : BoolDecl (evalEnvOf view cfg decls)) (hnpB : ¬ PropInductive E B ``Bool)
    (hdec : ∃ iv, findDecl decls ``Decidable = some (.inductInfo iv))
    (hdd : DecDeclM (evalEnvOf view cfg decls))
    (hrun : erasePureD view cfg decls e = .ok (.untyped lenv tb, inl)) :
    Middle.LBoxNat.RGoodS lenv :=
  Middle.SatLBInst.rgoodS_of_axResOK (erasePureD_axResOK_plain henv hwf hview hpre he hty hcol hm
    hpa hax hbool hbd hnpB hdec hdd hrun)

/-- **Every stored body of a state with `StateOK` has erased dependencies**: the entry found by
a lookup belongs to a registered constant (a block's entry is an inductive declaration, which a
constant lookup does not return). -/
theorem StateOK.body_deps {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {σ : EvalEnv}
    {st : ErasureState} (hok : StateOK E B σ st) {kn : Kername} {cb : ConstantBody} {b : LBTerm}
    (hl : lookupConst st.gdecls kn = some cb) (hb : cb.cst_body = some b) :
    ErasesDeps E B σ st.gdecls b := by
  have hf := hl
  unfold lookupConst at hf
  split at hf
  · rename_i k cb' hfind
    cases hf
    have hmem := List.mem_of_find?_eq_some hfind
    have hk : (k == kn) = true := by simpa using List.find?_some hfind
    rcases hok.entries _ hmem with ⟨c, hc⟩ | ⟨T, r, hT, hname⟩
    · obtain ⟨-, ci, cb'', -, -, hl', -, hdeps⟩ := hok.registered c _ hc
      have hk' := StateLemmas.kername_eq_of_beq hk
      subst hk'
      rw [hl] at hl'
      cases hl'
      exact hdeps b hb
    · obtain ⟨hid, ⟨iv, hiv, hall⟩, -⟩ := hok.inductives T r hT
      unfold IndIdOf at hid
      rw [hiv] at hid
      obtain ⟨j, hj, hjr⟩ := Option.map_eq_some_iff.1 hid
      have hjv : iv.all[j]? = some T := by
        obtain ⟨hlt, heq, -⟩ := List.idxOf?_eq_some_iff.mp hj
        rw [List.getElem?_eq_getElem hlt]
        simpa using heq
      obtain ⟨-, mib, ob, -, hli, -⟩ := hall j T hjv
      have hk' := StateLemmas.kername_eq_of_beq hk
      simp only at hk' hname
      unfold lookupInd at hli
      rw [← hjr] at hname
      simp only at hname
      rw [hname, hk', hfind] at hli
      cases hli
  · cases hf

/-- **The realizer's results have erased dependencies** when `Bool`'s and `Decidable`'s blocks are
erased in the λ□ environment (the first conjunct of `ResDeps`): a result is a number (`enc`), a
`Bool` or a `Decidable` over a `Bool`. -/
theorem resDeps_res {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {σ : EvalEnv}
    {lenv : GlobalDeclarations} (hbd : BoolDecl σ) (hEB : ErasesInd E B σ lenv ``Bool)
    (hdd : DecDeclM σ) (hED : ErasesInd E B σ lenv ``Decidable) :
    ∀ c ar g vs r, lookupConst lenv c = some ⟨none⟩ → RNatS c = some (ar, g) → g vs = some r →
      ErasesDepsM E B σ lenv r := by
  intro c ar g vs r _ hc hg
  obtain ⟨op, -, -, rfl⟩ := LcnfProof.LBEnv.G0.N.RNatS_inv hc
  unfold gS at hg
  split at hg
  · obtain ⟨xs, -, rfl⟩ := Option.map_eq_some_iff.1 hg
    cases op.f xs with
    | nat n => exact Machine.deps_enc n
    | bool b => exact .construct hbd.1 hEB (by simp)
    | dec b =>
      exact .app (.app (.app (.construct hdd.1 hED (by simp)) .box)
        (.construct hbd.1 hEB (by simp))) .box
  · cases hg

open Steps in
/-- **`MachineLenv` of `erasePureD`'s output** on the fragment of `erasePureD_erasesM_plain`, under
`extern := .preferAxiom`, with `Bool` and `Decidable` in the closure as in Lean: the λ□ part of
the conclusion of `erasePureD_erasesM_statement'` (the axioms `Nat.add`, `Nat.shiftLeft`, the
declarations of `Nat.casesOn`'s erasure, the dependencies of the realizer's results and of a
stored `Nat.rec`, and `RGoodS`). -/
theorem erasePureD_machineLenv_plain {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ}
    {P decls : List ConstantInfo} {lps : List Name} {e : Lean.Expr}
    {view : EnvView} {cfg : ErasureConfig} {lenv : GlobalDeclarations} {tb : Option LBTerm}
    {inl : List Kername}
    (henv : ProgEnv P ζ E B) (hwf : EnvWF E) (hview : ViewAgrees view P)
    (hpre : PreDefsOK E B view cfg P) {t : Metalean.Expr ζ lps.length 0}
    (he : TrM E B lps .nil List.nil e t) (hty : ∃ T, E[.nil] ⊢ t : T)
    (hcol : collectDeps view cfg e = .ok decls) (hpa : cfg.extern = .preferAxiom)
    (hax : AxDeclOK E B (evalEnvOf view cfg decls))
    (hN : NatPlainHyp (evalEnvOf view cfg decls) cfg)
    (hv : ValuesOK (evalEnvOf view cfg decls) (NatPlainM cfg))
    (hbool : ∃ iv, findDecl decls ``Bool = some (.inductInfo iv))
    (hbd : BoolDecl (evalEnvOf view cfg decls)) (hnpB : ¬ PropInductive E B ``Bool)
    (hdec : ∃ iv, findDecl decls ``Decidable = some (.inductInfo iv))
    (hdd : DecDeclM (evalEnvOf view cfg decls))
    (hrun : erasePureD view cfg decls e = .ok (.untyped lenv tb, inl)) :
    MachineLenv E B (evalEnvOf view cfg decls) lenv := by
  have hm := hN.machine
  have hax4 := erasePureD_axioms_plain henv hwf hview hpre he hty hcol hm hpa hax hbool hrun
  obtain ⟨st', rfl, hok, hEB, hED⟩ :=
    erasePureD_state_plain henv hwf hview hpre he hty hcol hm hpa hax hbool hrun
  refine ⟨hax4 _ (by simp [natAxNames]), hax4 _ (by simp [natAxNames]),
    erasePureD_casesEnv_plain henv hwf hview hpre he hty hcol hm hpa hax hbool hbd hnpB hrun,
    ⟨resDeps_res hbd hEB hdd (hED hdec), fun b hl => ?_⟩,
    erasePureD_rgood_plain henv hwf hview hpre he hty hcol hm hpa hax hbool hbd hnpB hdec hdd hrun⟩
  exact ErasesDeps.toM_of hN.toMHyp hv (fun c ci pre hc hp => hN.pre c ci pre hc hp)
    (StateOK.body_deps hok hl rfl)

end EraseProof.Machine.Trav
