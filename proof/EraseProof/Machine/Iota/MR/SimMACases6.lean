import EraseProof.Machine.SimMA
import EraseProof.Machine.EtaAlt
import EraseProof.Machine.SimMACases6
import EraseProof.Machine.Iota.MR.Base
import EraseProof.Machine.Iota.MR.SpecRiskInv
import EraseProof.Machine.Iota.MR.SpecRiskCases
import EraseProof.Machine.Iota.MR.SpecRiskCasesNat
import EraseProof.Machine.Iota.MR.Hyp
import EraseProof.Machine.Iota.MR.Cases
import EraseProof.Machine.Iota.MR.CasesNat
import EraseProof.Machine.Iota.MR.Deps
import EraseProof.Machine.Iota.MR.Inst
import EraseProof.Machine.Iota.MR.DepsEval
import EraseProof.Machine.Iota.MR.Closed
import EraseProof.Machine.Iota.MR.Zeta
import EraseProof.Machine.Iota.MR.CasesSpine
import EraseProof.Machine.Iota.MR.CasesCtor
import EraseProof.Machine.Iota.MR.CasesQuot
import EraseProof.Machine.Iota.MR.CasesProj
import EraseProof.Machine.Iota.MR.CasesProjProp
import EraseProof.Machine.Iota.MR.CasesProof
import EraseProof.Machine.Iota.MR.App
import EraseProof.Machine.Iota.MR.Beta
import EraseProof.Machine.Iota.MR.AppCong
import EraseProof.Machine.Iota.MR.AppCongTable
import EraseProof.Machine.Iota.MR.CasesIota0
import EraseProof.Machine.Iota.MR.CasesSucc
import EraseProof.Machine.Iota.MR.Levels
import EraseProof.Machine.Iota.MR.Delta
import EraseProof.Machine.Iota.MR.FixSubstM
import EraseProof.Machine.Iota.MR.DeltaRec
import EraseProof.Machine.Iota.MR.EtaAlt
import EraseProof.Machine.Iota.MR.SimKernelOpApp
import EraseProof.Machine.Iota.MR.SimMACases
import EraseProof.Machine.Iota.MR.SimMACases2
import EraseProof.Machine.Iota.MR.SimMACases3
import EraseProof.Machine.Iota.MR.SimMACases4
import EraseProof.Machine.Iota.MR.SimMACases5

/-!
# `Nat.casesOn` on a successor literal at a special alternative

The rule `SrcEvalMA.casesLitSucc` applies the successor alternative to the predecessor `k`. Two
kinds of alternatives that are special spines are simulated here: a short spine, which erases as
its η-expansion (`simM_casesLitSucc_etaA`), and a saturated spine (`simM_casesLitSucc_satA`).
-/

open Lean Erasure EraseProof AsmNat
open LcnfProof.PassB.N
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF WHRed WHRedS)
open EraseProof.SrcDefeq

namespace EraseProof.MachineMR
open EraseProof.Machine

variable {C : Lean.Expr → Lean.Expr → Prop}
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
  {lps : List Name} {σ : EvalEnv} {lenv : GlobalDeclarations}

/-- **`Nat.casesOn` on `k + 1` at a short special alternative** (`SrcEvalMA.casesLitSucc`): the
successor alternative is a spine with an arity and missing arguments (for example `Nat.succ`),
whose η-expansion binds a name other than `limbs`. Its erasure is `□`, a λ□ λ (`ErasesMR.eta_inv_nr`,
`ErasesMR.lam_inv`) or, for the recursor of `Nat`, the λ□ constant `Nat.rec` applied to the erased
arguments, which erases `alt k` with one more argument (`ErasesMR.natRec_inv`). λ□ applies the λ
to `enc k`, and the substituted body
(`ErasesMR.instS`) erases the application `alt k` (`SimIota.etaSpine?_snoc`). The typing of the
literal at the λ's domain comes from the weak-head reduct of the `casesOn` spine, the alternative's
translation applied to the literal's (`CasesWhred.casesOnLit_whred_spine`). -/
theorem simM_casesLitSucc_etaA (H : MachineEnv E B lps σ lenv) (sr : SubjRedMA E B lps σ)
    (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P) {c c' : Name}
    {us us' : List Level} {iv : InductiveVal} {as bs : List Lean.Expr} {m alt v : Lean.Expr}
    {k : Nat} {x : Name} {A b : Lean.Expr} {bi : BinderInfo}
    (hfn : alt = mkAppN (.const c' us') bs.toArray)
    (heta : σ.etaSpine? c' us' bs = some (.lam x A b bi))
    (hlimbs : binderNameOf x ≠ .named "limbs")
    (hcs : σ.casesOn? c = some iv) (hnat : iv.name = ``Nat) (hlen : as.length = casesArity iv)
    (hm : as[casesMajor iv]? = some m)
    (hmv : SrcEvalMA σ (SrcConv E B lps) m (.lit (.natVal (k + 1))))
    (halt : as[casesMajor iv + 2]? = some alt)
    (hv : SrcEvalMA σ (SrcConv E B lps) (.app alt (.lit (.natVal k))) v)
    (ihm : SimM E B lps σ lenv m (.lit (.natVal (k + 1))))
    (iha : SimM E B lps σ lenv (.app alt (.lit (.natVal k))) v) :
    SimM E B lps σ lenv (mkAppN (.const c us) as.toArray) v := by
  intro t tb he ⟨T, ht⟩ her hdeps
  have hok := SrcDefeq.nil_ok (E := E) (lps := lps)
  have hord := henv.metaOrderOK
  have hsrc : SrcEvalMA σ (SrcConv E B lps) (mkAppN (.const c us) as.toArray) v :=
    .casesLitSucc hcs hnat hlen hm hmv halt hv
  have hiv := H.natCases c iv hcs hnat
  -- the typed translations of the major, of `alt k` and of `alt₀ k₀`
  obtain ⟨m₀, M, hm₀, hM⟩ := SimInd.casesOn_arg henv hsub hcs hm he ht
  have hS : SrcDefeq.Sound E B lps m (.lit (.natVal (k + 1))) := fun he ht => sr he ht hmv
  obtain ⟨t₂, ht₂, hd2⟩ := SrcDefeq.major_congr henv hE hsub hcs hm hS he ht
  have hj : casesMajor iv + 1 < as.length := by
    have := (List.getElem?_eq_some_iff.mp halt).1; omega
  obtain ⟨args, a, hsplit, hlen₂, hm₂, hrest⟩ := SrcDefeq.split_set (.lit (.natVal (k + 1))) hj
  rw [hsplit] at ht₂
  obtain ⟨alt₁, t₃, halt₁, ht₃, hred⟩ := casesOnLit_whred henv hsub hcs hnat (by omega) hm₂ ht₂
  obtain ⟨alt₂, alt₀, fs', halt₂, halt₀, hfs', hred'⟩ :=
    CasesWhred.casesOnLit_whred_spine henv hsub hcs hnat (by omega) hm₂ ht₂
  have h2 : casesMajor iv + 1 + min (k + 1) 1 = casesMajor iv + 2 := by omega
  rw [h2, hrest _ (by omega), halt, Option.some.injEq] at halt₁ halt₂
  subst halt₁ halt₂
  simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at ht₃ hfs'
  obtain ⟨k₀, rfl⟩ : ∃ k₀, fs' = [k₀] := by
    cases hfs' with
    | cons _ hr => cases hr; exact ⟨_, rfl⟩
  have hk₀ : TrM E B lps .nil List.nil (.lit (.natVal k)) k₀ := by
    cases hfs' with
    | cons h _ => exact h
  have hd3 := WHRedS.defeq hE hok hred hd2.right
  have hd4 := WHRedS.defeq hE hok hred' hd2.right
  have happ : E[.nil] ⊢ .app alt₀ k₀ : T := by simpa [Metalean.Expr.appList] using hd4.right
  -- the erasure
  rcases ErasesMR.casesNat_inv hcs hiv hlen (findFix_nil (ζ := ζ) (lps := lps)) her with
    ⟨rfl, hbx⟩ | ⟨mot, d, z, s, d', z', s', nn, rfl, rfl, hd, -, hs⟩
  · exact simM_boxA H sr hsrc hbx
  have h1 : casesMajor iv = 1 := by rw [casesMajor, hiv.params, hiv.indices]
  rw [h1] at hm halt
  cases hm; cases halt
  obtain ⟨hdd, -, hds⟩ := deps_casesNatT hdeps
  obtain ⟨mb, -, hevm, hnum⟩ := ihm hm₀ ⟨M, hM⟩ hd hdd
  rw [hnum (k + 1) rfl] at hevm
  -- the alternative's value: its η-expansion
  obtain ⟨X, Y, hl, hka, -⟩ := happ.app_inv
  have hevη : SrcEvalMA σ (SrcConv E B lps) alt (.lam x A b bi) := by
    subst hfn; exact .eta heta
  obtain ⟨tl, htl, hdl⟩ := sr halt₀ hl hevη
  obtain ⟨ta', hta', hda'⟩ := sr hk₀ hka .lit
  subst hfn
  -- `□`: the application is erasable
  have hbox : ErasableS E B lps .nil List.nil (mkAppN (.const c' us') bs.toArray) →
      ∃ vb, ErasesMR E B lps σ .nil List.nil v vb ∧
        LBEvalS RNatS defaultFlags lenv (casesNatT nn d' (lbLift 1 0 z') (lbLift 1 0 .box)) vb ∧
        ∀ y, v = .lit (.natVal y) → vb = enc y := by
    intro hbA
    have hEv := ErasableS.evalMA sr hv (SimIota.erasable_app hE hbA halt₀ hk₀ happ)
    refine ⟨.box, .box hEv,
      evalS_casesNat_succ H.cases hevm (.box (.atom rfl) (Middle.LBoxNat.enc_self k)), ?_⟩
    intro y hy
    subst hy
    exact absurd hEv (H.natNE _ (.lit y))
  have hcase : (s' = .box ∧ ErasableS E B lps .nil List.nil (mkAppN (.const c' us') bs.toArray)) ∨
      ErasesMR E B lps σ .nil List.nil
        (.app (mkAppN (.const c' us') bs.toArray) (.lit (.natVal k))) (.app s' (enc k)) ∨
      ErasesMR E B lps σ .nil List.nil (.lam x A b bi) s' := by
    by_cases hrec : ∃ rv, findDecl σ.decls c' = some (.recInfo rv) ∧ rv.all = [``Nat]
    · obtain ⟨rv, hcr, hall⟩ := hrec
      rcases ErasesMR.natRec_inv H hcr hall heta hs (.litVal (k := k)) with h | h | h
      · exact .inl h
      · exact .inr (.inr h)
      · exact .inr (.inl h)
    · rcases ErasesMR.eta_inv_nr H (findFix_nil (ζ := ζ) (lps := lps)) heta
        (fun rv h1 h2 => hrec ⟨rv, h1, h2⟩) hs with h | h
      · exact .inl h
      · exact .inr (.inr h)
  rcases hcase with ⟨rfl, hbA⟩ | hext | hse
  · exact hbox hbA
  · obtain ⟨vb, hvb, hevb, hnumv⟩ := iha ht₃ ⟨T, hd3.right⟩ hext (.app hds (deps_enc k))
    exact ⟨vb, hvb, evalS_casesNat_succ H.cases hevm hevb, hnumv⟩
  rcases ErasesMR.lam_inv hse with ⟨rfl, hbL⟩ | ⟨A', b', rfl, hA', hA't, hb'⟩
  · obtain ⟨w, hw, Tw, hwT, hwA⟩ := hbL
    have hwt := SimCases.trM_defeq hE hw htl hwT hdl.right
    exact hbox ⟨alt₀, halt₀,
      RelInst.IsErasable.of_defeq (Defeq.retype hE hok hdl.symm hwt.right) hwA⟩
  -- a λ□ λ: β with the encoding of `k`
  obtain ⟨A₀, b₀, rfl, hA₀, hb₀⟩ := SimCases.trM_lam_inv htl
  have h1 : E[.nil] ⊢ .app alt₀ k₀ ≡ .app (.lam A₀ b₀) ta' : T :=
    DCong.defeq hE not_false (.app (.leaf hdl) (.leaf hda')) hok (DCong.CtxConv.refl hok) happ
  obtain ⟨X', Y', hl', hta'', -⟩ := h1.right.app_inv
  obtain ⟨T₀, -, hb₀T, hπ⟩ := hl'.lam_inv
  have htaA : E[.nil] ⊢ ta' : A₀ := (TypeEq.forallE_inj hE hok hπ).1.conv hta''
  obtain ⟨u, hA₀u⟩ := htaA.regular
  have hval : SpecialSpine σ (.lit (.natVal k)) → ShapeM σ (.lit (.natVal k)) := by
    rintro ⟨_, _, h, -⟩
    cases h
  obtain ⟨l, hl''⟩ := hA't
  have hAA : E[.nil] ⊢ A₀ ≡ _ : .sort u := SimCases.trM_defeq hE hA₀ hA' hA₀u hl''
  have hb₀T'' := Defeq.snocConv hAA hb₀T
  have hokA : E[Metalean.Ctx.nil.snoc _] ⊢ ok := .snoc hok ⟨l, hl''⟩
  have htb'' := InstPre.PreTr.recover hord (InstPre.PreTr.ofTrM hb₀) (InstPre.Thin.id _) hokA
    ⟨T₀, by rw [Metalean.Expr.rename_id]; exact hb₀T''⟩
  have hsubst := ErasesMR.instS henv hE hok hsub hval hb' htb'' hb₀T'' .litVal hta'
    (Defeq.defeqDF hAA htaA) (closed0M (σ := σ) hta' .litVal) fun _ => rfl
  -- the substituted body erases `alt k`
  have hEapp : ErasesMR E B lps σ .nil List.nil
      (.app (mkAppN (.const c' us') bs.toArray) (.lit (.natVal k))) (csubst (enc k) 0 b') := by
    obtain ⟨ar, -, hlt, hshort, hsat⟩ := SimIota.etaSpine?_snoc (.lit (.natVal k)) heta
    rw [← SrcDefeq.mkAppN_snoc]
    by_cases hlt' : bs.length + 1 < ar
    · exact .eta (hshort hlt') hsubst
    · rw [← hsat (by omega)]
      exact hsubst
  cases hds with
  | lambda hdb =>
  obtain ⟨vb, hvb, hevb, hnumv⟩ :=
    iha ht₃ ⟨T, hd3.right⟩ hEapp (ErasesDepsMR.csubst (deps_enc k) hdb)
  exact ⟨vb, hvb, evalS_casesNat_succ H.cases hevm
    (.beta (.atom rfl) (encLit_none_of hlimbs) (Middle.LBoxNat.enc_self k) hevb), hnumv⟩

/-- **`Nat.casesOn` on `k + 1` at a saturated special alternative** (`SrcEvalMA.casesLitSucc`): the
alternative's rule erases `alt k` to the λ□ application of its erasure to `enc k`
(`ErasesMR.app_extend`), which is what `casesNatT` evaluates; at `□`, `alt k` is erasable
(`SimIota.erasable_app`, typed through `CasesWhred.casesOnLit_whred_spine`). -/
theorem simM_casesLitSucc_satA (H : MachineEnv E B lps σ lenv) (sr : SubjRedMA E B lps σ)
    (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P) {c c' : Name}
    {us us' : List Level} {iv : InductiveVal} {as bs : List Lean.Expr} {m alt v : Lean.Expr}
    {k ar : Nat}
    (hfn : alt = mkAppN (.const c' us') bs.toArray)
    (har : specialArity σ c' = some ar) (hge : ar ≤ bs.length)
    (hz : c' ≠ ``Nat.zero) (hsu : c' ≠ ``Nat.succ)
    (hcs : σ.casesOn? c = some iv) (hnat : iv.name = ``Nat) (hlen : as.length = casesArity iv)
    (hm : as[casesMajor iv]? = some m)
    (hmv : SrcEvalMA σ (SrcConv E B lps) m (.lit (.natVal (k + 1))))
    (halt : as[casesMajor iv + 2]? = some alt)
    (hv : SrcEvalMA σ (SrcConv E B lps) (.app alt (.lit (.natVal k))) v)
    (ihm : SimM E B lps σ lenv m (.lit (.natVal (k + 1))))
    (iha : SimM E B lps σ lenv (.app alt (.lit (.natVal k))) v) :
    SimM E B lps σ lenv (mkAppN (.const c us) as.toArray) v := by
  intro t tb he ⟨T, ht⟩ her hdeps
  have hok := SrcDefeq.nil_ok (E := E) (lps := lps)
  have hord := henv.metaOrderOK
  have hsrc : SrcEvalMA σ (SrcConv E B lps) (mkAppN (.const c us) as.toArray) v :=
    .casesLitSucc hcs hnat hlen hm hmv halt hv
  have hiv := H.natCases c iv hcs hnat
  -- the typed translations of the major, of `alt k` and of `alt₀ k₀`
  obtain ⟨m₀, M, hm₀, hM⟩ := SimInd.casesOn_arg henv hsub hcs hm he ht
  have hS : SrcDefeq.Sound E B lps m (.lit (.natVal (k + 1))) := fun he ht => sr he ht hmv
  obtain ⟨t₂, ht₂, hd2⟩ := SrcDefeq.major_congr henv hE hsub hcs hm hS he ht
  have hj : casesMajor iv + 1 < as.length := by
    have := (List.getElem?_eq_some_iff.mp halt).1; omega
  obtain ⟨args, a, hsplit, hlen₂, hm₂, hrest⟩ := SrcDefeq.split_set (.lit (.natVal (k + 1))) hj
  rw [hsplit] at ht₂
  obtain ⟨alt₁, t₃, halt₁, ht₃, hred⟩ := casesOnLit_whred henv hsub hcs hnat (by omega) hm₂ ht₂
  obtain ⟨alt₂, alt₀, fs', halt₂, halt₀, hfs', hred'⟩ :=
    CasesWhred.casesOnLit_whred_spine henv hsub hcs hnat (by omega) hm₂ ht₂
  have h2 : casesMajor iv + 1 + min (k + 1) 1 = casesMajor iv + 2 := by omega
  rw [h2, hrest _ (by omega), halt, Option.some.injEq] at halt₁ halt₂
  subst halt₁ halt₂
  simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at ht₃ hfs'
  obtain ⟨k₀, rfl⟩ : ∃ k₀, fs' = [k₀] := by
    cases hfs' with
    | cons _ hr => cases hr; exact ⟨_, rfl⟩
  have hk₀ : TrM E B lps .nil List.nil (.lit (.natVal k)) k₀ := by
    cases hfs' with
    | cons h _ => exact h
  have hd3 := WHRedS.defeq hE hok hred hd2.right
  have hd4 := WHRedS.defeq hE hok hred' hd2.right
  have happ : E[.nil] ⊢ .app alt₀ k₀ : T := by simpa [Metalean.Expr.appList] using hd4.right
  -- the erasure
  rcases ErasesMR.casesNat_inv hcs hiv hlen (findFix_nil (ζ := ζ) (lps := lps)) her with
    ⟨rfl, hbx⟩ | ⟨mot, d, z, s, d', z', s', nn, rfl, rfl, hd, -, hs⟩
  · exact simM_boxA H sr hsrc hbx
  have h1 : casesMajor iv = 1 := by rw [casesMajor, hiv.params, hiv.indices]
  rw [h1] at hm halt
  cases hm; cases halt
  obtain ⟨hdd, -, hds⟩ := deps_casesNatT hdeps
  obtain ⟨mb, -, hevm, hnum⟩ := ihm hm₀ ⟨M, hM⟩ hd hdd
  rw [hnum (k + 1) rfl] at hevm
  subst hfn
  rcases ErasesMR.app_extend har hge hz hsu hs (.litVal (k := k)) with ⟨rfl, hbA⟩ | hext
  · have hEv := ErasableS.evalMA sr hv (SimIota.erasable_app hE hbA halt₀ hk₀ happ)
    refine ⟨.box, .box hEv,
      evalS_casesNat_succ H.cases hevm (.box (.atom rfl) (Middle.LBoxNat.enc_self k)), ?_⟩
    intro y hy
    subst hy
    exact absurd hEv (H.natNE _ (.lit y))
  obtain ⟨vb, hvb, hevb, hnumv⟩ := iha ht₃ ⟨T, hd3.right⟩ hext (.app hds (deps_enc k))
  exact ⟨vb, hvb, evalS_casesNat_succ H.cases hevm hevb, hnumv⟩






end EraseProof.MachineMR
