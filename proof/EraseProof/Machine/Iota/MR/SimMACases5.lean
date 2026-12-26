import EraseProof.Machine.AppCongTable
import EraseProof.Machine.CasesIota0
import EraseProof.Machine.CasesSucc
import EraseProof.Machine.EtaAlt
import EraseProof.Machine.Main
import EraseProof.Machine.QuotLift
import EraseProof.Machine.SimMACases4
import EraseProof.Machine.SimMACases5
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

/-!
# More cases of the simulation over `SrcEvalMA`

* `simM_casesLitSuccA`: `Nat.casesOn` on a successor literal;
* `simM_quotLiftA`, `simM_quotLift_orA`: `Quot.lift` on a `Quot.mk` value;
* `simM_appCongPartialA`: congruence at a partial spine of a kernel operation;
* `simM_kernelOpA`: a kernel operation on literals.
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

/-- **`casesOn` on a constructor without fields** (`SrcEvalMA.casesIota`), for an inductive other
than `Nat`. -/
theorem simM_casesIota0A (H : MachineEnv E B lps σ lenv) (sr : SubjRedMA E B lps σ)
    (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P)
    (hbinj : BlockNamesInj σ.decls) (harity : ArityTypes σ.decls)
    {c : Name} {us : List Level} {iv : InductiveVal} {as : List Lean.Expr}
    {m mv alt v : Lean.Expr} {i : Nat}
    (hnN : iv.name ≠ ``Nat)
    (hcs : σ.casesOn? c = some iv) (hlen : as.length = casesArity iv)
    (hm : as[casesMajor iv]? = some m) (hmv : SrcEvalMA σ (SrcConv E B lps) m mv)
    (hcv : CtorValue σ iv.name mv i List.nil)
    (halt : as[casesMajor iv + 1 + i]? = some alt)
    (hv : SrcEvalMA σ (SrcConv E B lps) (mkAppN alt (List.nil : List Lean.Expr).toArray) v)
    (ihm : SimM E B lps σ lenv m mv)
    (iha : SimM E B lps σ lenv (mkAppN alt (List.nil : List Lean.Expr).toArray) v) :
    SimM E B lps σ lenv (mkAppN (.const c us) as.toArray) v := by
  intro t tb he ⟨T, ht⟩ her hdeps
  have hok := SrcDefeq.nil_ok (E := E) (lps := lps)
  have hsrc : SrcEvalMA σ (SrcConv E B lps) (mkAppN (.const c us) as.toArray) v :=
    .casesIota hcs hlen hm hmv hcv halt hv
  have hivD := SimInd.casesOn?_ind hcs
  have hsnd : SrcDefeq.Sound E B lps m mv := fun he ht => sr he ht hmv
  obtain ⟨t₂, ht₂, hd2⟩ := SrcDefeq.major_congr henv hE hsub hcs hm hsnd he ht
  have hjlt : casesMajor iv < as.length := (List.getElem?_eq_some_iff.mp hm).1
  obtain ⟨ι, η, s, L, l', ps₀, ms, mins, is₀, m', hBT, hm', hredR, hlev, -, -⟩ :=
    SrcProof.casesOn_recr henv hE hsub hcs (by simp [hlen]) (List.getElem?_set_self hjlt) ht₂
  have hR := (WHRedS.defeq hE hok hredR hd2.right).right
  obtain ⟨-, hps₀, -, -, his₀, hmaj⟩ := Defeq.recr_typed hE hR
  obtain ⟨cn, us', cv, ps, hC, hind, hcidx, hps, hfs, rfl⟩ := hcv
  have hlenC : (ps ++ List.nil).length = cv.numParams + cv.numFields := by simp [hps, ← hfs]
  obtain ⟨ι', η', s', c', ls, ps', fds, rfs, hBC, rfl⟩ := SimInd.ctorNode_tr henv hsub hC hlenC hm'
  rw [hind, hBT] at hBC
  cases hBC
  obtain ⟨hCi, hnpI⟩ := SimInd.ctor_block henv hsub hC (by rw [hind]; exact hivD)
  obtain ⟨ι₂, η₂, s₂, hB₂, -, -, hnc⟩ := henv.lookup_ind (SrcDefeq.findDecl_sub hsub hivD)
  rw [hBT] at hB₂
  cases hB₂
  have hipos : cv.cidx < iv.ctors.length := (List.getElem?_eq_some_iff.mp hCi).1
  rcases ErasesMR.cases_inv H hcs hnN (by omega) her with ⟨rfl, hbx⟩ |
    ⟨pre, maj, alts, extra, iid, maj', brs, extra', rfl, hnr, hss, hid, hpre, halts, hmaj', hbrs,
      -, halt', hlex, -, rfl⟩ |
    ⟨pre, maj, alt₁, extra, cn₁, cv₁, alt', extra', rfl, -, hcn₁, hcv₁, -, hpre, halt₁, hlex, -,
      rfl⟩
  · exact simM_boxA H sr hsrc hbx
  · have hex : extra = List.nil := by
      apply List.eq_nil_of_length_eq_zero
      simp only [List.length_append, List.length_singleton, hpre, casesArity, halts] at hlen
      omega
    subst hex
    obtain rfl : extra' = List.nil := List.eq_nil_of_length_eq_zero hlex.symm
    have hmaj'' : maj = m := by
      rw [← hpre, List.append_assoc, SimInd.get_major] at hm
      simpa using hm
    subst hmaj''
    cases hdeps with
    | case hidT hindT hdmaj hdbrs =>
    rw [SimInd.indIdOf_inj hbinj hidT hid] at hindT
    obtain ⟨m₀, M, hm₀, hM⟩ := SimInd.casesOn_arg henv hsub hcs hm he ht
    obtain ⟨mb, hmb, hevmb, -⟩ := ihm hm₀ ⟨M, hM⟩ hmaj' hdmaj
    -- the inductive is not at level `0`
    have hnz : (E.get η).block.level{L} ≠ .zero := by
      intro hz
      by_cases h1 : iv.ctors.length = 1
      · have harS := harity iv ⟨_, (findDecl_eq_some hivD).1, rfl⟩
        obtain ⟨⟨n, u⟩, hau⟩ := Option.isSome_iff_exists.mp harS
        have hl₀ : casesSortLevel iv us = some (Pure.instLevel iv.levelParams
            (us.drop (us.length - iv.levelParams.length)) u) := by
          simp [casesSortLevel, hau]
        have hnz₀ : (Pure.instLevel iv.levelParams
            (us.drop (us.length - iv.levelParams.length)) u).isNeverZero = true := by
          cases hz' : (Pure.instLevel iv.levelParams
              (us.drop (us.length - iv.levelParams.length)) u).isNeverZero
          · exact absurd ⟨h1, _, hl₀, hz'⟩ hnr
          · rfl
        have := SimInd.isNeverZero_tr hnz₀ (hlev _ hl₀) (fun _ => 0)
        rw [hz, Metalean.Level.eval_zero] at this
        omega
      · have hind' := Defeq.indDF hps₀ his₀
        rw [hz] at hind'
        have hprf : EraseProof.IsProof E .nil (.ctor η s c' ls ps' fds rfs) := ⟨_, hmaj, hind'⟩
        have := (hss ι η s hBT .nil c' ls ps' fds rfs hE hok hprf).1
        omega
    have hnN' : cv.induct ≠ ``Nat := by rw [hind]; exact hnN
    rcases ErasesMR.ctor_inv H hC hnN' (by simp [hps, ← hfs]) (fun _ => rfl) hmb with
      ⟨rfl, hbx⟩ | ⟨iid', as', hnp, hid', rfl, hlen', hall⟩
    · exfalso
      obtain ⟨w, hw, Tw, hwT, hwA⟩ := hbx
      exact SimIota.ind_not_erasable hE hmaj hnz
        (RelInst.IsErasable.of_defeq (SimCases.trM_defeq hE hw hm' hwT hmaj) hwA)
    rw [hind, hid] at hid'
    cases hid'
    obtain ⟨mib, ob, cb, hlk, hnpars, hnargs, hprop⟩ :=
      SimInd.lookupCtor_of henv hsub hC (by rw [hind]; exact hid) (by rw [hind]; exact hindT)
    have hpf : ob.propositional = false := by
      cases h : ob.propositional
      · rfl
      · exact absurd (hprop.mp h) hnp
    -- the alternative and its branch
    have halti : alts[cv.cidx]? = some alt := by
      have := SimInd.get_alt pre alts List.nil maj (j := cv.cidx) (by omega)
      rw [hpre, hcidx] at this
      rw [hcidx, ← this]
      simpa using halt
    obtain ⟨br, hbr⟩ : ∃ br, brs[cv.cidx]? = some br :=
      ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have hk : ctorFields σ cn = some cv.numFields := by unfold ctorFields; rw [hC]
    obtain ⟨ns, tbr⟩ := br
    have halt'' := halt' _ cn alt _ _ hCi halti hbr hk
    rw [← hfs] at halt''
    obtain ⟨rfl, hbe⟩ : ns = List.nil ∧ ErasesMR E B lps σ .nil List.nil alt tbr := by
      cases halt'' with
      | done h => exact ⟨rfl, h⟩
    obtain ⟨a₀, A, ha₀, hA⟩ := SimInd.casesOn_arg henv hsub hcs halt he ht
    have hdbr : ErasesDepsMR E B σ lenv tbr := hdbrs _ (List.mem_of_getElem? hbr)
    obtain ⟨vb, hvb, hevb, hnum⟩ := iha ha₀ ⟨A, hA⟩ hbe hdbr
    have hlas : as'.length = cv.numParams := by
      rw [← hlen']; simp [hps]
    refine ⟨vb, hvb, .iota (xargs := as') (cdecl := cb) rfl hevmb ?_ hbr ?_ ?_ ?_, hnum⟩
    · show (lookupCtor lenv iid cv.cidx).map _ = _
      rw [hlk]
      simp [hpf, hnpars, hnpI]
    · rw [hlas, hnpI, hnargs, ← hfs]; rfl
    · simp [hnpI, hlas]
    · have hdr : as'.drop cv.numParams = List.nil := by simp [hlas]
      simpa [iotaRed, hnpI, hdr, substl] using hevb
  · -- the reduced form: the alternative applied to `□` for no field
    have hcn1 : iv.ctors.length = 1 := by rw [hcn₁]; rfl
    have hex : extra = List.nil := by
      apply List.eq_nil_of_length_eq_zero
      simp only [List.length_append, List.length_singleton, hpre, casesArity, hcn1] at hlen
      omega
    subst hex
    obtain rfl : extra' = List.nil := List.eq_nil_of_length_eq_zero hlex.symm
    have hi0 : cv.cidx = 0 := by omega
    rw [hcn₁, hi0] at hCi
    cases hCi
    rw [hC] at hcv₁
    cases hcv₁
    have halt₁' : alt₁ = alt := by
      rw [hcidx.symm.trans hi0, Nat.add_zero, ← hpre] at halt
      simpa using halt
    subst halt₁'
    obtain ⟨a₀, A, ha₀, hA⟩ := SimInd.casesOn_arg henv hsub hcs halt he ht
    have hnf : cv.numFields = 0 := by simpa using hfs.symm
    rw [hnf] at hdeps ⊢
    exact iha ha₀ ⟨A, hA⟩ halt₁ hdeps

/-- **`casesOn` reduced at erasure time** (`SrcEvalMA.casesIota` under `CasesReduced`), for an
inductive other than `Nat` and an alternative that is no special spine: the erasure is `□` or the
erased alternative applied to `□` for each field (`ErasesMR.casesReduced`); the fields are erasable
(`SimIota.fields_erasable`), so the same λ□ term erases the alternative applied to the fields
(`erasesM_mkAppN_boxes`), whose evaluation is the induction hypothesis. Reference: the reduced
branch of `erases_correct_casesIota` (`EraseProof/Simulation/Iota.lean`). -/
theorem simM_casesIotaRedA (H : MachineEnv E B lps σ lenv) (sr : SubjRedMA E B lps σ)
    (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P)
    {c : Name} {us : List Level} {iv : InductiveVal} {as fs : List Lean.Expr}
    {m mv alt v : Lean.Expr} {i : Nat}
    (hnN : iv.name ≠ ``Nat) (hred : CasesReduced iv us) (hns : ¬ SpecialSpine σ alt)
    (hcs : σ.casesOn? c = some iv) (hlen : as.length = casesArity iv)
    (hm : as[casesMajor iv]? = some m) (hmv : SrcEvalMA σ (SrcConv E B lps) m mv)
    (hcv : CtorValue σ iv.name mv i fs)
    (halt : as[casesMajor iv + 1 + i]? = some alt)
    (hv : SrcEvalMA σ (SrcConv E B lps) (mkAppN alt fs.toArray) v)
    (iha : SimM E B lps σ lenv (mkAppN alt fs.toArray) v) :
    SimM E B lps σ lenv (mkAppN (.const c us) as.toArray) v := by
  intro t tb he ⟨T, ht⟩ her hdeps
  have hok := SrcDefeq.nil_ok (E := E) (lps := lps)
  have hsrc : SrcEvalMA σ (SrcConv E B lps) (mkAppN (.const c us) as.toArray) v :=
    .casesIota hcs hlen hm hmv hcv halt hv
  have hsnd : SrcDefeq.Sound E B lps m mv := fun he ht => sr he ht hmv
  obtain ⟨t₂, ht₂, hd2⟩ := SrcDefeq.major_congr henv hE hsub hcs hm hsnd he ht
  have hjlt : casesMajor iv < as.length := (List.getElem?_eq_some_iff.mp hm).1
  obtain ⟨ι, η, s, L, l', ps₀, ms, mins, is₀, m', hBT, hm', hredR, -, -, -⟩ :=
    SrcProof.casesOn_recr henv hE hsub hcs (by simp [hlen]) (List.getElem?_set_self hjlt) ht₂
  have hR := (WHRedS.defeq hE hok hredR hd2.right).right
  obtain ⟨-, -, -, -, -, hmaj⟩ := Defeq.recr_typed hE hR
  have hj : casesMajor iv + 1 < as.length := by
    have := (List.getElem?_eq_some_iff.mp halt).1; omega
  obtain ⟨args, a, hsplit, hlen₂, hm₂, hrest⟩ := SrcDefeq.split_set mv hj
  have ht₂' := ht₂
  rw [hsplit] at ht₂'
  obtain ⟨alt₀, fs₀, halt₀, hfs₀, hredI⟩ := CasesWhred.casesOn_whred_spine henv hsub hcs (by omega)
    hm₂ hcv (by rw [hrest _ (by omega)]; exact halt) ht₂'
  have hTI := (WHRedS.defeq hE hok hredI hd2.right).right
  obtain ⟨cn, us', cv, ps, hC, hind, hcidx, hps, hfs, rfl⟩ := hcv
  have hCi := (SimInd.ctor_block henv hsub hC (by rw [hind]; exact SimInd.casesOn?_ind hcs)).1
  rcases ErasesMR.cases_inv H hcs hnN (by omega) her with ⟨rfl, hbx⟩ |
    ⟨-, -, -, -, -, -, -, -, -, hnr, -⟩ |
    ⟨pre, maj, alt₁, extra, cn₁, cv₁, alt', extra', rfl, hfe, hcn₁, hcv₁, -, hpre, halt₁, hlex, -,
      rfl⟩
  · exact simM_boxA H sr hsrc hbx
  · exact absurd hred hnr
  have hcn1 : iv.ctors.length = 1 := by rw [hcn₁]; rfl
  have hex : extra = List.nil := by
    apply List.eq_nil_of_length_eq_zero
    simp only [List.length_append, List.length_singleton, hpre, casesArity, hcn1] at hlen
    omega
  subst hex
  obtain rfl : extra' = List.nil := List.eq_nil_of_length_eq_zero hlex.symm
  have hipos : cv.cidx < iv.ctors.length := (List.getElem?_eq_some_iff.mp hCi).1
  have hi0 : cv.cidx = 0 := by omega
  rw [hcn₁, hi0] at hCi
  cases hCi
  rw [hC] at hcv₁
  cases hcv₁
  have halt₁' : alt₁ = alt := by
    rw [hcidx.symm.trans hi0, Nat.add_zero, ← hpre] at halt
    simpa using halt
  subst halt₁'
  have hfv := SimIota.fields_erasable henv hE hsub hC hps hfs hm' hmaj (hind ▸ hfe)
  have hG := erasesM_mkAppN_boxes fs hns halt₁ hfv
  obtain ⟨tA, htA, hredA⟩ := TrM.apps halt₀ hfs₀
  have htAT := (WHRedS.defeq hE hok hredA hTI).right
  rw [hfs] at hG
  rw [List.append_nil] at hdeps ⊢
  exact iha htA ⟨_, htAT⟩ hG hdeps

/-- `SrcEvalMA.casesIota`: `simM_casesIota0A` at a constructor without fields of an inductive other
than `Nat`, `simM_casesIotaRedA` under `CasesReduced` at an alternative that is no special spine;
`hO` for the other cases. -/
theorem simM_casesIota_orA (H : MachineEnv E B lps σ lenv) (sr : SubjRedMA E B lps σ)
    (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P)
    (hbinj : BlockNamesInj σ.decls) (harity : ArityTypes σ.decls)
    {c : Name} {us : List Level} {iv : InductiveVal} {as fs : List Lean.Expr}
    {m mv alt v : Lean.Expr} {i : Nat}
    (hO : ¬ (fs = List.nil ∧ iv.name ≠ ``Nat) →
      ¬ (iv.name ≠ ``Nat ∧ CasesReduced iv us ∧ ¬ SpecialSpine σ alt) →
      SimM E B lps σ lenv (mkAppN (.const c us) as.toArray) v)
    (hcs : σ.casesOn? c = some iv) (hlen : as.length = casesArity iv)
    (hm : as[casesMajor iv]? = some m) (hmv : SrcEvalMA σ (SrcConv E B lps) m mv)
    (hcv : CtorValue σ iv.name mv i fs)
    (halt : as[casesMajor iv + 1 + i]? = some alt)
    (hv : SrcEvalMA σ (SrcConv E B lps) (mkAppN alt fs.toArray) v)
    (ihm : SimM E B lps σ lenv m mv)
    (iha : SimM E B lps σ lenv (mkAppN alt fs.toArray) v) :
    SimM E B lps σ lenv (mkAppN (.const c us) as.toArray) v := by
  by_cases h0 : fs = List.nil ∧ iv.name ≠ ``Nat
  · obtain ⟨rfl, hN⟩ := h0
    exact simM_casesIota0A H sr henv hE hsub hbinj harity hN hcs hlen hm hmv hcv halt hv ihm iha
  by_cases h1 : iv.name ≠ ``Nat ∧ CasesReduced iv us ∧ ¬ SpecialSpine σ alt
  · obtain ⟨hN, hr, hns⟩ := h1
    exact simM_casesIotaRedA H sr henv hE hsub hN hr hns hcs hlen hm hmv hcv halt hv iha
  exact hO h0 h1

/-- **`Nat.casesOn` on `k + 1`** (`SrcEvalMA.casesLitSucc`), for a successor alternative that is
not a special spine. -/
theorem simM_casesLitSuccA (H : MachineEnv E B lps σ lenv) (sr : SubjRedMA E B lps σ)
    (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P) {c : Name}
    {us : List Level} {iv : InductiveVal} {as : List Lean.Expr} {m alt v : Lean.Expr} {k : Nat}
    (hns : ¬ SpecialSpine σ alt)
    (hcs : σ.casesOn? c = some iv) (hnat : iv.name = ``Nat) (hlen : as.length = casesArity iv)
    (hm : as[casesMajor iv]? = some m)
    (hmv : SrcEvalMA σ (SrcConv E B lps) m (.lit (.natVal (k + 1))))
    (halt : as[casesMajor iv + 2]? = some alt)
    (hv : SrcEvalMA σ (SrcConv E B lps) (.app alt (.lit (.natVal k))) v)
    (ihm : SimM E B lps σ lenv m (.lit (.natVal (k + 1))))
    (iha : SimM E B lps σ lenv (.app alt (.lit (.natVal k))) v) :
    SimM E B lps σ lenv (mkAppN (.const c us) as.toArray) v := by
  intro t tb he ⟨T, ht⟩ her hdeps
  have hsrc : SrcEvalMA σ (SrcConv E B lps) (mkAppN (.const c us) as.toArray) v :=
    .casesLitSucc hcs hnat hlen hm hmv halt hv
  have hiv := H.natCases c iv hcs hnat
  -- the typed translations of the major and of `alt k`
  obtain ⟨m₀, M, hm₀, hM⟩ := SimInd.casesOn_arg henv hsub hcs hm he ht
  have hS : SrcDefeq.Sound E B lps m (.lit (.natVal (k + 1))) := fun he ht => sr he ht hmv
  obtain ⟨t₂, ht₂, hd2⟩ := SrcDefeq.major_congr henv hE hsub hcs hm hS he ht
  have hj : casesMajor iv + 1 < as.length := by
    have := (List.getElem?_eq_some_iff.mp halt).1; omega
  obtain ⟨args, a, hsplit, hlen₂, hm₂, hrest⟩ := SrcDefeq.split_set (.lit (.natVal (k + 1))) hj
  rw [hsplit] at ht₂
  obtain ⟨alt', t₃, halt', ht₃, hred⟩ := casesOnLit_whred henv hsub hcs hnat (by omega) hm₂ ht₂
  have h2 : casesMajor iv + 1 + min (k + 1) 1 = casesMajor iv + 2 := by omega
  rw [h2, hrest _ (by omega), halt, Option.some.injEq] at halt'
  subst halt'
  simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at ht₃
  have hd3 := WHRedS.defeq hE SrcDefeq.nil_ok hred hd2.right
  -- the erasure
  rcases ErasesMR.casesNat_inv hcs hiv hlen (findFix_nil (ζ := ζ) (lps := lps)) her with
    ⟨rfl, hbx⟩ | ⟨mot, d, z, s, d', z', s', nn, rfl, rfl, hd, -, hs⟩
  · exact simM_boxA H sr hsrc hbx
  · have h1 : casesMajor iv = 1 := by rw [casesMajor, hiv.params, hiv.indices]
    rw [h1] at hm halt
    cases hm; cases halt
    obtain ⟨hdd, -, hds⟩ := deps_casesNatT hdeps
    obtain ⟨mb, -, hevm, hnum⟩ := ihm hm₀ ⟨M, hM⟩ hd hdd
    rw [hnum (k + 1) rfl] at hevm
    obtain ⟨vb, hvb, hevs, hnumv⟩ :=
      iha ht₃ ⟨T, hd3.right⟩ (.app hns hs .litVal) (.app hds (deps_enc k))
    exact ⟨vb, hvb, evalS_casesNat_succ H.cases hevm hevs, hnumv⟩

/-- **`Quot.lift`** (`SrcEvalMA.quotLift`) for a λ whose binder is not named `limbs`. -/
theorem simM_quotLiftA (H : MachineEnv E B lps σ lenv) (sr : SubjRedMA E B lps σ)
    (hB0 : BoolDecl σ) (henv : ProgEnv P ζ E B) (hE : EnvWF E)
    (hsub : SubEnv σ.decls P) {c c' : Name} {us us' : List Level} {qv qv' : QuotVal}
    {α r β f h q α' r' a b v A : Lean.Expr} {x : Name} {bi : BinderInfo}
    (hlimbs : binderNameOf x ≠ .named "limbs")
    (hc : findDecl σ.decls c = some (.quotInfo qv)) (hk : qv.kind = .lift)
    (hf : SrcEvalMA σ (SrcConv E B lps) f (.lam x A b bi))
    (hq : SrcEvalMA σ (SrcConv E B lps) q (mkAppN (.const c' us') ([α', r', a] : List Lean.Expr).toArray))
    (hc' : findDecl σ.decls c' = some (.quotInfo qv')) (hk' : qv'.kind = .ctor)
    (hb : SrcEvalMA σ (SrcConv E B lps) (b.instantiate1' a) v)
    (ihf : SimM E B lps σ lenv f (.lam x A b bi))
    (ihq : SimM E B lps σ lenv q (mkAppN (.const c' us') ([α', r', a] : List Lean.Expr).toArray))
    (ihb : SimM E B lps σ lenv (b.instantiate1' a) v) :
    SimM E B lps σ lenv (mkAppN (.const c us) ([α, r, β, f, h, q] : List Lean.Expr).toArray) v := by
  intro t tb he ⟨T, ht⟩ her hdeps
  have hok := SrcDefeq.nil_ok (E := E) (lps := lps)
  have hord := henv.metaOrderOK
  have hev : SrcEvalMA σ (SrcConv E B lps) (mkAppN (.const c us) ([α, r, β, f, h, q] : List Lean.Expr).toArray) v :=
    .quotLift hc hk hf hq hc' hk' hb
  obtain ⟨η, hB⟩ := henv.lookup_quot (SrcDefeq.findDecl_sub hsub hc)
  obtain ⟨η', hB'⟩ := henv.lookup_quot (SrcDefeq.findDecl_sub hsub hc')
  rw [hk] at hB
  rw [hk'] at hB'
  simp only [quotKindOf] at hB hB'
  obtain rfl := henv.quot_head_unique hB hB'
  rcases ErasesMR.quot_inv H hc (by rw [hk]; rfl) (by simp) her with ⟨rfl, hbx⟩ |
    ⟨_, _, _, _, _, _, hk₂, -⟩ |
    ⟨_, _, _, f₁, _, q₁, extra, f', q', extra', -, hl₁, herf, herq, hlex, -, rfl⟩
  · exact simM_boxA H sr hev hbx
  · rw [hk] at hk₂; cases hk₂
  simp only [List.cons_append, List.nil_append, List.cons.injEq] at hl₁
  obtain ⟨-, -, -, rfl, -, rfl, rfl⟩ := hl₁
  obtain rfl : extra' = List.nil := List.eq_nil_of_length_eq_zero (by simpa using hlex.symm)
  have hdeps' : ErasesDepsMR E B σ lenv (.app f' q') := hdeps
  -- the translation of the spine
  obtain ⟨as', hlen, hargs, hsat⟩ := TrM.special_inv hB rfl he
  cases hsat with
  | quotEta _ hlt => simp [quotArity] at hlen hlt; omega
  | @quotLift _ α₀ r₀ β₀ f₀ h₀ q₀ rest _ u w hu =>
  obtain rfl : rest = List.nil := by simpa using hlen
  have hf₀ : TrM E B lps .nil List.nil f f₀ := hargs 3 f f₀ rfl rfl
  have hq₀ : TrM E B lps .nil List.nil q q₀ := hargs 5 q q₀ rfl rfl
  have ht' : E[.nil] ⊢ Metalean.Expr.quotLift η u w α₀ r₀ β₀ f₀ h₀ q₀ : T := ht
  obtain ⟨_, _, _, _, _, _, -, -, -, hfT, -, hqT, -⟩ := ht'.quotLift_prem
  cases hdeps' with
  | app hdf hdq =>
  -- the λ□ values of the head and of the quotient argument
  obtain ⟨vf, hvf, hevf, -⟩ := ihf hf₀ ⟨_, hfT.right⟩ herf hdf
  obtain ⟨vq, hvq, hevq, -⟩ := ihq hq₀ ⟨_, hqT.right⟩ herq hdq
  -- the typed translations of the values: the λ, and `Quot.mk` of the element
  obtain ⟨tl, htl, hdl⟩ := sr hf₀ hfT.right hf
  obtain ⟨tq, htq, hdq'⟩ := sr hq₀ hqT.right hq
  obtain ⟨bs', hlen', hargs', hsat'⟩ := TrM.special_inv hB' rfl htq
  cases hsat' with
  | quotEta _ hlt => simp [quotArity] at hlen' hlt; omega
  | @quotMk _ α₁ r₁ a₀ rest' _ u' hu' =>
  obtain rfl : rest' = List.nil := by simpa using hlen'
  have ha₀ : TrM E B lps .nil List.nil a a₀ := hargs' 2 a a₀ rfl rfl
  have h1 : E[.nil] ⊢ Metalean.Expr.quotLift η u w α₀ r₀ β₀ f₀ h₀ q₀ ≡
      .quotLift η u w α₀ r₀ β₀ tl h₀ (.quotMk η u' α₁ r₁ a₀) : T :=
    DCong.defeq hE not_false (.quotLift .refl .refl .refl (.leaf hdl) .refl (.leaf hdq')) hok
      (DCong.CtxConv.refl hok) ht'
  have h2 := WHRed.quotIota_defeq hE hok h1.right
  obtain ⟨A₀, b₀, rfl, hA₀, hb₀⟩ := SimCases.trM_lam_inv htl
  obtain ⟨X, Y, hl, hta', -⟩ := h2.right.app_inv
  obtain ⟨T₀, -, hb₀T, hπ⟩ := hl.lam_inv
  have htaA : E[.nil] ⊢ a₀ : A₀ := (TypeEq.forallE_inj hE hok hπ).1.conv hta'
  obtain ⟨u₀, hA₀u⟩ := htaA.regular
  obtain ⟨tb', htb', hdb'⟩ := TrM.inst hE hok hord hb₀ ha₀ htaA hb₀T
  -- the element's erasure, which `q'` evaluates to
  have hval : SpecialSpine σ a → ShapeM σ a := fun hs =>
    shape_of_deep H.table (deepM_quotMk_arg H.table hc' hk' (ValueM.deepMA H.table hB0 hq)) hs
  obtain ⟨va, hva, rfl⟩ : ∃ va, ErasesMR E B lps σ .nil List.nil a va ∧ vq = va := by
    rcases ErasesMR.quot_inv H hc' (by rw [hk']; rfl) (by simp) hvq with ⟨rfl, hbx⟩ |
      ⟨_, _, a₁, extra₁, a', extra₁', -, hl₂, ha', hlex₂, -, rfl⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, hk₂, -⟩
    · refine ⟨.box, .box ?_, rfl⟩
      obtain ⟨w₀, hw, hwE⟩ := hbx
      obtain ⟨bs₂, hl₂, hargs₂, hsat₂⟩ := TrM.special_inv hB' rfl hw
      cases hsat₂ with
      | quotEta _ hlt => simp [quotArity] at hl₂ hlt; omega
      | @quotMk _ _ _ a₂ rest₂ _ _ _ =>
        obtain rfl : rest₂ = List.nil := by simpa using hl₂
        exact ⟨a₂, hargs₂ 2 a a₂ rfl rfl, IsErasable.quotMk_inv hE hok hwE⟩
    · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hl₂
      obtain ⟨-, -, rfl, rfl⟩ := hl₂
      obtain rfl : extra₁' = List.nil := List.eq_nil_of_length_eq_zero (by simpa using hlex₂.symm)
      exact ⟨_, ha', rfl⟩
    · rw [hk'] at hk₂; cases hk₂
  generalize hlv : Lean.Expr.lam x A b bi = lv at hvf
  cases hvf with
  | lam hA'' hAt hbody =>
    cases hlv
    obtain ⟨l, hl''⟩ := hAt
    have hAA : E[.nil] ⊢ A₀ ≡ _ : .sort u₀ := SimCases.trM_defeq hE hA₀ hA'' hA₀u hl''
    have hb₀T'' := Defeq.snocConv hAA hb₀T
    have hokA : E[Metalean.Ctx.nil.snoc _] ⊢ ok := .snoc hok ⟨l, hl''⟩
    have htb'' := InstPre.PreTr.recover hord (InstPre.PreTr.ofTrM hb₀) (InstPre.Thin.id _) hokA
      ⟨T₀, by rw [Metalean.Expr.rename_id]; exact hb₀T''⟩
    have hsubst := ErasesMR.instS henv hE hok hsub hval hbody htb'' hb₀T'' hva ha₀
      (Defeq.defeqDF hAA htaA) (closed0M ha₀ hva) fun _ => rfl
    have hdl' := ErasesDepsMR.eval H.resDeps hdf hevf
    cases hdl' with
    | lambda hdb =>
    obtain ⟨res, hres, hevres, hnum⟩ := ihb htb' ⟨_, hdb'.left⟩ hsubst
      (ErasesDepsMR.csubst (ErasesDepsMR.eval H.resDeps hdq hevq) hdb)
    exact ⟨res, hres, .beta hevf (encLit_none_of hlimbs) hevq hevres, hnum⟩
  | box hbx =>
    subst hlv
    obtain ⟨t₁, htr₁, U, ht₁, hU⟩ := hbx
    have hlam : IsErasable E .nil (.lam A₀ b₀) :=
      RelInst.IsErasable.of_defeq (SimCases.trM_defeq hE htr₁ htl ht₁ hl) hU
    obtain ⟨W, hW, hWe⟩ := IsErasable.inst hE htaA (IsErasable.lam_inv hE hok hlam)
    have hEb : IsErasable E .nil tb' :=
      RelInst.IsErasable.of_defeq (Defeq.retype hE hok hdb'.symm hW) hWe
    have hEv := ErasableS.evalMA sr hb ⟨tb', htb', hEb⟩
    refine ⟨.box, .box hEv, .box hevf hevq, fun k hk => ?_⟩
    subst hk
    exact absurd hEv (H.natNE _ (.lit k))
  | ctor | cases | casesReduced | eta | quotMk | quotLift | recLet | recFix | casesNat | natRec =>
    exact absurd hlv (CasesWhred.ne_mkAppN_const fun _ _ h => by cases h)
  | bvar | fvar | letE | app | const | fixVar | constFix | proj | litSmall | litBig | litVal
    | natZero | natSucc | mdata => cases hlv

/-- `Quot.lift` with the case of a `limbs` binder given. -/
theorem simM_quotLift_orA (H : MachineEnv E B lps σ lenv) (sr : SubjRedMA E B lps σ)
    (hB0 : BoolDecl σ) (henv : ProgEnv P ζ E B) (hE : EnvWF E)
    (hsub : SubEnv σ.decls P) {c c' : Name} {us us' : List Level} {qv qv' : QuotVal}
    {α r β f h q α' r' a b v A : Lean.Expr} {x : Name} {bi : BinderInfo}
    (hL : binderNameOf x = .named "limbs" →
      SimM E B lps σ lenv (mkAppN (.const c us) ([α, r, β, f, h, q] : List Lean.Expr).toArray) v)
    (hc : findDecl σ.decls c = some (.quotInfo qv)) (hk : qv.kind = .lift)
    (hf : SrcEvalMA σ (SrcConv E B lps) f (.lam x A b bi))
    (hq : SrcEvalMA σ (SrcConv E B lps) q (mkAppN (.const c' us') ([α', r', a] : List Lean.Expr).toArray))
    (hc' : findDecl σ.decls c' = some (.quotInfo qv')) (hk' : qv'.kind = .ctor)
    (hb : SrcEvalMA σ (SrcConv E B lps) (b.instantiate1' a) v)
    (ihf : SimM E B lps σ lenv f (.lam x A b bi))
    (ihq : SimM E B lps σ lenv q (mkAppN (.const c' us') ([α', r', a] : List Lean.Expr).toArray))
    (ihb : SimM E B lps σ lenv (b.instantiate1' a) v) :
    SimM E B lps σ lenv (mkAppN (.const c us) ([α, r, β, f, h, q] : List Lean.Expr).toArray) v := by
  by_cases hl : binderNameOf x = .named "limbs"
  · exact hL hl
  · exact simM_quotLiftA H sr hB0 henv hE hsub hl hc hk hf hq hc' hk' hb ihf ihq ihb

/-- **`appCong` at a partial table spine** (`SrcEvalMA.appCong`). -/
theorem simM_appCongPartialA (H : MachineEnv E B lps σ lenv) (sr : SubjRedMA E B lps σ)
    (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P)
    {f a f' a' : Lean.Expr} (hns : ¬ ShortSpine σ (.app f a)) (hnk : ¬ KernelFull (.app f' a'))
    (hf : SrcEvalMA σ (SrcConv E B lps) f f') (hnb : ¬ BlocksCong σ f')
    (ha : SrcEvalMA σ (SrcConv E B lps) a a')
    {c : Name} {us : List Level} {op : NatOp} (hfn : f'.getAppFn = .const c us)
    (hk : kernelOp? c = some op) (hpart : f'.getAppNumArgs + 1 < op.ar)
    (ihf : SimM E B lps σ lenv f f') (iha : SimM E B lps σ lenv a a') :
    SimM E B lps σ lenv (.app f a) (.app f' a') := by
  have hsat : ∀ {ι : Metalean.IndSig} (η : Metalean.Head ζ (.inductive ι)) (s : Fin ι.nsorts)
      {us : List Level} {as₁ as₂ : List (Metalean.Expr ζ lps.length 0)}
      {t₁ t T : Metalean.Expr ζ lps.length 0},
      SatTr E lps (.ind η s) us as₁ t₁ → SatTr E lps (.ind η s) us (as₁ ++ as₂) t →
      E[.nil] ⊢ t : T → ∃ T₁, E[.nil] ⊢ t₁ : T₁ :=
    fun η s _ _ _ _ _ _ h₁ h ht => SatTr.typed (b := .ind η s) hE SrcDefeq.nil_ok
      (fun _ _ _ _ h => nomatch h) (fun _ _ _ h => nomatch h) h₁ h ht
  have hsatq : ∀ (η : Metalean.Head ζ .quot) {us : List Level}
      {as₁ as₂ : List (Metalean.Expr ζ lps.length 0)} {t₁ t T : Metalean.Expr ζ lps.length 0},
      SatTr E lps (.quot η .type) us as₁ t₁ → SatTr E lps (.quot η .type) us (as₁ ++ as₂) t →
      E[.nil] ⊢ t : T → ∃ T₁, E[.nil] ⊢ t₁ : T₁ :=
    fun η _ _ _ _ _ _ h₁ h ht => SatTr.typed (b := .quot η .type) hE SrcDefeq.nil_ok
      (fun _ _ _ _ h => nomatch h) (fun _ _ _ h => nomatch h) h₁ h ht
  intro t tb he ⟨T, ht⟩ her hdeps
  have hok := SrcDefeq.nil_ok (E := E) (lps := lps)
  have hev : SrcEvalMA σ (SrcConv E B lps) (.app f a) (.app f' a') := .appCong hns hnk hf hnb ha
  have hnc : ∀ c us cv, f.getAppFn = .const c us → findDecl σ.decls c ≠ some (.ctorInfo cv) := by
    intro c us cv hfn hc
    obtain ⟨bs, rfl⟩ := eq_mkAppN_of_getAppFn hfn
    obtain ⟨ι, η, s, k, o, hB', -⟩ := henv.lookup_ctor (SrcDefeq.findDecl_sub hsub hc)
    exact hnb (ctor_spine_blocksA H henv hsub hf rfl hB' (SrcDefeq.spine_cond hns))
  obtain ⟨f₀, a₀, hf₀, ha₀, ⟨F, hF⟩, ⟨A₁, hA₁⟩⟩ : ∃ f₀ a₀, TrM E B lps .nil List.nil f f₀ ∧
      TrM E B lps .nil List.nil a a₀ ∧ (∃ F, E[.nil] ⊢ f₀ : F) ∧ ∃ A, E[.nil] ⊢ a₀ : A := by
    by_cases hsp : SpecialHead B f
    · obtain ⟨c, us, bb, hfn, hbb, hs⟩ := hsp
      obtain ⟨bs, rfl⟩ := eq_mkAppN_of_getAppFn hfn
      cases bb with
      | const η => cases hs
      | ctor η s k o =>
        exact absurd (ctor_spine_blocksA H henv hsub hf rfl hbb (SrcDefeq.spine_cond hns)) hnb
      | recr η s os =>
        obtain ⟨f₀, a₀, hf₀, ha₀, -, hF, hA⟩ := rec_app_trMA H henv hsub hbb hf hns he ht
        exact ⟨f₀, a₀, hf₀, ha₀, hF, hA⟩
      | ind η s =>
        have hB := hbb
        rw [← SrcDefeq.mkAppN_snoc] at he
        obtain ⟨as', hlen, hargs, hsat'⟩ := TrM.special_inv hB rfl he
        obtain ⟨bs', a₀, rfl⟩ : ∃ bs' a₀, as' = bs' ++ [a₀] := by
          rcases SimCases.eq_nil_or_snoc as' with rfl | h
          · simp at hlen
          · exact h
        simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at hlen
        obtain ⟨hargs', ha₀⟩ := SimCases.forall_snoc hlen hargs
        obtain ⟨t₁, hsat₁⟩ := SimCases.satTr_ind_init hsat'
        obtain ⟨T₁, ht₁⟩ := hsat η s hsat₁ hsat' ht
        exact ⟨t₁, a₀, .special hB rfl hlen hargs' hsat₁, ha₀, ⟨T₁, ht₁⟩,
          SrcDefeq.satTr_ind_typed hsat' ht a₀ (by simp)⟩
      | quot η k =>
        cases hk : k with
        | type =>
          subst hk
          have hB := hbb
          rw [← SrcDefeq.mkAppN_snoc] at he
          obtain ⟨as', hlen, hargs, hsat'⟩ := TrM.special_inv hB rfl he
          obtain ⟨bs', a₀, rfl⟩ : ∃ bs' a₀, as' = bs' ++ [a₀] := by
            rcases SimCases.eq_nil_or_snoc as' with rfl | h
            · simp at hlen
            · exact h
          simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at hlen
          obtain ⟨hargs', ha₀⟩ := SimCases.forall_snoc hlen hargs
          obtain ⟨t₁, hsat₁⟩ := SimCases.satTr_quotType_init hsat'
          obtain ⟨T₁, ht₁⟩ := hsatq η hsat₁ hsat' ht
          exact ⟨t₁, a₀, .special hB rfl hlen hargs' hsat₁, ha₀, ⟨T₁, ht₁⟩,
            SrcDefeq.satTr_quotType_typed hsat' ht a₀ (by simp)⟩
        | _ =>
          subst hk
          obtain ⟨f₀, a₀, hf₀, ha₀, -, hF, hA⟩ :=
            quot_app_trMA H henv hsub hbb (by decide) hf hns he ht
          exact ⟨f₀, a₀, hf₀, ha₀, hF, hA⟩
    · obtain ⟨f₀, a₀, hf₀, ha₀, -, hF, hA⟩ := TrM.wf_app hE hok hsp he ht
      exact ⟨f₀, a₀, hf₀, ha₀, hF, hA⟩
  rcases app_invM H hns hnc her with
    ⟨rfl, hbx⟩ | ⟨tf, ta, rfl, herf, hera⟩
  · exact simM_boxA H sr hev hbx
  cases hdeps with
  | app hdf hda =>
  obtain ⟨vf, hvf, hevf, -⟩ := ihf hf₀ ⟨F, hF⟩ herf hdf
  obtain ⟨va, hva, heva, -⟩ := iha ha₀ ⟨A₁, hA₁⟩ hera hda
  obtain ⟨xs, rfl⟩ := eq_mkAppN_of_getAppFn hfn
  have hlt : xs.length + 1 < op.ar := by
    rwa [SrcDefeq.getAppNumArgs_mkAppN_const] at hpart
  obtain ⟨xs', rfl, hl'⟩ := erasesM_tableSpine H hk xs hvf (by omega)
  have hdvf := ErasesDepsMR.eval H.resDeps hdf hevf
  have hax := deps_table_ax H hk (ErasesDepsMR.mkApps_iff.1 hdvf).1
  obtain ⟨hm, hname⟩ := kernelOp?_spec hk
  have hR := rNatS_kernelOp op hm
  rw [hname] at hR
  refine ⟨mkApps (.const (toKername c)) (xs' ++ [va]), ?_, ?_, fun k hk => by cases hk⟩
  · rw [RecEval.mkApps_snoc]
    exact .app (not_specialSpine_table H hk (SrcDefeq.getAppFn_mkAppN_const _ _ _)) hvf hva
  · exact .axPartial hevf hax hR (by omega) heva

/-- `SrcEvalMA.kernelOp` at the two arities of the kernel table. -/
theorem simM_kernelOpA (H : MachineEnv E B lps σ lenv) (sr : SubjRedMA E B lps σ) (hE : EnvWF E)
    (hB : BoolDecl σ) {c : Name} {us : List Level} {op : NatOp} {as : List Lean.Expr}
    {xs : List Nat} {v : Lean.Expr} (hk : kernelOp? c = some op) (hlen : as.length = op.ar)
    (hlen' : as.length = xs.length)
    (hargs : ∀ (i : Nat) a x, as[i]? = some a → xs[i]? = some x →
      SrcEvalMA σ (SrcConv E B lps) a (.lit (.natVal x)))
    (hres : resExprA σ c us xs (op.f xs) = some v)
    (ih : ∀ (i : Nat) a x, as[i]? = some a → xs[i]? = some x →
      SimM E B lps σ lenv a (.lit (.natVal x))) :
    SimM E B lps σ lenv (mkAppN (.const c us) as.toArray) v := by
  have hev : SrcEvalMA σ (SrcConv E B lps) (mkAppN (.const c us) as.toArray) v :=
    .kernelOp hk hlen hlen' hargs hres
  obtain ⟨hm, -⟩ := kernelOp?_spec hk
  rcases kernelOps_ar op hm with har | har
  · obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp (hlen.trans har)
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp (hlen'.symm.trans (hlen.trans har))
    have e1 : mkAppN (Lean.Expr.const c us) ([a] : List Lean.Expr).toArray =
        .app (.const c us) a := rfl
    rw [e1] at hev ⊢
    exact @simM_kernelOp1A _ _ _ _ _ _ H sr hE hB _ _ _ _ _ _ hk har hev hres (ih 0 a x rfl rfl)
  · obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp (hlen.trans har)
    obtain ⟨x, y, rfl⟩ := List.length_eq_two.mp (hlen'.symm.trans (hlen.trans har))
    have e1 : mkAppN (Lean.Expr.const c us) ([a, b] : List Lean.Expr).toArray =
        .app (.app (.const c us) a) b := rfl
    rw [e1] at hev ⊢
    exact @simM_kernelOp2A _ _ _ _ _ _ H sr hE hB _ _ _ _ _ _ _ _ hk har hev hres (ih 0 a x rfl rfl)
      (ih 1 b y rfl rfl)

end EraseProof.MachineMR
