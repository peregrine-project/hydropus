import NaturalModel.Struct3.EmitRec

open Metalean.OldSet

set_option autoImplicit false

/-!
# The structural meta-theorem with an α-equivalence check in place of a run of `erS`

`vdecide_struct_alpha`: as `Emitted.vdecide_struct_emitted`, with the bridge `EmitSim` replaced by
`an tb = an (erS Ep (pfL E) .nil t)`: the emitted main term and the erasure `erS` are equal up to
binder names, a syntactic check. The run of `erS`'s program is not needed: the fundamental
theorem gives a value of `erS`'s program (total correctness), binder names do not change runs
(`an_eval`), and λ□ evaluation is deterministic, so the run of `tb` to a constructor without
arguments is a run of `erS`'s program to it.

The instance: the `NVL` programs with `Nat`'s recursor erased by the shipped encoding (`EpLE`,
`asmLE`, `Asm.snocE`). `alpha_tEk`: for every literal `k`, the term the eraser emits (`eLk k`)
and `erS EpLE (pfL EN) .nil (tEk k)` are equal up to binder names. `vdecide_nvl_alpha`: a run
of `eLk k` to `B.t` gives `⟦tEk k⟧ = ⟦B.t⟧`.
-/

namespace NaturalModel.Struct3.EmitAlpha

open Metalean Metalean.StructSemantics EraseProof
open NaturalModel.SetModel.Real (RParams ErParams Final Ev)
open NaturalModel.Struct3 (erS pfL pfL_ok InFrag Uses ProofOracle real_fundamentalX canonPf
  canonPf_ok uses_agree erS_agree)
open NaturalModel.Struct3.BlockKB (MR SR)
open NaturalModel.Struct3.SK.GP
open NaturalModel.Struct3.Multi

universe u

theorem an_eq_ctor_nil {w : LBTerm} {i : InductiveId} {c : Nat}
    (h : Anon.an w = .construct i c List.nil) : w = .construct i c List.nil := by
  cases w with
  | construct i' c' args =>
    cases args with
    | nil => simpa [Anon.an, Anon.anL] using h
    | cons a l => simp [Anon.an, Anon.anL] at h
  | box => simp [Anon.an] at h
  | bvar => simp [Anon.an] at h
  | fvar => simp [Anon.an] at h
  | lambda => simp [Anon.an] at h
  | letIn => simp [Anon.an] at h
  | app => simp [Anon.an] at h
  | const => simp [Anon.an] at h
  | case => simp [Anon.an] at h
  | proj => simp [Anon.an] at h
  | fix => simp [Anon.an] at h
  | prim => simp [Anon.an] at h

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)
variable {ρ : RParams}

/-- **A term α-equivalent to the erasure `erS`**: a run of `tb` to a constructor without arguments,
with `an tb = an (erS Ep (pfL E) .nil t)`, determines the denotation of `t` (`vdecide_asm`
without a run of `erS`'s program). -/
theorem vdecide_alpha {L : List (GBlk ρ)} (hL : LOK L) (hB : BEnv ρ) {ζ : Sigs}
    {E : Env ζ} {H : HeadSem ζ (MR hm hi ρ)} {Ep : ErParams ζ} (hA : Asm hm hi L E H Ep)
    (A : Allow ζ) {tb : LBTerm}
    {t tB ttrue : Expr ζ 0 0} (hty : E[.nil] ⊢ t : tB) (hfr : InFrag t)
    (hu : Uses (pfL E) A Ctx.nil t) {i : InductiveId} {c : Nat}
    (hfo : ∀ o, (SR hm hi ρ).RelO ((MR hm hi ρ).decode (den E (MR hm hi ρ) H ν0 Ctx.nil tB Fin.elim0))
      o (.construct i c List.nil) → o = den E (MR hm hi ρ) H ν0 Ctx.nil ttrue Fin.elim0)
    (halpha : Anon.an tb = Anon.an (erS Ep (pfL E) Ctx.nil t))
    (hev : Ev ρ tb (.construct i c List.nil)) :
    den E (MR hm hi ρ) H ν0 Ctx.nil t Fin.elim0 = den E (MR hm hi ρ) H ν0 Ctx.nil ttrue Fin.elim0 := by
  have h := hA.inv hm hi hL hB
  have hE := h.1
  have HS := headSound_of_ok h.1 (h.2.1.ok h.1) ν0
  have OC := openCasesX_asm hm hi hL hB hA A
  have hu' := (uses_agree hE (pfL_ok hE) (canonPf_ok hE) A t .nil hty hfr).1 hu
  have C := ((real_fundamentalX hE HS (canonPf_ok hE) h.2.2.1 OC hty) .nil).1 hu' Fin.elim0
    List.nil rfl
  obtain ⟨w, hw⟩ := C.1
  have hw' : Ev ρ (erS Ep (pfL E) Ctx.nil t) w := by
    rw [erS_agree hE (pfL_ok hE) (canonPf_ok hE) Ep t .nil hty hfr]
    exact hw
  have hfl : ρ.fl.with_constructor_as_block = false := by rw [hB.fl]; rfl
  have a1 := Anon.an_eval hfl (hB.plain.ev ▸ hw')
  have a2 := Anon.an_eval hfl (hB.plain.ev ▸ hev)
  rw [halpha] at a2
  have e := Test.LBEval.deterministic a1 a2
  have hwv : w = .construct i c List.nil := an_eq_ctor_nil (by rw [e]; rfl)
  subst hwv
  exact vdecide_asm hm hi hL hB hA A (pfL_ok hE) hty hfr hu hfo hw'

/-- **The meta-theorem about the program the shipped erasure emits, with an α-equivalence check**:
as `vdecide_struct_emitted`, with `halpha : an tb = an (erS Ep (pfL E) .nil t)` in place of the
bridge `EmitSim`, for a result `construct i c []`. -/
theorem vdecide_struct_alpha {L : List (GBlk ρ)} (hL : LOK L) (hB : BEnv ρ) {ζ : Sigs}
    {E : Env ζ} {H : HeadSem ζ (MR hm hi ρ)} {Ep : ErParams ζ} (hA : Asm hm hi L E H Ep)
    (A : Allow ζ) {view : Erasure.EnvView} {cfg : Erasure.ErasureConfig} {e : Lean.Expr}
    {p : Program} {inl : List Kername} (_hrun : Erasure.eraseEntry view cfg e = pure (p, inl))
    {lenv : GlobalDeclarations} {tb : LBTerm} (_hp : p = .untyped lenv (some tb))
    (_hρ : ρ.lenv = lenv)
    {t tB ttrue : Expr ζ 0 0} (hty : E[.nil] ⊢ t : tB) (hfr : InFrag t)
    (hu : Uses (pfL E) A Ctx.nil t) {i : InductiveId} {c : Nat}
    (hfo : ∀ o, (SR hm hi ρ).RelO ((MR hm hi ρ).decode (den E (MR hm hi ρ) H ν0 Ctx.nil tB Fin.elim0))
      o (.construct i c List.nil) → o = den E (MR hm hi ρ) H ν0 Ctx.nil ttrue Fin.elim0)
    (halpha : Anon.an tb = Anon.an (erS Ep (pfL E) Ctx.nil t))
    (hev : Ev ρ tb (.construct i c List.nil)) :
    den E (MR hm hi ρ) H ν0 Ctx.nil t Fin.elim0 = den E (MR hm hi ρ) H ν0 Ctx.nil ttrue Fin.elim0 :=
  vdecide_alpha hm hi hL hB hA A hty hfr hu hfo halpha hev

/-! ## Blocks with parameters -/

theorem ap_an_eq_ctor_nil (np : Kername → Nat) {w : LBTerm} {i : InductiveId} {c : Nat}
    (h : Anon.an (ParBox.ap np w) = .construct i c List.nil) : w = .construct i c List.nil := by
  cases w with
  | construct i' c' args =>
    simp only [ParBox.ap, Anon.an_mkApps] at h
    obtain ⟨-, h2⟩ := NaturalModel.SetModel.Real.mkApps_eq_of_notApp
      (t := .construct i c List.nil) (fun _ _ e => LBTerm.noConfusion e) _ _ h
    simp only [Anon.an, LBTerm.construct.injEq] at h2
    obtain ⟨rfl, rfl, h3⟩ := h2
    cases args with
    | nil => rfl
    | cons a l => simp [ParBox.apL, Anon.anL] at h3
  | box => simp [ParBox.ap, Anon.an] at h
  | bvar => simp [ParBox.ap, Anon.an] at h
  | fvar => simp [ParBox.ap, Anon.an] at h
  | lambda => simp [ParBox.ap, Anon.an] at h
  | letIn => simp [ParBox.ap, Anon.an] at h
  | app => simp [ParBox.ap, Anon.an] at h
  | const => simp [ParBox.ap, Anon.an] at h
  | case p => obtain ⟨_, _⟩ := p; simp [ParBox.ap, Anon.an] at h
  | proj => simp [ParBox.ap, Anon.an] at h
  | fix => simp [ParBox.ap, Anon.an] at h
  | prim => simp [ParBox.ap, Anon.an] at h

/-- **The α-check for blocks with parameters**: the meta-theorem over `ρ` (its λ□ declarations without
parameters), the emitted program over `ρE`, whose declarations are those of `ρ` with `np kn`
parameters added to the block `kn` (`mapLenv np`, the form the eraser declares); the check is
`an tb = an (ap np (erS Ep (pfL E) .nil t))` (constructors applied to the parameters as boxes,
`case` over the parameters). -/
theorem vdecide_alpha_par {L : List (GBlk ρ)} (hL : LOK L) (hB : BEnv ρ) {ζ : Sigs}
    {E : Env ζ} {H : HeadSem ζ (MR hm hi ρ)} {Ep : ErParams ζ} (hA : Asm hm hi L E H Ep)
    (A : Allow ζ) (np : Kername → Nat) {ρE : RParams} (hfl : ρE.fl = ρ.fl)
    (hlenv : ρE.lenv = ParBox.mapLenv np ρ.lenv) {tb : LBTerm}
    {t tB ttrue : Expr ζ 0 0} (hty : E[.nil] ⊢ t : tB) (hfr : InFrag t)
    (hu : Uses (pfL E) A Ctx.nil t) {i : InductiveId} {c : Nat}
    (hfo : ∀ o, (SR hm hi ρ).RelO ((MR hm hi ρ).decode (den E (MR hm hi ρ) H ν0 Ctx.nil tB Fin.elim0))
      o (.construct i c List.nil) → o = den E (MR hm hi ρ) H ν0 Ctx.nil ttrue Fin.elim0)
    (halpha : Anon.an tb = Anon.an (ParBox.ap np (erS Ep (pfL E) Ctx.nil t)))
    (hev : Ev ρE tb (.construct i c List.nil))
    (hplE : NaturalModel.SetModel.Real.Plain ρE := by plain) :
    den E (MR hm hi ρ) H ν0 Ctx.nil t Fin.elim0 = den E (MR hm hi ρ) H ν0 Ctx.nil ttrue Fin.elim0 := by
  have h := hA.inv hm hi hL hB
  have hE := h.1
  have HS := headSound_of_ok h.1 (h.2.1.ok h.1) ν0
  have OC := openCasesX_asm hm hi hL hB hA A
  have hu' := (uses_agree hE (pfL_ok hE) (canonPf_ok hE) A t .nil hty hfr).1 hu
  have C := ((real_fundamentalX hE HS (canonPf_ok hE) h.2.2.1 OC hty) .nil).1 hu' Fin.elim0
    List.nil rfl
  obtain ⟨w, hw⟩ := C.1
  have hw' : Ev ρ (erS Ep (pfL E) Ctx.nil t) w := by
    rw [erS_agree hE (pfL_ok hE) (canonPf_ok hE) Ep t .nil hty hfr]
    exact hw
  have hfb : ρ.fl.with_constructor_as_block = false := by rw [hB.fl]; rfl
  have a1 := Anon.an_eval hfb (ParBox.ap_eval (np := np) hfb (hB.plain.ev ▸ hw'))
  have hev' : LBEval ρ.fl (ParBox.mapLenv np ρ.lenv) tb (.construct i c List.nil) := by
    have := hev
    rw [hplE.ev, hfl, hlenv] at this
    exact this
  have a2 := Anon.an_eval hfb hev'
  rw [halpha] at a2
  have e := Test.LBEval.deterministic a1 a2
  have hwv : w = .construct i c List.nil := ap_an_eq_ctor_nil np (by rw [e]; rfl)
  subst hwv
  exact vdecide_asm hm hi hL hB hA A (pfL_ok hE) hty hfr hu hfo hw'

/-! ## The `NVL(k)` programs with the shipped eraser's recursor encoding -/

section nvl

open NaturalModel.Struct3 (erSS_eq boxIf_of_not)
open NaturalModel.Struct3.LitStruct
open NaturalModel.Struct3.EmitNVL (ρL gNL bNL LL lokL bEnvL HL HL1 Ep0 natL_eq HSL)
open NaturalModel.Struct3.NatRecEnc (eLk tEk pfL_tEk hlevN tEk_typed tEk_frag AN)
open EraseProof.Test.NVL (EN ζN ηNN ηBN mvN minsE minSL natL wfN iidN fixL memberN nBlock
  nBlock_wf)
open NaturalModel.Struct3.SK.GRI (fl1 law1)
open EraseProof.Test.NV1 (iidB mT)
open NaturalModel.Struct3.SK.NS (wfBN hbBN)

/-- The minor premises' names, the constructors' field names and the minors of `Nat.rec`, as
`recShape` reads them (`Test/NVLRun.lean`'s `minorsN`). -/
def cnN : Fin 2 → Lean.Name := ![`zero, `succ]
def fnN : Fin 2 → List Lean.Name := ![List.nil, `n :: List.nil]
def misN : Fin 2 → Erasure.RecMinor :=
  ![⟨`zero, List.nil, List.nil⟩, ⟨`succ, `n :: List.nil, ⟨0, 0, List.nil⟩ :: List.nil⟩]

theorem memG_eq : RecEncGen.memG `Nat `t iidN (fun _ => 0) (fun c => c.val) cnN fnN = memberN := rfl

/-- **The erasure `erS` with the eraser's recursor encoding for `Nat`.** -/
abbrev EpLE : ErParams ζN :=
  EmitRec.EpSnocE (EpSnocB Ep0) iidN (fun _ => 0) (fun c => c.val) (fun _ c => c) `Nat `t cnN fnN
    misN

theorem hfnN : ∀ c, (fnN c).length = (fun _ => 0) c + (fun (c : Fin 2) => c.val) c := by
  intro c; fin_cases c <;> rfl

theorem asmLE : Asm hm hi LL EN (HL hm hi) EpLE := by
  have a1 : Asm hm hi LL EraseProof.Test.NV1.E1 (HL1 hm hi) (EpSnocB Ep0) :=
    (Asm.nil Ep0).snocB hm hi (closed_nil Ep0)
  exact EmitRec.Asm.snocE hm hi bNL (by simp [LL]) (fun _ _ => rfl) a1
    (EpSnocB_closed (closed_nil Ep0)) eN nBlock rfl (nBlock_wf _) (fun _ => 0)
    (castI_level eN nBlock (fun _ => rfl)) (law1 2) (fun _ c => c) (fun _ _ => rfl) `Nat `t cnN fnN
    hfnN misN

theorem erS_minsEE : (List.flatten (List.ofFn fun s => List.ofFn fun c =>
    erS EpLE (pfL EN) Ctx.nil (minsE s c))) =
      LBTerm.construct iidB 1 List.nil :: LBTerm.lambda .anon (.lambda .anon (.bvar 0)) :: List.nil := by
  have f0 : InFrag (minsE 0 0) := ⟨fun f => f.elim0, fun f => f.elim0⟩
  have f1 : InFrag (minsE 0 1) := trivial
  have h0 : erS EpLE (pfL EN) Ctx.nil (minsE 0 0) = .construct iidB 1 List.nil := by
    rw [← erSS_eq EpLE (pfL EN) _ .nil f0]; rfl
  have h1 : erS EpLE (pfL EN) Ctx.nil (minsE 0 1) = .lambda .anon (.lambda .anon (.bvar 0)) := by
    rw [← erSS_eq EpLE (pfL EN) _ .nil f1]; rfl
  simp only [List.ofFn_succ, List.ofFn_zero, Fin.isValue]
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
  show [erS EpLE (pfL EN) Ctx.nil (minsE 0 0), erS EpLE (pfL EN) Ctx.nil (minsE 0 1)] = _
  rw [h0, h1]

/-- The erasure of the `NVL` program at literal `k` under `EpLE`: the eraser's encoding at the erased minors and the
numeral. -/
theorem erS_tEkE (k : Nat) : erS EpLE (pfL EN) Ctx.nil (tEk k) =
    EmitRec.recEncE iidN (fun _ => 0) (fun c => c.val) `Nat `t cnN fnN misN
      (LBTerm.construct iidB 1 List.nil :: LBTerm.lambda .anon (.lambda .anon (.bvar 0)) :: List.nil)
      (numX iidN k) := by
  rw [tEk, NaturalModel.Struct3.erS]
  change NaturalModel.Struct3.boxIf (pfL EN) Ctx.nil (tEk k) _ = _
  rw [boxIf_of_not (pfL_tEk k), erS_minsEE,
    erS_natLitM (Ep := EpLE) (iid := iidN) (fun _ _ _ => rfl) Ctx.nil
      (fun k => pf_natLitM (pfL_ok wfN) hlevN .nil k)]
  rfl

/-- **The term the eraser emits for the `NVL` program at literal `k` and the erasure under `EpLE` are equal up to
binder names**, for every literal `k`. -/
theorem alpha_tEk (k : Nat) : Anon.an (eLk k) = Anon.an (erS EpLE (pfL EN) Ctx.nil (tEk k)) := by
  rw [erS_tEkE]
  unfold EmitRec.recEncE
  simp only [List.length_cons, List.length_nil, ↓reduceIte]
  rw [TargetLift.lbLift_closedn 2 (numX iidN k) 0 (numX_closed iidN k 0), memG_eq]
  unfold eLk
  rw [natL_eq]
  rfl

/-- **The meta-theorem for the `NVL` program at literal `k` with the eraser's recursor encoding**: a run of the
term the eraser emits (`eLk k`) to `B.t` gives `⟦tEk k⟧ = ⟦B.t⟧`, for every literal `k`; the
bridge is `alpha_tEk` (no run of `erS`'s program, no simulation lemma). -/
theorem vdecide_nvl_alpha (k : Nat) (hev : Ev ρL (eLk k) (.construct iidB 1 List.nil)) :
    den EN (MR hm hi ρL) (HL hm hi) ν0 Ctx.nil (tEk k) Fin.elim0 =
      den EN (MR hm hi ρL) (HL hm hi) ν0 Ctx.nil (mT ηBN) Fin.elim0 :=
  vdecide_alpha hm hi lokL bEnvL (asmLE hm hi) AN (tEk_typed k) (tEk_frag k)
    (ListProp.uses_all _ AN (fun _ => trivial) (fun _ => trivial) (fun _ => trivial) (fun _ => trivial) _ _)
    (NaturalModel.Struct3.SK.BSK.hfo_BK hm hi ρL wfBN (HSL hm hi) hbBN
      (wL_B hm hi lokL _ _) (fun _ _ _ _ _ _ => rfl))
    (alpha_tEk k) hev

/-- **The `NVL` program (`k = 2`) with every hypothesis of `vdecide_struct_alpha` discharged**: the run of
the eraser (`hrun`, kernel), its program `p0` over `ρL`'s declarations, the α-equivalence
(`alpha_tEk 2`), the run of the emitted main term (`eL_eval`, kernel). -/
theorem vdecide_nvl_alpha_emitted :
    den EN (MR hm hi ρL) (HL hm hi) ν0 Ctx.nil (tEk 2) Fin.elim0 =
      den EN (MR hm hi ρL) (HL hm hi) ν0 Ctx.nil (mT ηBN) Fin.elim0 :=
  vdecide_struct_alpha hm hi lokL bEnvL (asmLE hm hi) AN EraseProof.Test.NVL.hrun
    NaturalModel.Struct3.EmitNVL.p0_eq rfl (tEk_typed 2) (tEk_frag 2)
    (ListProp.uses_all _ AN (fun _ => trivial) (fun _ => trivial) (fun _ => trivial) (fun _ => trivial) _ _)
    (NaturalModel.Struct3.SK.BSK.hfo_BK hm hi ρL wfBN (HSL hm hi) hbBN
      (wL_B hm hi lokL _ _) (fun _ _ _ _ _ _ => rfl))
    (alpha_tEk 2) NaturalModel.Struct3.EmitNVL.eL_eval

/-- `vdecide_nvl_alpha_emitted` in the tower of Metalean's inaccessibles: no hypothesis left. -/
theorem vdecide_nvl_alpha_emitted_metalean :
    den EN (MR Cardinal.inaccessible_strictMono.{u} Cardinal.inaccessible_isInaccessible ρL)
        (HL Cardinal.inaccessible_strictMono Cardinal.inaccessible_isInaccessible) ν0 Ctx.nil (tEk 2)
        Fin.elim0 =
      den EN (MR Cardinal.inaccessible_strictMono Cardinal.inaccessible_isInaccessible ρL)
        (HL Cardinal.inaccessible_strictMono Cardinal.inaccessible_isInaccessible) ν0 Ctx.nil
        (mT ηBN) Fin.elim0 :=
  vdecide_nvl_alpha_emitted Cardinal.inaccessible_strictMono Cardinal.inaccessible_isInaccessible

end nvl

end NaturalModel.Struct3.EmitAlpha
