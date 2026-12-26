import EraseProof.Machine.Iface2.NatRecZero
import EraseProof.Machine.Rec.MR.Core

/-!
# The recursor of `Nat` at a successor: the simulation, from two typings

`simM_recIotaNat_succ`: the case `SrcEvalMA.recIota` at the recursor of `Nat` whose major premise
evaluates to the literal `m + 1`, over the pass's relations `ErasesMR`, `ErasesDepsMR`, given

* `AppArgsM` (values applied to an erased head),
* a typing of the recursive call `Nat.rec mo zv sv m` at the minors' values (`hIHty`), and
* a typing of the successor minor's value applied to `m` and to the recursive call's value
  (`hAppTy`).

The two typings come from Metalean's ι at the constructor form of the literal major
(`natSucc_typed`, `Iface2/NatRecSuccTyped.lean`), and `AppArgsM` holds by `appArgsM_holds`. The λ□ side is
`evalS_natRecMR_succ`, the recursive call goes through the λ□ constant `Nat.rec`
(`Rec.evalS_natRecF_of_const`).

Counterpart: MetaRocq's `eval_iota` (`MR E/EWcbvEval.v`) at a constructor with one recursive field;
none for the `.machine` encoding of `Nat`.
-/

open Lean Erasure EraseProof AsmNat
open LcnfProof.PassB.N
open Pipeline.Spec
open Metalean (Defeq EnvWF TypeEq WHRed WHRedS)
open TargetSubst TargetLift RecEval RecFix SimRec

namespace EraseProof.MachineMR.Rec
open EraseProof.Machine
open EraseProof.Machine.Rec hiding atom_evalS deps_letChainM deps_letChainM_intro deps_recBodyM
  simM_recIotaM ArgOKM AppArgsM rec_coreM

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
  {σ : EvalEnv} {lps : List Name} {lenv : GlobalDeclarations}

/-- A literal is a value of `SrcEvalMA`. -/
theorem resMA_natLit {C : Lean.Expr → Lean.Expr → Prop} (k : Nat) :
    ResMA σ C (.lit (.natVal k)) :=
  .mk .lit fixedMA_lit (not_kernelFull_of_head fun _ _ h => by cases h)
    (fun _ _ _ _ _ hx => absurd hx (CasesWhred.ne_mkAppN_const fun _ _ h => by cases h))

/-- An encoding evaluates to itself. -/
theorem enc_evalS_self (k : Nat) : LBEvalS RNatS defaultFlags lenv (enc k) (enc k) := by
  simp only [AsmNat.enc]
  split
  · exact .prim
  · exact .atom rfl

/-- **`recIotaNat` at a major `m + 1`** over the pass's relations, from `AppArgsM` and the typings
of the recursive call and of the successor minor's application: `Nat.rec mo z s maj` with
`maj ⇓ m + 1` evaluates as the successor minor's value applied to `m` and to the value `w` of
`Nat.rec mo zv sv m`. -/
theorem simM_recIotaNat_succ (H : MachineEnv E B lps σ lenv) (sr : SubjRedMA E B lps σ)
    (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P) (hB : BoolDecl σ)
    (hTab : TableOK σ) (hAA : AppArgsM E B lps σ lenv)
    {c : Name} {rv : RecursorVal} {iv : InductiveVal} {cvs : List ConstructorVal}
    {motives : List (List Name)} {minors : List RecMinor} {maj mk w : Lean.Expr} {m : Nat}
    {us : List Level} {v : Lean.Expr} {ps ms mins mvs : List Lean.Expr}
    (hcr : findDecl σ.decls c = some (.recInfo rv)) (hall : rv.all = [``Nat])
    (hcT : c = mkRecName ``Nat)
    (hblk : σ.recBlock? rv = some ([iv], cvs)) (hni : rv.numIndices = 0)
    (hshape : recShape rv.numParams rv.numMotives rv.type (cvs.map (·.numFields)) =
      some (motives, minors))
    (hps : ps.length = rv.numParams) (hms : ms.length = rv.numMotives)
    (hmins : mins.length = rv.numMinors) (hlm : mins.length = mvs.length)
    (hmv : ∀ (i : Nat) m mv, mins[i]? = some m → mvs[i]? = some mv →
      SrcEvalMA σ (SrcConv E B lps) m mv)
    (hatom : ∀ (i : Nat) m mi, mins[i]? = some m → minors[i]? = some mi →
      mi.ihs.map (fun h => (h.field, h.binders)) ≠
        (List.range' (mi.fields.length - mi.ihs.length) mi.ihs.length).map (fun f => (f, [])) →
      SrcAtom m)
    (hmk : mvs[1]? = some mk)
    (hih : SrcEvalMA σ (SrcConv E B lps)
      (mkAppN (.const c us) (ps ++ ms ++ mvs ++ [Lean.Expr.lit (.natVal m)]).toArray) w)
    (hIHty : ∃ (t : Metalean.Expr ζ lps.length 0) (T : Metalean.Expr ζ lps.length 0),
      TrM E B lps .nil List.nil
        (mkAppN (.const c us) (ps ++ ms ++ mvs ++ [Lean.Expr.lit (.natVal m)]).toArray) t ∧
      E[.nil] ⊢ t : T)
    (hAppTy : ∃ (F₀ : Metalean.Expr ζ lps.length 0) (fs₀ : List (Metalean.Expr ζ lps.length 0))
      (T : Metalean.Expr ζ lps.length 0), TrM E B lps .nil List.nil mk F₀ ∧
      List.Forall₂ (TrM E B lps .nil List.nil) (Lean.Expr.lit (.natVal m) :: w :: List.nil) fs₀ ∧
      E[.nil] ⊢ F₀.appList fs₀ : T)
    (ihm : ∀ (i : Nat) m mv, mins[i]? = some m → mvs[i]? = some mv → SimM E B lps σ lenv m mv)
    (ihmaj : SimM E B lps σ lenv maj (.lit (.natVal (m + 1))))
    (ihih : SimM E B lps σ lenv
      (mkAppN (.const c us) (ps ++ ms ++ mvs ++ [Lean.Expr.lit (.natVal m)]).toArray) w)
    (ihv : SimM E B lps σ lenv (mkAppN mk (Lean.Expr.lit (.natVal m) :: w :: List.nil).toArray) v)
    (hsrc : SrcEvalMA σ (SrcConv E B lps)
      (mkAppN (.const c us) (ps ++ ms ++ mins ++ [maj]).toArray) v) :
    SimM E B lps σ lenv (mkAppN (.const c us) (ps ++ ms ++ mins ++ [maj]).toArray) v := by
  intro t tb he ⟨T₀, ht⟩ her hdeps
  have hok := SrcDefeq.nil_ok (E := E) (lps := lps)
  obtain ⟨hnp, hnm, hnmin, -⟩ := Iface2.natRec_counts henv hsub H.natBinds hcr hall hcT hblk
  obtain ⟨hminTr, hminTy, ⟨a₀, A₀, hTm, hTmA⟩⟩ :=
    rec_args_gen henv hE hsub hcr hall hcT hblk hni hshape hps hms hmins he ht
  have hminor : ∀ (i : Nat) m, mins[i]? = some m → ∃ mi, minors[i]? = some mi := by
    intro i m h
    obtain ⟨-, hcl, hnm', hmin⟩ := RecWhred.rec_minors henv hsub hcr hall hcT hblk hni hshape
    have hi := (List.getElem?_eq_some_iff.mp h).1
    obtain ⟨cv, hcv'⟩ : ∃ cv, cvs[i]? = some cv := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨mi, hmi', -⟩ := hmin i cv hcv'
    exact ⟨mi, hmi'⟩
  have hcase : ∀ (i : Nat) m, mins[i]? = some m → SrcAtom m ∨
      ∃ (a₀ A : Metalean.Expr ζ lps.length 0), TrM E B lps .nil List.nil m a₀ ∧
        E[.nil] ⊢ a₀ : A := by
    intro i m h
    obtain ⟨mi, hmi'⟩ := hminor i m h
    by_cases htr : mi.ihs.map (fun h => (h.field, h.binders)) =
        (List.range' (mi.fields.length - mi.ihs.length) mi.ihs.length).map (fun f => (f, []))
    · exact .inr (hminTy i m mi h hmi' htr)
    · exact .inl (hatom i m mi h hmi' htr)
  have hmvTr : ∀ (i : Nat) m mv, mins[i]? = some m → mvs[i]? = some mv →
      ∃ a₀, TrM E B lps .nil List.nil mv a₀ := by
    intro i m mv h1 h2
    rcases hcase i m h1 with hat | ⟨a₀, A, hTr, hA⟩
    · rw [atom_eval_eqMA hat (hmv i m mv h1 h2)]
      exact hminTr i m h1
    · obtain ⟨mv₀, hmv₀, -⟩ := sr hTr hA (hmv i m mv h1 h2)
      exact ⟨mv₀, hmv₀⟩
  have hW : ∀ (i : Nat) m mv m', mins[i]? = some m → mvs[i]? = some mv →
      ErasesMR E B lps σ .nil List.nil m m' → ErasesDepsMR E B σ lenv m' →
      ∃ w, ErasesMR E B lps σ .nil List.nil mv w ∧ LBEvalS RNatS defaultFlags lenv m' w ∧
        closedn 0 w = true := by
    intro i m mv m' hm hmv' hE' hd'
    obtain ⟨a₀, hTrv⟩ := hmvTr i m mv hm hmv'
    rcases hcase i m hm with hat | ⟨a₀, A, hTr, hA⟩
    · have hmm := atom_eval_eqMA hat (hmv i m mv hm hmv')
      subst hmm
      exact ⟨m', hE', atom_evalS hat hE', closed0M hTrv hE'⟩
    · obtain ⟨w, hw, hev, -⟩ := ihm i m mv hm hmv' hTr ⟨A, hA⟩ hE' hd'
      exact ⟨w, hw, hev, closed0M hTrv hw⟩
  rcases Iface2.erasesMR_natRec_inv H hcr hall
      (by simp only [List.length_append, List.length_singleton, hps, hms, hmins, hni]; omega) her
    with ⟨rfl, hbx⟩ | ⟨as', hlen, hargs, hmot, rfl⟩
  · exact simM_boxA H sr hsrc hbx
  · obtain rfl : ps = [] := List.eq_nil_of_length_eq_zero (hps.trans hnp)
    obtain ⟨mo, rfl⟩ := List.length_eq_one_iff.mp (hms.trans hnm)
    obtain ⟨z, s, rfl⟩ := List.length_eq_two.mp (hmins.trans hnmin)
    obtain ⟨zv, sv, rfl⟩ := List.length_eq_two.mp (hlm ▸ hmins.trans hnmin)
    have has4 : as'.length = 4 := by simpa using hlen.symm
    obtain ⟨m0, z', s', d', rfl⟩ : ∃ m0 z' s' d', as' = [m0, z', s', d'] := by
      match as', has4 with
      | [m0, z', s', d'], _ => exact ⟨m0, z', s', d', rfl⟩
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hmk
    subst hmk
    have hm0 : m0 = .box := by simpa [hnp] using hmot
    subst hm0
    have hmo' := hargs 0 mo .box rfl rfl
    have hz' := hargs 1 z z' rfl rfl
    have hs' := hargs 2 s s' rfl rfl
    have hd' := hargs 3 maj d' rfl rfl
    obtain ⟨hdc, hda⟩ := ErasesDepsMR.mkApps_iff.mp hdeps
    obtain ⟨zb, hzb, hzev, hzcl⟩ := hW 0 z zv z' rfl rfl hz' (hda z' (by simp))
    obtain ⟨sb, hsb, hsev, hscl⟩ := hW 1 s sv s' rfl rfl hs' (hda s' (by simp))
    obtain ⟨mb, hmb, hdev, hnumm⟩ := ihmaj hTm ⟨A₀, hTmA⟩ hd' (hda d' (by simp))
    have hmb0 : mb = enc (m + 1) := hnumm (m + 1) rfl
    subst hmb0
    have hdz := ErasesDepsMR.eval H.resDeps (hda z' (by simp)) hzev
    have hds := ErasesDepsMR.eval H.resDeps (hda s' (by simp)) hsev
    -- the recursive call: its erasure through the λ□ constant `Nat.rec`
    have hEI : ErasesMR E B lps σ .nil List.nil
        (mkAppN (.const c us) (List.nil ++ [mo] ++ (zv :: sv :: List.nil) ++ [Lean.Expr.lit (.natVal m)]).toArray)
        (mkApps (.const (toKername ``Nat.rec)) (LBTerm.box :: zb :: sb :: enc m :: List.nil)) := by
      refine ErasesMR.natRec hcr hall
        (by simp only [List.length_append, List.length_cons, List.length_nil, hnp, hnm, hnmin,
          hni]; omega) rfl ?_ ?_
      · intro i a a' ha ha'
        match i, ha, ha' with
        | 0, ha, ha' => cases ha; cases ha'; exact hmo'
        | 1, ha, ha' => cases ha; cases ha'; exact hzb
        | 2, ha, ha' => cases ha; cases ha'; exact hsb
        | 3, ha, ha' => cases ha; cases ha'; exact .litVal
      · intro x hx
        simp [hnp] at hx
        exact hx.symm
    have hDI : ErasesDepsMR E B σ lenv
        (mkApps (.const (toKername ``Nat.rec)) (LBTerm.box :: zb :: sb :: enc m :: List.nil)) := by
      refine ErasesDepsMR.mkApps_iff.mpr ⟨hdc, fun a ha => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl
      · exact .box
      · exact hdz
      · exact hds
      · exact deps_enc m
    obtain ⟨tI, TI, hTrI, htyI⟩ := hIHty
    obtain ⟨wb, hwb, hevI, -⟩ := ihih hTrI ⟨TI, htyI⟩ hEI hDI
    -- the successor minor's value applied to `m` and to `w`
    obtain ⟨F₀, fs₀, TA, hF₀, hfs₀, htyA⟩ := hAppTy
    have hTrw : ∃ w₀, TrM E B lps .nil List.nil w w₀ := by
      cases hfs₀ with
      | cons _ h2 => cases h2 with
        | cons h3 _ => exact ⟨_, h3⟩
    obtain ⟨w₀, hw₀⟩ := hTrw
    have hOK : List.Forall₂ (ArgOKM E B lps σ lenv) (Lean.Expr.lit (.natVal m) :: w :: List.nil) (enc m :: wb :: List.nil) :=
      .cons ⟨resMA_natLit m, .litVal, enc_closed0 m, deps_enc m, enc_evalS_self m⟩
        (.cons ⟨resMA_of_eval hTab hih, hwb, closed0M hw₀ hwb,
          ErasesDepsMR.eval H.resDeps hDI hevI, Middle.LBoxNat.evalS_idem H.rgood hevI⟩ .nil)
    obtain ⟨G', hG', hdG', hevG'⟩ := hAA hfs₀ hOK hsb hds hF₀ ⟨TA, htyA⟩
    obtain ⟨t₄, ht₄, hred₄⟩ := TrM.apps hF₀ hfs₀
    have hd₄ := WHRedS.defeq hE hok hred₄ htyA
    obtain ⟨vb, hvb, hevb, hnum⟩ := ihv ht₄ ⟨_, hd₄.right⟩ hG' hdG'
    have hr : LBEvalS RNatS defaultFlags lenv
        (.app (.app sb (enc m)) (mkApps Rec.natRecF (.box :: zb :: sb :: enc m :: List.nil))) vb :=
      evalS_app_argM (hevG' vb hevb) (Middle.LBoxNat.evalS_idem H.rgood hevI)
        (EraseProof.Machine.Rec.evalS_natRecF_of_const (Iface2.natRecF_of_depsMR hB hdc) hevI)
    exact ⟨vb, hvb, Iface2.evalS_natRecMR_succ H hB hdc hzev hsev
      (Middle.LBoxNat.evalS_idem H.rgood hzev) (Middle.LBoxNat.evalS_idem H.rgood hsev) hzcl hscl
      hdev hr, hnum⟩

end EraseProof.MachineMR.Rec
