import EraseProof.Machine.Iface2.NatRecIota
import EraseProof.Machine.Rec.MR.Iota

/-!
# The recursor of `Nat` at zero: the simulation

`simM_recIotaNat_zero`: the case `SrcEvalMA.recIota` at the recursor of `Nat` whose major premise
evaluates to the literal `0`, over the pass's relations `ErasesMR`, `ErasesDepsMR`. The dependencies
give the body of the λ□ constant `Nat.rec` (`natRecF_of_depsMR`), and the motive erases to `□`
(`erasesMR_natRec_inv`); the λ□ side is
`evalS_natRecMR_zero`. The source side reads the counts of `Nat.rec` (`natRec_counts`), the zero
minor's shape (`Rec.natRec_minors`) and the minors' typings (`rec_args_gen`), as
`simM_recIotaM` does at other inductives.

The successor case is `simM_recIotaNat_succ` (`Iface2/NatRecSucc.lean`).

Counterpart: MetaRocq's `eval_iota` (`MR E/EWcbvEval.v`) at a constructor without fields; none for the
`.machine` encoding of `Nat`.
-/

open Lean Erasure EraseProof AsmNat
open LcnfProof.PassB.N
open Pipeline.Spec
open Metalean (Defeq EnvWF TypeEq WHRed WHRedS)
open TargetSubst TargetLift RecEval RecFix SimRec

namespace EraseProof.MachineMR.Rec
open EraseProof.Machine
open EraseProof.Machine.Rec hiding atom_evalS deps_letChainM deps_letChainM_intro deps_recBodyM
  simM_recIotaM

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
  {σ : EvalEnv} {lps : List Name} {lenv : GlobalDeclarations}

/-- **`recIotaNat` at a major `0`** over the pass's relations: `Nat.rec mot z s maj` with
`maj ⇓ 0` evaluates as the zero minor's value. -/
theorem simM_recIotaNat_zero (H : MachineEnv E B lps σ lenv) (sr : SubjRedMA E B lps σ)
    (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P) (hB : BoolDecl σ)
    {c : Name} {rv : RecursorVal} {iv : InductiveVal} {cvs : List ConstructorVal}
    {motives : List (List Name)} {minors : List RecMinor} {maj mk : Lean.Expr}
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
    (hmk : mvs[0]? = some mk)
    (ihm : ∀ (i : Nat) m mv, mins[i]? = some m → mvs[i]? = some mv → SimM E B lps σ lenv m mv)
    (ihmaj : SimM E B lps σ lenv maj (.lit (.natVal 0)))
    (ihv : SimM E B lps σ lenv mk v)
    (hsrc : SrcEvalMA σ (SrcConv E B lps)
      (mkAppN (.const c us) (ps ++ ms ++ mins ++ [maj]).toArray) v) :
    SimM E B lps σ lenv (mkAppN (.const c us) (ps ++ ms ++ mins ++ [maj]).toArray) v := by
  intro t tb he ⟨T₀, ht⟩ her hdeps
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
  -- the minors' erasures evaluate to closed erasures of their values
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
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hmk
    subst hmk
    have hm0 : m0 = .box := by simpa [hnp] using hmot
    subst hm0
    have hz' := hargs 1 z z' rfl rfl
    have hs' := hargs 2 s s' rfl rfl
    have hd' := hargs 3 maj d' rfl rfl
    obtain ⟨hdc, hda⟩ := ErasesDepsMR.mkApps_iff.mp hdeps
    obtain ⟨zb, hzb, hzev, hzcl⟩ := hW 0 z zv z' rfl rfl hz' (hda z' (by simp))
    obtain ⟨sb, hsb, hsev, hscl⟩ := hW 1 s sv s' rfl rfl hs' (hda s' (by simp))
    obtain ⟨mb, hmb, hdev, hnumm⟩ := ihmaj hTm ⟨A₀, hTmA⟩ hd' (hda d' (by simp))
    have hmb0 : mb = enc 0 := hnumm 0 rfl
    subst hmb0
    obtain ⟨mz, msu, h, rfl, hzf, hzi, -, -, -, -⟩ :=
      Rec.natRec_minors henv hsub H.natBinds hcr hall hcT hblk hshape
    obtain ⟨z₀, Z, hTrz, htyz⟩ := hminTy 0 z mz rfl rfl (by simp [hzf, hzi])
    obtain ⟨zv₀, hTrzv, hdefz⟩ := sr hTrz htyz (hmv 0 z zv rfl rfl)
    obtain ⟨vb, hvb, hzvb, hnum⟩ := ihv hTrzv ⟨_, hdefz.right⟩ hzb
      (ErasesDepsMR.eval H.resDeps (hda z' (by simp)) hzev)
    exact ⟨vb, hvb, Iface2.evalS_natRecMR_zero H hB hdc hzev hsev
      (Middle.LBoxNat.evalS_idem H.rgood hzev) (Middle.LBoxNat.evalS_idem H.rgood hsev) hzcl hscl
      hdev hzvb, hnum⟩

end EraseProof.MachineMR.Rec
