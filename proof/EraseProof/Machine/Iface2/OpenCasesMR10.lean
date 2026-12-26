import EraseProof.Machine.Iface2.NatRecZero
import EraseProof.Machine.Rec.MR.Statement
import EraseProof.Partial.RecShape8

/-!
# The cases of the simulation over the pass's relations at the recursor of `Nat`

`OpenCasesMR10` has two fields: `RecFixSubstSM`, and the recursor ι
of `Nat` at a successor major (`recIotaNatSucc`). Both hold (`openCasesMR10_holds`,
`Iface2/NatRecSuccTyped.lean`). They give the two fields of `OpenCasesMR8` at `Nat`:

* the zero major is `simM_recIotaNat_zero`;
* `recIotaMutNat` is `recIotaNat`: a block with `Nat` is `[Nat]` (`natRec_all`), its minors'
  shapes make `hatom` vacuous, and its induction hypotheses are calls of `Nat.rec` itself.

`OpenCasesMR10.to8` gives `OpenCasesMR8`, and `erases_correct_MR_of_M10` the simulation
`erases_correct_MR_statement7`.

Counterpart: MetaRocq's `eval_iota` (`MR E/EWcbvEval.v`); none for the `.machine` encoding of `Nat`.
-/

open Lean Erasure EraseProof AsmNat
open LcnfProof.PassB.N
open Pipeline.Spec
open Metalean (Defeq EnvWF TypeEq WHRed WHRedS)

namespace EraseProof.MachineMR

open EraseProof.Machine

/-- **The cases over the pass's relations at the recursor of `Nat`**: `RecFixSubstSM`, and the
recursor ι of `Nat` at a major that evaluates to a successor literal. -/
structure OpenCasesMR10 {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (lps : List Name)
    (σ : EvalEnv) (lenv : GlobalDeclarations) : Prop where
  /-- The minors of a recursor's fixpoint may be replaced by their values, at the use sites'
  premises (`RecFixSubstSM`). -/
  recFixSubst : Machine.Rec.RecFixSubstSM E B σ lenv
  /-- The `recIota` case at the recursor of `Nat` with a major that evaluates to `m + 1`. -/
  recIotaNatSucc : ∀ {ps ms mins mvs fs rfs ihvs : List Lean.Expr} {m : Nat},
      findDecl σ.decls c = some (.recInfo rv) →
      rv.all = [T] → T = ``Nat → c = mkRecName T → σ.recBlock? rv = some ([iv], cvs) → rv.numIndices = 0 →
      recShape rv.numParams rv.numMotives rv.type (cvs.map (·.numFields)) = some (motives, minors) →
      (∀ mi ∈ minors, ∀ h ∈ mi.ihs, h.binders = []) → ps.length = rv.numParams →
      ms.length = rv.numMotives → mins.length = rv.numMinors → mins.length = mvs.length →
      (∀ (i : Nat) m mv, mins[i]? = some m → mvs[i]? = some mv → SrcEvalMA σ (SrcConv E B lps) m mv) →
      (∀ (i : Nat) m mi, mins[i]? = some m → minors[i]? = some mi →
      mi.ihs.map (fun h => (h.field, h.binders)) ≠ (List.range' (mi.fields.length - mi.ihs.length) mi.ihs.length).map (fun f => (f, [])) →
      SrcAtom m) → SrcEvalMA σ (SrcConv E B lps) maj mj → mj = .lit (.natVal (m + 1)) →
      CtorValue σ T (natLitCtor mj) k fs →
      minors[k]? = some mi → mvs[k]? = some mk → (mi.ihs.mapM fun h => fs[h.field]?) = some rfs →
      rfs.length = ihvs.length → (∀ (i : Nat) f w, rfs[i]? = some f → ihvs[i]? = some w →
      SrcEvalMA σ (SrcConv E B lps) (mkAppN (.const c us) (ps ++ ms ++ mvs ++ [f]).toArray) w) →
      SrcEvalMA σ (SrcConv E B lps) (mkAppN mk (fs ++ ihvs).toArray) v →
      (∀ (i : Nat) m mv, mins[i]? = some m → mvs[i]? = some mv → SimM E B lps σ lenv m mv) →
      SimM E B lps σ lenv maj mj → (∀ (i : Nat) f w, rfs[i]? = some f → ihvs[i]? = some w →
      SimM E B lps σ lenv (mkAppN (.const c us) (ps ++ ms ++ mvs ++ [f]).toArray) w) →
      SimM E B lps σ lenv (mkAppN mk (fs ++ ihvs).toArray) v →
      SimM E B lps σ lenv (mkAppN (.const c us) (ps ++ ms ++ mins ++ [maj]).toArray) v

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
  {lps : List Name} {σ : EvalEnv} {lenv : GlobalDeclarations}

/-- **`OpenCasesMR8` from `OpenCasesMR10`**: `recIotaNat` at a zero major is
`simM_recIotaNat_zero`, at a successor major the field `recIotaNatSucc`; `recIotaMutNat` is
`recIotaNat` (the block is `[Nat]`, `natRec_all`). -/
theorem OpenCasesMR10.to8 (O : OpenCasesMR10 E B lps σ lenv) (H : MachineEnv E B lps σ lenv)
    (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P) (hB : BoolDecl σ) :
    OpenCasesMR8 E B lps σ lenv := by
  have hN : NatLitSound E B lps := natLitSound_of H.natBinds
  have sr : SubjRedMA E B lps σ := subjRedMA_holds H hN henv hE hsub
  have hTab : TableOK σ := tableOK_of H.table H.natDecl hB
  refine { recFixSubst := O.recFixSubst, recIotaNat := ?_, recIotaMutNat := ?_ }
  · intro c rv T iv cvs motives minors maj mj k mi mk us v ps ms mins mvs fs rfs ihvs hcr hall hTN
      hcT hblk hni hshape hbin hps hms hmins hlm hmv hatom hmaj hcv hmi hmk hrfs hrl hih hv ihm
      ihmaj ihih ihv
    subst hTN
    have hsrc := SrcEvalMA.recIota hcr hall hcT hblk hni hshape hbin hps hms hmins hlm hmv hatom
      hmaj hcv hmi hmk hrfs hrl hih hv
    rcases Iface2.natMajor_cases hTab H.natDecl (resMA_of_eval hTab hmaj) hcv with
      ⟨rfl, rfl, rfl⟩ | ⟨m, rfl, rfl, rfl⟩
    · obtain ⟨mz, msu, h, rfl, hzf, hzi, -, -, -, -⟩ :=
        Rec.natRec_minors henv hsub H.natBinds hcr hall hcT hblk hshape
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hmi
      subst hmi
      rw [hzi] at hrfs
      simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hrfs
      subst hrfs
      obtain rfl : ihvs = [] := List.eq_nil_of_length_eq_zero hrl.symm
      exact fun {t tb} => Rec.simM_recIotaNat_zero H sr henv hE hsub hB hcr hall hcT hblk hni
        hshape hps hms hmins hlm hmv hatom hmk ihm ihmaj ihv hsrc (t := t) (tb := tb)
    · exact fun {t tb} => O.recIotaNatSucc hcr hall rfl hcT hblk hni hshape hbin hps hms hmins hlm
        hmv hatom hmaj rfl hcv hmi hmk hrfs hrl hih hv ihm ihmaj ihih ihv (t := t) (tb := tb)
  · intro c rv T cvs motives minors maj mj k mi mk us v ps ms mins mvs fs rfs ihvs ivs j hcr hT hTN
      hcT hblk hni hivs hj hshape hstd hmem hsib harity hps hms hmins hlm hmv hmaj hcv hmi hmk hrfs
      hrl hih hv ihm ihmaj ihih ihv
    subst hTN
    have hall := natRec_all henv hsub H.natBinds hcr hT hcT hblk
    have hj0 : j = 0 := by
      rw [hall] at hj
      simp at hj
      omega
    subst hj0
    obtain ⟨iv, rfl⟩ : ∃ iv, ivs = [iv] := by
      unfold EvalEnv.recBlock? at hblk
      rw [hall] at hblk
      simp only [List.mapM_cons, List.mapM_nil] at hblk
      cases hi : σ.indOf? ``Nat with
      | none => simp [hi] at hblk
      | some iv =>
        simp [hi] at hblk
        cases hc : List.mapM σ.ctorOf? iv.ctors with
        | none => simp [hc] at hblk
        | some cvs' =>
          simp [hc] at hblk
          exact ⟨iv, hblk.1.symm⟩
    simp only [List.take_zero, List.map_nil, List.sum_nil, Nat.zero_add] at hmi hmk
    have hmem0 : ∀ h ∈ mi.ihs, h.member = 0 := fun h hh => by
      have := hmem mi (List.mem_of_getElem? hmi) h hh
      rw [hall] at this
      simpa using this
    have hname : ∀ h ∈ mi.ihs, mkRecName (rv.all.getD h.member .anonymous) = c := fun h hh => by
      rw [hmem0 h hh, hall]
      exact hcT.symm
    have hbin : ∀ mi ∈ minors, ∀ h ∈ mi.ihs, h.binders = [] := by
      intro mi' hmi' h hh
      have hs := hstd mi' hmi'
      have hm : (h.field, h.binders) ∈ mi'.ihs.map (fun h => (h.field, h.binders)) :=
        List.mem_map_of_mem hh
      rw [hs] at hm
      obtain ⟨f, -, hf⟩ := List.mem_map.mp hm
      exact (Prod.mk.inj hf).2.symm
    have hatom : ∀ (i : Nat) m mi', mins[i]? = some m → minors[i]? = some mi' →
        mi'.ihs.map (fun h => (h.field, h.binders)) ≠
          (List.range' (mi'.fields.length - mi'.ihs.length) mi'.ihs.length).map (fun f => (f, [])) →
        SrcAtom m := fun i m mi' _ h2 hne => absurd (hstd mi' (List.mem_of_getElem? h2)) hne
    have hihx : ∀ (i : Nat) f, rfs[i]? = some f → ∃ h, mi.ihs[i]? = some h := by
      intro i f hf
      have := EraseProof.Partial.option_mapM_getElem?8 hrfs i
      rw [hf] at this
      cases hh : mi.ihs[i]? with
      | none => rw [hh] at this; cases this
      | some h => exact ⟨h, rfl⟩
    have hih' : ∀ (i : Nat) f w, rfs[i]? = some f → ihvs[i]? = some w →
        SrcEvalMA σ (SrcConv E B lps) (mkAppN (.const c us) (ps ++ ms ++ mvs ++ [f]).toArray) w := by
      intro i f w hf hw
      obtain ⟨h, hh⟩ := hihx i f hf
      have := hih i h f w hh hf hw
      rwa [hname h (List.mem_of_getElem? hh)] at this
    have ihih' : ∀ (i : Nat) f w, rfs[i]? = some f → ihvs[i]? = some w →
        SimM E B lps σ lenv (mkAppN (.const c us) (ps ++ ms ++ mvs ++ [f]).toArray) w := by
      intro i f w hf hw
      obtain ⟨h, hh⟩ := hihx i f hf
      rw [← hname h (List.mem_of_getElem? hh)]
      exact fun {t tb} => ihih i h f w hh hf hw (t := t) (tb := tb)
    have hsrc := SrcEvalMA.recIota hcr hall hcT hblk hni hshape hbin hps hms hmins hlm hmv hatom
      hmaj hcv hmi hmk hrfs hrl hih' hv
    rcases Iface2.natMajor_cases hTab H.natDecl (resMA_of_eval hTab hmaj) hcv with
      ⟨rfl, rfl, rfl⟩ | ⟨m, rfl, rfl, rfl⟩
    · obtain ⟨mz, msu, h, rfl, hzf, hzi, -, -, -, -⟩ :=
        Rec.natRec_minors henv hsub H.natBinds hcr hall hcT hblk hshape
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hmi
      subst hmi
      rw [hzi] at hrfs
      simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hrfs
      subst hrfs
      obtain rfl : ihvs = [] := List.eq_nil_of_length_eq_zero hrl.symm
      exact fun {t tb} => Rec.simM_recIotaNat_zero H sr henv hE hsub hB hcr hall hcT hblk hni
        hshape hps hms hmins hlm hmv hatom hmk ihm ihmaj ihv hsrc (t := t) (tb := tb)
    · exact fun {t tb} => O.recIotaNatSucc hcr hall rfl hcT hblk hni hshape hbin hps hms hmins hlm
        hmv hatom hmaj rfl hcv hmi hmk hrfs hrl hih' hv ihm ihmaj ihih' ihv (t := t) (tb := tb)

/-- **The simulation over the pass's relations from `OpenCasesMR10`** (`erases_correct_MR_of_M8'`
over `OpenCasesMR10`): the statement `Pipeline.Spec.erases_correct_MR_statement`. -/
theorem erases_correct_MR_of_M10
    (hO : ∀ {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
      {σ : EvalEnv} {lps : List Name} {lenv : GlobalDeclarations},
      ProgEnv P ζ E B → EnvWF E → SubEnv σ.decls P → KernameInj σ.decls →
      BlockNamesInj σ.decls → ArityTypes σ.decls → LenvClosed lenv → BoolDecl σ →
      MachineEnv E B lps σ lenv → OpenCasesMR10 E B lps σ lenv) :
    erases_correct_MR_statement7 :=
  erases_correct_MR_of_M8' fun henv hE hsub hinj hbinj har hcl hB H =>
    (hO henv hE hsub hinj hbinj har hcl hB H).to8 H henv hE hsub hB

/-- **Non-vacuity of `OpenCasesMR10`**: at a source environment without declarations every field
holds (`recFixSubstS_nil`; no recursor is declared). -/
theorem openCasesMR10_nil (ax : ConstantInfo → Bool) (pre : ConstantInfo → Option Lean.Expr) :
    OpenCasesMR10 E B lps ⟨List.nil, ax, pre⟩ lenv where
  recFixSubst := Machine.Rec.RecFixSubstSM.of (Machine.Rec.recFixSubstS_nil ax pre)
  recIotaNatSucc hcr := by simp [findDecl] at hcr

/-- **Without a recursor of `Nat`, `OpenCasesMR10` is `RecFixSubstS`.** -/
theorem openCasesMR10_of_noNatRec (hN : NoNatRec σ) (hRS : Machine.Rec.RecFixSubstS E B σ lenv) :
    OpenCasesMR10 E B lps σ lenv where
  recFixSubst := Machine.Rec.RecFixSubstSM.of hRS
  recIotaNatSucc hcr hall hTN := by
    subst hTN
    exact (hN _ _ hcr hall).elim

end EraseProof.MachineMR
