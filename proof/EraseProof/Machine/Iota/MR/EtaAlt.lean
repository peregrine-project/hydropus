import EraseProof.Machine.CasesIota0
import EraseProof.Machine.CasesSucc
import EraseProof.Machine.Beta
import EraseProof.Machine.EtaAlt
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
import EraseProof.Machine.Iota.MR.CasesIota0
import EraseProof.Machine.Iota.MR.CasesSucc

/-!
# Inversions for an alternative of `Nat.casesOn` that is a special spine

* `ErasesMR.lam_inv`: an erasure of a λ is `□` or a λ□ λ whose body erases the body.
* `ErasesMR.natRec_inv`: an erasure of a short spine of the recursor of `Nat` is `□`, an erasure of
  its η-expansion, or extends by one more argument to a λ□ application.
* `ErasesMR.app_extend`: an erasure of a saturated special spine, whose head is neither `Nat.zero`
  nor `Nat.succ`, is `□` or extends by one more argument to a λ□ application.

Counterpart: used as in the `eval_iota` case of MetaRocq's `erases_correct`
(`MR E/ErasureCorrectness.v:182`) on a successor literal.
-/

open Lean Erasure EraseProof AsmNat
open LcnfProof.PassB.N
open Pipeline.Spec
open Metalean (Defeq TypeEq EnvWF WHRedS)

namespace EraseProof.MachineMR
open EraseProof.Machine

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {σ : EvalEnv}
variable {lps : List Name}

/-- **An erasure of a λ**: `□`, or a λ□ λ erasing the body under the binder's translation. -/
theorem _root_.EraseProof.Machine.ErasesMR.lam_inv {x : Name} {A b : Lean.Expr} {bi : BinderInfo} {F' : LBTerm}
    (h : ErasesMR E B lps σ .nil List.nil (.lam x A b bi) F') :
    (F' = .box ∧ ErasableS E B lps .nil List.nil (.lam x A b bi)) ∨
      ∃ A' b', F' = .lambda (binderNameOf x) b' ∧ TrM E B lps .nil List.nil A A' ∧
        E[.nil] ⊢ A' typ ∧
        ErasesMR E B lps σ (Metalean.Ctx.nil.snoc A') (MLCtx.pushLam List.nil none) b b' := by
  generalize hx : Lean.Expr.lam x A b bi = y at h
  cases h with
  | box hb => subst hx; exact .inl ⟨rfl, hb⟩
  | lam hA hAt hb => cases hx; exact .inr ⟨_, _, rfl, hA, hAt, hb⟩
  | ctor | cases | casesReduced | eta | quotMk | quotLift | recLet | recFix | casesNat | natRec =>
    exact absurd hx (CasesWhred.ne_mkAppN_const fun _ _ h => by cases h)
  | bvar | fvar | letE | app | const | fixVar | constFix | proj | litSmall | litBig | litVal
  | natZero | natSucc | mdata =>
    cases hx

variable {P : List ConstantInfo} {lenv : GlobalDeclarations}

/-- **An erasure of a short spine of the recursor of `Nat`**: `□`, an erasure of its η-expansion,
or `ErasesMR.natRec`, which erases the spine with one more argument to the λ□ application. -/
theorem _root_.EraseProof.Machine.ErasesMR.natRec_inv (H : MachineEnv E B lps σ lenv) {c : Name} {us : List Level}
    {bs : List Lean.Expr} {rv : RecursorVal} {e' a : Lean.Expr} {s' a' : LBTerm}
    (hc : findDecl σ.decls c = some (.recInfo rv)) (hall : rv.all = [``Nat])
    (heta : σ.etaSpine? c us bs = some e')
    (h : ErasesMR E B lps σ .nil List.nil (mkAppN (.const c us) bs.toArray) s')
    (ha : ErasesMR E B lps σ .nil List.nil a a') :
    (s' = .box ∧ ErasableS E B lps .nil List.nil (mkAppN (.const c us) bs.toArray)) ∨
      ErasesMR E B lps σ .nil List.nil e' s' ∨
      ErasesMR E B lps σ .nil List.nil (.app (mkAppN (.const c us) bs.toArray) a) (.app s' a') := by
  have key : ∀ (l : List Lean.Expr),
      mkAppN (.const c us) (l ++ [a]).toArray = .app (mkAppN (.const c us) l.toArray) a :=
    fun l => SrcDefeq.mkAppN_snoc c us l a
  have hfn := SrcDefeq.getAppFn_mkAppN_const c us bs
  have hsa : specialArity σ c = some (rv.numParams + rv.numMotives + rv.numMinors +
      rv.numIndices + 1) := by simp [specialArity, hc]
  have hnd : ∀ d, findDecl σ.decls c = some d → d = .recInfo rv := fun d hd => by
    rw [hc] at hd; cases hd; rfl
  generalize hx : mkAppN (.const c us) bs.toArray = x at h hfn
  cases h with
  | box hb => subst hx; exact .inl ⟨rfl, hb⟩
  | eta he h' =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hx
    rw [heta] at he; cases he
    exact .inr (.inl h')
  | natRec hcr hall' hsat hlen hargs hmot =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hx
    refine .inr (.inr ?_)
    have := ErasesMR.natRec (us := us) hcr hall' (by simp only [List.length_append, List.length_singleton]; omega) (by simp [hlen])
      (SimIota.forall_snoc_intro hlen hargs ha)
      (natRecMotive_append (by omega) hmot)
    rwa [key, RecEval.mkApps_snoc] at this
  | ctor hc' =>
    obtain ⟨rfl, -, -⟩ := SimIota.mkAppN_inj hx
    cases hnd _ hc'
  | cases hco | casesReduced hco | casesNat hco =>
    obtain ⟨rfl, -, -⟩ := SimIota.mkAppN_inj hx
    obtain ⟨d, hd⟩ := SrcDefeq.casesOn?_defn hco
    cases hnd _ hd
  | quotMk hcq | quotLift hcq =>
    obtain ⟨rfl, -, -⟩ := SimIota.mkAppN_inj hx
    cases hnd _ hcq
  | recLet hcr hnn | recFix hcr hnn =>
    obtain ⟨rfl, -, -⟩ := SimIota.mkAppN_inj hx
    rw [hc] at hcr; cases hcr
    exact absurd hall hnn
  | app hns => exact absurd ⟨c, us, hfn, .inr (.inr (.inr ⟨rv, hc⟩))⟩ hns
  | const _ hsa' =>
    obtain ⟨-, rfl, -⟩ := SrcDefeq.spine_const hx
    rw [hsa] at hsa'; cases hsa'
  | fixVar _ _ hF => cases hF
  | constFix hci hdef =>
    obtain ⟨-, rfl, -⟩ := SrcDefeq.spine_const hx
    cases hnd _ hci
    simp [ConstantInfo.isDefinition] at hdef
  | natZero =>
    obtain ⟨-, rfl, -⟩ := SrcDefeq.spine_const hx
    obtain ⟨⟨cv, hcv, -⟩, -⟩ := H.natDecl
    cases hnd _ hcv
  | natSucc =>
    simp only [Lean.Expr.getAppFn] at hfn
    cases hfn
    obtain ⟨-, ⟨cv, hcv, -⟩⟩ := H.natDecl
    cases hnd _ hcv
  | bvar | fvar | lam | letE | proj | litSmall | litBig | litVal | mdata => cases hfn







/-- **One more argument on a saturated special spine**: an erasure of a spine with its arity or
more arguments, whose head is neither `Nat.zero` nor `Nat.succ`, is `□`, or its rule (`ctor`,
`cases`, `casesReduced`, `casesNat`, `natRec`, `quotMk`, `quotLift`, `recLet`, `recFix`) erases the
spine with one more argument to the λ□ application. -/
theorem _root_.EraseProof.Machine.ErasesMR.app_extend {c : Name} {us : List Level} {bs : List Lean.Expr} {ar : Nat}
    {s' a' : LBTerm} {a : Lean.Expr} (har : specialArity σ c = some ar) (hge : ar ≤ bs.length)
    (hz : c ≠ ``Nat.zero) (hsu : c ≠ ``Nat.succ)
    (h : ErasesMR E B lps σ .nil List.nil (mkAppN (.const c us) bs.toArray) s')
    (ha : ErasesMR E B lps σ .nil List.nil a a') :
    (s' = .box ∧ ErasableS E B lps .nil List.nil (mkAppN (.const c us) bs.toArray)) ∨
      ErasesMR E B lps σ .nil List.nil (.app (mkAppN (.const c us) bs.toArray) a) (.app s' a') := by
  have key : ∀ (l : List Lean.Expr),
      mkAppN (.const c us) (l ++ [a]).toArray = .app (mkAppN (.const c us) l.toArray) a :=
    fun l => SrcDefeq.mkAppN_snoc c us l a
  have hfn := SrcDefeq.getAppFn_mkAppN_const c us bs
  generalize hx : mkAppN (.const c us) bs.toArray = x at h hfn
  cases h with
  | box hb => subst hx; exact .inl ⟨rfl, hb⟩
  | eta he _ =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hx
    obtain ⟨ar', har', hlt⟩ := SimCases.etaSpine?_lt he
    rw [har] at har'; cases har'; omega
  | ctor hc hnN hnp hid hle hlen hall =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hx
    refine .inr ?_
    have := ErasesMR.ctor (us := us) hc hnN hnp hid (by simp; omega) (by simp [hlen])
      (SimIota.forall_snoc_intro hlen hall ha)
    rwa [key, RecEval.mkApps_snoc] at this
  | cases hco hnN hnr hss hid hpre halts hm hbrs hcf halt hlex hext =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hx
    refine .inr ?_
    have := ErasesMR.cases (us := us) hco hnN hnr hss hid hpre halts hm hbrs hcf halt
      (by simp [hlex]) (SimIota.forall_snoc_intro hlex hext ha)
    rwa [← List.append_assoc, key, RecEval.mkApps_snoc] at this
  | casesReduced hco hfe hcs hcv hidx hpre hal hlex hext =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hx
    refine .inr ?_
    rw [← key, ← RecEval.mkApps_snoc, List.append_assoc _ _ (List.cons a' List.nil),
      List.append_assoc _ _ (List.cons a List.nil)]
    exact ErasesMR.casesReduced hco hfe hcs hcv hidx hpre hal
      (by simp [hlex]) (SimIota.forall_snoc_intro hlex hext ha)
  | casesNat hco hnat hd hzz hs hlex hext =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hx
    refine .inr ?_
    rw [← key, ← RecEval.mkApps_snoc, List.append_assoc _ _ (List.cons a List.nil)]
    exact ErasesMR.casesNat hco hnat hd hzz hs
      (by simp [hlex]) (SimIota.forall_snoc_intro hlex hext ha)
  | natRec hcr hall hsat hlen hargs hmot =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hx
    refine .inr ?_
    have := ErasesMR.natRec (us := us) hcr hall (by simp only [List.length_append, List.length_singleton]; omega) (by simp [hlen])
      (SimIota.forall_snoc_intro hlen hargs ha)
      (natRecMotive_append (by omega) hmot)
    rwa [key, RecEval.mkApps_snoc] at this
  | quotMk hcq hk hq hlex hext =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hx
    refine .inr ?_
    rw [← key, ← RecEval.mkApps_snoc, List.append_assoc _ _ (List.cons a List.nil)]
    exact ErasesMR.quotMk hcq hk hq (by simp [hlex]) (SimIota.forall_snoc_intro hlex hext ha)
  | quotLift hcq hk hf hq hlex hext =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hx
    refine .inr ?_
    rw [← key, ← RecEval.mkApps_snoc, List.append_assoc _ _ (List.cons a List.nil),
      List.cons_append]
    exact ErasesMR.quotLift hcq hk hf hq (by simp [hlex]) (SimIota.forall_snoc_intro hlex hext ha)
  | recLet hcr hnn hF hps hms hmins his hml hmins' hil his' hmaj hlex hext =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hx
    refine .inr ?_
    rw [← key, ← RecEval.mkApps_snoc, List.append_assoc _ _ (List.cons a List.nil)]
    exact ErasesMR.recLet hcr hnn hF hps hms hmins his hml hmins' hil his' hmaj
      (by simp [hlex]) (SimIota.forall_snoc_intro hlex hext ha)
  | recFix hcr hnn hF hps hms hmins his hml hmins' hws hil his' hmaj hlex hext =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hx
    refine .inr ?_
    rw [← key, ← RecEval.mkApps_snoc, List.append_assoc _ _ (List.cons a' List.nil),
      List.append_assoc _ _ (List.cons a List.nil)]
    exact ErasesMR.recFix hcr hnn hF hps hms hmins his hml hmins' hws hil his' hmaj
      (by simp [hlex]) (SimIota.forall_snoc_intro hlex hext ha)
  | app hns =>
    rcases SrcDefeq.specialArity_some har with ⟨cv, hcv, -⟩ | ⟨iv, hiv⟩ | ⟨qv, hqv, hq⟩ |
      ⟨rv, hrv, -⟩
    · exact absurd ⟨c, us, hfn, .inl ⟨cv, hcv⟩⟩ hns
    · exact absurd ⟨c, us, hfn, .inr (.inl (by rw [hiv]; rfl))⟩ hns
    · exact absurd ⟨c, us, hfn, .inr (.inr (.inl ⟨qv, hqv, by rw [hq]; rfl⟩))⟩ hns
    · exact absurd ⟨c, us, hfn, .inr (.inr (.inr ⟨rv, hrv⟩))⟩ hns
  | const _ hsa =>
    obtain ⟨-, rfl, -⟩ := SrcDefeq.spine_const hx
    rw [hsa] at har; cases har
  | fixVar _ _ hF => cases hF
  | constFix hci hdef hco =>
    obtain ⟨-, rfl, -⟩ := SrcDefeq.spine_const hx
    rw [SimCases.specialArity_defn hci hdef hco] at har; cases har
  | natZero =>
    obtain ⟨-, rfl, -⟩ := SrcDefeq.spine_const hx
    exact absurd rfl hz
  | natSucc =>
    simp only [Lean.Expr.getAppFn] at hfn
    cases hfn
    exact absurd rfl hsu
  | bvar | fvar | lam | letE | proj | litSmall | litBig | litVal | mdata => cases hfn






end EraseProof.MachineMR
