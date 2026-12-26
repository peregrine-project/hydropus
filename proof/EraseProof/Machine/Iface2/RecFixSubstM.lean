import EraseProof.Machine.Iface2.RecFixTransfer
import EraseProof.Machine.Rec.Iota

/-!
# The minors of a recursor's fixpoint may be replaced by their values

`RecFixSubstSM`: let `F` be the λ□ fixpoint of a recursor, with its minors as free indices. If `F`
with the values of the minors substituted, applied to a closed argument, evaluates to `r`, then so
does `F` with the terms of the minors substituted. The premises ask, among others, that the terms
number `rv.numMinors` and that the
members of the recursor's block are in the simple shape (`MembersOK`); both are available at the
uses (`simM_recIotaM`, `simM_recIotaMutM`). It holds in every λ□ environment with `RGoodS` whose
constants have closed bodies (`recFixSubstSM_holds`): the fixpoint `recFix` with the minors substituted is the block's fixpoint
`fixDefsM` (`substl_recFixM`), and `fixDefsM_transferS` transfers its evaluation from the
minors' values to their terms.

Counterpart: none (MetaRocq has no recursors; compare MetaRocq's `eval_fix`, with values substituted).
-/

open Lean Erasure EraseProof AsmNat
open LcnfProof.PassB.N
open Pipeline.Spec
open TargetSubst TargetLift RecEval RecFix SimRec MutFrag

namespace EraseProof.Machine.Rec

variable {ζ : Metalean.Sigs}

/-- **The minors of a recursor's fixpoint may be replaced by their values**: `F` with the minors'
terms `ws` substituted, applied to a closed argument, evaluates to every result of `F` with their
values `ws'` substituted. The substituted terms number the
recursor's minors, and the members of its block are in the simple shape. -/
def RecFixSubstSM (E : Metalean.Env ζ) (B : Binds ζ) (σ : EvalEnv) (lenv : GlobalDeclarations) :
    Prop :=
  ∀ {rv : RecursorVal} {us : List Level} {minors : List RecMinor} {F : LBTerm}
    {ws ws' : List LBTerm},
    RecFixOf E B σ rv us minors F → rv.numIndices = 0 →
    (∀ mi ∈ minors, ∀ h ∈ mi.ihs, h.binders = []) →
    ws.length = ws'.length → ws.length = rv.numMinors →
    (∀ ivs cvs motives members, σ.recBlock? rv = some (ivs, cvs) →
      recShape rv.numParams rv.numMotives rv.type (cvs.map (·.numFields)) = some (motives, minors) →
      recMembers σ minors 0 ivs motives = some members → MembersOK rv.numMinors members) →
    (∀ (i : Nat) w w', ws[i]? = some w → ws'[i]? = some w' →
      LBEvalS RNatS defaultFlags lenv w w') →
    (∀ w' ∈ ws', LBEvalS RNatS defaultFlags lenv w' w') → (∀ w ∈ ws, closedn 0 w = true) →
    (∀ w' ∈ ws', closedn 0 w' = true) →
    ∀ (a r : LBTerm), closedn 0 a = true →
      LBEvalS RNatS defaultFlags lenv (.app (substl ws'.reverse F) a) r →
      LBEvalS RNatS defaultFlags lenv (.app (substl ws.reverse F) a) r

/-- `RecFixSubstS` gives `RecFixSubstSM` (the extra premises are dropped). -/
theorem RecFixSubstSM.of {E : Metalean.Env ζ} {B : Binds ζ} {σ : EvalEnv}
    {lenv : GlobalDeclarations} (h : RecFixSubstS E B σ lenv) : RecFixSubstSM E B σ lenv :=
  fun hRF hni hbin hl _ _ hev hself hwc hvc a r ha hr => h hRF hni hbin hl hev hself hwc hvc a r ha hr

/-- Pointwise evaluation of two lists, read with the default `□`. -/
theorem evalS_getD_box {lenv : GlobalDeclarations} {ws vs : List LBTerm}
    (hl : ws.length = vs.length)
    (hev : ∀ (i : Nat) w w', ws[i]? = some w → vs[i]? = some w' →
      LBEvalS RNatS defaultFlags lenv w w') (gi : Nat) :
    LBEvalS RNatS defaultFlags lenv (ws.getD gi .box) (vs.getD gi .box) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  cases hw : ws[gi]? with
  | none =>
    have : ws.length ≤ gi := List.getElem?_eq_none_iff.mp hw
    rw [List.getElem?_eq_none_iff.mpr (by omega)]
    exact .atom rfl
  | some w =>
    have hi : gi < vs.length := by have := (List.getElem?_eq_some_iff.mp hw).1; omega
    rw [List.getElem?_eq_getElem hi]
    exact hev gi w _ hw (List.getElem?_eq_getElem hi)

/-- **`RecFixSubstSM` holds** in a λ□ environment with `RGoodS` where the constants' bodies are
closed. -/
theorem recFixSubstSM_holds {E : Metalean.Env ζ} {B : Binds ζ} {σ : EvalEnv}
    {lenv : GlobalDeclarations} (hR : Middle.LBoxNat.RGoodS lenv)
    (hBC : Middle.BodiesClosed lenv) : RecFixSubstSM E B σ lenv := by
  intro rv us minors F ws vs hRF _ _ hl hwl hMOK hev hself hwc hvc a r ha hr
  obtain ⟨ivs, cvs, motives, members, T, ivT, j, direct, hblk, hsh, hmlN, hrm, -, -, -, -, -, -,
    rfl, hFcl0, -⟩ := hRF
  have hok := hMOK ivs cvs motives members hblk hsh hrm
  have hFW := substl_recFixM (npars := rv.numParams) (direct := direct) (j := j) hok hwl hwc
  have hFV := substl_recFixM (npars := rv.numParams) (direct := direct) (j := j) hok
    (hl ▸ hwl) hvc
  have hclF : ∀ (us : List LBTerm), (∀ u ∈ us, closedn 0 u = true) → us.length = rv.numMinors →
      closedn 0 (substl us.reverse (recFix rv.numMinors rv.numParams direct members j)) = true := by
    intro us hus hul
    refine TargetLift.closedn_substl _ _ 0 (fun u hu => hus u (List.mem_reverse.1 hu)) ?_
    rw [List.length_reverse, Nat.zero_add, hul]
    exact hFcl0
  have hclW := hclF ws hwc hwl
  have hclV := hclF vs hvc (hl ▸ hwl)
  rw [hFW] at hclW ⊢
  rw [hFV] at hclV hr
  have hclW0 : closedn 0 (.fix (fixDefsM direct rv.numParams (fun gi _ => ws.getD gi .box)
      (callM members.length) members) 0) = true := by simpa [closedn] using hclW
  have hclV0 : closedn 0 (.fix (fixDefsM direct rv.numParams (fun gi _ => vs.getD gi .box)
      (callM members.length) members) 0) = true := by simpa [closedn] using hclV
  obtain ⟨n, hn⟩ := EraseProof.Machine.Rec.LBEvalS.toN hr
  exact fixDefsM_transferS hR hBC hok hwc hvc hclW0 hclV0 (evalS_getD_box hl hev)
    (evalS_getD_box rfl fun i w w' h1 h2 => by
      rw [h1] at h2; cases h2; exact hself w (List.mem_of_getElem? h1)) n j a r ha hn

section
variable {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo} {σ : EvalEnv}

/-- **`MembersOK` at a recursor of a single inductive** (the premise of `RecFixSubstSM` at the use
site `simM_recIotaM`). -/
theorem membersOK_single (henv : ProgEnv P ζ E B) (hsub : SubEnv σ.decls P)
    {c : Name} {rv : RecursorVal} {T : Name} {iv : InductiveVal} {cvs : List ConstructorVal}
    {motives : List (List Name)} {minors : List RecMinor} {us : List Level} {F : LBTerm}
    (hcr : findDecl σ.decls c = some (.recInfo rv)) (hall : rv.all = [T]) (hcT : c = mkRecName T)
    (hblk : σ.recBlock? rv = some ([iv], cvs)) (hni : rv.numIndices = 0)
    (hshape : recShape rv.numParams rv.numMotives rv.type (cvs.map (·.numFields)) =
      some (motives, minors))
    (hbin : ∀ mi ∈ minors, ∀ h ∈ mi.ihs, h.binders = [])
    (hRF : RecFixOf E B σ rv us minors F) :
    ∀ ivs cvs' motives' members, σ.recBlock? rv = some (ivs, cvs') →
      recShape rv.numParams rv.numMotives rv.type (cvs'.map (·.numFields)) =
        some (motives', minors) →
      recMembers σ minors 0 ivs motives' = some members → MembersOK rv.numMinors members := by
  intro ivs cvs' motives' members hb hs hrm
  rw [hblk] at hb
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
  rw [hshape] at hs
  obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hs)
  obtain ⟨-, hmlN, -, -, hsimple, -⟩ :=
    recFix_shape henv hsub hcr hall hcT hblk hni hshape hbin hRF
  obtain ⟨⟨x, hx⟩, -, -, hmin⟩ := RecWhred.rec_minors henv hsub hcr hall hcT hblk hni hshape
  have hfl : ∀ mi ∈ minors, ∀ h ∈ mi.ihs, h.field < mi.fields.length := by
    intro mi hmi h hh
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmi
    have hc : (i, minors[i], Array.replicate minors[i].fields.length ConstructorArgRelevance.keep) ∈
        recCs minors := by
      unfold recCs
      refine List.mem_map.2 ⟨i, List.mem_range.2 hi, ?_⟩
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact ((hsimple _ hc).2 h hh).2.2
  have hn : members.length = 1 :=
    recMembers_length (iv :: List.nil) motives 0 _ (by rw [hx]; rfl) hrm
  intro mem hmem
  obtain ⟨h1, h2⟩ := StepsG.recMembers_okG (n := 1) (cvs := cvs) (fun i cv h => by
      obtain ⟨mi, g1, g2, g3, g4⟩ := hmin i cv h
      exact ⟨mi, g1, g2, g3, fun h hh => by rw [g4 h hh]; omega⟩) hbin hfl (iv :: List.nil) motives 0 _
    (by rw [hx]; simp) (recBlock_facts hblk).2 hrm mem hmem
  refine ⟨h1, fun c hc => ?_⟩
  obtain ⟨h3, h4⟩ := h2 c hc
  exact ⟨hn ▸ h3, hmlN ▸ h4⟩

/-- **`MembersOK` at a recursor of a block** (the premise of `RecFixSubstSM` at the use site
`simM_recIotaMutM`; as in `rec_core_mutM`). -/
theorem membersOK_mut (henv : ProgEnv P ζ E B) (hsub : SubEnv σ.decls P)
    {c : Name} {rv : RecursorVal} {T : Name} {ivs : List InductiveVal} {cvs : List ConstructorVal}
    {motives : List (List Name)} {minors : List RecMinor} {us : List Level} {F : LBTerm}
    (hcr : findDecl σ.decls c = some (.recInfo rv)) (hT : T ∈ rv.all) (hcT : c = mkRecName T)
    (hblk : σ.recBlock? rv = some (ivs, cvs)) (hniv : ∀ iv ∈ ivs, iv.numIndices = 0)
    (hshape : recShape rv.numParams rv.numMotives rv.type (cvs.map (·.numFields)) =
      some (motives, minors))
    (hihs : ∀ mi ∈ minors, mi.ihs.map (fun h => (h.field, h.binders)) =
      (List.range' (mi.fields.length - mi.ihs.length) mi.ihs.length).map fun f => (f, []))
    (hRF : RecFixOf E B σ rv us minors F) :
    ∀ ivs' cvs' motives' members, σ.recBlock? rv = some (ivs', cvs') →
      recShape rv.numParams rv.numMotives rv.type (cvs'.map (·.numFields)) =
        some (motives', minors) →
      recMembers σ minors 0 ivs' motives' = some members → MembersOK rv.numMinors members := by
  intro ivs' cvs' motives' members hb hs hrm
  rw [hblk] at hb
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
  rw [hshape] at hs
  obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hs)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hmlN, -⟩ := hRF
  obtain ⟨hmolen, hmo1, -, -, -, hmin⟩ := rec_minors_mut henv hsub hcr hT hcT hblk hniv hshape
  have hn := recMembers_length ivs motives 0 _ hmolen.symm hrm
  intro mem hmem
  obtain ⟨h1, h2⟩ := recMembers_ok (n := ivs.length) (cvs := cvs) hmin hihs ivs motives 0 _ hmo1
    (recBlock_facts hblk).2 hrm mem hmem
  refine ⟨h1, fun c hc => ?_⟩
  obtain ⟨h3, h4⟩ := h2 c hc
  exact ⟨hn ▸ h3, hmlN ▸ h4⟩

end

end EraseProof.Machine.Rec
