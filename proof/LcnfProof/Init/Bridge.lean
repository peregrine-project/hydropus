import LcnfProof.Init.EncT
import LcnfProof.Sim.Builtins
import LcnfProof.PassBN.Kername

/-!
# From deterministic λ□ runs to strict runs

A realizer gives an arity and a partial function on values to axioms of a λ□ environment. This file
relates two λ□ evaluations with realised axioms: `LBEvalPD R` (`Init/TargetD.lean`) and the strict
evaluation `LBEvalS R'` (`PassBN/EvalS.lean`), which reads a term `t` as `encT t`, with every integer
in the binary representation `enc`.

* `RealCorr R R' lenv`: every axiom of `lenv` that `R` realises is realised by `R'` with the same
  arity, a result `r` of `R` on `ts` gives the result `encT r` of `R'` on `ts.map encT`, and no
  result of `R` is headed by a constant.
* `EnvOK lenv`: the bodies of `lenv` have small integers and no binder `limbs`.
* `LBEvalPD.head_ax`: a value headed by a constant is headed by a realised axiom.
* `bridge`: under `RealCorr R R' lenv` and `EnvOK lenv`, a run of `LBEvalPD R` from a term `t`
  without the binder `limbs` to `v` gives a run of `LBEvalS R'` from `encT t` to `encT v`.

The rule `appCong` of `LBEvalPD` does not apply when the function is headed by a realised axiom.
Without this condition a saturated application of such an axiom would also be a value, and a run
through that value would have no counterpart in `LBEvalS`.
-/

open Lean EraseProof LcnfProof LcnfProof.Sim AsmNat
open LcnfProof.PassB.N (LBEvalS RNatS gS decS decS_enc)

namespace LcnfProof.Init

/-! ## The realizers -/

/-- The result of a `Nat` operation as an LCNF value. -/
def ofRes : NatRes → Val
  | .nat m => .nat m
  | .bool b => boolV b
  | .dec b => decV b

/-- Each builtin of the LCNF route is an operation of `natOps`, with the same meaning on numbers. -/
theorem builtin_op : ∀ n ∈ builtinNames, ∃ op ∈ natOps,
    RNatS (toKername n) = some (op.ar, gS op) ∧ ∃ f, natPrims false n = some (op.ar, f) ∧
      ∀ xs : List Nat, xs.length = op.ar → f (xs.map .nat) = some (ofRes (op.f xs)) := by
  intro n hn
  simp only [builtinNames, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  refine ⟨_, ?_, rfl, _, rfl, ?_⟩ <;>
  (try simp [natOps, natOpsN]) <;>
  intro xs hx <;>
  (rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, xs⟩⟩⟩ <;>
    simp only [op1, op2, opAdd, opSub, opMul, opDiv, opMod, opPow, opGcd, opLand, opLor, opXor,
      opShiftLeft, opShiftRight, opPred, opLog2, opBeq, opBle, opBlt, opDecEq, opDecLt, opDecLe,
      List.length_cons, List.length_nil] at hx <;> (try omega)) <;>
  simp [nat1, nat2, ofRes, op1, op2, opAdd, opSub, opMul, opDiv, opMod, opPow, opGcd, opLand,
    opLor, opXor, opShiftLeft, opShiftRight, opPred, opLog2, opBeq, opBle, opBlt, opDecEq, opDecLt,
    opDecLe]

/-- `F` reads `Bool` and `Decidable` as the binary route does (`boolT`, `decT`). -/
def RbOK (F : Name → Option ConstantInfo) : Prop :=
  ctorTab F ``Bool.false = some (boolInd, 0, 0, 0) ∧ ctorTab F ``Bool.true = some (boolInd, 1, 0, 0) ∧
    ∃ np nf, ctorTab F ``Decidable.intro = some (decInd, 0, np, nf)

theorem readback_bool {F : Name → Option ConstantInfo} (hF : RbOK F) (b : Bool) :
    readback F (boolV b) = boolT b := by
  cases b
  · simp [boolV, readback, hF.1, readbackL, boolT, EraseProof.mkApps]
  · simp [boolV, readback, hF.2.1, readbackL, boolT, EraseProof.mkApps]

theorem noLimbs_natTerm (n : Nat) : noLimbs (natTerm n) = true := by unfold natTerm; split <;> rfl

/-- The readback of `natRealizer` read by `encT` is `RNatS`'s value. -/
theorem encT_readback_res {F : Name → Option ConstantInfo} (hF : RbOK F) (r : NatRes) :
    encT (readback F (ofRes r)) = r.toLB ∧ noLimbs (readback F (ofRes r)) = true := by
  cases r with
  | nat m =>
    simp only [ofRes, readback, NatRes.toLB]
    exact ⟨encT_natTerm m, noLimbs_natTerm m⟩
  | bool b =>
    simp only [ofRes, NatRes.toLB]
    rw [readback_bool hF]
    cases b <;> exact ⟨rfl, rfl⟩
  | dec b =>
    obtain ⟨np, nf, hd⟩ := hF.2.2
    simp only [ofRes, NatRes.toLB, decV, readback, hd, readbackL]
    rw [readback_bool hF]
    cases b <;> exact ⟨rfl, rfl⟩

theorem decodeArg_nat {t : LBTerm} {a : Nat} (h : decodeArg t = some (.nat a)) :
    encT t = enc a := by
  cases t with
  | prim p =>
    obtain ⟨tg, b⟩ := p
    cases tg
    simp only [decodeArg, Option.some.injEq, Val.nat.injEq] at h
    subst h
    rfl
  | box => simp [decodeArg] at h
  | fix ds i =>
    cases ds with
    | nil =>
      simp only [decodeArg, Option.some.injEq, Val.nat.injEq] at h
      subst h
      rfl
    | cons => simp [decodeArg] at h
  | _ => simp [decodeArg] at h

theorem mapM_decodeArg_nats : ∀ {ts : List LBTerm} {xs : List Nat},
    ts.mapM decodeArg = some (xs.map .nat) → ts.map encT = xs.map enc
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | t :: ts, xs, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨v, hv, vs, hvs, he⟩ := h
    cases xs with
    | nil => simp at he
    | cons x xs =>
      simp only [List.map_cons, List.cons.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      rw [List.map_cons, List.map_cons, decodeArg_nat hv, mapM_decodeArg_nats hvs]

theorem mapM_decS_enc : ∀ xs : List Nat, (xs.map enc).mapM decS = some xs
  | [] => rfl
  | x :: xs => by simp [List.mapM_cons, decS_enc, mapM_decS_enc xs]

/-- The arguments of a builtin on which it returns are numbers. -/
theorem nats_of_forall {vs : List Val} (h : ∀ v ∈ vs, ∃ a, v = .nat a) :
    ∃ xs : List Nat, vs = xs.map .nat := by
  induction vs with
  | nil => exact ⟨[], rfl⟩
  | cons v vs ih =>
    obtain ⟨a, rfl⟩ := h v (.head _)
    obtain ⟨xs, rfl⟩ := ih (fun w hw => h w (.tail _ hw))
    exact ⟨a :: xs, rfl⟩

theorem natPrims_len {n : Name} {ar : Nat} {f : List Val → Option Val}
    (h : natPrims false n = some (ar, f)) {vs : List Val} {r : Val} (hr : f vs = some r) :
    vs.length = ar := by
  unfold natPrims at h
  split at h <;> (try cases h) <;> simp only [nat2, nat1] at hr <;>
    split at hr <;> (try cases hr) <;> rfl

/-- **The two realizers agree on the axioms of `natRealizer F`.** -/
theorem natRealizer_corr {F : Name → Option ConstantInfo} (hF : RbOK F) {c : Kername} {ar : Nat}
    {g : List LBTerm → Option LBTerm} (h : natRealizer F c = some (ar, g)) :
    ∃ g', RNatS c = some (ar, g') ∧
      ∀ ts r, g ts = some r → g' (ts.map encT) = some (encT r) ∧ noLimbs r = true := by
  unfold natRealizer at h
  cases hfind : builtinNames.find? (fun n => toKername n == c) with
  | none => rw [hfind] at h; cases h
  | some n =>
    rw [hfind] at h
    have hn : n ∈ builtinNames := List.mem_of_find?_eq_some hfind
    have hc : toKername n = c := by simpa using List.find?_some hfind
    subst hc
    obtain ⟨op, -, hR, f, hP, hf⟩ := builtin_op n hn
    have hns : (n == ``Nat.succ) = false := by
      simp only [builtinNames, List.mem_cons, List.not_mem_nil, or_false] at hn
      rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    simp only [natPrimsS, hns, Bool.false_eq_true, ite_false, hP, Option.map_some,
      Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨gS op, hR, fun ts r hr => ?_⟩
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hr
    obtain ⟨vs, hvs, v, hv0, rfl⟩ := hr
    obtain ⟨-, hshape⟩ := natPrims_shape hP
    obtain ⟨hnats, -⟩ := hshape vs v hv0
    obtain ⟨xs, rfl⟩ := nats_of_forall hnats
    have hlen : xs.length = op.ar := by simpa using natPrims_len hP hv0
    rw [hf xs hlen] at hv0
    cases hv0
    have hts := mapM_decodeArg_nats hvs
    obtain ⟨he, hl⟩ := encT_readback_res hF (op.f xs)
    refine ⟨?_, hl⟩
    rw [hts, he]
    simp only [gS, List.length_map, hlen, ↓reduceIte, mapM_decS_enc, Option.map_some]

/-- The correspondence of two realizers that the bridge needs, on the axioms of `lenv`: every
axiom realised by `R` is realised by `R'` with the same arity and the results read by `encT`
(results without the binder `limbs`), and no result of `R` is headed by a constant. -/
structure RealCorr (R R' : Realizer) (lenv : GlobalDeclarations) : Prop where
  ax : ∀ c ar g, lookupConst lenv c = some ⟨none⟩ → R c = some (ar, g) →
    ∃ g', R' c = some (ar, g') ∧
      ∀ ts r, g ts = some r → g' (ts.map encT) = some (encT r) ∧ noLimbs r = true
  head : ∀ c ar g ts r, R c = some (ar, g) → g ts = some r → ∀ c', headOf r ≠ .const c'

/-- The bodies of `lenv` have small integers and no binder `limbs`. -/
def EnvOK (lenv : GlobalDeclarations) : Prop :=
  ∀ c d b, lookupConst lenv c = some d → d.cst_body = some b →
    smallLits b = true ∧ noLimbs b = true

/-- A value of `LBEvalPD R` headed by a constant is headed by an axiom of `lenv` that `R`
realises: constants without body are evaluated by `axConst`, `axPartial` and `axFull` only
(`lbAtom` excludes constants), and the results of `R` are not headed by a constant. -/
theorem LBEvalPD.head_ax {R : Realizer} {fl : WcbvFlags} {lenv : GlobalDeclarations}
    (hR : ∀ c ar g ts r, R c = some (ar, g) → g ts = some r → ∀ c', headOf r ≠ .const c')
    {t v : LBTerm} (h : LBEvalPD R fl lenv t v) :
    ∀ c, headOf v = .const c → lookupConst lenv c = some ⟨none⟩ ∧ (R c).isSome = true := by
  induction h with
  | box => intro c hc; simp [headOf] at hc
  | beta _ _ _ _ _ ih => exact ih
  | zeta _ _ _ ih => exact ih
  | iota _ _ _ _ _ _ _ _ ih => exact ih
  | iotaSing _ _ _ _ _ _ ih => exact ih
  | fix _ _ _ _ _ _ _ ih => exact ih
  | fixValue =>
    intro c hc
    simp only [headOf, headOf_mkApps] at hc
    cases hc
  | fix' _ _ _ _ _ _ _ ih => exact ih
  | delta _ _ _ ih => exact ih
  | proj _ _ _ _ _ _ _ ih => exact ih
  | projProp => intro c hc; simp [headOf] at hc
  | construct =>
    intro c hc
    simp only [headOf, headOf_mkApps] at hc
    cases hc
  | appCong _ _ _ ih1 _ =>
    intro c hc
    exact ih1 c (by simpa only [headOf] using hc)
  | prim => intro c hc; simp [headOf] at hc
  | @atom t ha =>
    intro c hc
    cases t <;> simp_all [headOf, lbAtom]
  | @axConst c ar g hl hRc _ =>
    intro c' hc
    simp only [headOf, LBTerm.const.injEq] at hc
    subst hc
    exact ⟨hl, by simp [hRc]⟩
  | @axPartial f c vs ar g a v _ hl hRc _ _ _ _ =>
    intro c' hc
    simp only [headOf_mkApps, headOf, LBTerm.const.injEq] at hc
    subst hc
    exact ⟨hl, by simp [hRc]⟩
  | @axFull f c vs ar g a v r _ hl hRc _ _ hg _ _ =>
    intro c' hc
    exact absurd hc (hR c ar g _ r hRc hg c')

/-- In the rule `appCong`: a value of `LBEvalPD R` that is not a realised axiom application of
`R` is not one of any realizer. -/
theorem isRAxApp_of_head {R R' : Realizer} {lenv : GlobalDeclarations} {t : LBTerm}
    (hv : ∀ c, headOf t = .const c → lookupConst lenv c = some ⟨none⟩ ∧ (R c).isSome = true)
    (h : isRAxAppP R lenv t = false) : isRAxApp R' lenv t = false := by
  unfold isRAxAppP at h
  unfold isRAxApp
  cases hh : headOf t with
  | const c =>
    obtain ⟨h1, h2⟩ := hv c hh
    rw [hh] at h
    simp [h1, h2] at h
  | _ => rfl

/-! ## The bridge -/

variable {R R' : Realizer} {lenv : GlobalDeclarations}

/-- A number of the run-time system is a value. -/
theorem enc_eval (n : Nat) : LBEvalS R' defaultFlags lenv (enc n) (enc n) := by
  unfold enc
  split
  · exact .prim
  · exact .atom rfl

/-- **The bridge**: a deterministic run with `R` from a term without the binder `limbs` is a strict
run with `R'` of its binary reading, to the binary reading of the value, which has no binder
`limbs` either. -/
theorem bridge (hc : RealCorr R R' lenv) (hE : EnvOK lenv) {t v : LBTerm}
    (h : LBEvalPD R defaultFlags lenv t v) (ht : noLimbs t = true) :
    LBEvalS R' defaultFlags lenv (encT t) (encT v) ∧ noLimbs v = true := by
  induction h with
  | box _ _ ih1 ih2 =>
    simp only [noLimbs, Bool.and_eq_true] at ht
    exact ⟨.box (ih1 ht.1).1 (ih2 ht.2).1, rfl⟩
  | @beta f na b a a' res _ _ _ ih1 ih2 ih3 =>
    simp only [noLimbs, Bool.and_eq_true] at ht
    obtain ⟨e1, n1⟩ := ih1 ht.1
    obtain ⟨e2, n2⟩ := ih2 ht.2
    simp only [noLimbs, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at n1
    obtain ⟨e3, n3⟩ := ih3 (noLimbs_csubst n2 n1.2)
    rw [encT_csubst] at e3
    exact ⟨.beta e1 (encLit?_of_not_limbs n1.1) e2 e3, n3⟩
  | zeta _ _ ih1 ih2 =>
    simp only [noLimbs, Bool.and_eq_true] at ht
    obtain ⟨e1, n1⟩ := ih1 ht.1
    obtain ⟨e2, n2⟩ := ih2 (noLimbs_csubst n1 ht.2)
    rw [encT_csubst] at e2
    exact ⟨.zeta e1 e2, n2⟩
  | @iota discr ind c args pars cdecl brs br res a _ hpd hbr hlen hlen' _ ih1 ih2 =>
    simp only [noLimbs, Bool.and_eq_true] at ht
    obtain ⟨e1, n1⟩ := ih1 ht.1
    rw [noLimbs_mkApps] at n1
    obtain ⟨e2, n2⟩ := ih2 (noLimbs_iotaRed n1.2 (noLimbsB_get ht.2 hbr))
    rw [encT_mkApps] at e1
    rw [encT_iotaRed] at e2
    refine ⟨.iota a e1 hpd (encTB_get hbr) (by simpa using hlen) (by simpa using hlen') e2, n2⟩
  | iotaSing a _ hp hbrs _ ih1 ih2 =>
    subst hbrs
    simp only [noLimbs, noLimbsB, Bool.and_eq_true] at ht
    obtain ⟨e1, -⟩ := ih1 ht.1
    obtain ⟨e2, n2⟩ := ih2 (noLimbs_substl (fun t ht' => by
      rw [(List.mem_replicate.mp ht').2]; rfl) ht.2.1)
    rw [encT_substl, List.map_replicate] at e2
    exact ⟨.iotaSing a e1 hp rfl e2, n2⟩
  | @fix f mfix idx argsv a av fn res a0 _ _ hu _ ih1 ih2 ih3 =>
    simp only [noLimbs, Bool.and_eq_true] at ht
    obtain ⟨e1, n1⟩ := ih1 ht.1
    obtain ⟨e2, n2⟩ := ih2 ht.2
    rw [noLimbs_mkApps] at n1
    have hfn : noLimbs fn = true := noLimbs_cunfoldFix (by simpa [noLimbs] using n1.1) hu
    obtain ⟨e3, n3⟩ := ih3 (by
      simp only [noLimbs, Bool.and_eq_true]
      exact ⟨noLimbs_mkApps.mpr ⟨hfn, n1.2⟩, n2⟩)
    rw [encT_mkApps, encT_fix (ne_nil_of_cunfoldFix hu)] at e1
    simp only [encT, encT_mkApps] at e3
    exact ⟨.fix a0 e1 e2 (by rw [cunfoldFix_encTD hu, List.length_map]) e3, n3⟩
  | @fixValue f mfix idx argsv a av narg fn a0 _ _ hu hlt ih1 ih2 =>
    simp only [noLimbs, Bool.and_eq_true] at ht
    obtain ⟨e1, n1⟩ := ih1 ht.1
    obtain ⟨e2, n2⟩ := ih2 ht.2
    rw [encT_mkApps, encT_fix (ne_nil_of_cunfoldFix hu)] at e1
    refine ⟨?_, ?_⟩
    · simp only [encT, encT_mkApps]
      rw [encT_fix (ne_nil_of_cunfoldFix hu)]
      exact .fixValue a0 e1 e2 (cunfoldFix_encTD hu) (by simpa using hlt)
    · simp only [noLimbs, Bool.and_eq_true]
      exact ⟨n1, n2⟩
  | @fix' f mfix idx narg fn a av res a0 _ hu _ _ ih1 ih2 ih3 =>
    simp only [noLimbs, Bool.and_eq_true] at ht
    obtain ⟨e1, n1⟩ := ih1 ht.1
    obtain ⟨e2, n2⟩ := ih2 ht.2
    have hfn : noLimbs fn = true := noLimbs_cunfoldFix (by simpa [noLimbs] using n1) hu
    obtain ⟨e3, n3⟩ := ih3 (by simp only [noLimbs, Bool.and_eq_true]; exact ⟨hfn, n2⟩)
    rw [encT_fix (ne_nil_of_cunfoldFix hu)] at e1
    exact ⟨.fix' a0 e1 (cunfoldFix_encTD hu) e2 e3, n3⟩
  | @delta c decl body res hl hb _ ih =>
    obtain ⟨hs, hn⟩ := hE c decl body hl hb
    obtain ⟨e, n⟩ := ih hn
    rw [encT_of_small hs] at e
    exact ⟨.delta hl hb e, n⟩
  | @proj discr args cdecl a res p a0 _ hpd hlen hget _ ih1 ih2 =>
    simp only [noLimbs] at ht
    obtain ⟨e1, n1⟩ := ih1 ht
    rw [noLimbs_mkApps] at n1
    have ha : noLimbs a = true := n1.2 a (List.mem_of_getElem? hget)
    obtain ⟨e2, n2⟩ := ih2 ha
    rw [encT_mkApps] at e1
    exact ⟨.proj a0 e1 hpd (by simpa using hlen) (by rw [List.getElem?_map, hget]; rfl) e2, n2⟩
  | projProp a _ hp ih =>
    simp only [noLimbs] at ht
    exact ⟨.projProp a (ih ht).1 hp, rfl⟩
  | @construct ind c mdecl idecl cdecl f args a a' a0 hl _ hlt _ ih1 ih2 =>
    simp only [noLimbs, Bool.and_eq_true] at ht
    obtain ⟨e1, n1⟩ := ih1 ht.1
    obtain ⟨e2, n2⟩ := ih2 ht.2
    rw [encT_mkApps] at e1
    refine ⟨?_, ?_⟩
    · simp only [encT, encT_mkApps]
      exact .construct a0 hl e1 (by simpa using hlt) e2
    · simp only [noLimbs, Bool.and_eq_true]
      exact ⟨n1, n2⟩
  | @appCong f f' a a' hf hcond _ ih1 ih2 =>
    simp only [noLimbs, Bool.and_eq_true] at ht
    obtain ⟨e1, n1⟩ := ih1 ht.1
    obtain ⟨e2, n2⟩ := ih2 ht.2
    have hcond' := hcond
    simp only [Bool.or_eq_false_iff] at hcond'
    obtain ⟨⟨⟨⟨⟨-, hfx⟩, -⟩, -⟩, hp⟩, hra⟩ := hcond'
    have hfx : isFixApp f' = false := hfx
    obtain ⟨sl, sf, sfa, sb, sc, sp, -⟩ := encT_shape hp hfx
    refine ⟨.appCong e1 ?_ e2, by simp only [noLimbs, Bool.and_eq_true]; exact ⟨n1, n2⟩⟩
    rw [sl, sf, sfa, sb, sc, sp, isRAxApp_encT hp hfx,
      isRAxApp_of_head (LBEvalPD.head_ax hc.head hf) hra]
    simpa [hp, hra] using hcond
  | @prim p =>
    obtain ⟨tg, b⟩ := p
    cases tg
    refine ⟨?_, rfl⟩
    simp only [encT]
    exact enc_eval _
  | atom a =>
    refine ⟨?_, ht⟩
    rcases lbAtom_encT a with h | ⟨n, h⟩
    · exact .atom h
    · rw [h]; exact enc_eval n
  | @axConst c ar g hl hR har =>
    obtain ⟨g', hR', -⟩ := hc.ax c ar g hl hR
    exact ⟨.axConst hl hR' har, rfl⟩
  | @axPartial f c vs ar g a v _ hl hR hlt _ ih1 ih2 =>
    simp only [noLimbs, Bool.and_eq_true] at ht
    obtain ⟨e1, n1⟩ := ih1 ht.1
    obtain ⟨e2, n2⟩ := ih2 ht.2
    obtain ⟨g', hR', -⟩ := hc.ax c ar g hl hR
    rw [encT_mkApps] at e1
    refine ⟨?_, ?_⟩
    · rw [encT_mkApps, List.map_append]
      exact .axPartial e1 hl hR' (by simpa using hlt) e2
    · rw [noLimbs_mkApps] at n1 ⊢
      refine ⟨n1.1, fun x hx => ?_⟩
      rcases List.mem_append.mp hx with hx | hx
      · exact n1.2 x hx
      · rw [List.mem_singleton] at hx; subst hx; exact n2
  | @axFull f c vs ar g a v r _ hl hR hlen _ hg ih1 ih2 =>
    simp only [noLimbs, Bool.and_eq_true] at ht
    obtain ⟨e1, -⟩ := ih1 ht.1
    obtain ⟨e2, -⟩ := ih2 ht.2
    obtain ⟨g', hR', hgg⟩ := hc.ax c ar g hl hR
    obtain ⟨hr, nr⟩ := hgg _ _ hg
    rw [encT_mkApps] at e1
    rw [List.map_append] at hr
    exact ⟨.axFull e1 hl hR' (by simpa using hlen) e2 hr, nr⟩

/-- The readback of a value is headed by `□`, a primitive integer or a constructor. -/
theorem headOf_readback (F : Name → Option ConstantInfo) (v : Val) (c : Kername) :
    headOf (readback F v) ≠ .const c := by
  cases v with
  | ctor k args =>
    simp only [readback]
    split
    · rw [headOf_mkApps]; simp [headOf]
    · simp [headOf]
  | nat n => rw [readback]; unfold natTerm; split <;> simp [headOf]
  | _ => simp [readback, headOf]

/-- `RealCorr` for the realizer of the LCNF front and the strict realizer. -/
theorem realCorr_nat {F : Name → Option ConstantInfo} (hF : RbOK F) :
    RealCorr (natRealizer F) RNatS lenv where
  ax := fun _ _ _ _ hR => natRealizer_corr hF hR
  head := by
    intro c ar g ts r hR hg c'
    unfold natRealizer at hR
    split at hR
    · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hR
      obtain ⟨⟨ar0, g0⟩, -, rfl, rfl⟩ := hR
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at hg
      obtain ⟨-, -, v, -, rfl⟩ := hg
      exact headOf_readback F v c'
    · cases hR

end LcnfProof.Init
