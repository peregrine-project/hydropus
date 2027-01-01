import Middle.M4.WfChain3
import Middle.M4.PassBStore
import LcnfProof.PassBN.WInst

/-!
# The chain conditions of P1–P5 on pass B's output

The λpure passes P1–P5 keep `WfPure` under the conditions `PureChainConds3` on their input. This
file relates these conditions, on the λpure program that pass B emits, to pass B's precondition
`WfLBE3`:

* the store conjuncts of `PureChainConds3` follow from `WfLBE3` for every program:
  `noStore_chain_passB` (pass B emits no store, `WfB.St.noStoreDs_passBOut`, and P1–P4 create
  none, `noStore_chain`), and so does P5's `constObjDs` (`constObj_chain_passB`: pass B declares
  every global with the type `tobj`, P1–P4 keep the types); the remaining conjuncts are the
  decidable checks `PureChainChecks3`;
* `pureChainConds3_of_checks`: a program without stores that satisfies `constObjDs` after P4 and
  `PureChainChecks3` satisfies `PureChainConds3`.

Whether `PureChainChecks3` holds on pass B's output for every `WfLBE3` program is open (the checks
are about the programs after P1, P2, P3, P4).

Counterpart: CertiRocq's `correct_rel_compose` (`LambdaANF/toplevel_theorems.v:901`) needs the
postcondition of a pass to imply the precondition of the next.
-/

open Lean Lean.Compiler.LCNF
open Pipeline Pipeline.Spec E2E.NatW E2E.NatE2E
open LcnfProof.PassB.N.WfB (WfLBE3)

namespace Middle.M4

open Middle.Known.Wf Middle.Uncurry.Wf Middle.Dead.Wf Middle.Glob.Wf

/-! ## Stores along the chain -/

theorem noStore_unwrap : ∀ (N : Nat) (c : Code .impure), sizeOf c < N →
    noStoreC (wrapC c) = true → noStoreC c = true := by
  intro N
  induction N with
  | zero => intro c hc; omega
  | succ N ih =>
  intro c hN h
  cases c with
  | «let» d k =>
    simp only [wrapC, noStoreC] at h ⊢
    exact ih k (by simp only [Code.let.sizeOf_spec] at hN; omega) h
  | jp fd k =>
    obtain ⟨x, nm, ps, t, v⟩ := fd
    simp only [wrapC, noStoreC, Bool.and_eq_true] at h ⊢
    simp only [Code.jp.sizeOf_spec, FunDecl.mk.sizeOf_spec] at hN
    exact ⟨ih v (by omega) h.1, ih k (by omega) h.2⟩
  | cases cs =>
    obtain ⟨tn, rty, dsc, alts⟩ := cs
    simp only [wrapC, noStoreC] at h ⊢
    rw [wrapAs_eq_map] at h
    rcases alts with ⟨l⟩
    simp only [List.map_toArray, noStoreAs] at h ⊢
    induction l with
    | nil => rfl
    | cons a l ihl =>
      simp only [List.map_cons, noStoreAl, Bool.and_eq_true] at h ⊢
      refine ⟨?_, ihl ?_ h.2⟩
      · rw [noStoreA_eq]
        rw [noStoreA_eq, getCode_wrapA] at h
        have hs := sizeOf_mem_alt (cs := ⟨tn, rty, dsc, ⟨a :: l⟩⟩)
          (by show a ∈ (⟨a :: l⟩ : Array (Alt .impure)); simp)
        simp only [Code.cases.sizeOf_spec] at hN
        exact ih _ (by omega) h.1
      · simp only [Code.cases.sizeOf_spec, Cases.mk.sizeOf_spec] at hN ⊢
        simp only [Array.mk.sizeOf_spec, List.cons.sizeOf_spec] at hN ⊢
        omega
  | sset => simp [wrapC, noStoreC] at h
  | uset => simp [wrapC, noStoreC] at h
  | _ => rfl

theorem noStoreDs_iff (ds : Array (Decl .impure)) :
    noStoreDs ds = true ↔ ∀ d ∈ ds.toList, noStoreD d = true := by
  simp only [noStoreDs, List.all_eq_true]
  rfl

/-- A pass that maps each declaration's code by `g` keeps `noStoreDs` when `g` keeps
`noStoreC` under `wrapC`. -/
theorem noStoreDs_map (ds : Array (Decl .impure)) (f : Decl .impure → Decl .impure)
    (hf : ∀ d, (∀ b, d.value = .code b → noStoreC b = true) →
      ∀ b', (f d).value = .code b' → noStoreC (wrapC b') = true)
    (h : noStoreDs ds = true) : noStoreDs (ds.map f) = true := by
  rw [noStoreDs_iff] at h ⊢
  intro x hx
  simp only [Array.toList_map, List.mem_map] at hx
  obtain ⟨d, hd, rfl⟩ := hx
  have hd' : ∀ b, d.value = .code b → noStoreC b = true := by
    intro b hb
    have := h d hd
    simpa [noStoreD, hb] using this
  unfold noStoreD
  split
  · rename_i b' hb'
    exact noStore_unwrap _ _ (Nat.lt_succ_self _) (hf d hd' b' hb')
  · rfl

theorem noStore_d1 {ds : Array (Decl .impure)} (h : noStoreDs ds = true) :
    noStoreDs (d1 ds) = true := by
  refine noStoreDs_map ds _ ?_ h
  intro d hd b' hb'
  cases hv : d.value with
  | extern e => simp [Middle.Known.knownDecl, hv] at hb'
  | code b =>
    simp only [Middle.Known.knownDecl, hv, DeclValue.code.injEq] at hb'
    subst hb'
    exact noStore_known _ _ b (Nat.lt_succ_self _) List.nil (hd b hv)

theorem noStore_d2 {ds : Array (Decl .impure)} (h : noStoreDs (d1 ds) = true) :
    noStoreDs (d2 ds) = true := by
  unfold d2
  rw [uncurryDsP_false]
  refine noStoreDs_map _ _ ?_ h
  intro d hd b' hb'
  cases hv : d.value with
  | extern e => simp [Uncurry.trDecl, hv] at hb'
  | code b =>
    simp only [Uncurry.trDecl, hv, DeclValue.code.injEq] at hb'
    subst hb'
    exact noStore_tr _ _ b (Nat.lt_succ_self _) List.nil (hd b hv)

theorem noStore_d3 {ds : Array (Decl .impure)} (h : noStoreDs (d2 ds) = true) :
    noStoreDs (d3 ds) = true := by
  rw [noStoreDs_iff]
  intro x hx
  have := Uncurry.WfC.noStoreD_wrapDs_spec h (wrapDecl x)
    (List.mem_append_left _ (List.mem_map_of_mem hx))
  unfold noStoreD at this ⊢
  cases hv : x.value with
  | extern e => rfl
  | code b =>
    simp only [wrapDecl, hv] at this
    exact noStore_unwrap _ _ (Nat.lt_succ_self _) this

theorem noStore_d4 {ds : Array (Decl .impure)} (h : noStoreDs (d3 ds) = true) :
    noStoreDs (d4 ds) = true := by
  unfold d4
  refine noStoreDs_map _ _ ?_ h
  intro d hd b' hb'
  cases hv : d.value with
  | extern e => simp [Middle.Dead.deadDecl, hv] at hb'
  | code b =>
    simp only [Middle.Dead.deadDecl, hv, DeclValue.code.injEq] at hb'
    subst hb'
    exact noStore_dead _ _ b (Nat.lt_succ_self _) (hd b hv)

/-- **P1–P4 create no store.** -/
theorem noStore_chain {ds : Array (Decl .impure)} (h : noStoreDs ds = true) :
    noStoreDs (d1 ds) = true ∧ noStoreDs (d2 ds) = true ∧ noStoreDs (d3 ds) = true ∧
      noStoreDs (d4 ds) = true := by
  have h1 := noStore_d1 h
  have h2 := noStore_d2 h1
  have h3 := noStore_d3 h2
  exact ⟨h1, h2, h3, noStore_d4 h3⟩

/-! ## Result types along the chain: P5's `constObjDs` -/

/-- Every declaration has the type `tobj`. -/
def AllObj (ds : Array (Decl .impure)) : Prop := ∀ d ∈ ds.toList, d.type = LcnfProof.PassB.tobjTy

theorem allObj_map {ds : Array (Decl .impure)} (f : Decl .impure → Decl .impure)
    (hf : ∀ d, (f d).type = d.type) (h : AllObj ds) : AllObj (ds.map f) := by
  intro x hx
  simp only [Array.toList_map, List.mem_map] at hx
  obtain ⟨d, hd, rfl⟩ := hx
  rw [hf]; exact h d hd

theorem allObj_d4 {ds : Array (Decl .impure)} (h : AllObj ds) : AllObj (d4 ds) := by
  have h1 : AllObj (d1 ds) := allObj_map _ (fun d => rfl) h
  have h2 : AllObj (d2 ds) := by
    unfold d2; rw [uncurryDsP_false]; exact allObj_map _ (fun d => rfl) h1
  have h3 : AllObj (d3 ds) := by
    intro x hx
    simp only [d3, Uncurry.uncurryDsP, Array.toList_append, Array.toList_map,
      List.mem_append, List.mem_map] at hx
    rcases hx with ⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩
    · exact h2 d hd
    · simp only [Uncurry.specDecls, List.mem_filterMap, Option.map_eq_some_iff] at hd
      obtain ⟨e, -, d0, hd0, rfl⟩ := hd
      have hm : d0 ∈ (d2 ds).toList := by
        rw [decl?_PU] at hd0
        exact List.mem_of_find?_eq_some hd0
      show (Uncurry.specDecl0 d0 e.2.1 e.2.2).type = _
      simp only [Uncurry.specDecl0]
      exact h2 d0 hm
  exact allObj_map _ (fun d => rfl) h3

theorem constObjDs_of_allObj {ds : Array (Decl .impure)} (h : AllObj ds) : constObjDs ds = true := by
  simp only [constObjDs, List.all_eq_true]
  intro c _
  split
  · rename_i d hd
    rw [h d (List.mem_of_find?_eq_some hd)]
    rfl
  · rfl

/-- **P5's `constObjDs` on pass B's output**: pass B declares every global with the type `tobj`,
and P1–P4 keep the types. -/
theorem constObj_chain_passB {p : LProg} {out : LcnfProof.PassB.PassBOut} (hp : WfLBE3 p)
    (ho : LcnfProof.PassB.N.passBOut p.1 p.2 = .ok out) : constObjDs (d4 out.decls) = true := by
  apply constObjDs_of_allObj
  apply allObj_d4
  intro d hd
  obtain ⟨f, ps, b, rfl⟩ := LcnfProof.PassB.N.WfB.St.mkDecl_passBOut hp.self ho d hd
  rfl

/-! ## The chain conditions on pass B's output -/

/-- The conjuncts of `PureChainConds3` other than the stores and `constObjDs`: decidable checks
on the source and the intermediate programs. -/
def PureChainChecks3 (ds : Array (Decl .impure)) : Prop :=
  noSelfCallDs3 ds = true ∧ noBadCallDs3 (d1 ds) = true ∧ p3CondB (d2 ds) = true ∧
    deadOKDs (d3 ds) = true ∧ arityGDs (d4 ds) = true

theorem pureChainConds3_of_checks {ds : Array (Decl .impure)} (hs : noStoreDs ds = true)
    (hco : constObjDs (d4 ds) = true) (h : PureChainChecks3 ds) : PureChainConds3 ds := by
  obtain ⟨h1, h2, h3, h4⟩ := noStore_chain hs
  obtain ⟨c0, c1, c2, c3, c5⟩ := h
  exact ⟨c0, hs, c1, h1, c2, h2, c3, h3, hco, c5, h4⟩

/-- **The store conjuncts from `WfLBE3`**: on pass B's output for a program satisfying pass B's
corrected precondition, pass B and P1–P4 emit no store. -/
theorem noStore_chain_passB {p : LProg} {out : LcnfProof.PassB.PassBOut} (hp : WfLBE3 p)
    (ho : LcnfProof.PassB.N.passBOut p.1 p.2 = .ok out) :
    noStoreDs out.decls = true ∧ noStoreDs (d1 out.decls) = true ∧
      noStoreDs (d2 out.decls) = true ∧ noStoreDs (d3 out.decls) = true ∧
      noStoreDs (d4 out.decls) = true := by
  have h := LcnfProof.PassB.N.WfB.St.noStoreDs_passBOut hp.self ho
  exact ⟨h, noStore_chain h⟩

/-- **The chain conditions on pass B's output from `WfLBE3` and the checks.** -/
theorem pureChainConds3_of_passB {p : LProg} {out : LcnfProof.PassB.PassBOut} (hp : WfLBE3 p)
    (ho : LcnfProof.PassB.N.passBOut p.1 p.2 = .ok out) (hc : PureChainChecks3 out.decls) :
    PureChainConds3 out.decls :=
  pureChainConds3_of_checks (noStore_chain_passB hp ho).1 (constObj_chain_passB hp ho) hc

/-- The same through `passBCompile` (the compiler of `Pipeline.Spec.passBPass`). -/
theorem pureChainConds3_of_passBCompile {p : LProg} {ds : Array (Decl .impure)} (hp : WfLBE3 p)
    (ho : passBCompile p = .ok ds) (hc : PureChainChecks3 ds) : PureChainConds3 ds := by
  obtain ⟨out, e, rfl⟩ := LcnfProof.PassB.N.WfB.passBCompile_ok ho
  exact pureChainConds3_of_passB hp e hc

/-- **Non-vacuity**: the outputs of the three `WfLBE3` instances satisfy the checks, hence
`PureChainConds3` (`(L1, T1)`: `2 ^ 100 + 1`; `(LR3, TR3)`: `pow2 70`; `(LC, TC)`: a `case` on a
saturated `Nat.beq` and a closure call). -/
theorem pureChainChecks3_out1 : PureChainChecks3 LcnfProof.PassB.N.Instance.out1.decls := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    (try simp only [p3CondB, Uncurry.WfS.specNamesB, NamesSplit.namesP2_eq_D,
      NamesSplit.namesP2D_eq_E]) <;>
    decide +kernel

theorem pureChainChecks3_out3 : PureChainChecks3 LcnfProof.PassB.N.Instance.out3.decls := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    (try simp only [p3CondB, Uncurry.WfS.specNamesB, NamesSplit.namesP2_eq_D,
      NamesSplit.namesP2D_eq_E]) <;>
    decide +kernel

theorem pureChainChecks3_outC : PureChainChecks3 LcnfProof.PassB.N.Instance.outC.decls := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    (try simp only [p3CondB, Uncurry.WfS.specNamesB, NamesSplit.namesP2_eq_D,
      NamesSplit.namesP2D_eq_E]) <;>
    decide +kernel

/-! ## Run 1's conditions fail on pass B's output -/

/-- **`PureChainConds` does not follow from `WfLBE3`**: on the instance
`(LR3, TR3)` (`pow2 70` by a fixpoint) pass B's output fails `noSelfCallDs`; P1–P5's output is
`WfPure`, and the output satisfies the weaker `PureChainConds3`. -/
theorem pureChainConds_not_passB :
    WfLBE3 (LcnfProof.PassB.N.Instance.LR3, LcnfProof.PassB.N.Instance.TR3) ∧
      LcnfProof.PassB.N.passBOut LcnfProof.PassB.N.Instance.LR3 LcnfProof.PassB.N.Instance.TR3 =
        .ok LcnfProof.PassB.N.Instance.out3 ∧
      ¬ PureChainConds LcnfProof.PassB.N.Instance.out3.decls ∧
      PureChainConds3 LcnfProof.PassB.N.Instance.out3.decls ∧
      WfPure (m4Ds LcnfProof.PassB.N.Instance.out3.decls) := by
  have hc3 : PureChainConds3 LcnfProof.PassB.N.Instance.out3.decls :=
    pureChainConds3_of_passB LcnfProof.PassB.N.WfB.B_wf_corrected3_instances.2.1
      LcnfProof.PassB.N.Instance.passBOut3 pureChainChecks3_out3
  refine ⟨LcnfProof.PassB.N.WfB.B_wf_corrected3_instances.2.1, LcnfProof.PassB.N.Instance.passBOut3,
    ?_, hc3, pureM4_wf3 ⟨LcnfProof.PassB.N.WfB.B_wf_corrected3_instances.2.2, hc3⟩⟩
  intro h
  have : noSelfCallDs LcnfProof.PassB.N.Instance.out3.decls = false := by decide +kernel
  rw [h.1] at this
  cases this


/-! ## The end-to-end theorem with pass B's corrected precondition -/

/-- **Lean to VeIR, kernel front, from `WfLBE3` of the λ□ program and the checks**:
`lean_veir_correct_ofC3` with its hypothesis on the λpure program replaced by `WfLBE3` of the
λ□ program of `K1 ≫ M` and the decidable checks `PureChainChecks3` of pass B's output (the store
conjuncts and `constObjDs` follow from `WfLBE3`, `pureChainConds3_of_passBCompile`). -/
theorem lean_veir_correct_ofB (hK : K1_statement) (hM : M_statement) (hB : B_statement)
    (hE : E_statement) (p : FrontProg) (hF : FrontHyp p) (hnat : p.cfg.nat = .machine)
    (n₀ l : Nat) (ds : Array (Decl .impure)) (q : VProgN)
    (hcond : ∀ L, compileComp frontM (lboxCompile n₀) p = .ok L →
      LcnfProof.PassB.N.WfB.WfLBE3 L ∧ ∀ ds', passBCompile L = .ok ds' → PureChainChecks3 ds')
    (hc : compileKD n₀ p = .ok ds) (hq : emitCompileN ds = .ok q) (hl : EmitRes l q)
    (n : Nat) (hv : LeanMN.Eval p n) (rt : LeanRt) :
    VeirNum rt l ds q n := by
  refine lean_veir_correct_ofC3 hK hM hB hE p hF hnat n₀ l ds q ?_ hc hq hl n hv rt
  intro ds' h'
  unfold compileKB compileComp at h'
  split at h'
  · cases h'
  · rename_i L hL
    split at h'
    · cases h'
    · rename_i ds'' hds
      cases h'
      obtain ⟨hw, hch⟩ := hcond L (by unfold compileComp; rw [hL])
      exact pureChainConds3_of_passBCompile hw hds (hch _ hds)

end Middle.M4
