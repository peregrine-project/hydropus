import EraseProof.Machine.Trav.M.CasesNatInd
import Pipeline.Spec.OpTypes

/-!
# The oracle's answers on `Nat.beq n 0` and `Nat.sub n 1`

The `.machine` erasure of `Nat.casesOn` builds the terms `Nat.beq n 0`, `Nat.sub n 1` and
`s (Nat.sub n 1)`, under the locals extended by `n : Nat`, and is correct only if the erasability
oracle answers `false` on them. With the types `OpTypes` the first two have typed
translations at `Bool` and `Nat`, which are not erasable (`not_erasable_of_FO`), so the oracle
answers `false` (`isErasable_false_of`):

* `isErasable_op_natCase`: the spine `op n k` of a constant bound to a Metalean constant of type
  `Nat → Nat → C` with `C` first-order (`Nat` or `Bool`);
* `isErasable_beq_natCase`, `isErasable_sub_natCase`: `Nat.beq n 0` and `Nat.sub n 1`.

The third term, the successor branch `s (Nat.sub n 1)`, is not treated in this file.

Counterpart: MetaRocq's `isErasable` on terms of a non-propositional inductive type
(`MR E/EArities.v`); none for the `.machine` encoding.
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec
open Metalean (Head ConstKind EnvWF Defeq TypeEq IsType CtxWF Ctx Sigs Env)

namespace EraseProof.Machine.Iface2

open EraseProof.Machine.Trav.M EraseProof.MachineEnv

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P decls : List ConstantInfo}
  {view : EnvView} {cfg : ErasureConfig}

/-- **The oracle keeps `op n k`** for a constant `op` bound to a Metalean constant of type
`Nat → Nat → C`, `C` first-order, under the locals extended by `n : Nat`. -/
theorem isErasable_op_natCase (hG : CoreEnvM E B P decls view cfg)
    (hD : Trav.FrameM.DeclsOK ⟨decls, view⟩ cfg) (hNv : NatEnvM E B)
    {ηN : Head ζ (.inductive Metalean.Nat.sig)} {ηB : Head ζ (.inductive Metalean.Bool.sig)}
    (hNB : B ``Nat = some (.ind ηN 0))
    (hlB : (E.get ηB).block.level{(![] : Fin 0 → Metalean.Level 0)} ≠ .zero)
    {op : Name} {C : Metalean.Expr ζ 0 2}
    (hC : C = Metalean.Expr.nat ηN ∨ C = Metalean.Expr.bool ηB)
    (hop : ConstOfType E B op (natArrow2 ηN C)) (k : Nat) (x : FVarId) (ls : List Local) :
    ∀ b, Pure.isErasable ⟨decls⟩ oracleFuel (⟨x, `n, .const ``Nat List.nil, none⟩ :: ls)
      (mkAppN (.const op List.nil) (List.toArray [.fvar x, .lit (.natVal k)])) = .ok b →
      b = false := by
  intro b h
  obtain ⟨kind, η, hb, hty⟩ := hop
  have hspine : mkAppN (.const op List.nil) (List.toArray [Lean.Expr.fvar x, .lit (.natVal k)]) =
      Lean.Expr.app (.app (.const op List.nil) (.fvar x)) (.lit (.natVal k)) := rfl
  rw [hspine] at h
  have hfx : Pure.findLocal (⟨x, `n, .const ``Nat List.nil, none⟩ :: ls) x =
      some ⟨x, `n, .const ``Nat List.nil, none⟩ := by
    simp [Pure.findLocal]
  have hfx1 : Pure.findLocal [⟨x, `n, .const ``Nat List.nil, none⟩] x =
      some ⟨x, `n, .const ``Nat List.nil, none⟩ := by
    simp [Pure.findLocal]
  rw [Pure.isErasable_agree (S := (· = x)) (ls₂ := [⟨x, `n, .const ``Nat List.nil, none⟩])
    hD.closed
    (fun y hy l hl => by
      subst hy; rw [hfx] at hl; cases hl
      exact ⟨by simp [FVarsIn], fun v hv => nomatch hv⟩)
    (fun y hy => by subst hy; rw [hfx, hfx1]) (by simp [FVarsIn])] at h
  obtain ⟨ηNat, o₀, o₁, hBN, hB0, hB1⟩ := hNv.binds
  rw [hNB] at hBN
  cases hBN
  obtain ⟨ls0, hls⟩ : ∃ ls, TrLevels (List.nil : List Name) List.nil natSig.nlevels = some ls :=
    ⟨_, rfl⟩
  obtain rfl : ls0 = ![] := funext fun i => i.elim0
  have hsat : SatTr E (List.nil : List Name) (.ind ηN 0) List.nil
      (List.ofFn (![] : Fin 0 → Metalean.Expr ζ 0 0) ++
        List.ofFn (![] : Fin 0 → Metalean.Expr ζ 0 0) ++ List.nil)
      ((Metalean.Expr.ind ηN 0 ![] ![] ![]).appList List.nil) :=
    .indSat ![] ![] List.nil hls
  have hA : TrM E B List.nil (.nil : Metalean.Ctx ζ 0 0 0) List.nil (.const ``Nat List.nil)
      ((Metalean.Expr.ind ηN 0 ![] ![] ![]).appList List.nil) :=
    .special (as := List.nil) hNB rfl (by simp) (fun i a a' h => by simp at h) hsat
  have hind : E[(.nil : Metalean.Ctx ζ 0 0 0)] ⊢
      ((Metalean.Expr.ind ηN 0 ![] ![] ![]).appList List.nil : Metalean.Expr ζ 0 0) :
      .sort ((E.get ηN).block.level{![]}) :=
    .indDF (fun p => p.elim0) (fun i => i.elim0)
  have hA' : E[(.nil : Metalean.Ctx ζ 0 0 0)] ⊢
      ((Metalean.Expr.ind ηN 0 ![] ![] ![]).appList List.nil : Metalean.Expr ζ 0 0) typ := ⟨_, hind⟩
  have hnil : E[(.nil : Metalean.Ctx ζ 0 0 0)] ⊢ ok := .nil
  have hΓ' : E[(Metalean.Ctx.nil : Metalean.Ctx ζ 0 0 0).snoc
      ((Metalean.Expr.ind ηN 0 ![] ![] ![]).appList List.nil)] ⊢ ok := .snoc hnil hA'
  have hloc := LocalsOK.pushFVar (lps := List.nil) (Γ := .nil) (Δ := List.nil) (ls := List.nil)
    (x := x) (nm := `n) (fun l hl => nomatch hl) rfl hA hA' hnil
  have hF0 : (MLCtx.pushLam (List.nil : MLCtx ζ 0 0) (some x)).findF x =
      some (.var (Fin.last 0)) := by
    simp [MLCtx.pushLam, MLCtx.findF, MLDecl.denote]
  have hns1 : ¬ SpecialHead B (Lean.Expr.const op List.nil) := by
    rintro ⟨c, us, b', hc, hb', hsp⟩
    cases hc
    rw [hb] at hb'
    cases hb'
    cases hsp
  have hns2 : ¬ SpecialHead B (Lean.Expr.app (.const op List.nil) (.fvar x)) := by
    rintro ⟨c, us, b', hc, hb', hsp⟩
    simp only [Lean.Expr.getAppFn] at hc
    cases hc
    rw [hb] at hb'
    cases hb'
    cases hsp
  obtain ⟨lsc, hlsc⟩ : ∃ ls, TrLevels (List.nil : List Name) List.nil 0 = some ls := ⟨_, rfl⟩
  obtain rfl : lsc = ![] := funext fun i => i.elim0
  have htr : TrM E B List.nil ((Metalean.Ctx.nil : Metalean.Ctx ζ 0 0 0).snoc
      ((Metalean.Expr.ind ηN 0 ![] ![] ![]).appList List.nil)) (MLCtx.pushLam List.nil (some x))
      (.app (.app (.const op List.nil) (.fvar x)) (.lit (.natVal k)))
      (.app (.app (.const η ![]) (.var (Fin.last 0))) (natLitM ηN k)) :=
    .app hns2 (.app hns1 (.const hb hlsc) (.fvar hF0)) (.lit hNB hB0 hB1)
  have hf := hty.wk ((Metalean.Expr.ind ηN 0 ![] ![] ![]).appList List.nil)
  obtain ⟨l, hT⟩ := hf.regular
  obtain ⟨l₁, l₂, hA1, hB1', -⟩ := Metalean.Defeq.forallE_ty_inv hT
  have hvar : E[(Metalean.Ctx.nil : Metalean.Ctx ζ 0 0 0).snoc
      ((Metalean.Expr.ind ηN 0 ![] ![] ![]).appList List.nil)] ⊢
      (.var (Fin.last 0)) : (Metalean.Expr.nat ηN).wk := by
    have hv := hΓ'.var (Fin.last 0)
    rw [Metalean.Ctx.get_last] at hv
    convert hv using 1
    simp only [Metalean.Expr.appList]
    rfl
  have hf' : E[(Metalean.Ctx.nil : Metalean.Ctx ζ 0 0 0).snoc
      ((Metalean.Expr.ind ηN 0 ![] ![] ![]).appList List.nil)] ⊢
      (.const η ![]) : (natArrow2 ηN C).wk := hf
  have happ1 := Metalean.Defeq.appDF hA1 hB1' hf' hvar (hB1'.inst_congr hvar)
  obtain ⟨l', hT1⟩ := happ1.regular
  obtain ⟨l₃, l₄, hA2, hB2, -⟩ := Metalean.Defeq.forallE_ty_inv hT1
  have hlit0 := OracleInfer.natLitM_typed (E := E) (lps := List.nil)
    (Γ := (Metalean.Ctx.nil : Metalean.Ctx ζ 0 0 0).snoc
      ((Metalean.Expr.ind ηN 0 ![] ![] ![]).appList List.nil)) ηN k
  have hlit : E[(Metalean.Ctx.nil : Metalean.Ctx ζ 0 0 0).snoc
      ((Metalean.Expr.ind ηN 0 ![] ![] ![]).appList List.nil)] ⊢ natLitM ηN k :
      Metalean.Expr.subst (Metalean.Subst.id.extend (Metalean.Expr.var (Fin.last 0)))
        (Metalean.Expr.rename (Metalean.Ren.wkFrom 0).lift (Metalean.Expr.nat ηN)) := by
    convert hlit0 using 2 <;>
      (simp [Metalean.Expr.nat, Metalean.Expr.rename, Metalean.Expr.subst]
       try (constructor <;> funext i <;> exact i.elim0))
  have happ2 := Metalean.Defeq.appDF hA2 hB2 happ1 hlit (hB2.inst_congr hlit)
  obtain ⟨lR, hR⟩ := happ2.regular
  refine isErasable_false_of hG.prog hG.wf hG.sub hΓ' hloc
    (fun i => by simp [MLCtx.pushLam, MLCtx.findB]) htr ⟨_, happ2⟩ ?_ b h
  rintro ⟨t', ht', her⟩
  have hspecial : ∀ {c : Name} {us : List Level} {as : List Lean.Expr} {b' : MBinding ζ},
      B c = some b' → b'.isSpecial = true → ∀ {e : Lean.Expr}, e.getAppFn = .const op List.nil →
      e = mkAppN (.const c us) as.toArray → False := by
    intro c us as b' hb' hsp e he hx
    have hfn := congrArg Lean.Expr.getAppFn hx
    rw [mkAppN_eq_foldl, EraseProof.foldl_app_getAppFn, he] at hfn
    cases hfn
    rw [hb] at hb'
    cases hb'
    cases hsp
  have ht'eq : t' = .app (.app (.const η ![]) (.var (Fin.last 0))) (natLitM ηN k) := by
    generalize hxe : Lean.Expr.app (.app (.const op List.nil) (.fvar x)) (.lit (.natVal k)) = e
      at ht'
    cases ht' with
    | app _ hf₁ ha₁ =>
      cases hxe
      obtain ⟨η', hη', rfl⟩ := CasesWhred.trM_lit_inv ha₁
      rw [hNB] at hη'
      cases hη'
      generalize hxe2 : Lean.Expr.app (.const op List.nil) (.fvar x) = e2 at hf₁
      cases hf₁ with
      | app _ hc₁ hv₁ =>
        cases hxe2
        obtain ⟨ls, rfl, -⟩ := SrcDefeq.trM_const_inv' hb hc₁
        obtain rfl : ls = ![] := funext fun i => i.elim0
        generalize hxe3 : Lean.Expr.fvar x = e3 at hv₁
        cases hv₁ with
        | fvar hF' =>
          cases hxe3
          rw [hF0] at hF'
          cases hF'
          rfl
        | special => exact absurd hxe3 (CasesWhred.ne_mkAppN_const fun _ _ h => by cases h)
        | _ => cases hxe3
      | special hb' hsp => exact (hspecial hb' hsp rfl hxe2).elim
      | _ => cases hxe2
    | special hb' hsp => exact (hspecial hb' hsp rfl hxe).elim
    | _ => cases hxe
  subst ht'eq
  refine not_erasable_of_FO hG.wf (hNv.lev (lps := List.nil) ηN hNB) hlB hΓ' happ2
    (.single ⟨_, hR⟩) ?_ her
  rcases hC with rfl | rfl <;>
    [convert (FOTy.nat (ηN := ηN) (ηB := ηB)) using 1;
      convert (FOTy.bool (ηN := ηN) (ηB := ηB)) using 1] <;>
    simp [Metalean.Expr.rename, Metalean.Expr.subst, Metalean.Expr.inst]

/-- **The oracle keeps `Nat.beq n 0`** (`Nat.beq : Nat → Nat → Bool`, by `OpTypes`), `Bool` at a
nonzero level. -/
theorem isErasable_beq_natCase (hG : CoreEnvM E B P decls view cfg)
    (hD : Trav.FrameM.DeclsOK ⟨decls, view⟩ cfg) (hNv : NatEnvM E B) (hOp : OpTypes E B)
    (hlB : ∀ ηB : Head ζ (.inductive Metalean.Bool.sig), B ``Bool = some (.ind ηB 0) →
      (E.get ηB).block.level{(![] : Fin 0 → Metalean.Level 0)} ≠ .zero)
    (x : FVarId) (ls : List Local) :
    ∀ b, Pure.isErasable ⟨decls⟩ oracleFuel (⟨x, `n, .const ``Nat List.nil, none⟩ :: ls)
      (mkAppN (.const ``Nat.beq List.nil) (List.toArray [.fvar x, .lit (.natVal 0)])) = .ok b →
      b = false := by
  obtain ⟨ηN, ηB, hNB, hBB, hbeq, -⟩ := hOp
  exact isErasable_op_natCase hG hD hNv hNB (hlB ηB hBB) (.inr rfl) hbeq 0 x ls

/-- **The oracle keeps `Nat.sub n 1`** (`Nat.sub : Nat → Nat → Nat`, by `OpTypes`). -/
theorem isErasable_sub_natCase (hG : CoreEnvM E B P decls view cfg)
    (hD : Trav.FrameM.DeclsOK ⟨decls, view⟩ cfg) (hNv : NatEnvM E B) (hOp : OpTypes E B)
    (hlB : ∀ ηB : Head ζ (.inductive Metalean.Bool.sig), B ``Bool = some (.ind ηB 0) →
      (E.get ηB).block.level{(![] : Fin 0 → Metalean.Level 0)} ≠ .zero)
    (x : FVarId) (ls : List Local) :
    ∀ b, Pure.isErasable ⟨decls⟩ oracleFuel (⟨x, `n, .const ``Nat List.nil, none⟩ :: ls)
      (mkAppN (.const ``Nat.sub List.nil) (List.toArray [.fvar x, .lit (.natVal 1)])) = .ok b →
      b = false := by
  obtain ⟨ηN, ηB, hNB, hBB, -, hsub⟩ := hOp
  exact isErasable_op_natCase hG hD hNv hNB (hlB ηB hBB) (.inl rfl) hsub 1 x ls

/-- **`CasesNatOracleM` from its successor-branch member**: with the types of decision 8 the
operation members hold (`isErasable_beq_natCase`, `isErasable_sub_natCase`), and the open part
of the T5 is the oracle's answer on the successor branch `s (Nat.sub n 1)`. -/
theorem casesNatOracleM_of_succ {Q : Lean.Expr → Prop} (hG : CoreEnvM E B P decls view cfg)
    (hD : Trav.FrameM.DeclsOK ⟨decls, view⟩ cfg) (hNv : NatEnvM E B) (hOp : OpTypes E B)
    (hlB : ∀ ηB : Head ζ (.inductive Metalean.Bool.sig), B ``Bool = some (.ind ηB 0) →
      (E.get ηB).block.level{(![] : Fin 0 → Metalean.Level 0)} ≠ .zero)
    (hS : ∀ (ls : List Local) (x : FVarId) (us : List Level) (as : List Lean.Expr),
      Q (mkAppN (.const ``Nat.casesOn us) as.toArray) → ∀ s, as[3]? = some s →
      ∀ b, Pure.isErasable ⟨decls⟩ oracleFuel (⟨x, `n, .const ``Nat List.nil, none⟩ :: ls)
        (.app s (mkAppN (.const ``Nat.sub List.nil)
          (List.toArray [.fvar x, .lit (.natVal 1)]))) = .ok b → b = false) :
    CasesNatOracleM decls Q where
  oracle ls x us as hQ T hT b h := by
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_map,
      Option.mem_toList] at hT
    rcases hT with rfl | rfl | ⟨s, hs, rfl⟩
    · exact isErasable_beq_natCase hG hD hNv hOp hlB x ls b h
    · exact isErasable_sub_natCase hG hD hNv hOp hlB x ls b h
    · exact hS ls x us as hQ s (Option.mem_def.mp hs) b h

end EraseProof.Machine.Iface2
