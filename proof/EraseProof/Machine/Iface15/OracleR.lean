import EraseProof.Machine.Iface15.BranchLevel
import EraseProof.Machine.Iface2.OracleOps
import EraseProof.Machine.Trav.M.CasesNatSub

/-!
# The erasability oracle at the `Nat.casesOn` step

The eraser translates `Nat.casesOn` with successor alternative `s` through the terms `Nat.beq x 0`,
`Nat.sub x 1` and `s (Nat.sub x 1)`, for a new variable `x`. The step is correct if the erasability
oracle answers `false` on them. For the third term, the successor branch, this does not hold at
every `Nat.casesOn` spine. This file proves it at the spines that pass a decidable check (`SpineOK`),
which reads the universe level and the motive of the spine, not the branch:

* `levParamB us`: the level is a level parameter. Then the branch is not erasable, whatever the motive,
  the branch and the locals are (`not_erasable_of_level`);
* `levNZB us` (the level is a parameter or never `0`) with the motive `fun _ => T₁ → … → I a₁ … aₖ`, `I` an
  inductive type of the closure with all its arguments (`motEndB`), or a λ-bound variable (`SpineOK`, the
  form that the η-expansion of a short spine gives).

The levels at which the branch may be a proof are rejected (`0`, `max u v`, … unless never `0`), and so
are, at a level that is not a parameter, the motives into a sort (the branch is a type former there).

`CasesNatOracleMR`: the statement on the oracle's answers at the translated and typed spines with
`SpineOK`.
`casesNatOracleMR_of`: **it holds**, with no premise on the locals' types, from the types of
`Nat.casesOn` (`casesOnTyB`, a check on its declaration), `Nat.beq` and `Nat.sub` (`OpTypes`).

Counterpart: none for the `.machine` encoding; compare MetaRocq's `Is_type_or_proof`
(`MR E/EArities.v`).
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec
open Metalean (Head ConstKind EnvWF Defeq TypeEq IsType CtxWF Ctx Sigs Env)

namespace EraseProof.Machine.Iface15

open EraseProof.MachineEnv EraseProof.MachineEnv.FO NaturalModel.Norm EraseProof.Machine.Trav
  EraseProof.Machine.Trav.M

/-! ## The check -/

/-- The level of `Nat.casesOn` is a level parameter. -/
def levParamB : List Level → Bool
  | [.param _] => true
  | _ => false

/-- The level of `Nat.casesOn` is a level parameter or is never `0`. -/
def levNZB : List Level → Bool
  | [u] => levParamB [u] || u.isNeverZero
  | _ => false

/-- The term applied to `k` more arguments is an inductive type of `decls` with all its arguments. -/
def indAppB (decls : List ConstantInfo) : Lean.Expr → Nat → Bool
  | .app f _, k => indAppB decls f (k + 1)
  | .const c _, k =>
    match findDecl decls c with
    | some (.inductInfo iv) => k == iv.numParams + iv.numIndices
    | _ => false
  | _, _ => false

/-- The type is a Π-type into an inductive type of `decls` with all its arguments. -/
def endIndB (decls : List ConstantInfo) : Lean.Expr → Bool
  | .forallE _ _ b _ => endIndB decls b
  | .app f a => indAppB decls (.app f a) 0
  | .const c us => indAppB decls (.const c us) 0
  | _ => false

/-- The motive is a λ whose body is a Π-type into an inductive type. -/
def motEndB (decls : List ConstantInfo) : Lean.Expr → Bool
  | .lam _ _ b _ => endIndB decls b
  | _ => false

/-- **The spines at which the member is asked**, in the locals `Δ`. Counterpart: none. -/
def SpineOK {ζ : Sigs} {ℓ n : Nat} (decls : List ConstantInfo) (Δ : MLCtx ζ ℓ n) (us : List Level)
    (as : List Lean.Expr) : Prop :=
  levParamB us = true ∨ (levNZB us = true ∧ ∀ m, as[0]? = some m →
    motEndB decls m = true ∨ ∃ y i, m = .fvar y ∧ Δ.findF y = some (.var i))

/-- A λ-bound variable stays one under a new binder. -/
theorem findF_pushLam_var {ζ : Sigs} {ℓ n : Nat} {Δ : MLCtx ζ ℓ n} {x y : FVarId} {i : Fin n}
    (hx : Δ.findF x = none) (hy : Δ.findF y = some (.var i)) :
    ∃ j, (Δ.pushLam (some x)).findF y = some (.var j) := by
  have hne := MLCtx.findF_ne hx hy
  refine ⟨i.castSucc, ?_⟩
  simp only [MLCtx.pushLam, MLCtx.findF, hne, Bool.false_eq_true, ↓reduceIte, MLCtx.findF_map_wk, hy,
    Option.map_some]
  congr 1
  simp [Metalean.Expr.wk, Metalean.Expr.wkFrom, Metalean.Expr.rename]

/-- `SpineOK` is kept under a new binder. -/
theorem SpineOK.wk {ζ : Sigs} {ℓ n : Nat} {decls : List ConstantInfo} {Δ : MLCtx ζ ℓ n}
    {us : List Level} {as : List Lean.Expr} {x : FVarId} (hx : Δ.findF x = none)
    (h : SpineOK decls Δ us as) : SpineOK decls (Δ.pushLam (some x)) us as := by
  rcases h with h | ⟨h, hm⟩
  · exact .inl h
  · refine .inr ⟨h, fun m hmm => (hm m hmm).imp_right ?_⟩
    rintro ⟨y, i, rfl, hy⟩
    obtain ⟨j, hj⟩ := findF_pushLam_var hx hy
    exact ⟨y, j, rfl, hj⟩

/-- **`SpineOK` is kept by the η-expansion of a short spine**: the new argument is a λ-bound variable,
so a missing motive becomes one. Counterpart: none. -/
theorem SpineOK.eta {ζ : Sigs} {ℓ n : Nat} {decls : List ConstantInfo} {Δ : MLCtx ζ ℓ n}
    {us : List Level} {as : List Lean.Expr} {x : FVarId} (hx : Δ.findF x = none)
    (h : SpineOK decls Δ us as) : SpineOK decls (Δ.pushLam (some x)) us (as ++ [.fvar x]) := by
  rcases h.wk hx with h' | ⟨h', hm⟩
  · exact .inl h'
  · refine .inr ⟨h', fun m hmm => ?_⟩
    cases as with
    | nil =>
      simp only [List.nil_append, List.getElem?_cons_zero, Option.some.injEq] at hmm
      exact .inr ⟨x, Fin.last n, hmm.symm, by simp [MLCtx.pushLam, MLCtx.findF, MLDecl.denote]⟩
    | cons a as => exact hm m (by simpa using hmm)

/-- **The declared type of `Nat.casesOn`** is
`Π (motive : Π _. Sort u). Π _ _. Π (succ : Π n : Nat. motive _). _`, `u` the only level parameter. -/
def casesOnTyB (P : List ConstantInfo) : Bool :=
  match findDecl P ``Nat.casesOn with
  | some (.defnInfo d) =>
    match d.levelParams, d.type with
    | [u], .forallE _ (.forallE _ _ (.sort (.param v)) _) (.forallE _ _ (.forallE _ _
        (.forallE _ (.forallE _ (.const c vs) (.app (.bvar 3) _) _) _ _) _) _) _ =>
      u == v && c == ``Nat && vs.isEmpty
    | _, _ => false
  | _ => false

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P decls : List ConstantInfo}
  {view : EnvView} {cfg : ErasureConfig} {lps : List Name}

/-! ## Translations -/

/-- **The translation of `Nat`** is Metalean's `Nat` where the table binds `Nat` to its block. -/
theorem trM_nat {ηN : Head ζ (.inductive natSig)} (hNB : B ``Nat = some (.ind ηN 0)) {m : Nat}
    {Γ : Ctx ζ lps.length 0 m} {Δ : MLCtx ζ lps.length m} :
    TrM E B lps Γ Δ (.const ``Nat List.nil) (natM ηN) := by
  have hl : TrLevels lps List.nil natSig.nlevels = some ![] := by
    simp only [TrLevels, List.mapM_nil, pure_bind, List.length_nil, dite_true]
    congr 1
    funext i
    exact i.elim0
  have hs := SatTr.indSat (E := E) (n := m) (us := List.nil) (η := ηN) (s := 0) ![] ![] List.nil hl
  exact TrM.special (Γ := Γ) (Δ := Δ) (as := List.nil) hNB rfl rfl (fun i a a' h _ => by simp at h) hs

/-- Every translation of `Nat` is Metalean's `Nat`. -/
theorem trM_nat_inv {ηN : Head ζ (.inductive natSig)} (hNB : B ``Nat = some (.ind ηN 0)) {m : Nat}
    {Γ : Ctx ζ lps.length 0 m} {Δ : MLCtx ζ lps.length m} {t : Metalean.Expr ζ lps.length m}
    (h : TrM E B lps Γ Δ (.const ``Nat List.nil) t) : t = natM ηN := by
  generalize hx : Lean.Expr.const ``Nat List.nil = e at h
  cases h with
  | const hb => cases hx; rw [hNB] at hb; cases hb
  | @special c us _ _ _ as as' b _ hb hsp hlen _ hsat =>
    have h1 := congrArg Lean.Expr.getAppFn hx
    rw [SrcDefeq.getAppFn_mkAppN_const] at h1
    simp only [Lean.Expr.getAppFn, Lean.Expr.const.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    rw [hNB] at hb
    cases hb
    have has : as = [] := by
      cases as using List.reverseRecOn with
      | nil => rfl
      | append_singleton as a => rw [SrcDefeq.mkAppN_snoc] at hx; cases hx
    subst has
    have has' : as' = [] := List.length_eq_zero_iff.1 hlen.symm
    subst has'
    generalize hl : ([] : List (Metalean.Expr ζ lps.length m)) = l at hsat
    cases hsat with
    | indSat ps is rest =>
      have hr : rest = [] := by
        have := congrArg List.length hl
        simp only [List.length_nil, List.length_append] at this
        exact List.length_eq_zero_iff.1 (by omega)
      subst hr
      simp only [natM, Metalean.Expr.appList, List.foldl_nil]
      congr 1 <;> funext i <;> exact i.elim0
    | indEta _ hlt => exact absurd hlt (Nat.not_lt_zero _)
  | _ => cases hx

/-- The inductive types of `decls` are bound to blocks with the declared numbers of parameters and
indices. Counterpart: none. -/
def IndBinds (B : Binds ζ) (decls : List ConstantInfo) : Prop :=
  ∀ c iv, findDecl decls c = some (.inductInfo iv) →
    ∃ (ι : Metalean.IndSig) (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts),
      B c = some (.ind η s) ∧ iv.numParams = ι.nparams ∧ iv.numIndices = ι.nindices s

/-- The shape that `indAppB` checks. -/
theorem indAppB_spine : ∀ {e : Lean.Expr} {k : Nat}, indAppB decls e k = true →
    ∃ c us as iv, e = mkAppN (.const c us) (List.toArray as) ∧
      findDecl decls c = some (.inductInfo iv) ∧ as.length + k = iv.numParams + iv.numIndices := by
  intro e
  induction e with
  | app f a ihf _ =>
    intro k h
    obtain ⟨c, us, as, iv, rfl, hd, hl⟩ := ihf (k := k + 1) h
    exact ⟨c, us, as ++ [a], iv, (SrcDefeq.mkAppN_snoc c us as a).symm, hd, by
      simp only [List.length_append, List.length_singleton]; omega⟩
  | const c us =>
    intro k h
    unfold indAppB at h
    split at h
    · rename_i iv hd
      exact ⟨c, us, [], iv, rfl, hd, by simpa using h⟩
    · cases h
  | _ => intro k h; cases h

/-- **An inductive type with all its arguments is translated to one.** Counterpart: none. -/
theorem endInd_of_indAppB (hI : IndBinds B decls) {e : Lean.Expr} {m : Nat}
    {Γ : Ctx ζ lps.length 0 m} {Δ : MLCtx ζ lps.length m} {t : Metalean.Expr ζ lps.length m}
    (h : indAppB decls e 0 = true) (ht : TrM E B lps Γ Δ e t) : EndInd t := by
  obtain ⟨c, us, as, iv, rfl, hd, hl⟩ := indAppB_spine h
  obtain ⟨ι, η, s, hB, hp, hi⟩ := hI c iv hd
  obtain ⟨as', hlen, -, hsat⟩ := TrM.special_inv hB rfl ht
  have hl' : as'.length = ι.nparams + ι.nindices s := by omega
  generalize hx : as' = l at hsat
  cases hsat with
  | indSat ps is rest =>
    have hr : rest = [] := by
      have := congrArg List.length hx
      simp only [List.length_append, List.length_ofFn] at this
      exact List.length_eq_zero_iff.1 (by omega)
    subst hr
    exact .ind
  | indEta _ hlt => subst hx; omega

/-- A Π-type into an inductive type is translated to one. -/
theorem endInd_of_endIndB (hI : IndBinds B decls) :
    ∀ {e : Lean.Expr} {m : Nat} {Γ : Ctx ζ lps.length 0 m} {Δ : MLCtx ζ lps.length m}
      {t : Metalean.Expr ζ lps.length m}, endIndB decls e = true → TrM E B lps Γ Δ e t → EndInd t := by
  intro e
  induction e with
  | forallE _ _ b _ _ ih =>
    intro m Γ Δ t h ht
    obtain ⟨A', b', rfl, -, hb⟩ := SrcDefeq.trM_forallE_inv ht
    exact .forallE (ih h hb)
  | const c us => intro m Γ Δ t h ht; exact endInd_of_indAppB hI h ht
  | app f a _ _ => intro m Γ Δ t h ht; exact endInd_of_indAppB hI h ht
  | _ => intro m Γ Δ t h; cases h

/-- One level is translated to one level. -/
theorem trLevels_one {us : List Level} {ls : Fin 1 → Metalean.Level lps.length}
    (h : TrLevels lps us 1 = some ls) : ∃ u, us = [u] ∧ TrLevel lps u = some (ls 0) := by
  unfold TrLevels at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨l, hl, h⟩ := h
  split at h
  · rename_i hlen
    cases h
    match us, hl with
    | [u], hl =>
      simp only [List.mapM_cons, List.mapM_nil, Option.pure_def, Option.bind_eq_bind,
        Option.bind_eq_some_iff, Option.some.injEq, exists_eq_left'] at hl
      obtain ⟨a, ha, rfl⟩ := hl
      exact ⟨u, rfl, by simpa using ha⟩
    | [], hl => simp at hl; subst hl; simp at hlen
    | u :: v :: us, hl =>
      simp only [List.mapM_cons, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.some.injEq] at hl
      obtain ⟨a, -, r, ⟨b, -, r', -, rfl⟩, rfl⟩ := hl
      simp only [List.length_cons] at hlen
      omega
  · cases h

/-- **The type of the constant bound to `Nat.casesOn`** from the check of its declared type. -/
theorem casesTy_of_B (hP : ProgEnv P ζ E B) {ηN : Head ζ (.inductive natSig)}
    (hNB : B ``Nat = some (.ind ηN 0)) (h : casesOnTyB P = true) :
    ∃ η : Head ζ (.const .def 1), B ``Nat.casesOn = some (.const η) ∧
      CasesTy ηN (.param 0) (E.get η).constType := by
  unfold casesOnTyB at h
  split at h
  · rename_i d hd
    obtain ⟨η, hB, hT⟩ := SrcDefeq.lookup_def_type hP hd
    split at h
    · rename_i u x₀ y₀ D v bi₀ x₁ A₁ x₂ A₂ x₃ y₃ c vs S bi₃ R bi₄ bi₂ bi₁ bi hlp hty
      simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
      rw [hty] at hT
      generalize d.levelParams = lp at hlp η hT
      subst hlp
      refine ⟨η, hB, ?_⟩
      obtain ⟨X₀, K₁, e₀, hX₀, h₁⟩ := SrcDefeq.trM_forallE_inv hT
      obtain ⟨D', L, rfl, -, hL⟩ := SrcDefeq.trM_forallE_inv hX₀
      obtain ⟨X₁, K₂, rfl, -, h₂⟩ := SrcDefeq.trM_forallE_inv h₁
      obtain ⟨X₂, K₃, rfl, -, h₃⟩ := SrcDefeq.trM_forallE_inv h₂
      obtain ⟨X₃, R', rfl, hX₃, -⟩ := SrcDefeq.trM_forallE_inv h₃
      obtain ⟨N, M, rfl, hN, hM⟩ := SrcDefeq.trM_forallE_inv hX₃
      obtain rfl := trM_nat_inv hNB hN
      have eL : L = .sort (.param 0) := by
        generalize hx : Lean.Expr.sort (.param u) = e at hL
        cases hL with
        | sort hl =>
          cases hx
          simp [TrLevel, List.finIdxOf?, List.findFinIdx?, List.findFinIdx?.go] at hl
          rw [← hl]
        | special => exact absurd hx (CasesWhred.ne_mkAppN_const fun _ _ h => by cases h)
        | _ => cases hx
      subst eL
      obtain ⟨S', eM⟩ : ∃ S', M = .app (((Metalean.Expr.var (Fin.last 0)).wk.wk).wk) S' := by
        generalize hx : Lean.Expr.app (.bvar 3) S = e at hM
        cases hM with
        | app _ hf ha =>
          cases hx
          generalize hx2 : Lean.Expr.bvar 3 = e2 at hf
          cases hf with
          | bvar hb =>
            cases hx2
            simp [MLCtx.pushLam, MLCtx.findB, MLDecl.wk, MLDecl.denote] at hb
            exact ⟨_, congrArg (fun f => Metalean.Expr.app f _) hb.symm⟩
          | special => exact absurd hx2 (CasesWhred.ne_mkAppN_const fun _ _ h => by cases h)
          | _ => cases hx2
        | special => exact absurd hx (CasesWhred.ne_mkAppN_const fun _ _ h => by cases h)
        | _ => cases hx
      subst eM
      exact ⟨D', _, e₀, _, _, rfl, _, _, rfl, _, _, rfl⟩
    · cases h
  · cases h

/-! ## `Nat.sub x 1` in a context -/

/-- `Nat → Nat → Nat`. -/
def natArr {ℓ n : Nat} (ηN : Head ζ (.inductive natSig)) : Metalean.Expr ζ ℓ n :=
  .forallE (natM ηN) (.forallE (natM ηN) (natM ηN))

theorem natArr_rename {ℓ n k : Nat} (ηN : Head ζ (.inductive natSig)) (ρ : Metalean.Ren n k) :
    (natArr ηN : Metalean.Expr ζ ℓ n).rename ρ = natArr ηN := by
  simp only [natArr, Metalean.Expr.rename, natM_rename]

/-- A constant of type `Nat → Nat → Nat` has that type in every context, at every level context. -/
theorem natOp_typed {ηN : Head ζ (.inductive natSig)} {kind : ConstKind} {η : Head ζ (.const kind 0)}
    (h : E[(Ctx.nil : Ctx ζ 0 0 0)] ⊢ .const η ![] : natArrow2 ηN (Metalean.Expr.nat ηN))
    {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} : E[Γ] ⊢ .const η ![] : natArr ηN := by
  have h1 : E[(Ctx.nil : Ctx ζ 0 0 0)] ⊢ .const η ![] : natArr ηN := h
  have h2 := (h1.instLevel (fun i => i.elim0 : Metalean.Param 0 → Metalean.Level ℓ)).wkClosed (Γ := Γ)
  have e1 : ((Metalean.Expr.const η ![] : Metalean.Expr ζ 0 0){(fun i => i.elim0 :
      Metalean.Param 0 → Metalean.Level ℓ)}.wkClosed : Metalean.Expr ζ ℓ n) = .const η ![] := by
    simp only [Metalean.Expr.inst_const, Metalean.Expr.wkClosed_const]
    congr 1
    funext i
    exact i.elim0
  have e2 : ((natArr ηN : Metalean.Expr ζ 0 0){(fun i => i.elim0 :
      Metalean.Param 0 → Metalean.Level ℓ)}.wkClosed : Metalean.Expr ζ ℓ n) = natArr ηN := by
    have : (natArr ηN : Metalean.Expr ζ 0 0){(fun i => i.elim0 :
        Metalean.Param 0 → Metalean.Level ℓ)} = natArr ηN := by
      simp only [natArr, Metalean.Expr.inst_forallE, natM_instL]
    rw [this]
    exact Metalean.Expr.wkClosed_of_rename (f := fun n => natArr ηN)
      (fun ρ => natArr_rename ηN ρ) n
  rw [e1, e2] at h2
  exact h2

/-- **`Nat.sub x 1` is translated and typed at `Nat`** for a variable `x` typed at `Nat`. -/
theorem sub_typed (hNv : NatEnvM E B) (hOp : OpTypes E B) {ηN : Head ζ (.inductive natSig)}
    (hNB : B ``Nat = some (.ind ηN 0)) {n : Nat} {Γ : Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {x : FVarId} {v : Metalean.Expr ζ lps.length n} (hx : Δ.findF x = some v)
    (hv : E[Γ] ⊢ v : natM ηN) :
    ∃ a, TrM E B lps Γ Δ (mkAppN (.const ``Nat.sub List.nil)
      (List.toArray [.fvar x, .lit (.natVal 1)])) a ∧ E[Γ] ⊢ a : natM ηN := by
  obtain ⟨ηN', ηB, hNB', -, -, kind, η, hb, hty⟩ := hOp
  rw [hNB] at hNB'
  cases hNB'
  obtain ⟨ηN', o₀, o₁, hBN, hB0, hB1⟩ := hNv.binds
  rw [hNB] at hBN
  cases hBN
  have hns : ∀ as : List Lean.Expr, ¬ SpecialHead B (mkAppN (.const ``Nat.sub List.nil) as.toArray) := by
    rintro as ⟨c, us, b', hc, hb', hsp⟩
    rw [SrcDefeq.getAppFn_mkAppN_const] at hc
    cases hc
    rw [hb] at hb'
    cases hb'
    cases hsp
  have hl : TrLevels lps List.nil 0 = some ![] := by
    simp only [TrLevels, List.mapM_nil, pure_bind, List.length_nil, dite_true]
    congr 1
    funext i
    exact i.elim0
  refine ⟨.app (.app (.const η ![]) v) (natLitM ηN 1),
    .app (hns [.fvar x]) (.app (hns []) (.const hb hl) (.fvar hx)) (.lit hNB hB0 hB1), ?_⟩
  have h1 := (natOp_typed hty (Γ := Γ)).app hv
  have h1' : E[Γ] ⊢ .app (.const η ![]) v : .forallE (natM ηN) (natM ηN) := by
    simpa only [Metalean.Expr.inst, Metalean.Expr.subst, natM_subst] using h1
  have h2 := h1'.app (OracleInfer.natLitM_typed (E := E) (Γ := Γ) ηN 1)
  simpa only [Metalean.Expr.inst, natM_subst] using h2

/-! ## The member -/

/-- **The premise on the oracle at the spines with `SpineOK`**: at a translated and typed
`Nat.casesOn` spine with `SpineOK`, whose successor alternative is a λ or a free variable, and a
variable `x` fresh for the context, the oracle's answer on `Nat.beq x 0`, `Nat.sub x 1` and the successor
branch `s (Nat.sub x 1)` is `false`. Counterpart: none. -/
structure CasesNatOracleMR (E : Metalean.Env ζ) (B : Binds ζ) (cfg : ErasureConfig)
    (decls : List ConstantInfo) : Prop where
  oracle : ∀ {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n}
    {Δ : MLCtx ζ lps.length n} {tc : TravCtx} {ps : PureState},
    Steps.CtxOK E B lps Γ Δ cfg tc ps →
    ∀ (x : FVarId), Δ.findF x = none →
    ∀ (us : List Level) (as : List Lean.Expr), SpineOK decls Δ us as →
    (∀ s, as[3]? = some s → (∃ nm A b bi, s = .lam nm A b bi) ∨ ∃ y, s = .fvar y) →
    ∀ t, TrM E B lps Γ Δ (mkAppN (.const ``Nat.casesOn us) as.toArray) t → (∃ T, E[Γ] ⊢ t : T) →
    ∀ T ∈ [mkAppN (.const ``Nat.beq List.nil) (List.toArray [.fvar x, .lit (.natVal 0)]),
        mkAppN (.const ``Nat.sub List.nil) (List.toArray [.fvar x, .lit (.natVal 1)])] ++
        (as[3]?.toList.map fun s => Lean.Expr.app s
          (mkAppN (.const ``Nat.sub List.nil) (List.toArray [.fvar x, .lit (.natVal 1)]))),
      ∀ b, Pure.isErasable ⟨decls⟩ oracleFuel
        (⟨x, `n, .const ``Nat List.nil, none⟩ :: tc.locals) T = .ok b → b = false

/-- **The branch of a typed `Nat.casesOn` spine with `SpineOK` is not erasable**: no translation of
`s a` is a type or a proof, for a branch `s` and every argument `a`. Nothing is asked of the locals or of
the branch. Counterpart: none. -/
theorem branch_not_erasable (hE : EnvWF E) (hI : IndBinds B decls) {ηN : Head ζ (.inductive natSig)}
    {η : Head ζ (.const .def 1)}
    (hBc : B ``Nat.casesOn = some (.const η)) (hK : CasesTy ηN (.param 0) (E.get η).constType)
    {n : Nat} {Γ : Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} (hΓ : E[Γ] ⊢ ok)
    {us : List Level} {as : List Lean.Expr} (hsp : SpineOK decls Δ us as) {t : Metalean.Expr ζ lps.length n}
    (he : TrM E B lps Γ Δ (mkAppN (.const ``Nat.casesOn us) as.toArray) t) (ht : ∃ T, E[Γ] ⊢ t : T)
    {s : Lean.Expr} (hs : as[3]? = some s) :
    (∃ s' S, TrM E B lps Γ Δ s s' ∧ E[Γ] ⊢ s' : .forallE (natM ηN) S) ∧
      ∀ {s' a' : Metalean.Expr ζ lps.length n}, TrM E B lps Γ Δ s s' → ¬ IsErasable E Γ (.app s' a') := by
  have hns : ¬ SpecialHead B (.const ``Nat.casesOn us) := by
    rintro ⟨c, us', b, h1, h2, h3⟩
    simp only [Lean.Expr.getAppFn, Lean.Expr.const.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    rw [hBc] at h2
    cases h2
    cases h3
  obtain ⟨m, x, z, rest, rfl⟩ : ∃ m x z rest, as = m :: x :: z :: s :: rest := by
    match as, hs with
    | m :: x :: z :: s' :: rest, hs =>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hs
      exact ⟨m, x, z, rest, by rw [hs]⟩
  obtain ⟨h', as', hh, has, rfl⟩ := CasesWhred.trM_spine_inv hns _ he
  obtain ⟨ls, rfl, hls⟩ := SrcDefeq.trM_const_inv' hBc hh
  obtain ⟨u, rfl, hu⟩ := trLevels_one hls
  cases has with
  | @cons _ M _ as₁ hM has =>
  cases has with
  | @cons _ x' _ as₂ _ has =>
  cases has with
  | @cons _ z' _ as₃ _ has =>
  cases has with
  | @cons _ s₁ _ rest' hs₁ _ =>
  obtain ⟨T, hT⟩ := ht
  obtain ⟨⟨F, hF⟩, -⟩ := InstPre.appList_inv (as := rest')
    (f := .app (.app (.app (.app (.const η ls) M) x') z') s₁) hT
  obtain ⟨⟨Fc, hFc⟩, -⟩ := InstPre.appList_inv (as := [M, x', z', s₁]) (f := .const η ls) hF
  have hc := (Defeq.const_inv hFc).conv hFc
  have hK' : CasesTy ηN (ls 0) ((E.get η).constType{ls}.wkClosed : Metalean.Expr ζ lps.length n) := by
    have := casesTy_wkClosed (n := n) (casesTy_instL ls hK)
    simpa using this
  obtain ⟨⟨D, hMt⟩, S, hst⟩ := casesSpine_typed hE hΓ hc hK' hF
  refine ⟨⟨s₁, _, hs₁, hst⟩, ?_⟩
  intro s' a' hs' her
  obtain ⟨T', ht', -⟩ := id her
  obtain ⟨_, _, hs't, -, -⟩ := Defeq.app_inv ht'
  have hs'' := OracleInfer.trM_retype hE hΓ hs' hs₁ hs't hst
  obtain ⟨b, hb, hbl⟩ := branch_app_typed hE hΓ hMt hs'' ht'
  rcases hsp with hl | ⟨hl, hmot⟩
  · -- a level parameter
    cases u with
    | param p =>
      simp only [TrLevel, Option.map_eq_some_iff] at hu
      obtain ⟨i, -, hi⟩ := hu
      refine not_erasable_of_level hE hΓ hb hbl (fun h0 => ?_) ⟨fun _ => 0, ?_⟩ her
      · rw [← hi] at h0
        have := congrArg (Metalean.Level.eval fun _ => 1) h0
        simp at this
      · rw [← hi]; simp
    | _ => cases hl
  · have hl0 : ls 0 ≠ .zero := by
      intro h0
      rcases Bool.or_eq_true_iff.1 hl with hl | hl
      · cases u with
        | param p =>
          simp only [TrLevel, Option.map_eq_some_iff] at hu
          obtain ⟨i, -, hi⟩ := hu
          rw [← hi] at h0
          have := congrArg (Metalean.Level.eval fun _ => 1) h0
          simp at this
        | _ => cases hl
      · have := SimInd.isNeverZero_tr hl hu (fun _ => 0)
        rw [h0] at this
        simp at this
    refine not_erasable_of hE hΓ hb hbl hl0 (fun X hX hTX => ?_) her
    rcases hmot m rfl with hm | ⟨y, i, rfl, hy⟩
    · cases m with
      | lam nm A C bi =>
        obtain ⟨A', C', rfl, -, hC⟩ := Steps.trM_lam_inv hM
        exact ((endInd_of_endIndB hI hm hC).subst _).not_shape hE hΓ hX
          ((motive_beta hE hΓ hMt hbl).symm.trans hTX)
      | _ => cases hm
    · have hMi : M = .var i := by
        generalize hx : Lean.Expr.fvar y = e at hM
        cases hM with
        | fvar hF' => cases hx; rw [hy] at hF'; exact (Option.some.inj hF').symm
        | special => exact absurd hx (CasesWhred.ne_mkAppN_const fun _ _ h => by cases h)
        | _ => cases hx
      subst hMi
      exact varHead_not_shape hE (F := .app (.var i) b) trivial hΓ hX hTX

/-- **`CasesNatOracleMR` holds** in every environment of the program: no premise on the locals'
types, on the branch or on the oracle. `hty` is a check on the declaration of `Nat.casesOn`; `hOp`,
`hlB` are the types of `Nat.beq`, `Nat.sub` and the level of `Bool`.
Counterpart: none. -/
theorem casesNatOracleMR_of (hG : CoreEnvM E B P decls view cfg)
    (hD : Trav.FrameM.DeclsOK ⟨decls, view⟩ cfg) (hNv : NatEnvM E B) (hOp : OpTypes E B)
    (hlB : ∀ ηB : Head ζ (.inductive Metalean.Bool.sig), B ``Bool = some (.ind ηB 0) →
      (E.get ηB).block.level{(![] : Fin 0 → Metalean.Level 0)} ≠ .zero)
    (hty : casesOnTyB P = true) : CasesNatOracleMR E B cfg decls where
  oracle {lps n Γ Δ tc ps} hctx x hxΔ us as hsp hshape t he ht T hT b h := by
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_map,
      Option.mem_toList] at hT
    rcases hT with rfl | rfl | ⟨s, hs, rfl⟩
    · exact Iface2.isErasable_beq_natCase hG hD hNv hOp hlB x tc.locals b h
    · exact Iface2.isErasable_sub_natCase hG hD hNv hOp hlB x tc.locals b h
    have hs : as[3]? = some s := Option.mem_def.mp hs
    obtain ⟨ηN, -, -, hNB, -, -⟩ := hNv.binds
    obtain ⟨η, hBc, hK⟩ := casesTy_of_B hG.prog hNB hty
    have hNt : E[Γ] ⊢ (natM ηN : Metalean.Expr ζ lps.length n) typ :=
      ⟨_, .indDF (fun p => p.elim0) (fun i => i.elim0)⟩
    have hΓ' : E[Γ.snoc (natM ηN)] ⊢ ok := .snoc hctx.wf hNt
    have hloc := hctx.locals.pushFVar (nm := `n) hxΔ (trM_nat hNB) hNt hctx.wf
    have hnb : ∀ i, (Δ.pushLam (some x)).findB i = none := fun i => by
      simp [MLCtx.pushLam, MLCtx.findB, MLCtx.findB_map_wk, hctx.nobv i]
    obtain ⟨U, hU⟩ := ht
    have he' : TrM E B lps (Γ.snoc (natM ηN)) (Δ.pushLam (some x)) _ t.wk := TrM.weakFV hxΔ he
    obtain ⟨⟨s', S, hs', hst⟩, hne⟩ := branch_not_erasable hG.wf (fun c iv hd => by
        obtain ⟨ι, η, s, h1, h2, h3, -⟩ := hG.prog.lookup_ind
          (SrcDefeq.findDecl_sub (σ := evalEnvOf view cfg decls) hG.sub hd)
        exact ⟨ι, η, s, h1, h2, h3⟩) hBc hK hΓ' (hsp.wk hxΔ) he'
      ⟨_, hU.wk _⟩ hs
    have hxF : (Δ.pushLam (some x)).findF x = some (.var (Fin.last n)) := by
      simp [MLCtx.pushLam, MLCtx.findF, MLDecl.denote]
    have hxt : E[Γ.snoc (natM ηN)] ⊢ (.var (Fin.last n)) : natM ηN := by
      have hv := hΓ'.var (Fin.last n)
      rw [Metalean.Ctx.get_last] at hv
      have e : (natM ηN : Metalean.Expr ζ lps.length n).wk = natM ηN := natM_rename ηN _
      rwa [e] at hv
    obtain ⟨a', ha', hat⟩ := sub_typed hNv hOp hNB (Γ := Γ.snoc (natM ηN)) hxF hxt
    have hnsS : ¬ SpecialHead B s := by
      rintro ⟨c, us', b', hc, -, -⟩
      rcases hshape s hs with ⟨_, _, _, _, rfl⟩ | ⟨_, rfl⟩ <;> cases hc
    refine isErasable_false_of hG.prog hG.wf hG.sub hΓ' hloc hnb (.app hnsS hs' ha')
      ⟨_, hst.app hat⟩ ?_ b h
    rintro ⟨t', ht', her⟩
    generalize hx : Lean.Expr.app s _ = e at ht'
    cases ht' with
    | app _ hf _ => cases hx; exact hne hf her
    | @special c us' _ _ _ as'' _ _ _ hb' hsp' =>
      have h1 := congrArg Lean.Expr.getAppFn hx
      rw [SrcDefeq.getAppFn_mkAppN_const] at h1
      exact hnsS ⟨c, us', _, by simpa [Lean.Expr.getAppFn] using h1, hb', hsp'⟩
    | _ => cases hx

end

end EraseProof.Machine.Iface15
