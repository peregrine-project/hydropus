import CaseTrees.Indexed.TestTyped

/-!
# A typed test: `head` on vectors

`Vec (A : Type) : Nat → Type`, `nil : Vec A 0`, `cons {m} (a : A) (v : Vec A m) : Vec A (m+1)`
(Metalean order of the fields: `m a` ordinary, `v` recursive). In every well-formed environment
whose heads `ηN`, `ηE`, `ηV` have the blocks of `Nat`, `Eq` and `Vec`, the case tree of
`head : Vec A (n+1) → A` (the `nil` branch absurd by `0 = n+1`; the `cons` branch unified by
injectivity, symmetry, a reordering and the solution `m := n`) is typed, its elaboration is well
typed, and its single clause `head A n (cons {n} a v) = a` holds definitionally.
-/

namespace CaseTrees.Indexed.TestHead

open Metalean EqBlock NatBlock TestTyped

abbrev vecSig : IndSig :=
  { nlevels := 0, nparams := 1, nsorts := 1, nindices := fun _ => 1, nctors := fun _ => 2,
    ctors := fun _ c => match c with
      | ⟨0, _⟩ => NatBlock.csig 0 0
      | ⟨_ + 1, _⟩ => NatBlock.csig 2 1 }

theorem vec_hidx : ∀ s', vecSig.nindices s' = 1 := fun _ => rfl

variable {ζ : Sigs}

/-- `Vec`. -/
@[reducible] def vecBlock (ηN : Head ζ (.inductive natSig)) : Inductive ζ vecSig where
  params := (Ctx.nil : Ctx ζ 0 0 0).snoc (.sort (.succ .zero))
  indices _ := (Ctx.nil : Ctx ζ 0 1 1).snoc (natT ηN)
  level := .succ .zero
  ctors _ c := match c with
    | ⟨0, _⟩ => { ordinary := fun f => f.elim0, recursive := fun f => f.elim0,
                  targetIndices := fun _ => zeroT ηN }
    | ⟨1, _⟩ => { ordinary := fun f => match f with
                    | ⟨0, _⟩ => ⟨natT ηN, .succ .zero⟩
                    | ⟨1, _⟩ => ⟨.var ⟨0, by simp⟩, .succ .zero⟩,
                  recursive := fun _ => ⟨.nil, fun _ => .var ⟨1, by simp⟩⟩,
                  targetIndices := fun _ => succT ηN (.var ⟨1, by simp⟩) }

def vecT (ηV : Head ζ (.inductive vecSig)) {ℓ n : Nat} (A i : Expr ζ ℓ n) : Expr ζ ℓ n :=
  .ind ηV 0 Fin.elim0 ![A] ![i]

variable {E : Env ζ} {ηN : Head ζ (.inductive natSig)} {ηE : Head ζ (.inductive eqSig)}
  {ηV : Head ζ (.inductive vecSig)}

theorem consFieldTele (hbV : (E.get ηV).block = vecBlock ηN) {n0 : Nat} (A : Expr ζ 0 n0) :
    ((E.get ηV).block.ctors 0 ⟨1, by decide⟩).fieldTele ηV Fin.elim0 ![A] =
      ((((Ctx.nil : Ctx ζ 0 n0 n0).snoc (natT ηN)).snoc A.wk).snoc
        (vecT ηV A.wk.wk (.var ⟨n0, by omega⟩)) : Ctx ζ 0 n0 (n0 + 1 + 1 + 1)) := by
  rw [hbV]
  dsimp (config := { decide := true }) only [Ctor.fieldTele, Ctor.ordinaryFieldTele,
    Ctor.ordinaryFieldTeleAux, Ctor.recursiveFieldTeleAux, Fin.isValue, ↓reduceIte,
    Ctor.ordinaryTeleAux, Ctx.substN, Ctx.ofTypes, RecField.instantiatedType,
    RecField.instantiatedTelescope, RecField.instantiatedIndices, csig, Fin.val_mk]
  simp only [Ctx.substN, InstLevel.inst, Ctx.pi, Expr.wkN]
  show ((Ctx.nil.snoc _).snoc _).snoc _ = _
  congr 1
  · congr 1
    · congr 1
      show Expr.subst _ (InstLevel.inst (Fin.elim0 : Param 0 → Level 0) (natT ηN : Expr ζ 0 1)) = _
      rw [natT_instL, natT_subst]
    all_goals (try (simp only [Expr.subst, Subst.liftN, Subst.lift]; simp [Expr.var_wk]; rfl))
  · show Expr.ind ηV 0 Fin.elim0 _ _ = _
    unfold vecT
    congr 1
    · funext i; fin_cases i; rfl
    · funext i; fin_cases i
      simp [RecField.instantiatedIndices, Expr.subst, Fin.append, Fin.addCases, Expr.boundVars]
      rfl

theorem var_wkN {n : Nat} (v : Fin n) (k : Nat) :
    (Expr.var v : Expr ζ 0 n).wkN k = .var (v.castAdd k) := by
  rw [Expr.wkN_eq_rename]; rfl

theorem succT_wkN {n : Nat} (a : Expr ζ 0 n) (k : Nat) :
    (succT ηN a).wkN k = succT ηN (a.wkN k) := by
  rw [Expr.wkN_eq_rename, ← Expr.subst_vars, succT_subst, Expr.subst_vars, ← Expr.wkN_eq_rename]

section Ctxs
variable (ηN ηV)

/-- `A : Type, n : Nat`. -/
def Γ₀ : Ctx ζ 0 0 2 := (Ctx.nil.snoc (.sort (.succ .zero))).snoc (natT ηN)

/-- `A, n, m : Nat, a : A, v : Vec A m`. -/
def Δc : Ctx ζ 0 0 5 :=
  (((Γ₀ ηN).snoc (natT ηN)).snoc (.var ⟨0, by omega⟩)).snoc (vecT ηV (.var ⟨0, by omega⟩)
    (.var ⟨2, by omega⟩))

end Ctxs

theorem consCtx (hbV : (E.get ηV).block = vecBlock ηN) :
    Γ₀ ηN ++ ((E.get ηV).block.ctors 0 ⟨1, by decide⟩).fieldTele ηV Fin.elim0
      ![(.var ⟨0, by omega⟩ : Expr ζ 0 2)] = Δc ηN ηV := by
  rw [consFieldTele hbV]
  rfl

theorem consCtorIdx (hbV : (E.get ηV).block = vecBlock ηN) :
    ctorIdx E ηV 0 vec_hidx ⟨1, by decide⟩ Fin.elim0 ![(.var ⟨0, by omega⟩ : Expr ζ 0 2)] =
      succT ηN (.var ⟨2, by show 2 < 2 + 2 + 1; omega⟩) := by
  unfold ctorIdx Ctor.targetIndex
  rw [hbV]
  dsimp only [vecBlock]
  rw [succT_instL, succT_subst]
  rfl

theorem vecT_subst {n m : Nat} (σ : Subst ζ 0 n m) (A i : Expr ζ 0 n) :
    (vecT ηV A i).subst σ = vecT ηV (A.subst σ) (i.subst σ) := by
  unfold vecT; simp only [Expr.subst]
  congr 1 <;> funext j <;> fin_cases j <;> rfl

section Reorder
variable (ηN ηE ηV)

/-- `A, n, m, a, v, e : n = m`. -/
def D3 : Ctx ζ 0 0 6 := (Δc ηN ηV).snoc (eqT ηE (.succ .zero) (natT ηN) (.var ⟨1, by omega⟩)
  (.var ⟨2, by omega⟩))

/-- `Θ = a : A, v : Vec A x` over `A, n, x, e`. -/
def Θh : Ctx ζ 0 4 6 :=
  ((Ctx.nil : Ctx ζ 0 4 4).snoc (.var ⟨0, by omega⟩)).snoc
    (vecT ηV (.var ⟨0, by omega⟩) (.var ⟨2, by omega⟩))

/-- The renaming `A n x e a v ↦ A n m e a v` (variables of `D4` as variables of `D3`). -/
def rf : Subst ζ 0 6 6 := fun v => .var (![0, 1, 2, 5, 3, 4] v)
/-- Its inverse. -/
def rg : Subst ζ 0 6 6 := fun v => .var (![0, 1, 2, 4, 5, 3] v)

end Reorder

theorem rg_comp_rf : (rg (ζ := ζ)).comp rf = Subst.id := by
  funext v; fin_cases v <;> rfl

theorem rf_comp_rg : (rf (ζ := ζ)).comp rg = Subst.id := by
  funext v; fin_cases v <;> rfl

theorem vecIndexType (hbV : (E.get ηV).block = vecBlock ηN) {n : Nat}
    (ps : Fin 1 → Expr ζ 0 n) (is : Fin 1 → Expr ζ 0 n) (i : Fin 1) :
    (E.get ηV).block.indexType Fin.elim0 0 ps is i = natT ηN := by
  rw [hbV]
  fin_cases i
  show Expr.subst _ (InstLevel.inst (Fin.elim0 : Param 0 → Level 0) (natT ηN : Expr ζ 0 1)) = _
  rw [natT_instL, natT_subst]

theorem vecParamType (hbV : (E.get ηV).block = vecBlock ηN) {n : Nat}
    (ps : Fin 1 → Expr ζ 0 n) (p : Fin 1) :
    (E.get ηV).block.paramType Fin.elim0 ps p = .sort (.succ .zero) := by
  rw [hbV]; fin_cases p; rfl

theorem vecT_typed (hbV : (E.get ηV).block = vecBlock ηN) {n : Nat} {Γ : Ctx ζ 0 0 n}
    {A i : Expr ζ 0 n} (hA : E[Γ] ⊢ A : .sort (.succ .zero)) (hi : E[Γ] ⊢ i : natT ηN) :
    E[Γ] ⊢ vecT ηV A i : .sort (.succ .zero) := by
  have h := Defeq.indDF (E := E) (Γ := Γ) (η := ηV) (s := 0) (ls := Fin.elim0)
    (ps₁ := ![A]) (ps₂ := ![A]) (is₁ := ![i]) (is₂ := ![i])
    (fun p => by rw [vecParamType hbV]; fin_cases p; exact hA)
    (fun j => by rw [vecIndexType hbV]; fin_cases j; exact hi)
  rw [hbV] at h
  exact h

section Oks
variable (hE : EnvWF E) (hbN : (E.get ηN).block = natBlock) (hbE : (E.get ηE).block = eqBlock)
  (hbV : (E.get ηV).block = vecBlock ηN)

theorem var_of_get {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) (v : Var n)
    {T : Expr ζ 0 n} (h : Γ.get v = T) : E[Γ] ⊢ .var v : T :=
  h ▸ hΓ.var v

theorem sort_wk {n : Nat} (l : Level 0) : (Expr.sort l : Expr ζ 0 n).wk = .sort l := rfl

include hbN in
theorem Γ₀_ok : E[Γ₀ ηN] ⊢ ok := by
  have hnil : E[(Ctx.nil : Ctx ζ 0 0 0)] ⊢ ok := .nil
  exact (hnil.snoc ⟨_, .sortDF⟩).snoc ⟨_, natT_typed hbN⟩

include hbN hbV in
theorem Δc_ok : E[Δc ηN ηV] ⊢ ok := by
  have h1 : E[(Γ₀ ηN).snoc (natT ηN)] ⊢ ok := (Γ₀_ok hbN).snoc ⟨_, natT_typed hbN⟩
  have hA : E[(Γ₀ ηN).snoc (natT ηN)] ⊢ .var ⟨0, by omega⟩ : .sort (.succ .zero) :=
    var_of_get h1 _ (by simp [Ctx.get, Γ₀, sort_wk])
  have h2 : E[((Γ₀ ηN).snoc (natT ηN)).snoc (.var ⟨0, by omega⟩)] ⊢ ok := h1.snoc ⟨_, hA⟩
  have hA2 : E[((Γ₀ ηN).snoc (natT ηN)).snoc (.var ⟨0, by omega⟩)] ⊢ .var ⟨0, by omega⟩ :
      .sort (.succ .zero) := var_of_get h2 _ (by simp [Ctx.get, Γ₀, sort_wk])
  have hm : E[((Γ₀ ηN).snoc (natT ηN)).snoc (.var ⟨0, by omega⟩)] ⊢ .var ⟨2, by omega⟩ :
      natT ηN := var_of_get h2 _ (by simp [Ctx.get, Γ₀, natT_wk])
  exact h2.snoc ⟨_, vecT_typed hbV hA2 hm⟩

include hbN hbE hbV in
theorem D3_ok : E[D3 ηN ηE ηV] ⊢ ok := by
  have h := Δc_ok hbN hbV
  have h1 : E[Δc ηN ηV] ⊢ .var ⟨1, by omega⟩ : natT ηN :=
    var_of_get h _ (by simp [Ctx.get, Δc, Γ₀, natT_wk])
  have h2 : E[Δc ηN ηV] ⊢ .var ⟨2, by omega⟩ : natT ηN :=
    var_of_get h _ (by simp [Ctx.get, Δc, Γ₀, natT_wk])
  exact h.snoc ⟨_, eqT_congr hbE (natT_typed hbN) h1 h2⟩

include hbN hbE hbV in
theorem D4_ok : E[solCtx (eqPkg hE hbE) (Γ₀ ηN) (.succ .zero) (natT ηN) (.var ⟨1, by omega⟩) ++
    Θh ηV] ⊢ ok := by
  have hn : E[Γ₀ ηN] ⊢ .var ⟨1, by omega⟩ : natT ηN :=
    var_of_get (Γ₀_ok hbN) _ (by simp [Ctx.get, Γ₀, natT_wk])
  have h := solCtx_ok (eqPkg hE hbE) (Γ₀_ok hbN) (natT_typed hbN) hn
  have hA : E[solCtx (eqPkg hE hbE) (Γ₀ ηN) (.succ .zero) (natT ηN) (.var ⟨1, by omega⟩)] ⊢
      .var ⟨0, by omega⟩ : .sort (.succ .zero) :=
    var_of_get h _ (by simp [Ctx.get, Γ₀, solCtx, sort_wk])
  have h2 := h.snoc ⟨_, hA⟩
  have hA2 : E[(solCtx (eqPkg hE hbE) (Γ₀ ηN) (.succ .zero) (natT ηN) (.var ⟨1, by omega⟩)).snoc
      (.var ⟨0, by omega⟩)] ⊢ .var ⟨0, by omega⟩ : .sort (.succ .zero) :=
    var_of_get h2 _ (by simp [Ctx.get, Γ₀, solCtx, sort_wk])
  have hx : E[(solCtx (eqPkg hE hbE) (Γ₀ ηN) (.succ .zero) (natT ηN) (.var ⟨1, by omega⟩)).snoc
      (.var ⟨0, by omega⟩)] ⊢ .var ⟨2, by omega⟩ : natT ηN :=
    var_of_get h2 _ (by simp [Ctx.get, Γ₀, solCtx, natT_wk])
  exact h2.snoc ⟨_, vecT_typed hbV hA2 hx⟩

include hbN hbE hbV in
theorem rf_typed : E[D3 ηN ηE ηV] ⊢ rf ⊣
    solCtx (eqPkg hE hbE) (Γ₀ ηN) (.succ .zero) (natT ηN) (.var ⟨1, by omega⟩) ++ Θh ηV := by
  have h := D3_ok hbN hbE hbV
  intro v
  fin_cases v
  all_goals
    refine var_of_get h _ ?_
    simp [Ctx.get, D3, Δc, Γ₀, solCtx, Θh, rf, eqPkg, natT_wk, natT_subst, sort_wk]
    try simp only [← Expr.subst_wk, Expr.subst_subst, eqT_subst, vecT_subst, natT_subst]
    try (simp [Expr.subst, Subst.comp, Subst.wk, rf]; done)

include hbN hbE hbV in
theorem rg_typed : E[solCtx (eqPkg hE hbE) (Γ₀ ηN) (.succ .zero) (natT ηN) (.var ⟨1, by omega⟩) ++
    Θh ηV] ⊢ rg ⊣ D3 ηN ηE ηV := by
  have h := D4_ok hE hbN hbE hbV
  intro v
  fin_cases v
  all_goals
    refine var_of_get h _ ?_
    simp [Ctx.get, D3, Δc, Γ₀, solCtx, Θh, rg, eqPkg, natT_wk, natT_subst, sort_wk]
    try simp only [← Expr.subst_wk, Expr.subst_subst, eqT_subst, vecT_subst, natT_subst]
    try (simp [Expr.subst, Subst.comp, Subst.wk, rg]; done)

end Oks

theorem ictorSubst_last {n : Nat} {ι : IndSig} (η : Head ζ (.inductive ι))
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (ls : Fin ι.nlevels → Level 0)
    (ps : Fin ι.nparams → Expr ζ 0 n) :
    ictorSubst η s c ls ps (Fin.last n) = (ctorTerm η s c ls ps).wk := by
  simp [ictorSubst, ctorSubst]

/-! ## The tree -/

section Tree
variable (ηN ηE ηV) (Q : EqPkg E 0) (JP : JPkg Q)

@[reducible] def mH : (s' : Fin vecSig.nsorts) → Fin (vecSig.nctors s') → Nat
  | _, ⟨0, _⟩ => 3
  | _, ⟨_ + 1, _⟩ => 4

/-- The level of `Π (a : A) (v : Vec A x), T` from that of `T`. -/
def LH (v : Level 0) : Level 0 := .imax (.succ .zero) (.imax (.succ .zero) v)

/-- The unifier of the `cons` branch: injectivity, symmetry, reordering, solution `m := n`. -/
def consU : Unifier ζ 0 6 4 :=
  (propU (injT ηN ηE (Expr.var ⟨2, by omega⟩ : Expr ζ 0 5).wk (Expr.var ⟨1, by omega⟩).wk
      (.var (Fin.last 5)))
    (congT ηN ηE (Expr.var ⟨2, by omega⟩ : Expr ζ 0 5).wk (Expr.var ⟨1, by omega⟩).wk
      (.var (Fin.last 5)))).comp
  ((propU (Q.symm (.succ .zero) (natT ηN).wk (Expr.var ⟨2, by omega⟩ : Expr ζ 0 5).wk
      (Expr.var ⟨1, by omega⟩).wk (.var (Fin.last 5)))
    (Q.symm (.succ .zero) (natT ηN).wk (Expr.var ⟨1, by omega⟩ : Expr ζ 0 5).wk
      (Expr.var ⟨2, by omega⟩).wk (.var (Fin.last 5)))).comp
  ((renameU rf rg).comp
   (Unifier.liftTele (k := 2)
      (solBasic Q JP (.succ .zero) (natT ηN) (.var ⟨1, by omega⟩ : Expr ζ 0 2)) (Θh ηV) LH)))

/-- The unified context of `cons`: `A, n, a : A, v : Vec A n`. -/
def consCtx' : Ctx ζ 0 0 4 :=
  Γ₀ ηN ++ (Θh ηV).substN
    (solBasic Q JP (.succ .zero) (natT ηN) (.var ⟨1, by omega⟩ : Expr ζ 0 2)).g 2

/-- `head : Vec A (n+1) → A`. -/
def headT : ICT ζ 0 3 :=
  .split ηV 0 vec_hidx Fin.elim0 (.succ .zero) (.succ .zero) (.succ .zero) ![.var ⟨0, by omega⟩]
    ![succT ηN (.var ⟨1, by omega⟩)] (natT ηN)
    (imotive E Q ηV 0 vec_hidx Fin.elim0 (.succ .zero) ![.var ⟨0, by omega⟩]
      (succT ηN (.var ⟨1, by omega⟩)) (natT ηN) (.var ⟨0, by omega⟩))
    (.var ⟨0, by omega⟩) mH
    (fun s' c => match s', c with
      | _, ⟨0, _⟩ => branchCtx E Q (Γ₀ ηN) ηV 0 vec_hidx ⟨0, by simp⟩ Fin.elim0 (.succ .zero)
          ![.var ⟨0, by omega⟩] (succT ηN (.var ⟨1, by omega⟩)) (natT ηN)
      | _, ⟨_ + 1, _⟩ => consCtx' ηN ηV Q JP)
    (fun s' c => match s', c with
      | _, ⟨0, _⟩ => Unifier.id 3
      | _, ⟨_ + 1, _⟩ => consU ηN ηE ηV Q JP)
    (fun s' c => match s', c with
      | _, ⟨0, _⟩ => .absurd (noConfZS ηN ηE (.succ .zero) (.var ⟨0, by show 0 < 3; omega⟩)
          (.var ⟨1, by show 1 < 3; omega⟩) (.var ⟨2, by show 2 < 3; omega⟩))
      | _, ⟨_ + 1, _⟩ => .leaf (.var ⟨2, by show 2 < 4; omega⟩))

end Tree

theorem zeroT_instL {ℓ ℓ' n : Nat} (ls : Param ℓ → Level ℓ') :
    (zeroT ηN : Expr ζ ℓ n){ls} = zeroT ηN := by
  unfold zeroT
  simp only [Expr.inst_ctor]
  congr 1 <;> funext i <;> exact i.elim0

theorem nilCtorIdx (hbV : (E.get ηV).block = vecBlock ηN) :
    ctorIdx E ηV 0 vec_hidx ⟨0, by decide⟩ Fin.elim0 ![(.var ⟨0, by omega⟩ : Expr ζ 0 2)] =
      zeroT ηN := by
  unfold ctorIdx Ctor.targetIndex
  rw [hbV]
  dsimp only [vecBlock]
  rw [zeroT_instL, zeroT_subst]

/-! ## Typing -/

section Typed
variable (hE : EnvWF E) (hbN : (E.get ηN).block = natBlock) (hbE : (E.get ηE).block = eqBlock)
  (hbV : (E.get ηV).block = vecBlock ηN)
include hE hbN hbE hbV

theorem consBranchCtx :
    branchCtx E (eqPkg hE hbE) (Γ₀ ηN) ηV 0 vec_hidx ⟨1, by decide⟩ Fin.elim0 (.succ .zero)
      ![.var ⟨0, by omega⟩] (succT ηN (.var ⟨1, by omega⟩)) (natT ηN) =
    (Δc ηN ηV).snoc (eqT ηE (.succ .zero) (natT ηN) (succT ηN (.var ⟨2, by omega⟩))
      (succT ηN (.var ⟨1, by omega⟩))) := by
  unfold branchCtx branchEq
  rw [consCtx hbV, natT_wkN, natT_wkN, consCtorIdx hbV, succT_wkN, succT_wkN, var_wkN, var_wkN]
  rfl

/-- The unifier of `cons` is correct: injectivity, symmetry, reordering, solution. -/
theorem consU_ok :
    (consU ηN ηE ηV (eqPkg hE hbE) (jPkg hE hbE)).OK E
      ((Δc ηN ηV).snoc (eqT ηE (.succ .zero) (natT ηN) (succT ηN (.var ⟨2, by omega⟩))
        (succT ηN (.var ⟨1, by omega⟩))))
      (consCtx' ηN ηV (eqPkg hE hbE) (jPkg hE hbE)) := by
  have hΔ := Δc_ok hbN hbV
  have h2 : E[Δc ηN ηV] ⊢ .var ⟨2, by omega⟩ : natT ηN :=
    var_of_get hΔ _ (by simp [Ctx.get, Δc, Γ₀, natT_wk])
  have h1 : E[Δc ηN ηV] ⊢ .var ⟨1, by omega⟩ : natT ηN :=
    var_of_get hΔ _ (by simp [Ctx.get, Δc, Γ₀, natT_wk])
  have hU1 := (injectivity (natSuccInj hE hbN hbE) hΔ h2 h1).toUnifier_ok
  have hU2 := (symmetry (eqPkg hE hbE) hΔ (natT_typed hbN) h2 h1).toUnifier_ok
  have hU3 := (DefEquiv.ofInverse (Δ := D3 ηN ηE ηV) rf rg rg_comp_rf rf_comp_rg
    (fun _ => D4_ok hE hbN hbE hbV) (fun _ => rf_typed hE hbN hbE hbV)
    (fun _ => rg_typed hE hbN hbE hbV)).toUnifier_ok
  have hn : E[Γ₀ ηN] ⊢ .var ⟨1, by omega⟩ : natT ηN :=
    var_of_get (Γ₀_ok hbN) _ (by simp [Ctx.get, Γ₀, natT_wk])
  have hS := solCtx_ok (eqPkg hE hbE) (Γ₀_ok hbN) (natT_typed hbN) hn
  have hA : E[solCtx (eqPkg hE hbE) (Γ₀ ηN) (.succ .zero) (natT ηN) (.var ⟨1, by omega⟩)] ⊢
      .var ⟨0, by omega⟩ : .sort (.succ .zero) :=
    var_of_get hS _ (by simp [Ctx.get, Γ₀, solCtx, sort_wk])
  have hS2 := hS.snoc ⟨_, hA⟩
  have hA2 : E[(solCtx (eqPkg hE hbE) (Γ₀ ηN) (.succ .zero) (natT ηN) (.var ⟨1, by omega⟩)).snoc
      (.var ⟨0, by omega⟩)] ⊢ .var ⟨0, by omega⟩ : .sort (.succ .zero) :=
    var_of_get hS2 _ (by simp [Ctx.get, Γ₀, solCtx, sort_wk])
  have hx : E[(solCtx (eqPkg hE hbE) (Γ₀ ηN) (.succ .zero) (natT ηN) (.var ⟨1, by omega⟩)).snoc
      (.var ⟨0, by omega⟩)] ⊢ .var ⟨2, by omega⟩ : natT ηN :=
    var_of_get hS2 _ (by simp [Ctx.get, Γ₀, solCtx, natT_wk])
  have hv := vecT_typed hbV hA2 hx
  have hΘ : TeleWF E (fun _ => True)
      (solCtx (eqPkg hE hbE) (Γ₀ ηN) (.succ .zero) (natT ηN) (.var ⟨1, by omega⟩)) (Θh ηV) :=
    .snoc (.snoc .nil ⟨_, trivial, hA⟩) ⟨_, trivial, hv⟩
  have hL : ∀ {T : Expr ζ 0 (2 + 2 + 2)} {v : Level 0},
      E[solCtx (eqPkg hE hbE) (Γ₀ ηN) (.succ .zero) (natT ηN) (.var ⟨1, by omega⟩) ++ Θh ηV] ⊢
        T : .sort v →
      E[solCtx (eqPkg hE hbE) (Γ₀ ηN) (.succ .zero) (natT ηN) (.var ⟨1, by omega⟩)] ⊢
        (Θh ηV).pi T : .sort (LH v) := by
    intro T v hT
    exact Defeq.forallEDF hA (Defeq.forallEDF hv hT hT) (Defeq.forallEDF hv hT hT)
  have hU4 := solution_eq (k := 2) hE hbE (Γ₀_ok hbN) (natT_typed hbN) hn (Θ := Θh ηV) (L := LH)
    hΘ hL
  exact Unifier.comp_ok hU1 (Unifier.comp_ok hU2 (Unifier.comp_ok hU3 hU4))

theorem nilBranchCtx :
    branchCtx E (eqPkg hE hbE) (Γ₀ ηN) ηV 0 vec_hidx ⟨0, by decide⟩ Fin.elim0 (.succ .zero)
      ![.var ⟨0, by omega⟩] (succT ηN (.var ⟨1, by omega⟩)) (natT ηN) =
    (Γ₀ ηN).snoc (eqT ηE (.succ .zero) (natT ηN) (zeroT ηN) (succT ηN (.var ⟨1, by omega⟩))) := by
  unfold branchCtx branchEq
  rw [natT_wkN, natT_wkN, nilCtorIdx hbV, succT_wkN, succT_wkN, var_wkN, var_wkN]
  rfl

omit hbN hbV in
theorem consU_g_ctorIdx :
    ((succT ηN (.var ⟨2, by omega⟩) : Expr ζ 0 5).wk).subst
      (consU ηN ηE ηV (eqPkg hE hbE) (jPkg hE hbE)).g = succT ηN (.var ⟨1, by omega⟩) := by
  simp [consU, Unifier.comp, propU, renameU, solBasic, Unifier.liftTele, Subst.comp, succT_subst,
    ← Expr.subst_wk, Expr.subst, rg, Subst.liftN, Subst.lift, Subst.extend, Fin.snoc, Subst.wk]

omit hbN hbV in
theorem consU_g_splitIdx :
    ((((succT ηN (.var ⟨1, by omega⟩) : Expr ζ 0 2).wkN 2).wkN 1).wk).subst
      (consU ηN ηE ηV (eqPkg hE hbE) (jPkg hE hbE)).g = succT ηN (.var ⟨1, by omega⟩) := by
  simp [consU, Unifier.comp, propU, renameU, solBasic, Unifier.liftTele, Subst.comp, succT_subst,
    succT_wkN, ← Expr.subst_wk, Expr.subst, rg, Subst.liftN, Subst.lift, Subst.extend,
    Fin.snoc, Subst.wk, Subst.id]

omit hbN hbV in
theorem consU_g_T :
    ((((Expr.var ⟨0, by omega⟩ : Expr ζ 0 2).wkN 2).wkN 1).wk).subst
      (consU ηN ηE ηV (eqPkg hE hbE) (jPkg hE hbE)).g = .var ⟨0, by omega⟩ := by
  simp [consU, Unifier.comp, propU, renameU, solBasic, Unifier.liftTele, Subst.comp,
    ← Expr.subst_wk, Expr.subst, rg, Subst.liftN, Subst.lift, Subst.extend,
    Fin.snoc, Subst.wk, Subst.id]

/-- **`head` is typed**: `A : Type, n : Nat, x : Vec A (n+1) ⊢ head : A`. -/
theorem head_typed :
    ITyped E (eqPkg hE hbE)
      ((Γ₀ ηN).snoc (.ind ηV 0 Fin.elim0 ![.var ⟨0, by omega⟩] ![succT ηN (.var ⟨1, by omega⟩)]))
      (headT ηN ηE ηV (eqPkg hE hbE) (jPkg hE hbE)) (Expr.var ⟨0, by omega⟩).wk := by
  have hΓ := Γ₀_ok hbN
  have hA0 : E[Γ₀ ηN] ⊢ .var ⟨0, by omega⟩ : .sort (.succ .zero) :=
    var_of_get hΓ _ (by simp [Ctx.get, Γ₀, sort_wk])
  have hn : E[Γ₀ ηN] ⊢ .var ⟨1, by omega⟩ : natT ηN :=
    var_of_get hΓ _ (by simp [Ctx.get, Γ₀, natT_wk])
  have hsn := succT_typed hbN hn
  have hΔ := Δc_ok hbN hbV
  have hsrc : E[(Δc ηN ηV).snoc (eqT ηE (.succ .zero) (natT ηN) (succT ηN (.var ⟨2, by omega⟩))
      (succT ηN (.var ⟨1, by omega⟩)))] ⊢ ok := by
    have h2 : E[Δc ηN ηV] ⊢ .var ⟨2, by omega⟩ : natT ηN :=
      var_of_get hΔ _ (by simp [Ctx.get, Δc, Γ₀, natT_wk])
    have h1 : E[Δc ηN ηV] ⊢ .var ⟨1, by omega⟩ : natT ηN :=
      var_of_get hΔ _ (by simp [Ctx.get, Δc, Γ₀, natT_wk])
    exact hΔ.snoc ⟨_, eqT_congr hbE (natT_typed hbN) (succT_typed hbN h2) (succT_typed hbN h1)⟩
  have hC := (consU_ok hE hbN hbE hbV).okT hsrc
  refine ITyped.split' hE hΓ (fun _ => Subsingleton.elim _ _) ?hrec ?hps ?his (natT_typed hbN)
    hsn ?hAidx hA0 ?hcidx ?hU ?hunif ?hbr
  case hrec =>
    rw [hbV]; exact Or.inl (Or.inr fun ν => by
      simp only [Level.one, Level.eval_succ, Level.eval_zero]
      exact Nat.one_le_iff_ne_zero.mpr fun h => by simp at h)
  case hps =>
    intro p; rw [vecParamType hbV]; fin_cases p; exact hA0
  case his =>
    intro i; rw [vecIndexType hbV]; fin_cases i; exact hsn
  case hAidx =>
    rw [vecIndexType hbV]; exact natT_typed hbN
  case hcidx =>
    intro s' c
    obtain rfl : s' = 0 := Subsingleton.elim _ _
    match c with
    | ⟨0, _⟩ =>
      rw [nilCtorIdx hbV]
      exact zeroT_typed hbN
    | ⟨1, _⟩ =>
      rw [natT_wkN, natT_wkN, consCtorIdx hbV, consCtx hbV]
      exact succT_typed hbN (var_of_get (Δc_ok hbN hbV) _ (by simp [Ctx.get, Δc, Γ₀, natT_wk]))
    | ⟨k + 2, h⟩ => exact absurd h (by simp)
  case hU =>
    intro s' c
    obtain rfl : s' = 0 := Subsingleton.elim _ _
    match c with
    | ⟨0, _⟩ => exact Unifier.id_ok
    | ⟨1, _⟩ =>
      show (consU ηN ηE ηV (eqPkg hE hbE) (jPkg hE hbE)).OK E
        (branchCtx E (eqPkg hE hbE) (Γ₀ ηN) ηV 0 vec_hidx ⟨1, by decide⟩ Fin.elim0 (.succ .zero)
          ![.var ⟨0, by omega⟩] (succT ηN (.var ⟨1, by omega⟩)) (natT ηN))
        (consCtx' ηN ηV (eqPkg hE hbE) (jPkg hE hbE))
      rw [consBranchCtx hE hbN hbE hbV]
      exact consU_ok hE hbN hbE hbV
    | ⟨k + 2, h⟩ => exact absurd h (by simp)
  case hunif =>
    intro s' c habs
    obtain rfl : s' = 0 := Subsingleton.elim _ _
    match c with
    | ⟨0, _⟩ => simp [ICT.isAbsurd] at habs
    | ⟨1, _⟩ =>
      show E[consCtx' ηN ηV (eqPkg hE hbE) (jPkg hE hbE)] ⊢
        (ctorIdx E ηV 0 vec_hidx ⟨1, by decide⟩ Fin.elim0 ![.var ⟨0, by omega⟩]).wk.subst
          (consU ηN ηE ηV (eqPkg hE hbE) (jPkg hE hbE)).g ≡
        ((((succT ηN (.var ⟨1, by omega⟩) : Expr ζ 0 2).wkN 2).wkN 1).wk).subst
          (consU ηN ηE ηV (eqPkg hE hbE) (jPkg hE hbE)).g :
        ((((natT ηN : Expr ζ 0 2).wkN 2).wkN 1).wk).subst
          (consU ηN ηE ηV (eqPkg hE hbE) (jPkg hE hbE)).g
      rw [consCtorIdx hbV, consU_g_ctorIdx hE hbE, consU_g_splitIdx hE hbE, natT_wkN, natT_wkN,
        natT_wk, natT_subst]
      exact succT_typed hbN (var_of_get hC _ (by
        simp [Ctx.get, consCtx', Γ₀, Θh, Ctx.substN, natT_wk]))
    | ⟨k + 2, h⟩ => exact absurd h (by simp)
  case hbr =>
    intro s' c
    obtain rfl : s' = 0 := Subsingleton.elim _ _
    match c with
    | ⟨0, _⟩ =>
      refine ITyped.absurd ?_
      show E[branchCtx E (eqPkg hE hbE) (Γ₀ ηN) ηV 0 vec_hidx ⟨0, by decide⟩ Fin.elim0 (.succ .zero)
          ![.var ⟨0, by omega⟩] (succT ηN (.var ⟨1, by omega⟩)) (natT ηN)] ⊢
        noConfZS ηN ηE (.succ .zero) (.var ⟨0, by omega⟩) (.var ⟨1, by omega⟩) (.var ⟨2, by omega⟩) :
        (branchType 0 0 (Expr.var ⟨0, by omega⟩ : Expr ζ 0 2)).subst Subst.id
      rw [nilBranchCtx hE hbN hbE hbV, Expr.subst_id]
      have hc : E[(Γ₀ ηN).snoc (eqT ηE (.succ .zero) (natT ηN) (zeroT ηN)
          (succT ηN (.var ⟨1, by omega⟩)))] ⊢ ok :=
        hΓ.snoc ⟨_, eqT_congr hbE (natT_typed hbN) (zeroT_typed hbN) hsn⟩
      refine noConfZS_typed hE hbN hbE hc ?_ ?_ ?_
      · exact var_of_get hc _ (by simp [Ctx.get, Γ₀, sort_wk])
      · exact var_of_get hc _ (by simp [Ctx.get, Γ₀, natT_wk])
      · refine var_of_get hc _ ?_
        simp [Ctx.get, Γ₀]
        simp only [← Expr.subst_wk, eqT_subst, natT_subst, zeroT_subst, succT_subst]
        rfl
    | ⟨1, _⟩ =>
      refine ITyped.leaf ?_
      show E[consCtx' ηN ηV (eqPkg hE hbE) (jPkg hE hbE)] ⊢ .var ⟨2, by omega⟩ :
        ((((Expr.var ⟨0, by omega⟩ : Expr ζ 0 2).wkN 2).wkN 1).wk).subst
          (consU ηN ηE ηV (eqPkg hE hbE) (jPkg hE hbE)).g
      rw [consU_g_T hE hbE]
      exact var_of_get hC _ (by
        simp [Ctx.get, consCtx', Γ₀, Θh, Ctx.substN, solBasic, Subst.liftN, Subst.extend, Fin.snoc,
          Subst.id, Expr.var_wk])
    | ⟨k + 2, h⟩ => exact absurd h (by simp)

theorem headΓ_ok : E[(Γ₀ ηN).snoc
    (.ind ηV 0 Fin.elim0 ![.var ⟨0, by omega⟩] ![succT ηN (.var ⟨1, by omega⟩)])] ⊢ ok := by
  have hΓ := Γ₀_ok hbN
  have hA0 : E[Γ₀ ηN] ⊢ .var ⟨0, by omega⟩ : .sort (.succ .zero) :=
    var_of_get hΓ _ (by simp [Ctx.get, Γ₀, sort_wk])
  have hn : E[Γ₀ ηN] ⊢ .var ⟨1, by omega⟩ : natT ηN :=
    var_of_get hΓ _ (by simp [Ctx.get, Γ₀, natT_wk])
  exact hΓ.snoc ⟨_, vecT_typed hbV hA0 (succT_typed hbN hn)⟩

/-- **The elaboration of `head` is well typed.** -/
theorem head_elab_typed :
    E[(Γ₀ ηN).snoc (.ind ηV 0 Fin.elim0 ![.var ⟨0, by omega⟩] ![succT ηN (.var ⟨1, by omega⟩)])] ⊢
      ielab E (eqPkg hE hbE) (headT ηN ηE ηV (eqPkg hE hbE) (jPkg hE hbE)) :
      (Expr.var ⟨0, by omega⟩ : Expr ζ 0 2).wk :=
  ielab_typed hE (head_typed hE hbN hbE hbV) (headΓ_ok hE hbN hbE hbV)

/-- **The clauses of `head` hold definitionally** (instance of `ielab_clause`). -/
theorem head_clauses_hold :
    ∀ q ∈ iclauses E ((Γ₀ ηN).snoc
        (.ind ηV 0 Fin.elim0 ![.var ⟨0, by omega⟩] ![succT ηN (.var ⟨1, by omega⟩)]))
      (headT ηN ηE ηV (eqPkg hE hbE) (jPkg hE hbE)),
      E[q.Δ] ⊢ ok ∧ E[q.Δ] ⊢ q.σ ⊣ (Γ₀ ηN).snoc
          (.ind ηV 0 Fin.elim0 ![.var ⟨0, by omega⟩] ![succT ηN (.var ⟨1, by omega⟩)]) ∧
        E[q.Δ] ⊢ (ielab E (eqPkg hE hbE) (headT ηN ηE ηV (eqPkg hE hbE) (jPkg hE hbE))).subst q.σ ≡
          q.rhs : (Expr.var ⟨0, by omega⟩ : Expr ζ 0 2).wk.subst q.σ :=
  ielab_clause hE (head_typed hE hbN hbE hbV) (headΓ_ok hE hbN hbE hbV)

omit hbN hbV in
/-- **The clause of `head`**: `head A n (cons {n} a v) = a` over `A, n, a, v`, the length of `v`
forced to `n` by unification. -/
theorem head_clause_list :
    iclauses E ((Γ₀ ηN).snoc
        (.ind ηV 0 Fin.elim0 ![.var ⟨0, by omega⟩] ![succT ηN (.var ⟨1, by omega⟩)]))
      (headT ηN ηE ηV (eqPkg hE hbE) (jPkg hE hbE)) =
      [⟨4, consCtx' ηN ηV (eqPkg hE hbE) (jPkg hE hbE),
        ![.var ⟨0, by omega⟩, .var ⟨1, by omega⟩,
          .ctor ηV 0 1 Fin.elim0 ![.var ⟨0, by omega⟩] ![.var ⟨1, by omega⟩, .var ⟨2, by omega⟩]
            ![.var ⟨3, by omega⟩]],
        .var ⟨2, by omega⟩⟩] := by
  simp only [headT, iclauses]
  rw [show List.finRange (vecSig.nctors 0) = [⟨0, by decide⟩, ⟨1, by decide⟩] from rfl]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, iclauses, List.map_nil,
    List.map_cons, List.nil_append, List.cons.injEq, and_true]
  congr 1
  funext v
  cases v using Fin.lastCases with
  | cast v =>
    fin_cases v <;>
    simp [ictorSubst, ctorSubst, wkSubst, consU, Unifier.comp, propU, renameU, solBasic,
      Unifier.liftTele, Subst.comp, ← Expr.subst_wk, Expr.subst, rg, Subst.liftN, Subst.lift,
      Subst.extend, Fin.snoc, Subst.wk, Subst.id] <;> rfl
  | last =>
    simp only [Expr.subst_id, TestHead.ictorSubst_last]
    simp only [ctorTerm, ← Expr.subst_wk, Expr.subst]
    show _ = Expr.ctor ηV 0 1 Fin.elim0 ![(.var ⟨0, by omega⟩ : Expr ζ 0 4)]
      ![.var ⟨1, by omega⟩, .var ⟨2, by omega⟩] ![.var ⟨3, by omega⟩]
    congr 1 <;> funext i <;> fin_cases i <;>
    simp [CtorSig.fieldParams, CtorSig.fieldOrdinary, CtorSig.fieldRecursive, Expr.wkN_eq_rename,
      consU, Unifier.comp, propU, renameU, solBasic, Unifier.liftTele, Subst.comp, Expr.subst, rg,
      Subst.liftN, Subst.lift, Subst.extend, Fin.snoc, Subst.wk, Subst.id] <;> rfl

end Typed

end CaseTrees.Indexed.TestHead
