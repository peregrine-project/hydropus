import NaturalModel.LitSmall.Lit

open Metalean.OldSet

/-!
# Facts about the unary numeral

For the numeral `natLitM ηNat k` (the translation of the literal `k`, `TrM.lit`), proved by
induction on `k`, never by reducing a numeral in the kernel:

* `natLitM_rename`, `natLitM_subst'`: it is closed (invariant under renaming and substitution);
  `natLitM_typed'`: it is typed at `Nat` (EraseProof's `natLitM_typed`);
* `natLitM_aden`: its denotation in the assembly model is `natDen`, the `k`-fold application of the
  denotation of ``Nat.succ`` to that of ``Nat.zero``;
* `natE`, `trM_natE`: the Lean value ``Nat.succ^k Nat.zero`` translates to the same numeral;
  `foValue_natE`, `foErase_natE`: it is a first-order value whose structural erasure is `natLB`;
* `erG_natLitM`: the erasure of the numeral is the λ□ numeral `natLB iid k` (`LitFacts`);
  `natLB_closed`, `natLB_eval`: closed and a λ□ value; `vrt_natLB`: related to itself by the
  typed relation at `ind iid []`; `erases_lit`: `Erases` relates the literal to `natLB iid k`.
-/

namespace NaturalModel.LitSmall

open Lean EraseProof NaturalModel.EraseSim NaturalModel.EraseSim2 NaturalModel.EraseSim3
  NaturalModel.EraseSim4 NaturalModel.SetModel.Real NaturalModel.Asm
open Metalean (Defeq)

variable {ζ : Metalean.Sigs}

/-! ## The Metalean numeral -/

theorem natLitM_subst' {ℓ n m : Nat} (ηNat : Metalean.Head ζ (.inductive natSig)) (k : Nat)
    (σ : Metalean.Subst ζ ℓ n m) : (natLitM ηNat k : Metalean.Expr ζ ℓ n).subst σ = natLitM ηNat k :=
  natLitM_subst ηNat k σ

/-- The numeral is closed: renaming leaves it unchanged. -/
theorem natLitM_rename {ℓ n m : Nat} (ηNat : Metalean.Head ζ (.inductive natSig)) (k : Nat)
    (ρ : Metalean.Ren n m) : (natLitM ηNat k : Metalean.Expr ζ ℓ n).rename ρ = natLitM ηNat k := by
  induction k with
  | zero =>
    simp only [natLitM, Metalean.Expr.rename]
    congr <;> funext i <;> exact i.elim0
  | succ k ih =>
    simp only [natLitM, Metalean.Expr.rename]
    congr
    all_goals funext i
    all_goals first | exact i.elim0 | (refine Fin.cases ?_ (fun j => j.elim0) i; simpa using ih)

/-- The numeral is typed at `Nat` in every context. -/
theorem natLitM_typed' {E : Metalean.Env ζ} {lps : List Name} {n : Nat}
    {Γ : Metalean.Ctx ζ lps.length 0 n} (ηNat : Metalean.Head ζ (.inductive natSig)) (k : Nat) :
    E[Γ] ⊢ natLitM ηNat k : .ind ηNat 0 ![] ![] ![] :=
  OracleInfer.natLitM_typed (E := E) ηNat k

/-! ## The denotation -/

universe u

/-- The denotation of the numeral `k` in the empty valuation. -/
noncomputable def natDen (ρ : RParams) (ε : Metalean.OldSet.Atom ζ 0 → ZFSet.{u})
    (ηNat : Metalean.Head ζ (.inductive natSig)) (k : Nat) : ZFSet.{u} :=
  aden ρ ε ![] (natLitM ηNat k : Metalean.Expr ζ 0 0)

/-- **The numeral denotes `k`**: its denotation does not depend on the valuation. -/
theorem natLitM_aden (ρ : RParams) (ε : Metalean.OldSet.Atom ζ 0 → ZFSet.{u})
    (ηNat : Metalean.Head ζ (.inductive natSig)) :
    ∀ (k : Nat) {n : Nat} (γ : Fin n → ZFSet.{u}),
      aden ρ ε γ (natLitM ηNat k : Metalean.Expr ζ 0 n) = natDen ρ ε ηNat k := by
  intro k
  induction k with
  | zero =>
    intro n γ
    simp only [natDen, aden, natLitM, NaturalModel.ZSem.zden]
    congr 1
    congr 1 <;> funext i <;> exact i.elim0
  | succ k ih =>
    intro n γ
    simp only [natDen, aden, natLitM, NaturalModel.ZSem.zden]
    congr 1
    congr 1
    all_goals funext i
    all_goals first | exact i.elim0 | (refine Fin.cases ?_ (fun j => j.elim0) i; simpa [natDen, aden] using ih γ)

/-! ## The λ□ numeral -/

/-- The λ□ numeral: `Nat`'s constructor chain in λ□ (the target of the erasure rules for `Nat`
literals). -/
def natLB (iid : InductiveId) : Nat → LBTerm
  | 0 => .construct iid 0 List.nil
  | k + 1 => .app (.construct iid 1 List.nil) (natLB iid k)

theorem natLB_closed (iid : InductiveId) (d : Nat) : ∀ k, closedn d (natLB iid k) = true
  | 0 => rfl
  | k + 1 => by simp [natLB, closedn, closednL, natLB_closed iid d k]

/-- The literal erases to the λ□ numeral. -/
theorem erases_lit {E : Metalean.Env ζ} {B : Binds ζ} {lps : List Name} {σ : EvalEnv} {n : Nat}
    {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {iid : InductiveId}
    (h : IndIdOf σ ``Nat = some iid) :
    ∀ k, Erases E B lps σ Γ Δ (.lit (.natVal k)) (natLB iid k)
  | 0 => .litZero h
  | k + 1 => .litSucc h (erases_lit h k)

/-- The literal erases to the λ□ numeral, in the typed derivations at `ind iid []`. -/
theorem erasesTD_lit {E : Metalean.Env ζ} {B : Binds ζ} {lps : List Name} {σ : EvalEnv}
    {Kty : Name → List Level → TyC}
    {RecOK : Name → List TyC → InductiveId → List TyC → TyC → Prop}
    {ProjOK : Name → Nat → List TyC → TyC → Prop} {CtorOK : Name → List TyC → List TyC → Prop}
    {CasesOK : Name → List TyC → TyC → List (List TyC) → Prop} {RedOK : Name → Expr → TyC → Prop}
    {LetOK : Expr → LBTerm → Prop} {EtaOK : Name → Prop} {CstOK : Name → Prop} {n : Nat}
    {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n} {Γs : List TyC}
    {iid : InductiveId} (h : IndIdOf σ ``Nat = some iid) :
    ∀ k, ErasesTD E B lps σ Kty RecOK ProjOK CtorOK CasesOK RedOK LetOK EtaOK CstOK Γ Δ Γs
      (.lit (.natVal k)) (natLB iid k) (.ind iid List.nil)
  | 0 => .litZero h
  | k + 1 => .litSucc h (erasesTD_lit h k)

/-- The erasure of the numeral is the λ□ numeral, under the encoding facts of `LitFacts`. -/
theorem erG_natLitM {Ep : ErParams ζ} {ℓ n : Nat} {ηNat : Metalean.Head ζ (.inductive natSig)}
    {iid : InductiveId} (h0 : Ep.ctor ηNat 0 0 List.nil = .construct iid 0 List.nil)
    (h1 : ∀ w, Ep.ctor ηNat 0 1 (w :: List.nil) = .app (.construct iid 1 List.nil) w) :
    ∀ k, erG Ep (natLitM ηNat k : Metalean.Expr ζ ℓ n) = natLB iid k
  | 0 => by
    show Ep.ctor ηNat 0 0 List.nil = _
    exact h0
  | k + 1 => by
    show Ep.ctor ηNat 0 1 (List.nil ++ List.cons (erG Ep (natLitM ηNat k : Metalean.Expr ζ ℓ n)) List.nil) = _
    rw [List.nil_append, h1, erG_natLitM h0 h1 k]
    rfl

section Eval
variable {fl : WcbvFlags} {lenv : GlobalDeclarations}

/-- The λ□ numeral is a value. -/
theorem natLB_eval (hfl : fl.with_constructor_as_block = false) {iid : InductiveId}
    {m₀ : MutualInductiveBody} {i₀ : OneInductiveBody} {c₀ : ConstructorBody}
    {m₁ : MutualInductiveBody} {i₁ : OneInductiveBody} {c₁ : ConstructorBody}
    (hl0 : lookupCtor lenv iid 0 = some (m₀, i₀, c₀))
    (hl1 : lookupCtor lenv iid 1 = some (m₁, i₁, c₁)) (hn1 : 0 < m₁.npars + c₁.nargs) :
    ∀ k, LBEval fl lenv (natLB iid k) (natLB iid k)
  | 0 => .atom (by simp [lbAtom, hfl, hl0, natLB])
  | k + 1 => .construct (args := List.nil) hfl hl1 (.atom (by simp [lbAtom, hfl, hl1])) hn1
      (natLB_eval hfl hl0 hl1 hn1 k)

/-- The λ□ numeral is related to itself by the typed relation at `ind iid []`, at every index. -/
theorem vrt_natLB (hfl : fl.with_constructor_as_block = false) {T : TEnv} {iid : InductiveId}
    {m₀ : MutualInductiveBody} {i₀ : OneInductiveBody} {c₀ : ConstructorBody}
    {m₁ : MutualInductiveBody} {i₁ : OneInductiveBody} {c₁ : ConstructorBody}
    (hl0 : lookupCtor lenv iid 0 = some (m₀, i₀, c₀)) (hp0 : m₀.npars = 0) (ha0 : c₀.nargs = 0)
    (hl1 : lookupCtor lenv iid 1 = some (m₁, i₁, c₁)) (hp1 : m₁.npars = 0) (ha1 : c₁.nargs = 1)
    (hs0 : T.sig iid List.nil 0 = some List.nil)
    (hs1 : T.sig iid List.nil 1 = some (.ind iid List.nil :: List.nil))
    (hrz : ∀ k, T.rz (.ind iid List.nil) (natLB iid k)) :
    ∀ (k j : Nat), VRT fl lenv T j (.ind iid List.nil) (natLB iid k) (natLB iid k)
  | 0, j => by
    rw [vrt_eq]
    exact VT.ctor (I := iid) (ps := List.nil) (c := 0) (fts := List.nil) (pl := List.nil)
      (pr := List.nil) (ls := List.nil) (rs := List.nil) hs0 hl0 (by simp [ha0]) (by simp [hp0]) .nil
      rfl rfl (fun i l r hl _ => by simp at hl) (fun i A l r hA _ _ => by simp at hA) (hrz 0)
  | k + 1, j => by
    have h := vrt_natLB hfl hl0 hp0 ha0 hl1 hp1 ha1 hs0 hs1 hrz k j
    have hev := natLB_eval hfl hl0 hl1 (by omega) k
    have hcv : CV fl lenv (natLB iid k) (natLB iid k) :=
      ⟨natLB_closed iid 0 k, natLB_closed iid 0 k, hev, hev⟩
    rw [vrt_eq] at h ⊢
    exact VT.ctor (I := iid) (ps := List.nil) (c := 1) (fts := .ind iid List.nil :: List.nil)
      (pl := List.nil) (pr := List.nil) (ls := natLB iid k :: List.nil) (rs := natLB iid k :: List.nil)
      hs1 hl1 (by simp [ha1]) (by simp [hp1]) .nil rfl rfl
      (fun i l r hl hr => by
        cases i with
        | zero => simp at hl hr; subst hl hr; exact hcv
        | succ i => simp at hl)
      (fun i A l r hA hl hr => by
        cases i with
        | zero =>
          simp at hA hl hr; subst hA hl hr
          exact h
        | succ i => simp at hl) (hrz (k + 1))

end Eval

/-! ## The realizer of the denotation -/

/-- **The numeral's denotation is realized by the λ□ numeral** in the assembly model: the
erasure `er Ep (natLitM ηNat k)` evaluates to `natLB iid k`, which realizes `natDen k` at the
denotation of `Nat` (from `asm_closed` and `natLitM_typed'`). -/
theorem natLB_realizes {ρ : RParams} {E : Metalean.Env ζ} {ε : Metalean.OldSet.Atom ζ 0 → ZFSet.{u}}
    {Ep : ErParams ζ} (hrule : NaturalModel.ZSem.ZRules (asmZ ρ) E ε ![]) (hE : Metalean.EnvWF E)
    (hc : Ep.Closed) (O : AOpen ρ ε Ep E) {ηNat : Metalean.Head ζ (.inductive natSig)}
    {iid : InductiveId} (h0 : Ep.ctor ηNat 0 0 List.nil = .construct iid 0 List.nil)
    (h1 : ∀ w, Ep.ctor ηNat 0 1 (w :: List.nil) = .app (.construct iid 1 List.nil) w)
    (hfl : ρ.fl.with_constructor_as_block = false)
    {m₀ : MutualInductiveBody} {i₀ : OneInductiveBody} {c₀ : ConstructorBody}
    {m₁ : MutualInductiveBody} {i₁ : OneInductiveBody} {c₁ : ConstructorBody}
    (hl0 : lookupCtor ρ.lenv iid 0 = some (m₀, i₀, c₀))
    (hl1 : lookupCtor ρ.lenv iid 1 = some (m₁, i₁, c₁)) (hn1 : 0 < m₁.npars + c₁.nargs) (k : Nat)
    (hpl : NaturalModel.SetModel.Real.Plain ρ := by plain) :
    er Ep (natLitM ηNat k : Metalean.Expr ζ 0 0) = natLB iid k ∧
    Ev ρ (natLB iid k) (natLB iid k) ∧
    RelZ (aden ρ ε ![] (.ind ηNat 0 ![] ![] ![] : Metalean.Expr ζ 0 0)) (natDen ρ ε ηNat k) (natLB iid k) := by
  have her : er Ep (natLitM ηNat k : Metalean.Expr ζ 0 0) = natLB iid k := by
    rw [← erG_zero]; exact erG_natLitM h0 h1 k
  have hev : Ev ρ (natLB iid k) (natLB iid k) := by
    rw [hpl.ev]; exact natLB_eval hfl hl0 hl1 hn1 k
  refine ⟨her, hev, ?_⟩
  have hC := asm_closed hrule hE hc O (natLitM_typed' (E := E) (lps := List.nil) (Γ := .nil) ηNat k)
  rw [her] at hC
  exact (hC.2 _ hev).2.2

/-! ## The Lean numeral -/

theorem trLevels_nil' {lps : List Name} :
    TrLevels lps List.nil 0 = some (Fin.elim0 : Fin 0 → Metalean.Level lps.length) := by
  simp [TrLevels]
  funext i
  exact i.elim0

/-- The Lean value ``Nat.succ^k Nat.zero``. -/
def natE : Nat → Expr
  | 0 => .const ``Nat.zero List.nil
  | k + 1 => .app (.const ``Nat.succ List.nil) (natE k)

/-- The Lean numeral translates to the Metalean numeral (as `TrM.lit` translates the literal). -/
theorem trM_natE {E : Metalean.Env ζ} {B : Binds ζ} {lps : List Name} {n : Nat}
    {Γ : Metalean.Ctx ζ lps.length 0 n} {Δ : MLCtx ζ lps.length n}
    {ηNat : Metalean.Head ζ (.inductive natSig)}
    (h0 : B ``Nat.zero = some (.ctor ηNat 0 0 List.nil))
    (h1 : B ``Nat.succ = some (.ctor ηNat 0 1 (0 :: List.nil))) :
    ∀ k, TrM E B lps Γ Δ (natE k) (natLitM ηNat k)
  | 0 =>
    TrM.special (as := List.nil) (as' := List.nil) h0 rfl rfl (fun _ _ _ h => nomatch h)
      (SatTr.ctorSat (E := E) (lps := lps) (η := ηNat) (s := 0) (c := 0) (us := List.nil)
        (order := List.nil) (ls := Fin.elim0) (fs := List.nil) (rest := List.nil) (ps := Fin.elim0)
        (fds := Fin.elim0) (recFds := Fin.elim0) trLevels_nil' rfl rfl (fun o => Fin.elim0 o))
  | k + 1 =>
    TrM.special (as := natE k :: List.nil) (as' := natLitM ηNat k :: List.nil) h1 rfl rfl
      (by
        intro i x x' h1 h2
        rcases i with _ | i <;> simp at h1 h2
        subst h1 h2
        exact trM_natE h0 h1 k)
      (SatTr.ctorSat (E := E) (lps := lps) (η := ηNat) (s := 0) (c := 1) (us := List.nil)
        (order := 0 :: List.nil) (ls := Fin.elim0) (fs := natLitM ηNat k :: List.nil) (rest := List.nil)
        (ps := Fin.elim0) (fds := Fin.elim0) (recFds := ![natLitM ηNat k]) trLevels_nil' rfl rfl
        (by intro o; fin_cases o; exact ⟨_, _, rfl, rfl, rfl⟩))

/-- `Nat` is a non-propositional inductive of `σ` whose sort is never `Prop`. -/
structure NatFO (σ : EvalEnv) : Prop where
  ind : ∃ (iv : InductiveVal) (n : Nat) (u : Level), findDecl σ.decls ``Nat = some (.inductInfo iv) ∧
    Erasure.arityShape iv.type = some (n, u) ∧ u.isNeverZero = true
  notProp : σ.propInd ``Nat = false

/-- The Lean numeral is a first-order value. -/
theorem foValue_natE {σ : EvalEnv} {B : Binds ζ} (hN : NatStd B σ) (hF : NatFO σ) :
    ∀ k, FirstOrderValue σ (natE k)
  | 0 => by
    obtain ⟨cz, hcz, hzi, _hzc, hzp, hzf⟩ := hN.zero
    obtain ⟨iv, n, u, hiv, har, hu⟩ := hF.ind
    exact FirstOrderValue.ctor (as := List.nil) hcz (by rw [hzi]; exact hiv) har hu
      (by simp [hzp, hzf]) (by simp)
  | k + 1 => by
    obtain ⟨cs, hcs, hsi, _hsc, hsp, hsf⟩ := hN.succ
    obtain ⟨iv, n, u, hiv, har, hu⟩ := hF.ind
    exact FirstOrderValue.ctor (as := natE k :: List.nil) hcs (by rw [hsi]; exact hiv) har hu
      (by simp [hsp, hsf]) (by
        intro a ha
        rw [List.mem_singleton] at ha
        subst ha
        exact foValue_natE hN hF k)

/-- The structural erasure of the Lean numeral is the λ□ numeral. -/
theorem foErase_natE {σ : EvalEnv} {B : Binds ζ} (hN : NatStd B σ) (hF : NatFO σ)
    {iid : InductiveId} (hid : IndIdOf σ ``Nat = some iid) :
    ∀ k, foErase σ (natE k) List.nil = natLB iid k
  | 0 => by
    obtain ⟨cz, hcz, hzi, hzc, _hzp, _hzf⟩ := hN.zero
    simp only [natE, foErase, hcz, hzi, hF.notProp, hid, hzc]
    rfl
  | k + 1 => by
    obtain ⟨cs, hcs, hsi, hsc, _hsp, _hsf⟩ := hN.succ
    simp only [natE, foErase, hcs, hsi, hF.notProp, hid, hsc, foErase_natE hN hF hid k]
    rfl

/-- The denotation of the numeral and the λ□ numeral are related by the first-order value
relation of the assembly model's corollary (`AFoValRel`), through the Lean numeral `natE k`. -/
theorem afoValRel_natLB {ρ : RParams} {E : Metalean.Env ζ} {B : Binds ζ} {σ : EvalEnv}
    {ε : Metalean.OldSet.Atom ζ 0 → ZFSet.{u}} (hN : NatStd B σ) (hF : NatFO σ)
    {ηNat : Metalean.Head ζ (.inductive natSig)} (hB : B ``Nat = some (.ind ηNat 0))
    {iid : InductiveId} (hid : IndIdOf σ ``Nat = some iid) (k : Nat) :
    AFoValRel ρ σ E B ε (natDen ρ ε ηNat k) (natLB iid k) := by
  obtain ⟨h0, h1⟩ := hN.bind ηNat hB
  exact ⟨natE k, natLitM ηNat k, foValue_natE hN hF k, trM_natE h0 h1 k, rfl,
    (foErase_natE hN hF hid k).symm⟩

end NaturalModel.LitSmall
