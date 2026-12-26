import CLB.Statement

open Metalean.OldSet

/-!
# The corollary from `berase_defeq`

`berase_defeq` (`proof/EraseProof/BErase/Main.lean`, the first half of `berase_correct_defeq`)
gives, for a source term `e` that evaluates to `v`, a Metalean translation `tv` of `v` with
`E[.nil] ⊢ t ≡ tv : T`. When `v` is the literal `n`, `tv` is the numeral `natLitM ηN n`
(`trM_lit_inv`), and `nat_value` applies: `nat_value_berase`.
-/

open ConLeche ConLeche.SetTheory ConLeche.SetModel Metalean

namespace CLB

universe u

variable {ζ : Sigs}

theorem getAppFn_foldl_app (f : Lean.Expr) :
    ∀ as : List Lean.Expr, (as.foldl .app f).getAppFn = f.getAppFn
  | [] => rfl
  | a :: as => by rw [List.foldl_cons, getAppFn_foldl_app _ as]; rfl

/-- **The translation of a literal is the numeral.** -/
theorem trM_lit_inv {E : Env ζ} {B : EraseProof.Binds ζ} {n : Nat} {tv : Metalean.Expr ζ 0 0}
    (h : EraseProof.TrM0 E B (.lit (.natVal n)) tv) :
    ∃ ηN : Head ζ (.inductive EraseProof.natSig), B ``Nat = some (.ind ηN 0) ∧
      tv = EraseProof.natLitM ηN n := by
  unfold EraseProof.TrM0 at h
  generalize hx : (Lean.Expr.lit (.natVal n)) = x at h
  cases h with
  | lit hBN _ _ =>
    cases hx
    exact ⟨_, hBN, rfl⟩
  | special =>
    rename_i c us as _ _ _ _ _ _ _
    have h1 := congrArg Lean.Expr.getAppFn hx
    rw [EraseProof.mkAppN_toArray, getAppFn_foldl_app] at h1
    cases h1
  | _ => cases hx

/-- A source value that is the numeral `n`: a literal, or `Nat.zero`/`Nat.succ` applications. -/
inductive NatValue : Lean.Expr → Nat → Prop
  | lit (n : Nat) : NatValue (.lit (.natVal n)) n
  | zero : NatValue (.const ``Nat.zero List.nil) 0
  | succ {v : Lean.Expr} {n : Nat} : NatValue v n → NatValue (.app (.const ``Nat.succ List.nil) v) (n + 1)

theorem mkAppN_eq_const {c d : Lean.Name} {us vs : List Lean.Level} {as : List Lean.Expr}
    (h : Lean.mkAppN (.const c us) as.toArray = .const d vs) : c = d ∧ us = vs ∧ as = List.nil := by
  rw [EraseProof.mkAppN_toArray] at h
  cases as using List.reverseRecOn with
  | nil => cases h; exact ⟨rfl, rfl, rfl⟩
  | append_singleton as a _ => rw [List.foldl_append] at h; cases h

theorem mkAppN_eq_app {c d : Lean.Name} {us vs : List Lean.Level} {as : List Lean.Expr} {v : Lean.Expr}
    (h : Lean.mkAppN (.const c us) as.toArray = .app (.const d vs) v) :
    c = d ∧ us = vs ∧ as = v :: List.nil := by
  rw [EraseProof.mkAppN_toArray] at h
  cases as using List.reverseRecOn with
  | nil => cases h
  | append_singleton as a _ =>
    rw [List.foldl_append] at h
    simp only [List.foldl_cons, List.foldl_nil, Lean.Expr.app.injEq] at h
    obtain ⟨h1, rfl⟩ := h
    have := mkAppN_eq_const (by rw [EraseProof.mkAppN_toArray]; exact h1)
    obtain ⟨rfl, rfl, rfl⟩ := this
    exact ⟨rfl, rfl, rfl⟩

/-- The translation of a constant bound to `Nat`'s first constructor. -/
theorem trM_ctor0_inv {E : Env ζ} {B : EraseProof.Binds ζ} {ηN : Head ζ (.inductive EraseProof.natSig)}
    {c : Lean.Name} {us : List Lean.Level} {o₀ : List Nat} (hBz : B c = some (.ctor ηN 0 0 o₀))
    {tv : Metalean.Expr ζ 0 0} (h : EraseProof.TrM0 E B (.const c us) tv) : tv = EraseProof.natLitM ηN 0 := by
  unfold EraseProof.TrM0 at h
  generalize hx : (Lean.Expr.const c us) = x at h
  cases h with
  | const hB _ =>
    cases hx
    rw [hBz] at hB
    cases hB
  | special hB hsp hlen hargs hsat =>
    obtain ⟨rfl, rfl, rfl⟩ := mkAppN_eq_const hx.symm
    rw [hBz] at hB
    cases hB
    cases hsat with
    | ctorSat ps fs rest fds recFds hls hfs hord hperm =>
      have hfs0 : fs = List.nil := List.eq_nil_of_length_eq_zero hfs
      subst hfs0
      have hr : rest = List.nil := by
        simp at hlen
        exact List.eq_nil_of_length_eq_zero hlen.symm
      subst hr
      show Metalean.Expr.ctor _ _ _ _ _ _ _ = _
      congr 1 <;> exact Subsingleton.elim _ _
    | ctorEta hls hlt => exact absurd hlt (by simp)
  | _ => cases hx

/-- The translation of a constant bound to `Nat`'s second constructor, applied. -/
theorem trM_ctor1_inv {E : Env ζ} {B : EraseProof.Binds ζ} {ηN : Head ζ (.inductive EraseProof.natSig)}
    {c : Lean.Name} {us : List Lean.Level} {o₁ : List Nat} (hBs : B c = some (.ctor ηN 0 1 o₁))
    {v : Lean.Expr} {tv : Metalean.Expr ζ 0 0} (h : EraseProof.TrM0 E B (.app (.const c us) v) tv) :
    ∃ tv', EraseProof.TrM0 E B v tv' ∧ tv = .ctor ηN 0 1 ![] ![] ![] ![tv'] := by
  unfold EraseProof.TrM0 at h
  generalize hx : (Lean.Expr.app (.const c us) v) = x at h
  cases h with
  | app hns _ _ =>
    cases hx
    exact absurd ⟨_, _, _, rfl, hBs, rfl⟩ hns
  | special hB hsp hlen hargs hsat =>
    obtain ⟨rfl, rfl, rfl⟩ := mkAppN_eq_app hx.symm
    rw [hBs] at hB
    cases hB
    cases hsat with
    | ctorSat ps fs rest fds recFds hls hfs hord hperm =>
      match fs, hfs, rest, hlen, hargs, hperm with
      | a :: List.nil, _, List.nil, _, hargs, hperm =>
        refine ⟨a, hargs 0 v a rfl (by simp), ?_⟩
        obtain ⟨j, b, hj, hb, hab⟩ := hperm 0
        show Metalean.Expr.ctor _ _ _ _ _ _ _ = _
        congr 1
        · exact Subsingleton.elim _ _
        · exact Subsingleton.elim _ _
        · exact Subsingleton.elim _ _
        · funext i
          fin_cases i
          have hj0 : j = 0 := by
            cases j with
            | zero => rfl
            | succ j => simp at hb
          subst hj0
          have hba : b = a := by simpa using hb.symm
          subst hba
          simpa [Fin.append, Fin.addCases] using hab
    | ctorEta hls hlt => exact absurd hlt (by rw [← hlen]; simp)
  | _ => cases hx

/-- **The translation of a numeral value is the numeral.** -/
theorem trM_natValue_inv {E : Env ζ} {B : EraseProof.Binds ζ} {ηN : Head ζ (.inductive EraseProof.natSig)}
    {o₀ o₁ : List Nat} (hBN : B ``Nat = some (.ind ηN 0))
    (hBz : B ``Nat.zero = some (.ctor ηN 0 0 o₀)) (hBs : B ``Nat.succ = some (.ctor ηN 0 1 o₁))
    {v : Lean.Expr} {n : Nat} (hv : NatValue v n) {tv : Metalean.Expr ζ 0 0}
    (h : EraseProof.TrM0 E B v tv) : tv = EraseProof.natLitM ηN n := by
  induction hv generalizing tv with
  | lit n =>
    obtain ⟨ηN', hB', rfl⟩ := trM_lit_inv h
    rw [hBN] at hB'
    simp only [Option.some.injEq, EraseProof.MBinding.ind.injEq, heq_eq_eq, true_and] at hB'
    obtain ⟨rfl, -⟩ := hB'
    rfl
  | zero => exact trM_ctor0_inv hBz h
  | succ _ ih =>
    obtain ⟨tv', h', rfl⟩ := trM_ctor1_inv hBs h
    rw [ih h']
    rfl

variable [ConLeche.SetTheory ZFSet.{u}]

/-- **The corollary from `berase_defeq`.** A first-order program whose source term `e` (translated
to `t`, typed at `Nat` by the pilot derivations) evaluates to the literal `n`: in the con-leche
model of the step, `e` reads as the numeral `n`. -/
theorem nat_value_berase {P P' : List Lean.ConstantInfo} {E E' : Env ζ} {B : EraseProof.Binds ζ}
    {m : Env.Model.{u} E} {si : ∀ {ι : IndSig}, Head ζ (.inductive ι) → Prop}
    (S : ModelStep P E B m si) {ηN : Head ζ (.inductive EraseProof.natSig)}
    (hN : NatStep S.toModelCore ηN) (hnat : IndHeads m.atoms (catomsOf S.model S.nm) S.D E si)
    (hBN : B ``Nat = some (.ind ηN 0))
    {view view' : Erasure.EnvView} {cfg : Erasure.ErasureConfig} {e v v' : Lean.Expr}
    {t : Metalean.Expr ζ 0 0} {n : Nat}
    (henv : EraseProof.ProgEnv P ζ E B) (hwf : EnvWF E) (hview : EraseProof.ViewAgrees view P)
    (henv' : EraseProof.ProgEnv P' ζ E' B) (hwf' : EnvWF E')
    (hview' : EraseProof.ViewAgrees view' P') (hbodies : EraseProof.BodiesAgree E E')
    (he : EraseProof.TrM0 E B e t) (hty : E[.nil] ⊢ t : natTy ηN)
    (he' : EraseProof.TrM0 E' B e t) (hty' : E'[.nil] ⊢ t : natTy ηN)
    (hev : EraseProof.SrcEval0 (EraseProof.evalEnvOf view cfg P) E B e v)
    (hev' : EraseProof.SrcEval0 (EraseProof.evalEnvOf view' cfg P') E' B e v')
    (hv : v = .lit (.natVal n)) (ht : PDer E si .nil t t (natTy ηN)) :
    ∃ model : ConLeche.Name → List Nat → ZFSet.{u}, IsModel ZFSet.{u} model (clConstants P) ∧
      Expr.eval model φ₀ σ₀ ρ₀ (conv e) = natLitVal model n := by
  obtain ⟨tv, -, htv, -, hd, -, -⟩ :=
    EraseProof.berase_defeq henv hwf hview henv' hwf' hview' hbodies he hty he' hty' hev hev'
  subst hv
  obtain ⟨ηN', hB', rfl⟩ := trM_lit_inv htv
  rw [hBN] at hB'
  simp only [Option.some.injEq, EraseProof.MBinding.ind.injEq, heq_eq_eq, true_and] at hB'
  obtain ⟨rfl, -⟩ := hB'
  exact nat_value S hN hwf hnat he ht hd

/-- **The corollary from `berase_defeq`, at a value in constructor form** (`NatValue`: a literal
or `Nat.zero`/`Nat.succ` applications). -/
theorem nat_value_berase_natValue {P P' : List Lean.ConstantInfo} {E E' : Env ζ} {B : EraseProof.Binds ζ}
    {m : Env.Model.{u} E} {si : ∀ {ι : IndSig}, Head ζ (.inductive ι) → Prop}
    (S : ModelStep P E B m si) {ηN : Head ζ (.inductive EraseProof.natSig)}
    (hN : NatStep S.toModelCore ηN) (hnat : IndHeads m.atoms (catomsOf S.model S.nm) S.D E si)
    {o₀ o₁ : List Nat} (hBN : B ``Nat = some (.ind ηN 0))
    (hBz : B ``Nat.zero = some (.ctor ηN 0 0 o₀)) (hBs : B ``Nat.succ = some (.ctor ηN 0 1 o₁))
    {view view' : Erasure.EnvView} {cfg : Erasure.ErasureConfig} {e v v' : Lean.Expr}
    {t : Metalean.Expr ζ 0 0} {n : Nat}
    (henv : EraseProof.ProgEnv P ζ E B) (hwf : EnvWF E) (hview : EraseProof.ViewAgrees view P)
    (henv' : EraseProof.ProgEnv P' ζ E' B) (hwf' : EnvWF E')
    (hview' : EraseProof.ViewAgrees view' P') (hbodies : EraseProof.BodiesAgree E E')
    (he : EraseProof.TrM0 E B e t) (hty : E[.nil] ⊢ t : natTy ηN)
    (he' : EraseProof.TrM0 E' B e t) (hty' : E'[.nil] ⊢ t : natTy ηN)
    (hev : EraseProof.SrcEval0 (EraseProof.evalEnvOf view cfg P) E B e v)
    (hev' : EraseProof.SrcEval0 (EraseProof.evalEnvOf view' cfg P') E' B e v')
    (hv : NatValue v n) (ht : PDer E si .nil t t (natTy ηN)) :
    ∃ model : ConLeche.Name → List Nat → ZFSet.{u}, IsModel ZFSet.{u} model (clConstants P) ∧
      Expr.eval model φ₀ σ₀ ρ₀ (conv e) = natLitVal model n := by
  obtain ⟨tv, -, htv, -, hd, -, -⟩ :=
    EraseProof.berase_defeq henv hwf hview henv' hwf' hview' hbodies he hty he' hty' hev hev'
  rw [trM_natValue_inv hBN hBz hBs hv htv] at hd
  exact nat_value S hN hwf hnat he ht hd

end CLB
