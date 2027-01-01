import NaturalModel.Er.Gen.MachGiven
import NaturalModel.Er.Gen.WalkMain

/-!
# The walk against a decoded program is sound

`succArm_snd`: `Nat.add a 1` is an erasure of `Nat.succ a`, since the kernel has `a + 1 ≡ Nat.succ a` (`AddFact`). With the
lemmas on the other nodes, which hold for every sound walk, `walkM` is sound (`walkM_snd`).
-/

set_option autoImplicit false

namespace NaturalModel.E4.Gen.Mach

open Lean Erasure EraseProof
open Metalean (EnvWF Defeq TypeEq SubstWF Env Sigs Ctx Head IndSig ConstKind Subst)
open EraseProof.Test.NVL (nSig nBlock mN mS mN_typed)
open NaturalModel.SetModel.Real (RParams)
open NaturalModel.Struct3 NaturalModel.E4 NaturalModel.E4.Gen
open NaturalModel.Struct3.Anon (an)

variable {ζ : Sigs}

/-! ## The successor in the kernel -/

/-- The argument of a typed successor is a number. -/
theorem succ_typed {E : Env ζ} {η : Head ζ (.inductive nSig)} (hn : (E.get η).block = nBlock) {ℓ n : Nat}
    {Γ : Ctx ζ ℓ 0 n} {a T : Metalean.Expr ζ ℓ n} (h : E[Γ] ⊢ mS η a : T) : E[Γ] ⊢ a : mN η := by
  obtain ⟨_, _, _, _, _, hr, -⟩ := Defeq.ctor_inv h
  have h0 := (hr (0 : Fin 1)).right
  rw [hn] at h0
  convert h0 using 1
  · rfl
  · rfl
  · show mN η = Metalean.Expr.ind η 0 _ _ _
    simp only [mN]; congr 1 <;> (funext i; exact i.elim0)

/-- `trM_ctor_inv` for a constructor of one field: the field is the translation of the argument. -/
theorem trM_ctor1_inv {E : Env ζ} {B : Binds ζ} {lps : List Name} {n : Nat} {Γ : Ctx ζ lps.length 0 n}
    {Δ : MLCtx ζ lps.length n} {D : Name} {vs : List Level} {a : Lean.Expr} {t : Metalean.Expr ζ lps.length n} {ι : IndSig}
    {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {o : List Nat} (hB : B D = some (.ctor η s c o))
    (h0 : ι.nparams = 0) (h1 : (ι.ctors s c).nfields + (ι.ctors s c).nrecFields = 1)
    (h : TrM E B lps Γ Δ (mkAppN (.const D vs) (List.cons a .nil).toArray) t) :
    ∃ (l : Fin ι.nlevels → Metalean.Level lps.length) (ps : Fin ι.nparams → Metalean.Expr ζ lps.length n)
      (fds : Fin (ι.ctors s c).nfields → Metalean.Expr ζ lps.length n)
      (rs : Fin (ι.ctors s c).nrecFields → Metalean.Expr ζ lps.length n) (b : Metalean.Expr ζ lps.length n),
      t = .ctor η s c l ps fds rs ∧ TrM E B lps Γ Δ a b ∧ ∀ i, Fin.append fds rs i = b := by
  obtain ⟨bs', hl, hget, hsat⟩ := TrM.special_inv hB rfl h
  cases hsat with
  | ctorEta _ hlt => simp only [List.length_append, List.length_cons, List.length_nil] at *; omega
  | ctorSat ps fs rest fds rs hls hfs _ hperm =>
    simp only [List.length_append, List.length_ofFn, List.length_cons, List.length_nil] at hl
    match fs, rest with
    | .nil, rest => simp only [List.length_nil] at hfs; omega
    | .cons b .nil, .nil =>
      refine ⟨_, ps, fds, rs, b, Metalean.Expr.appList_nil _, hget 0 a b rfl ?_, fun i => ?_⟩
      · rw [List.append_nil, List.getElem?_append_right (by simp [h0])]; simp [h0]
      · obtain ⟨j, a', -, h2, h3⟩ := hperm i
        match j, h2 with
        | 0, h2 => cases h2; exact h3
    | .cons b .nil, .cons _ _ => simp only [List.length_cons, List.length_nil] at hl; omega
    | .cons b (.cons _ _), rest => simp only [List.length_cons] at hfs; omega

/-- **The kernel has `a + 1 ≡ Nat.succ a`**, for the constant `η`. -/
def AddFact (E : Env ζ) (ηN : Head ζ (.inductive nSig)) {kind : ConstKind} (η : Head ζ (.const kind 0)) : Prop :=
  ∀ {n : Nat} {Γ : Ctx ζ 0 0 n} (ls : Fin 0 → Metalean.Level 0) (a : Metalean.Expr ζ 0 n), E[Γ] ⊢ ok → E[Γ] ⊢ a : mN ηN →
    E[Γ] ⊢ .app (.app (.const η ls) a) (natLitM ηN 1) ≡ mS ηN a : mN ηN

/-- A function that is applied in a term that is no proof is no proof. -/
theorem pf_fun {E : Env ζ} (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ 0 0 n} {f a T : Metalean.Expr ζ 0 n} (hΓ : E[Γ] ⊢ ok)
    (he : E[Γ] ⊢ .app f a : T) (hl : pfL2 E Γ (.app f a) = false) : pfL2 E Γ f = false := by
  obtain ⟨t₁, t', hf, ha, -⟩ := he.app_inv
  obtain ⟨k, hk⟩ := hf.regular
  obtain ⟨l₁, l₂, h1, h2, -⟩ := hk.forallE_ty_inv
  refine Bool.eq_false_iff.2 fun h => Bool.false_ne_true (hl.symm.trans ?_)
  have h0 := (pfL2_ok hE _ _ _ _ hΓ hf (Defeq.forallEDF h1 h2 h2)).1 h
  rw [Metalean.Level.eval_imax] at h0
  exact (pfL2_ok hE _ _ _ _ hΓ (Defeq.app hf ha) (h2.inst_congr ha)).2 (Nat.imax_eq_zero_iff.1 h0)

/-! ## The arm -/

/-- What the arm for the successor needs: how `Nat` is bound and declared, and, if `Nat.add` is kept, its equation. -/
structure SuccOK (E : Env ζ) (P : List ConstantInfo) (B : Binds ζ) (A : AllowG ζ) (w : WCtx) : Prop where
  ex : ∃ (ηN : Head ζ (.inductive nSig)) (o₀ o₁ : List Nat) (iv : InductiveVal), B ``Nat = some (.ind ηN 0) ∧
    (E.get ηN).block = nBlock ∧ B ``Nat.zero = some (.ctor ηN 0 0 o₀) ∧ B ``Nat.succ = some (.ctor ηN 0 1 o₁) ∧
    findDecl P ``Nat = some (.inductInfo iv) ∧ WCtx.iid iv = natIndP ∧ w.declB iv true = true ∧
    ((``Nat.add, .nil) ∈ w.S → ∃ (kind : ConstKind) (η : Head ζ (.const kind 0)), B ``Nat.add = some (.const η) ∧
      A.const η (zpat Fin.elim0) ∧ AddFact E ηN η)

variable {R : Option (Rc ζ)} {E : Env ζ} {P : List ConstantInfo} {B : Binds ζ} {N : Names ζ} {A : AllowG ζ} {ρ : RParams}
  {w : WCtx} {us : Fin w.lps.length → Metalean.Level 0} {Old : Name → Prop}

/-- **`Nat.succ a` against `Nat.add a 1`.** -/
theorem succArm_snd {rec : WalkT} (W : WEnv E P B R N A w us Old) (hS : SuccOK E P B A w)
    (hr : Snd E B R ρ N A w us Old rec) : Snd E B R ρ N A w us Old (succArm w rec) := by
  intro m n₀ n Γ₀ Δ₀ τ C ls xs k h e t tb ho he ht hw
  obtain ⟨ηN, o₀, o₁, iv, hBN, hn, hB0, hB1, hiv, hid, hd, hadd⟩ := hS.ex
  unfold succArm at hw
  split at hw
  case h_2 => cases hw
  rename_i c vs a kn ta i i'
  simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hw
  obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, hmem⟩, hi⟩, hi'⟩, hw⟩ := hw
  obtain rfl := iidB_eq hi
  obtain rfl := iidB_eq hi'
  obtain ⟨kind, η, hBa, hA, hF⟩ := hadd hmem
  -- the translation is a successor
  obtain ⟨l, ps, fds, rs, b, rfl, hab, hbs⟩ := trM_ctor1_inv (a := a) hB1 rfl rfl
    (show TrM E B w.lps Γ₀ Δ₀ (mkAppN (.const ``Nat.succ vs) (List.cons a .nil).toArray) t from he)
  have hrb : rs (0 : Fin 1) = b := (Fin.append_right fds rs 0).symm.trans (hbs _)
  have hx : tm us τ (.ctor ηN 0 1 l ps fds rs) = mS ηN (tm us τ b) := by
    simp only [tm, Metalean.Expr.inst_ctor, Metalean.Expr.subst, mS]
    congr 1 <;> funext i
    · exact i.elim0
    · exact i.elim0
    · exact i.elim0
    · obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      rw [← hrb]; rfl
  have hts := ht
  obtain ⟨T, hT⟩ := ht
  have hT' := h.defeq hT
  rw [hx] at hT' ⊢
  have hbn : E[C.Γ] ⊢ tm us τ b : mN ηN := succ_typed hn hT'
  have hbt : ∃ U, E[Γ₀] ⊢ b : U := by
    obtain ⟨_, _, _, _, _, hr', -⟩ := Defeq.ctor_inv hT
    have h0 := (hr' (0 : Fin 1)).right
    exact ⟨_, by rw [← hrb]; exact h0⟩
  have hcv := hF Fin.elim0 (tm us τ b) h.wfC hbn
  -- the erasure
  have hp : pfL2 E C.Γ (.app (.app (.const η Fin.elim0) (tm us τ b)) (natLitM ηN 1)) = false :=
    Bool.eq_false_iff.2 fun h' => by
      have := (pfL2_ok W.wf _ _ _ _ h.wfC hcv.left (mN_typed hn)).1 h'
      simp at this
  obtain ⟨_, _, hg, _, -⟩ := hcv.left.app_inv
  have hp1 := pf_fun W.wf h.wfC hcv.left hp
  have hp2 := pf_fun W.wf h.wfC hg hp1
  have hlit : ErV E (genSys E ρ N A) C (natLitM ηN 1) (.app (.construct natIndP 1 .nil) (.construct natIndP 0 .nil)) := by
    have := lit_snd (ρ := ρ) (v := 1) (tb := numP 1) W h (.lit hBN hB0 hB1) hiv hd (by rw [hid]; exact isNum_numP 1)
    rw [an_numP] at this
    rwa [tm, natLitM_instL, natLitM_subst] at this
  have hc : ErV E (genSys E ρ N A) C (.const η Fin.elim0) (.const (toKername ``Nat.add)) := by
    rw [← W.names.cst hBa (zpat Fin.elim0)]
    exact ErV.const (X := genSys E ρ N A) hp2 hA
  exact ErV.conv cvIn_gen h.cover (.app hp (.app hp1 hc (hr h ho.2 hab hbt hw)) hlit) (.symm (.defeq hcv))

/-- **One node.** -/
theorem walkStepM_snd {rec : WalkT} (W : WEnv E P B R N A w us Old) (hL : LEnvOK ρ w.lenv) (hS : SuccOK E P B A w)
    (hr : Snd E B R ρ N A w us Old rec) : Snd E B R ρ N A w us Old (walkStepM w rec) := by
  intro m n₀ n Γ₀ Δ₀ τ C ls xs k h e t tb ho he ht hw
  rw [walkStepM, Bool.or_eq_true] at hw
  rcases hw with hw | hw
  · exact walkStep_snd W hL hr h ho he ht hw
  · exact succArm_snd W hS hr h ho he ht hw

/-- **The walk against a decoded term is sound.** -/
theorem walkM_snd (W : WEnv E P B R N A w us Old) (hL : LEnvOK ρ w.lenv) (hS : SuccOK E P B A w) :
    ∀ fuel : Nat, Snd E B R ρ N A w us Old (walkM w fuel)
  | 0 => fun _ _ _ _ _ _ _ hw => by cases hw
  | fuel + 1 => walkStepM_snd W hL hS (walkM_snd W hL hS fuel)

/-- The walk of a constant is sound; only a constant younger than `Nat.add` needs the premises of the arm. -/
theorem walkY_snd (W : WEnv E P B R N A w us Old) (hL : LEnvOK ρ w.lenv) {y : Bool} (hS : y = true → SuccOK E P B A w)
    (fuel : Nat) : Snd E B R ρ N A w us Old (walkY y w fuel) := by
  cases y with
  | false => exact walk_snd W hL fuel
  | true => exact walkM_snd W hL (hS rfl) fuel

end NaturalModel.E4.Gen.Mach
