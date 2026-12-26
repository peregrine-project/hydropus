import NaturalModel.Struct3.EntryBool

open Metalean.OldSet

set_option autoImplicit false

/-!
# `hfo` for values of generic blocks

`vdecide_entry3` and `vdecide_entryE` need `hfo`: a value of the program's type realised by
the λ□ value of the erasure `erS` is the denotation of the expected value. For `B` this is
`SK.BSK.hfo_BK` and `hfo_BKF`. This file gives it for values of blocks of the list `L` (`GBlk`):

* `hfo_of_uniq`: if the realised values of a type at `v` are unique and the erasure `erS` of a
  closed term `ttrue` of that type evaluates to `v`, then every value realised by `v` is `⟦ttrue⟧`
  (the fundamental theorem over an `Asm` environment).
* `tree_eq_G`, `relO_uniq_G`: uniqueness at `construct iid (fl s c) []` for a constructor `c`
  without fields and recursive fields, with `fl` injective on `s`. The relation of the tree code is
  `RGtX` (`rel_codeKK`, `wL_iff`), and `RGtX` at that value fixes the root constructor.
* `tree_uniq_D`, `relO_uniq_T`, `relO_uniq_TI`: for a block without ordinary fields whose
  recursive fields have arity `0`, realised trees are unique (induction on trees), hence realised
  values; `relO_uniq_TI` handles a block declared at a signature equal to its `genSigX`.
* `decode_last`: the type former of a block added last to an `Asm` prefix decodes to its tree code.
* `entryCheckE`, `vdecide_entryE`: the run check with arbitrary λ□ values.

A block with ordinary fields needs uniqueness at the field types as well.
-/

namespace NaturalModel.Struct3.Multi

open Metalean Metalean.StructSemantics EraseProof
open NaturalModel.SetModel.Real (RParams ErParams Final Ev)
open NaturalModel.Struct3 (erS erSS pfL pfL2 pfL_ok erS_eq_erSS2 InFrag Uses real_fundamentalX
  canonPf canonPf_ok erS_agree)
open NaturalModel.Struct3.BlockKB (MR SR)
open NaturalModel.Struct3.SK
open NaturalModel.Struct3.SK.GP

universe u

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)
variable {ρ : RParams}

theorem mkApps_eq_ctor0 {f : LBTerm} {as : List LBTerm} {i : InductiveId} {c : Nat}
    (h : mkApps f as = .construct i c List.nil) : as = [] ∧ f = .construct i c List.nil := by
  induction as generalizing f with
  | nil => exact ⟨rfl, h⟩
  | cons a as ih => obtain ⟨rfl, h'⟩ := ih h; cases h'

/-- **Two trees related by `RGtX` to the λ□ value of a field-free constructor are equal.** -/
theorem tree_eq_G (b : GBlk ρ) {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ (MR hm hi ρ)}
    {I : Inductive ζ b.sig} {us : Fin b.nl → ℕ} {pv : Fin b.np → (MR hm hi ρ).Obj} {s : Fin b.ns}
    {iv : Fin (b.ni s) → (MR hm hi ρ).Obj} {c : Fin (b.Ns s)}
    (hk : b.k (b.fl s c) = 0) (hj : b.j (b.fl s c) = 0)
    (hinj : ∀ c', b.fl s c' = b.fl s c → c' = c)
    (t₁ t₂ : Block.Tree E (MR hm hi ρ) H I us pv ⟨s, iv⟩)
    (h₁ : RGb hm hi b t₁ (.construct b.iid (b.fl s c) List.nil))
    (h₂ : RGb hm hi b t₂ (.construct b.iid (b.fl s c) List.nil)) : t₁ = t₂ := by
  cases t₁ with
  | sup x a₁ ch₁ =>
  cases t₂ with
  | sup _ a₂ ch₂ =>
  obtain ⟨c₁, fv₁, hp₁⟩ := a₁
  obtain ⟨c₂, fv₂, hp₂⟩ := a₂
  obtain ⟨-, ws₁, rs₁, hv₁, -⟩ := h₁
  obtain ⟨-, ws₂, rs₂, hv₂, -⟩ := h₂
  obtain ⟨-, e₁⟩ := mkApps_eq_ctor0 hv₁.symm
  obtain ⟨-, e₂⟩ := mkApps_eq_ctor0 hv₂.symm
  simp only [LBTerm.construct.injEq, true_and, and_true] at e₁ e₂
  have hc₁ : c₁ = c := hinj c₁ (Fin.ext e₁)
  have hc₂ : c₂ = c := hinj c₂ (Fin.ext e₂)
  subst c₁ c₂
  obtain rfl : fv₁ = fv₂ := funext fun i =>
    absurd (show i.val < b.k (b.fl s c) from i.isLt) (by rw [hk]; exact Nat.not_lt_zero _)
  congr 1
  funext p
  exact absurd (show p.1.val < b.j (b.fl s c) from p.1.isLt) (by rw [hj]; exact Nat.not_lt_zero _)

/-- **Realised values of a field-free constructor are unique**: two values of the tree code of a
block of `L` at sort `s` that are realised by `construct iid (fl s c) []` are equal. -/
theorem relO_uniq_G {L : List (GBlk ρ)} (hL : LOK L) {b : GBlk ρ} (hb : b ∈ L) {E : Env b.ζ}
    {H : HeadSem b.ζ (MR hm hi ρ)} {us : Fin b.nl → ℕ} {pv : Fin b.np → (MR hm hi ρ).Obj}
    {s : Fin b.ns} {iv : Fin (b.ni s) → (MR hm hi ρ).Obj} {lev : ℕ}
    (hs : (SmL hm hi L).Small lev (Block.Tree E (MR hm hi ρ) H b.I us pv ⟨s, iv⟩))
    {c : Fin (b.Ns s)} (hk : b.k (b.fl s c) = 0) (hj : b.j (b.fl s c) = 0)
    (hinj : ∀ c', b.fl s c' = b.fl s c → c' = c) {o₁ o₂ : (MR hm hi ρ).Obj}
    (h₁ : (SR hm hi ρ).RelO ⟨lev + 1, (SmL hm hi L).codeK hs⟩ o₁ (.construct b.iid (b.fl s c) List.nil))
    (h₂ : (SR hm hi ρ).RelO ⟨lev + 1, (SmL hm hi L).codeK hs⟩ o₂ (.construct b.iid (b.fl s c) List.nil)) :
    o₁ = o₂ := by
  obtain ⟨z₁, rfl, r₁⟩ := h₁
  obtain ⟨z₂, rfl, r₂⟩ := h₂
  have g₁ := (wL_iff hm hi hL hb _ _).1 ((rel_codeKK hm hi _ _ (WL hm hi L) hs z₁ _).1 r₁)
  have g₂ := (wL_iff hm hi hL hb _ _).1 ((rel_codeKK hm hi _ _ (WL hm hi L) hs z₂ _).1 r₂)
  rw [((SmL hm hi L).codeKEquiv hs).injective (tree_eq_G hm hi b hk hj hinj _ _ g₁ g₂)]

/-- **`hfo` from uniqueness**: if the values of `tB` realised by `v` are unique and the
erasure `erS` of `ttrue : tB` evaluates to `v`, every value realised by `v` is `⟦ttrue⟧`. -/
theorem hfo_of_uniq {L : List (GBlk ρ)} (hL : LOK L) (hB : BEnv ρ) {ζ : Sigs} {E : Env ζ}
    {H : HeadSem ζ (MR hm hi ρ)} {Ep : ErParams ζ} (hA : Asm hm hi L E H Ep)
    (A : NaturalModel.Struct3.Allow ζ) {tB ttrue : Expr ζ 0 0} (hty : E[.nil] ⊢ ttrue : tB)
    (hfr : InFrag ttrue) (hu : Uses (canonPf E) A Ctx.nil ttrue) {v : LBTerm}
    (hev : Ev ρ (erSS Ep (pfL2 E) Ctx.nil ttrue) v)
    (huniq : ∀ o₁ o₂, (SR hm hi ρ).RelO ((MR hm hi ρ).decode
        (den E (MR hm hi ρ) H ν0 Ctx.nil tB Fin.elim0)) o₁ v →
      (SR hm hi ρ).RelO ((MR hm hi ρ).decode (den E (MR hm hi ρ) H ν0 Ctx.nil tB Fin.elim0)) o₂ v →
      o₁ = o₂) :
    ∀ o, (SR hm hi ρ).RelO ((MR hm hi ρ).decode (den E (MR hm hi ρ) H ν0 Ctx.nil tB Fin.elim0))
      o v → o = den E (MR hm hi ρ) H ν0 Ctx.nil ttrue Fin.elim0 := by
  intro o ho
  have h := hA.inv hm hi hL hB
  have OC := openCasesX_asm hm hi hL hB hA A
  have HS := headSound_of_ok h.1 (h.2.1.ok h.1) ν0
  have hev' : Ev ρ (erS Ep (canonPf E) Ctx.nil ttrue) v := by
    rw [← erS_agree h.1 (pfL_ok h.1) (canonPf_ok h.1) Ep ttrue .nil hty hfr,
      erS_eq_erSS2 h.1 Ep hty hfr]
    exact hev
  exact huniq _ _ ho ((((real_fundamentalX h.1 HS (canonPf_ok h.1) h.2.2.1 OC hty) .nil).1 hu
    Fin.elim0 List.nil rfl).2 _ hev').2

/-! ## Blocks without ordinary fields: realised trees are unique -/

section dataFree

variable {nl np N : Nat} {j : Fin N → Nat}
  {iid : InductiveId} [hρ : GEnvC ρ iid N (fun c => (fun _ => 0) c + j c)]
  {ns : Nat} {Ns : Fin ns → Nat} {ni : Fin ns → Nat} {fl : (s : Fin ns) → Fin (Ns s) → Fin N}
  {tg : (c : Fin N) → Fin (j c) → Fin ns}

theorem piRelL_zero {ζ : Sigs} {ℓ : Nat} {E : Env ζ} {M : StructModel.{u}} {H : HeadSem ζ M}
    {ν : Param ℓ → Nat} {S : AsmStruct M (kleene.{u} ρ)} {n : Nat} {Γ : Ctx ζ ℓ 0 n}
    {γ : Fin n → M.Obj} {Δ : Ctx ζ ℓ n (n + 0)} {P : (Fin 0 → M.Obj) → LBTerm → Prop} {L : LBTerm}
    (h : PiRelL E M H ν ρ S Γ γ 0 Δ P L) : P Fin.elim0 L := by
  cases h; assumption

/-- **Trees of a block without ordinary fields and with recursive fields of arity `0` are
determined by a realiser**, when the flat numbering is injective on each sort. -/
theorem tree_uniq_D {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ (MR hm hi ρ)}
    {I : Inductive ζ (genSigX nl np ns Ns ni N fl (fun _ => 0) j (fun _ _ => 0) tg)}
    {us : Fin nl → ℕ} {pv : Fin np → (MR hm hi ρ).Obj}
    (hinj : ∀ s c c', fl s c = fl s c' → c = c') :
    ∀ {x : IdxSet (MR hm hi ρ) (genSigX nl np ns Ns ni N fl (fun _ => 0) j (fun _ _ => 0) tg)}
      (t₁ t₂ : Block.Tree E (MR hm hi ρ) H I us pv x) {v : LBTerm},
      RGtX hm hi (iid := iid) t₁ v → RGtX hm hi (iid := iid) t₂ v → t₁ = t₂ := by
  intro x t₁
  induction t₁ with
  | sup x a₁ ch₁ ih =>
  intro t₂ v h₁ h₂
  cases t₂ with
  | sup _ a₂ ch₂ =>
  obtain ⟨c₁, fv₁, hp₁⟩ := a₁
  obtain ⟨c₂, fv₂, hp₂⟩ := a₂
  obtain ⟨-, ws₁, rs₁, hv₁, -, hr₁⟩ := h₁
  obtain ⟨-, ws₂, rs₂, hv₂, -, hr₂⟩ := h₂
  obtain ⟨-, hc, hargs⟩ := EraseProof.Test.LBEval.mkApps_construct_inj (hv₁.symm.trans hv₂)
  have hc' : c₁ = c₂ := hinj _ _ _ (Fin.ext hc)
  subst hc'
  have hw : ∀ w : Fin 0 → LBTerm, List.ofFn w = [] := fun _ => rfl
  have hrs : rs₁ = rs₂ := List.ofFn_injective (by
    have := hargs
    rw [hw ws₁, hw ws₂, List.nil_append, List.nil_append] at this
    exact this)
  subst hrs
  obtain rfl : fv₁ = fv₂ := funext fun i => i.elim0
  congr 1
  funext p
  obtain ⟨f, tv, hf⟩ := p
  obtain rfl : tv = Fin.elim0 := funext fun i => i.elim0
  have q₁ := piRelL_zero (hr₁ f).2
  have q₂ := piRelL_zero (hr₂ f).2
  exact ih _ _ (q₁ hf) (q₂ hf)

end dataFree

/-- **Realised values are unique when realised trees are**: the step from tree uniqueness
(`tree_eq_G`, `tree_uniq_D`) to values of the tree code of a block of `L`. -/
theorem relO_uniq_T {L : List (GBlk ρ)} (hL : LOK L) {b : GBlk ρ} (hb : b ∈ L) {E : Env b.ζ}
    {H : HeadSem b.ζ (MR hm hi ρ)} {us : Fin b.nl → ℕ} {pv : Fin b.np → (MR hm hi ρ).Obj}
    {x : IdxSet (MR hm hi ρ) b.sig} {lev : ℕ}
    (hs : (SmL hm hi L).Small lev (Block.Tree E (MR hm hi ρ) H b.I us pv x)) {v : LBTerm}
    (huniq : ∀ t₁ t₂ : Block.Tree E (MR hm hi ρ) H b.I us pv x,
      RGb hm hi b t₁ v → RGb hm hi b t₂ v → t₁ = t₂) {o₁ o₂ : (MR hm hi ρ).Obj}
    (h₁ : (SR hm hi ρ).RelO ⟨lev + 1, (SmL hm hi L).codeK hs⟩ o₁ v)
    (h₂ : (SR hm hi ρ).RelO ⟨lev + 1, (SmL hm hi L).codeK hs⟩ o₂ v) : o₁ = o₂ := by
  obtain ⟨z₁, rfl, r₁⟩ := h₁
  obtain ⟨z₂, rfl, r₂⟩ := h₂
  have g₁ := (wL_iff hm hi hL hb _ _).1 ((rel_codeKK hm hi _ _ (WL hm hi L) hs z₁ _).1 r₁)
  have g₂ := (wL_iff hm hi hL hb _ _).1 ((rel_codeKK hm hi _ _ (WL hm hi L) hs z₂ _).1 r₂)
  rw [((SmL hm hi L).codeKEquiv hs).injective (huniq _ _ g₁ g₂)]

/-- **`relO_uniq_T` for a block declared at a signature equal to the block's** (`Asm.snocG`'s
`e : ι = b.sig`, `castI e I = b.I`): tree uniqueness is asked of `b.I`. -/
theorem relO_uniq_TI {L : List (GBlk ρ)} (hL : LOK L) {b : GBlk ρ} (hb : b ∈ L) {E : Env b.ζ}
    {H : HeadSem b.ζ (MR hm hi ρ)} {ι : IndSig} (e : ι = b.sig) (I : Inductive b.ζ ι)
    (hIb : castI e I = b.I) {us : Fin ι.nlevels → ℕ} {pv : Fin ι.nparams → (MR hm hi ρ).Obj}
    {x : IdxSet (MR hm hi ρ) ι} {lev : ℕ}
    (hs : (SmL hm hi L).Small lev (Block.Tree E (MR hm hi ρ) H I us pv x)) {v : LBTerm}
    (huniq : ∀ us pv x (t₁ t₂ : Block.Tree E (MR hm hi ρ) H b.I us pv x),
      RGb hm hi b t₁ v → RGb hm hi b t₂ v → t₁ = t₂) {o₁ o₂ : (MR hm hi ρ).Obj}
    (h₁ : (SR hm hi ρ).RelO ⟨lev + 1, (SmL hm hi L).codeK hs⟩ o₁ v)
    (h₂ : (SR hm hi ρ).RelO ⟨lev + 1, (SmL hm hi L).codeK hs⟩ o₂ v) : o₁ = o₂ := by
  subst e
  change I = b.I at hIb
  subst hIb
  exact relO_uniq_T hm hi hL hb hs (huniq us pv x) h₁ h₂

/-- **The type former of a block added last decodes to the code of its trees**: for a block `I`
declared after an `Asm` prefix with the head values of `IndL L`, at levels where its sort is
`lev + 1`. This is the per-environment step that `relO_uniq_G`, `relO_uniq_T` and `relO_uniq_TI`
take as input. -/
theorem decode_last {L : List (GBlk ρ)} (hL : LOK L) (hB : BEnv ρ) {ζ₀ : Sigs} {E₀ : Env ζ₀}
    {H₀ : HeadSem ζ₀ (MR hm hi ρ)} {Ep₀ : ErParams ζ₀} (a₀ : Asm hm hi L E₀ H₀ Ep₀) {ι : IndSig}
    (I : Inductive ζ₀ ι) (hI : InductiveWF E₀ I) {n : Nat}
    {Γ : Ctx (ζ₀.snoc (.inductive ι)) 0 0 n} {γ : Fin n → (MR hm hi ρ).Obj} {s : Fin ι.nsorts}
    {ls : Fin ι.nlevels → Level 0} {ps : Fin ι.nparams → Expr (ζ₀.snoc (.inductive ι)) 0 n}
    {is : Fin (ι.nindices s) → Expr (ζ₀.snoc (.inductive ι)) 0 n} {lev : ℕ}
    (hlev : I.level.eval (fun i => (ls i).eval ν0) = lev + 1) :
    ∃ hs : (SmL hm hi L).Small lev (Block.Tree E₀ (MR hm hi ρ) H₀ I (fun i => (ls i).eval ν0)
        (fun p => den (E₀.snoc (.inductive I)) (MR hm hi ρ) (H₀.snoc ((IndL hm hi L).sem E₀ H₀ I))
          ν0 Γ (ps p) γ)
        ⟨s, fun i => den (E₀.snoc (.inductive I)) (MR hm hi ρ)
          (H₀.snoc ((IndL hm hi L).sem E₀ H₀ I)) ν0 Γ (is i) γ⟩),
      (MR hm hi ρ).decode (den (E₀.snoc (.inductive I)) (MR hm hi ρ)
        (H₀.snoc ((IndL hm hi L).sem E₀ H₀ I)) ν0 Γ (.ind Head.here s ls ps is) γ) =
        ⟨lev + 1, (SmL hm hi L).codeK hs⟩ := by
  have h₀ := a₀.inv hm hi hL hB
  have hs := fun x => SK.small_tree_of_wf (SmL hm hi L) h₀.1 hI
    (headSound_of_ok h₀.1 (h₀.2.1.ok h₀.1) _) hlev
    (fun p => den (E₀.snoc (.inductive I)) (MR hm hi ρ) (H₀.snoc ((IndL hm hi L).sem E₀ H₀ I))
      ν0 Γ (ps p) γ) x
  refine ⟨hs _, ?_⟩
  rw [den_ind]
  show (MR hm hi ρ).decode (SK.Block.indVal E₀ (MR hm hi ρ) H₀ I _ _ (SmL hm hi L) s _) = _
  unfold SK.Block.indVal
  split
  · next h0 => rw [hlev] at h0; cases h0
  · next k hk =>
    rw [hlev] at hk
    obtain rfl : k = lev := by omega
    rw [dite_eq_left (hs _), (MR hm hi ρ).decode_tyVal]

/-! ## The entry check for first-order values -/

open NaturalModel.Struct3.EmitTLP (lbEqB lbEqB_sound)
open NaturalModel.Struct3.EntryCheck (routeProg routeProg_entry)

/-- `o = some v`, decided by `lbEqB`. -/
def optEqB : Option LBTerm → LBTerm → Bool
  | some t, v => lbEqB t v
  | none, _ => false

theorem optEqB_sound {o : Option LBTerm} {v : LBTerm} (h : optEqB o v = true) : o = some v := by
  match o, h with
  | some t, h => rw [lbEqB_sound h]

/-- **The run check with arbitrary λ□ values**: the emitted program evaluates to `vE` in its
declarations and the erasure `s` to `vS` in the declarations `lenvS`. `entryCheckD` is the case of nullary
constructors, with an α branch in addition. -/
def entryCheckE (n : Nat) (view : Erasure.EnvView) (cfg : Erasure.ErasureConfig) (e : Lean.Expr)
    (lenvS : GlobalDeclarations) (s vE vS : LBTerm) : Bool :=
  match routeProg view cfg e with
  | some (lenvE, tb) => optEqB (NaturalModel.LBEvalFuel.lbEvalEnv n lenvE tb) vE &&
      optEqB (NaturalModel.LBEvalFuel.lbEvalEnv n lenvS s) vS
  | none => false

/-- **The meta-theorem for every program the shipped erasure emits, with any first-order value**:
the run of the eraser, the run of the emitted program to `vE` and the run of the erasure `s` to
`vS` are one Boolean check; `hfo` is about `vS`. -/
theorem vdecide_entryE {L : List (GBlk ρ)} (hL : LOK L) (hB : BEnv ρ) {ζ : Sigs} {E : Env ζ}
    {H : HeadSem ζ (MR hm hi ρ)} {Ep : ErParams ζ} (hA : Asm hm hi L E H Ep)
    (A : NaturalModel.Struct3.Allow ζ) {view : Erasure.EnvView} {cfg : Erasure.ErasureConfig}
    {e : Lean.Expr} {t tB ttrue : Expr ζ 0 0} (hty : E[.nil] ⊢ t : tB) (hfr : InFrag t)
    (hu : Uses (pfL E) A Ctx.nil t) {vE vS : LBTerm}
    (hfo : ∀ o, (SR hm hi ρ).RelO ((MR hm hi ρ).decode (den E (MR hm hi ρ) H ν0 Ctx.nil tB Fin.elim0))
      o vS → o = den E (MR hm hi ρ) H ν0 Ctx.nil ttrue Fin.elim0) (n : Nat)
    (hchk : entryCheckE n view cfg e ρ.lenv (erSS Ep (pfL2 E) Ctx.nil t) vE vS = true) :
    (∃ lenvE tb inl, Erasure.eraseEntry view cfg e = pure (.untyped lenvE (some tb), inl) ∧
      LBEval ρ.fl lenvE tb vE) ∧
    den E (MR hm hi ρ) H ν0 Ctx.nil t Fin.elim0 = den E (MR hm hi ρ) H ν0 Ctx.nil ttrue Fin.elim0 := by
  unfold entryCheckE at hchk
  split at hchk
  · rename_i lenvE tb hr
    simp only [Bool.and_eq_true] at hchk
    obtain ⟨hv, hw⟩ := hchk
    obtain ⟨inl, hrun⟩ := routeProg_entry hr
    refine ⟨⟨lenvE, tb, inl, hrun, ?_⟩, ?_⟩
    · rw [hB.fl]
      exact NaturalModel.LBEvalFuel.lbEvalEnv_sound (optEqB_sound hv)
    · have h := hA.inv hm hi hL hB
      have hw' : Ev ρ (erS Ep (pfL E) Ctx.nil t) vS := by
        rw [erS_eq_erSS2 h.1 Ep hty hfr]
        show LBEval ρ.fl ρ.lenv _ _
        rw [hB.fl]
        exact NaturalModel.LBEvalFuel.lbEvalEnv_sound (optEqB_sound hw)
      exact vdecide_asm hm hi hL hB hA A (pfL_ok h.1) hty hfr hu hfo hw'
  · simp at hchk

end NaturalModel.Struct3.Multi
