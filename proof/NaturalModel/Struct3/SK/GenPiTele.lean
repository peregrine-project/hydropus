import NaturalModel.Struct3.SK.GenRecTele
import NaturalModel.Struct3.SK.GenBeta

/-!
# Realizers of a `Π` over a semantic telescope

`PiRelL Γ γ k Δ P L`: the λ□ term `L` realises the iterated `Π` over the telescope `Δ` with the
predicate `P` at its end: for `k = 0`, `P` holds of `L`; for `Δ.snoc A`, the predicate of the
prefix is "a value whose application to every realizer of `A` computes a term satisfying `P`".
This is the relation of `piLv` (Metalean's semantic `Π` over a telescope) in the assembly tower
(`relO_piLv_iff`). `piRelL_mono` (monotonicity on valuations of the telescope), `piRelL_app` (full
application to realizers of a valuation) and `piRelL_lams` (a chain of abstractions) are the
operations used by the recursor and the constructors of blocks with recursive fields of positive
arity.
-/

namespace NaturalModel.Struct3.SK

open Metalean Metalean.StructSemantics EraseProof
open NaturalModel.SetModel.Real (RParams Ev)
open NaturalModel.Struct3.SK.GP (lams substAll substAllAt substAllAt_zero substAllAt_lams appWs_eq_mkApps)

universe w

variable {ζ : Sigs} {E : Env ζ} {M : StructModel.{w}} {H : HeadSem ζ M} {ℓ : Nat}
  {ν : Param ℓ → Nat} {ρ : RParams} {S : AsmStruct M (kleene.{w} ρ)}

/-- **The relation of a `Π`-type of positive level.** -/
theorem relO_piTy_iff (A : M.Ty) {l : Nat} (hl : l ≠ 0) (B : M.Elt A → M.U l) {f : M.Obj}
    (hf : M.Mem f (M.piTy A l B)) (v : LBTerm) :
    S.RelO (M.piTy A l B) f v ↔ Val ρ v ∧ ∀ (y : M.Elt A) (vy : LBTerm), Val ρ vy →
      S.Rel A.2 y vy → CompR ρ (S.RelO ⟨l, B y⟩ (M.app f (M.enc A y))) (.app v vy) := by
  obtain ⟨g', rfl⟩ := hf
  obtain ⟨g, rfl⟩ : ∃ g, M.piElt A l B g = g' := (M.piEquiv A.2 B).symm.surjective g'
  rw [S.relO_enc]
  refine (S.rel_pi A.2 B hl _ v).trans ?_
  simp only [kleene, ModelCore.piElt, Equiv.apply_symm_apply]
  refine and_congr Iff.rfl (forall_congr' fun y => forall_congr' fun vy => forall_congr' fun _ =>
    forall_congr' fun _ => ?_)
  have e := M.app_enc A hl B g y
  simp only [ModelCore.piElt] at e
  rw [e]
  exact ⟨compR_mono ρ (fun w hw => S.relO_enc.2 hw), compR_mono ρ (fun w hw => S.relO_enc.1 hw)⟩

variable (E M H ν ρ S) in
/-- **Realizers of a `Π` over a telescope**, layer by layer from the innermost binder. -/
inductive PiRelL {n : Nat} (Γ : Ctx ζ ℓ 0 n) (γ : Fin n → M.Obj) :
    (k : Nat) → Ctx ζ ℓ n (n + k) → ((Fin k → M.Obj) → LBTerm → Prop) → LBTerm → Prop
  | nil {P : (Fin 0 → M.Obj) → LBTerm → Prop} {L : LBTerm} : P Fin.elim0 L → PiRelL Γ γ 0 .nil P L
  | snoc {k : Nat} {Δ : Ctx ζ ℓ n (n + k)} {A : Expr ζ ℓ (n + k)}
      {P : (Fin (k + 1) → M.Obj) → LBTerm → Prop} {L : LBTerm} :
      PiRelL Γ γ k Δ (fun tv w => Val ρ w ∧ ∀ x wx, Val ρ wx →
        S.RelO (M.decode (den E M H ν (Γ ++ Δ) A (Fin.append γ tv))) x wx →
        CompR ρ (P (Fin.snoc (α := fun _ => M.Obj) tv x)) (.app w wx)) L →
      PiRelL Γ γ (k + 1) (Δ.snoc A) P L

/-- A valuation extended by a member of the next entry. -/
theorem ctxVal_append_snoc {n k : Nat} {Γ : Ctx ζ ℓ 0 n} {Δ : Ctx ζ ℓ n (n + k)} {A : Expr ζ ℓ (n + k)}
    {γ : Fin n → M.Obj} {tv : Fin k → M.Obj} {x : M.Obj}
    (htv : CtxVal E M H ν (Γ ++ Δ) (Fin.append γ tv))
    (hx : M.Mem x (M.decode (den E M H ν (Γ ++ Δ) A (Fin.append γ tv)))) :
    CtxVal E M H ν (Γ ++ Δ.snoc A) (Fin.append (m := n) (n := k + 1) γ
      (Fin.snoc (α := fun _ => M.Obj) tv x)) := by
  rw [Tele.append_snoc, Fin.append_snoc]
  exact ⟨by simpa using htv, by simpa using hx⟩

theorem appChain_snoc {k : Nat} (F : M.Obj) (tv : Fin k → M.Obj) (x : M.Obj) :
    appChain F (Fin.snoc (α := fun _ => M.Obj) tv x) = M.app (appChain F tv) x := by
  change M.app (appChain F (Fin.init (Fin.snoc (α := fun _ => M.Obj) tv x)))
    (Fin.snoc (α := fun _ => M.Obj) tv x (Fin.last k)) = _
  rw [Fin.init_snoc, Fin.snoc_last]

/-- **Monotonicity** on valid valuations of the telescope. -/
theorem piRelL_mono {n : Nat} {Γ : Ctx ζ ℓ 0 n} {γ : Fin n → M.Obj} (hγ : CtxVal E M H ν Γ γ) :
    ∀ {k : Nat} {Δ : Ctx ζ ℓ n (n + k)} {P : (Fin k → M.Obj) → LBTerm → Prop} {L : LBTerm},
      PiRelL E M H ν ρ S Γ γ k Δ P L → ∀ {Q : (Fin k → M.Obj) → LBTerm → Prop},
      (∀ tv w, CtxVal E M H ν (Γ ++ Δ) (Fin.append γ tv) → P tv w → Q tv w) →
      PiRelL E M H ν ρ S Γ γ k Δ Q L := by
  intro k Δ P L hP
  induction hP with
  | nil h =>
    intro Q hQ
    exact .nil (hQ _ _ (by rw [fin_append_zero]; exact hγ) h)
  | @snoc k Δ A P L _ ih =>
    intro Q hQ
    refine .snoc (ih fun tv w htv hw => ⟨hw.1, fun x wx hvx hrx => ?_⟩)
    exact compR_mono ρ (fun r hr => hQ _ _ (ctxVal_append_snoc htv (S.relO_mem hrx)) hr)
      (hw.2 x wx hvx hrx)

/-- **The relation of a semantic `Π`-type over a telescope** (positive level). -/
theorem relO_piLv_iff (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ ℓ 0 n} {k : Nat}
    (Δ : Ctx ζ ℓ n (n + k)) (hΓΔ : E[Γ ++ Δ] ⊢ ok) (hsem : SemTele E M H ν Γ Δ) {u : Nat}
    (hu : u ≠ 0) {γ : Fin n → M.Obj} (hγ : CtxVal E M H ν Γ γ) (C : (Fin k → M.Obj) → M.U u)
    {F : M.Obj} (hF : M.Mem F (piLv E M H ν Γ Δ u γ C)) (L : LBTerm) :
    S.RelO (piLv E M H ν Γ Δ u γ C) F L ↔
      PiRelL E M H ν ρ S Γ γ k Δ (fun tv w => S.RelO ⟨u, C tv⟩ (appChain F tv) w) L := by
  induction Δ using Tele.addInduction generalizing u with
  | nil =>
    rw [piLv_nil]
    exact ⟨fun h => .nil h, fun h => by cases h; assumption⟩
  | snoc k Δ A ih =>
    obtain ⟨hsem', lA, hA, hAsem⟩ := hsem
    rw [Tele.append_snoc] at hΓΔ
    obtain ⟨hΓΔ', -⟩ : E[Γ ++ Δ] ⊢ ok ∧ True := by
      cases hΓΔ; exact ⟨by assumption, trivial⟩
    rw [piLv_snoc] at hF ⊢
    have hu' : Nat.imax ((tyLevel E (Γ ++ Δ) A).eval ν) u ≠ 0 := ModelCore.imax_ne_zero hu
    rw [ih hΓΔ' hsem' hu' _ hF]
    constructor
    · intro h
      refine .snoc (piRelL_mono hγ h fun tv w htv hw => ?_)
      have hmem := mem_appChain_piLv hE Δ hΓΔ' hsem' hF tv htv
      rw [piLv_stage hE hΓΔ' hA hAsem htv] at hw hmem
      obtain ⟨hv, h2⟩ := (relO_piTy_iff (S := S) _ hu _ hmem w).1 hw
      refine ⟨hv, fun x wx hvx hrx => ?_⟩
      obtain ⟨y, rfl, hry⟩ := hrx
      have := h2 y wx hvx hry
      rwa [← appChain_snoc] at this
    · intro h
      cases h with
      | snoc h =>
      refine piRelL_mono hγ h fun tv w htv hw => ?_
      have hmem := mem_appChain_piLv hE Δ hΓΔ' hsem' hF tv htv
      rw [piLv_stage hE hΓΔ' hA hAsem htv] at hmem ⊢
      refine (relO_piTy_iff (S := S) _ hu _ hmem w).2 ⟨hw.1, fun y vy hvy hry => ?_⟩
      have := hw.2 _ vy hvy ⟨y, rfl, hry⟩
      simpa only [appChain_snoc] using this

variable (E M H ν ρ S) in
/-- Realizers of a valuation of a telescope, entry by entry (any level parameters). -/
inductive RelTeleL {n : Nat} (Γ : Ctx ζ ℓ 0 n) (γ : Fin n → M.Obj) :
    (k : Nat) → Ctx ζ ℓ n (n + k) → (Fin k → M.Obj) → (Fin k → LBTerm) → Prop
  | nil (tv : Fin 0 → M.Obj) (ws : Fin 0 → LBTerm) : RelTeleL Γ γ 0 .nil tv ws
  | snoc {k : Nat} {Δ : Ctx ζ ℓ n (n + k)} {A : Expr ζ ℓ (n + k)} {tv : Fin (k + 1) → M.Obj}
      {ws : Fin (k + 1) → LBTerm} :
      RelTeleL Γ γ k Δ (Fin.init tv) (Fin.init ws) → Val ρ (ws (Fin.last k)) →
      S.RelO (M.decode (den E M H ν (Γ ++ Δ) A (Fin.append γ (Fin.init tv))))
        (tv (Fin.last k)) (ws (Fin.last k)) →
      RelTeleL Γ γ (k + 1) (Δ.snoc A) tv ws

theorem relTeleL_snoc {n k : Nat} {Γ : Ctx ζ ℓ 0 n} {γ : Fin n → M.Obj} {Δ : Ctx ζ ℓ n (n + k)}
    {A : Expr ζ ℓ (n + k)} {tv : Fin k → M.Obj} {ws : Fin k → LBTerm}
    (h : RelTeleL E M H ν ρ S Γ γ k Δ tv ws) {x : M.Obj} {wx : LBTerm} (hv : Val ρ wx)
    (hr : S.RelO (M.decode (den E M H ν (Γ ++ Δ) A (Fin.append γ tv))) x wx) :
    RelTeleL E M H ν ρ S Γ γ (k + 1) (Δ.snoc A) (Fin.snoc (α := fun _ => M.Obj) tv x)
      (Fin.snoc (α := fun _ => LBTerm) ws wx) := by
  refine .snoc ?_ ?_ ?_
  · rw [Fin.init_snoc, Fin.init_snoc]; exact h
  · rw [Fin.snoc_last]; exact hv
  · rw [Fin.init_snoc, Fin.snoc_last, Fin.snoc_last]; exact hr

/-- The values of a realised valuation are closed. -/
theorem relTeleL_closed {n : Nat} {Γ : Ctx ζ ℓ 0 n} {γ : Fin n → M.Obj} :
    ∀ {k : Nat} {Δ : Ctx ζ ℓ n (n + k)} {tv : Fin k → M.Obj} {ws : Fin k → LBTerm},
      RelTeleL E M H ν ρ S Γ γ k Δ tv ws → ∀ i, Val ρ (ws i) := by
  intro k Δ tv ws h
  induction h with
  | nil => intro i; exact i.elim0
  | @snoc k Δ A tv ws _ hv _ ih =>
    intro i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · exact hv
    · exact ih i

/-- **Full application** of a realizer of a `Π` over a telescope of positive length to realizers
of a valuation. -/
theorem piRelL_app {n : Nat} {Γ : Ctx ζ ℓ 0 n} {γ : Fin n → M.Obj} :
    ∀ {k : Nat} {Δ : Ctx ζ ℓ n (n + (k + 1))} {P : (Fin (k + 1) → M.Obj) → LBTerm → Prop}
      {L : LBTerm} {tv : Fin (k + 1) → M.Obj} {ws : Fin (k + 1) → LBTerm},
      PiRelL E M H ν ρ S Γ γ (k + 1) Δ P L → RelTeleL E M H ν ρ S Γ γ (k + 1) Δ tv ws →
      CompR ρ (P tv) (appWs (k + 1) ws L) := by
  intro k
  induction k with
  | zero =>
    intro Δ P L tv ws hP hR
    cases hP with
    | snoc hP' =>
    cases hR with
    | snoc hR' hv hr =>
    cases hP' with
    | nil h =>
    rw [show Fin.init tv = (Fin.elim0 : Fin 0 → M.Obj) from funext fun i => i.elim0] at hr
    have := h.2 _ _ hv hr
    rw [show (Fin.snoc (α := fun _ => M.Obj) (Fin.elim0 : Fin 0 → M.Obj) (tv (Fin.last 0))) = tv from
      funext fun i => by fin_cases i; rfl] at this
    exact this
  | succ k ih =>
    intro Δ P L tv ws hP hR
    cases hP with
    | snoc hP' =>
    cases hR with
    | snoc hR' hv hr =>
    have C := ih hP' hR'
    show CompR ρ (P tv) (.app (appWs (k + 1) (Fin.init ws) L) (ws (Fin.last (k + 1))))
    refine compR_app ρ C.1 ⟨_, hv.1.1⟩ fun wf wa hwf hwa => ?_
    obtain rfl := hv.1.2 wa hwa
    have h2 := (C.2 wf hwf).2.2 _ _ hv hr
    rwa [Fin.snoc_init_self] at h2

theorem lams_succ' : ∀ (n : Nat) (b : LBTerm), lams (n + 1) b = lams n (.lambda .anon b)
  | 0, _ => rfl
  | n + 1, b => by
    show LBTerm.lambda .anon (lams (n + 1) b) = LBTerm.lambda .anon (lams n (.lambda .anon b))
    rw [lams_succ' n b]

theorem closedn_substAllAt (d : Nat) : ∀ (n : Nat) (vs : Fin n → LBTerm),
    (∀ i, closedn 0 (vs i) = true) → ∀ {B : LBTerm}, closedn (d + n) B = true →
      closedn d (substAllAt d n vs B) = true
  | 0, _, _, _, hB => hB
  | n + 1, vs, hvs, B, hB => by
    simp only [substAllAt]
    refine closedn_substAllAt d n _ (fun i => hvs _) ?_
    exact TargetLift.closedn_csubst (hvs 0) B (d + n) (d + n) (by simpa [Nat.add_assoc] using hB) le_rfl

theorem csubst_substAllAt_one {wx : LBTerm} (hwx : closedn 0 wx = true) :
    ∀ (n : Nat) (ws : Fin n → LBTerm), (∀ i, closedn 0 (ws i) = true) → ∀ B : LBTerm,
      csubst wx 0 (substAllAt 1 n ws B) = substAll (n + 1) (Fin.snoc (α := fun _ => LBTerm) ws wx) B
  | 0, ws, _, B => by
    simp only [substAllAt, substAll]
    rfl
  | n + 1, ws, hws, B => by
    simp only [substAllAt]
    rw [csubst_substAllAt_one hwx n _ (fun i => hws _)]
    conv_rhs => rw [substAll]
    have e0 : (Fin.snoc (α := fun _ => LBTerm) ws wx : Fin (n + 1 + 1) → LBTerm) 0 = ws 0 := by
      simp [Fin.snoc]
    have e1 : (fun i : Fin (n + 1) => (Fin.snoc (α := fun _ => LBTerm) ws wx : Fin (n + 1 + 1) → LBTerm)
        i.succ) = Fin.snoc (α := fun _ => LBTerm) (fun i : Fin n => ws i.succ) wx := by
      funext i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_last]
      · rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
    rw [e0, e1, Nat.add_comm 1 n]

/-- **A chain of abstractions realises a `Π` over a telescope** when its body, with realizers of
a valuation substituted, computes the predicate. -/
theorem piRelL_lams {n : Nat} {Γ : Ctx ζ ℓ 0 n} {γ : Fin n → M.Obj} {k : Nat}
    (Δ : Ctx ζ ℓ n (n + k)) (hk : 0 < k) :
    ∀ {P : (Fin k → M.Obj) → LBTerm → Prop} {B : LBTerm}, closedn k B = true →
      (∀ tv ws, RelTeleL E M H ν ρ S Γ γ k Δ tv ws → CompR ρ (P tv) (substAll k ws B)) →
      PiRelL E M H ν ρ S Γ γ k Δ P (lams k B) := by
  induction Δ using Tele.addInduction with
  | nil => exact absurd hk (lt_irrefl 0)
  | snoc k Δ A ih =>
    intro P B hB hP
    rw [lams_succ']
    refine .snoc ?_
    -- the predicate of the prefix at the substituted abstraction
    have core : ∀ tv ws, RelTeleL E M H ν ρ S Γ γ k Δ tv ws →
        Val ρ (.lambda .anon (substAllAt 1 k ws B)) ∧ ∀ x wx, Val ρ wx →
          S.RelO (M.decode (den E M H ν (Γ ++ Δ) A (Fin.append γ tv))) x wx →
          CompR ρ (P (Fin.snoc (α := fun _ => M.Obj) tv x))
            (.app (.lambda .anon (substAllAt 1 k ws B)) wx) := by
      intro tv ws hR
      have hws := fun i => (relTeleL_closed hR i).2
      have hV : Val ρ (.lambda .anon (substAllAt 1 k ws B)) := by
        have hc : closedn 0 (.lambda .anon (substAllAt 1 k ws B)) = true := by
          simp only [closedn]
          exact closedn_substAllAt 1 k ws hws (by rw [Nat.add_comm]; exact hB)
        exact ⟨⟨.atom rfl, fun w hw => NaturalModel.SetModel.Real.Ev.det hw (.atom rfl)⟩, hc⟩
      refine ⟨hV, fun x wx hvx hrx => ?_⟩
      have C := hP _ _ (relTeleL_snoc hR hvx hrx)
      rw [← csubst_substAllAt_one hvx.2 k ws hws B] at C
      exact compR_fwd (fun r hr => NaturalModel.SetModel.Real.Ev.beta (.atom rfl) hvx.1.1 hr) C
    rcases Nat.eq_zero_or_pos k with rfl | hk'
    · obtain rfl := ctx_zero Δ
      have := core Fin.elim0 Fin.elim0 (.nil _ _)
      simp only [substAllAt, lams] at this ⊢
      exact .nil this
    · refine ih hk' (by simpa only [closedn] using hB) fun tv ws hR => ?_
      rw [← substAllAt_zero, show LBTerm.lambda .anon B = lams 1 B from rfl, substAllAt_lams 0 1,
        Nat.zero_add]
      exact compR_val ρ (core tv ws hR).1 (core tv ws hR)

/-- **A valuation realised entry by entry is a valuation.** -/
theorem ctxVal_of_relTeleL {n : Nat} {Γ : Ctx ζ ℓ 0 n} {γ : Fin n → M.Obj}
    (hγ : CtxVal E M H ν Γ γ) {k : Nat} {Δ : Ctx ζ ℓ n (n + k)} {tv : Fin k → M.Obj}
    {ws : Fin k → LBTerm} (hR : RelTeleL E M H ν ρ S Γ γ k Δ tv ws) :
    CtxVal E M H ν (Γ ++ Δ) (Fin.append γ tv) := by
  induction hR with
  | nil tv ws => rw [fin_append_zero]; exact hγ
  | @snoc k Δ A tv ws _ _ hr ih =>
    rw [fin_append_init_snoc]
    refine ⟨by rw [Fin.init_snoc]; exact ih, ?_⟩
    change M.Mem (Fin.snoc (α := fun _ => M.Obj) (Fin.append γ (Fin.init tv)) (tv (Fin.last k))
      (Fin.last _)) (M.decode (den E M H ν (Γ ++ Δ) A (Fin.init (Fin.snoc (α := fun _ => M.Obj)
        (Fin.append γ (Fin.init tv)) (tv (Fin.last k))))))
    rw [Fin.init_snoc, Fin.snoc_last (α := fun _ => M.Obj)]
    exact S.relO_mem hr

/-- **Application at any arity** of a realizer that is a value. -/
theorem piRelL_app' {n : Nat} {Γ : Ctx ζ ℓ 0 n} {γ : Fin n → M.Obj} {k : Nat}
    {Δ : Ctx ζ ℓ n (n + k)} {P : (Fin k → M.Obj) → LBTerm → Prop} {L : LBTerm}
    (hP : PiRelL E M H ν ρ S Γ γ k Δ P L) (hL : Val ρ L) {tv : Fin k → M.Obj} {ws : Fin k → LBTerm}
    (hR : RelTeleL E M H ν ρ S Γ γ k Δ tv ws) : CompR ρ (P tv) (mkApps L (List.ofFn ws)) := by
  cases k with
  | zero =>
    cases hP with
    | nil h =>
    obtain rfl : tv = Fin.elim0 := funext fun i => i.elim0
    simp only [List.ofFn_zero, mkApps]
    exact compR_val ρ hL h
  | succ k =>
    rw [← appWs_eq_mkApps]
    exact piRelL_app hP hR

/-- **An abstraction chain realises a semantic `Π`-type over a telescope** (any length; for
length `0` the chain is its body, a computation). -/
theorem compR_piLv_lams (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ ℓ 0 n} {k : Nat}
    (Δ : Ctx ζ ℓ n (n + k)) (hΓΔ : E[Γ ++ Δ] ⊢ ok) (hsem : SemTele E M H ν Γ Δ) {u : Nat}
    (hu : u ≠ 0) {γ : Fin n → M.Obj} (hγ : CtxVal E M H ν Γ γ) (C : (Fin k → M.Obj) → M.U u)
    {G : M.Obj} (hG : M.Mem G (piLv E M H ν Γ Δ u γ C)) {B : LBTerm} (hB : closedn k B = true)
    (h : ∀ tv ws, RelTeleL E M H ν ρ S Γ γ k Δ tv ws →
      CompR ρ (S.RelO ⟨u, C tv⟩ (appChain G tv)) (substAll k ws B)) :
    CompR ρ (S.RelO (piLv E M H ν Γ Δ u γ C) G) (lams k B) := by
  cases k with
  | zero =>
    obtain rfl := ctx_zero Δ
    exact h Fin.elim0 Fin.elim0 (.nil _ _)
  | succ k =>
    have hV : Val ρ (lams (k + 1) B) := by
      have hc : closedn 0 (lams (k + 1) B) = true :=
        NaturalModel.Struct3.SK.GP.closedn_lamsJ (k + 1) 0 (by simpa using hB)
      exact ⟨⟨.atom rfl, fun w hw => NaturalModel.SetModel.Real.Ev.det hw (.atom rfl)⟩, hc⟩
    refine compR_val ρ hV ((relO_piLv_iff hE Δ hΓΔ hsem hu hγ C hG _).2 ?_)
    exact piRelL_lams Δ (Nat.succ_pos _) hB h

end NaturalModel.Struct3.SK
