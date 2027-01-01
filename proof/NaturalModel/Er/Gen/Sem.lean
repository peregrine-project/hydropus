import NaturalModel.Er.Gen.Rel
import NaturalModel.Er.RSub
import NaturalModel.Er.FundEr
import NaturalModel.Struct3.SK.GenPiTele

/-!
# Semantics of the contexts of the general erasure relation

* `ApL k Q A y t`: the term `t`, applied to `k` realizers along the `Π`-codes of `A`, satisfies `Q` of
  the arguments, the code, the value and the term that are reached. `apL_tele` gives it from a
  telescope, `apL_use` uses it at a typed application. The codes of `Π`-types of positive level are
  injective (`StructModel.pi_inj`), so the statement does not mention a syntactic type; for this
  reason weakening needs no lemma.
* `CxWF`: a typed context of a node; `RSubG C γ w`: the terms `w` realise the scope of `C` at the
  valuation `γ`: an unmarked variable is realised at its type, a marked one is realised at calls with
  smaller arguments.
* `HeadLaws`: what the relation needs of the constants, constructors and case splits of a program.
* `SysOK`: correctness of the oracles.
-/

set_option autoImplicit false

namespace NaturalModel.E4.Gen

open Metalean Metalean.StructSemantics EraseProof
open NaturalModel.SetModel.Real (RParams Ev)
open NaturalModel.Struct3 NaturalModel.E4
open NaturalModel.Struct3.SK (RelTeleL relTeleL_snoc appChain_snoc)

universe u

variable {ζ : Sigs} {E : Env ζ} {M : StructModel.{u}} {H : HeadSem ζ M} {ρ : RParams}
  (S : AsmStruct M (kleene.{u} ρ))

/-! ## Application along `Π`-codes -/

/-- `t` applied to `k` realizers along the `Π`-codes of `A`. -/
def ApL : (k : Nat) → (List M.Obj → M.Ty → M.Obj → LBTerm → Prop) → M.Ty → M.Obj → LBTerm → Prop
  | 0, Q, A, y, t => Q List.nil A y t
  | k + 1, Q, A, y, t => ∀ (A₁ : M.Ty) (l : Nat) (B : M.Elt A₁ → M.U l), l ≠ 0 → A = M.piTy A₁ l B →
      ∀ (x : M.Elt A₁) (vx : LBTerm), Val ρ vx → S.Rel A₁.2 x vx →
        ApL k (fun xs => Q (M.enc A₁ x :: xs)) ⟨l, B x⟩ (M.app y (M.enc A₁ x)) (.app t vx)

variable {S}

/-- One more argument at the end. -/
theorem apL_succ : ∀ {k : Nat} {Q : List M.Obj → M.Ty → M.Obj → LBTerm → Prop} {A : M.Ty} {y : M.Obj}
    {t : LBTerm}, ApL S (k + 1) Q A y t ↔
      ApL S k (fun xs A y t => ∀ (A₁ : M.Ty) (l : Nat) (B : M.Elt A₁ → M.U l), l ≠ 0 →
        A = M.piTy A₁ l B → ∀ (x : M.Elt A₁) (vx : LBTerm), Val ρ vx → S.Rel A₁.2 x vx →
          Q (xs ++ [M.enc A₁ x]) ⟨l, B x⟩ (M.app y (M.enc A₁ x)) (.app t vx)) A y t
  | 0, _, _, _, _ => Iff.rfl
  | k + 1, Q, A, y, t => by
    rw [ApL]
    conv_rhs => rw [ApL]
    refine forall_congr' fun A₁ => forall_congr' fun l => forall_congr' fun B =>
      forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun x => forall_congr' fun vx =>
        forall_congr' fun _ => forall_congr' fun _ => ?_
    exact apL_succ

theorem mkApps_concat (t : LBTerm) (as : List LBTerm) (a : LBTerm) :
    mkApps t (as ++ [a]) = .app (mkApps t as) a := by
  induction as generalizing t with
  | nil => rfl
  | cons b as ih => exact ih _

theorem ofFn_snoc' {α : Type*} {k : Nat} (f : Fin k → α) (x : α) :
    List.ofFn (Fin.snoc (α := fun _ => α) f x) = List.ofFn f ++ [x] := by
  rw [List.ofFn_succ_last]
  simp

/-- `Π`-codes of positive level are injective. -/
theorem piTy_inj {A₁ A₂ : M.Ty} {l₁ l₂ : Nat} {B₁ : M.Elt A₁ → M.U l₁} {B₂ : M.Elt A₂ → M.U l₂}
    (h₁ : l₁ ≠ 0) (h₂ : l₂ ≠ 0) (h : M.piTy A₁ l₁ B₁ = M.piTy A₂ l₂ B₂) :
    (⟨A₁, l₁, B₁⟩ : Σ A : M.Ty, Σ l : Nat, M.Elt A → M.U l) = ⟨A₂, l₂, B₂⟩ := by
  obtain ⟨a₁, A₁⟩ := A₁
  obtain ⟨a₂, A₂⟩ := A₂
  have := M.pi_inj ⟨a₁, l₁, A₁, B₁⟩ ⟨a₂, l₂, A₂, B₂⟩ h₁ h₂ h
  cases this
  rfl

/-- **A value has one type** in the model. -/
theorem ty_unique {A B : M.Ty} {o : M.Obj} (hA : M.Mem o A) (hB : M.Mem o B) : A = B := by
  obtain ⟨x, rfl⟩ := hA
  obtain ⟨y, hy⟩ := hB
  by_cases h : A.1 = 0
  · have hB0 : B.1 = 0 := by
      by_contra hB
      rw [M.enc_zero h, M.enc_ne_zero hB] at hy
      cases hy
    obtain ⟨a, A⟩ := A
    obtain ⟨b, B⟩ := B
    dsimp only at h hB0
    subst h hB0
    congr 1
    refine (M.propEquiv).injective (ULift.down_injective (propext ?_))
    exact iff_of_true ((M.prop_nonempty_iff _).1 ⟨x⟩) ((M.prop_nonempty_iff _).1 ⟨y⟩)
  · rw [M.enc_ne_zero h] at hy
    have hB0 : B.1 ≠ 0 := by
      intro h0
      rw [M.enc_zero h0] at hy
      cases hy
    rw [M.enc_ne_zero hB0] at hy
    cases A; cases B; cases hy; rfl

/-- **Application along the codes of a `Π` over a telescope.** -/
theorem apL_tele (hE : EnvWF E) {n : Nat} {Γ : Ctx ζ 0 0 n} {γ : Fin n → M.Obj} {k : Nat}
    (Δ : Ctx ζ 0 n (n + k)) (hΓΔ : E[Γ ++ Δ] ⊢ ok) (hsem : SemTele E M H ν0 Γ Δ) {u : Nat} (hu : u ≠ 0)
    (hγ : CtxVal E M H ν0 Γ γ) (C : (Fin k → M.Obj) → M.U u) {F : M.Obj}
    (hF : M.Mem F (piLv E M H ν0 Γ Δ u γ C)) {t : LBTerm}
    {Q : List M.Obj → M.Ty → M.Obj → LBTerm → Prop}
    (h : ∀ tv ws, RelTeleL E M H ν0 ρ S Γ γ k Δ tv ws →
      Q (List.ofFn tv) ⟨u, C tv⟩ (appChain F tv) (mkApps t (List.ofFn ws))) :
    ApL S k Q (piLv E M H ν0 Γ Δ u γ C) F t := by
  induction Δ using Tele.addInduction generalizing u Q with
  | nil =>
    rw [piLv_nil]
    exact h Fin.elim0 Fin.elim0 (.nil _ _)
  | snoc k Δ A ih =>
    obtain ⟨hsem', lA, hA, hAsem⟩ := hsem
    rw [Tele.append_snoc] at hΓΔ
    have hΓΔ' : E[Γ ++ Δ] ⊢ ok := by cases hΓΔ; assumption
    rw [piLv_snoc] at hF ⊢
    refine apL_succ.2 (ih hΓΔ' hsem' (ModelCore.imax_ne_zero hu) _ hF fun tv ws hR => ?_)
    have htv := NaturalModel.Struct3.SK.ctxVal_of_relTeleL hγ hR
    rw [piLv_stage hE hΓΔ' hA hAsem htv]
    intro A₁ l B hl hAB x vx hvx hrx
    have := piTy_inj hu hl hAB
    cases this
    have h1 := h _ _ (relTeleL_snoc hR hvx (S.relO_enc.2 hrx))
    rw [ofFn_snoc', ofFn_snoc', mkApps_concat, appChain_snoc] at h1
    exact h1

/-! ## Evaluation of an application spine -/

/-- Arguments may be evaluated first. -/
theorem ev_mkApps_congr : ∀ {as vs : List LBTerm} {f f' : LBTerm},
    (∀ r, Ev ρ f r ↔ Ev ρ f' r) → List.Forall₂ (fun a v => Ev ρ a v) as vs →
    ∀ r, Ev ρ (mkApps f as) r ↔ Ev ρ (mkApps f' vs) r
  | _, _, _, _, hf, .nil, r => hf r
  | _, _, _, _, hf, .cons (a := a) (b := v) ha has, r => by
    refine ev_mkApps_congr (fun r => ?_) has r
    rw [Ev.appSplit, Ev.appSplit]
    constructor
    · rintro ⟨wf, wa, h1, h2, h3⟩
      obtain rfl := Ev.det ha h2
      exact ⟨wf, v, (hf _).1 h1, ha.idem, h3⟩
    · rintro ⟨wf, wa, h1, h2, h3⟩
      obtain rfl := Ev.det ha.idem h2
      exact ⟨wf, v, (hf _).2 h1, ha, h3⟩

theorem forall2_ofFn' {α β : Type*} {R : α → β → Prop} : ∀ {k : Nat} {f : Fin k → α} {g : Fin k → β},
    (∀ i, R (f i) (g i)) → List.Forall₂ R (List.ofFn f) (List.ofFn g)
  | 0, _, _, _ => by simp
  | k + 1, f, g, h => by
    rw [List.ofFn_succ, List.ofFn_succ]
    exact .cons (h 0) (forall2_ofFn' fun i => h i.succ)

/-! ## Contexts -/

variable (E) in
/-- A typed term. -/
def Typed {n : Nat} (Γ : Ctx ζ 0 0 n) (e : Expr ζ 0 n) : Prop := ∃ T, E[Γ] ⊢ e : T

variable (E) in
/-- **A typed context**: the typing context is well formed; the values of the scope, the sides of the
guards and the terms of the marks are typed. -/
structure CxWF {L : Type} {m n : Nat} (C : Cx ζ L m n) : Prop where
  ctx : E[C.Γ] ⊢ ok
  s : ∀ v, Typed E C.Γ (C.s v)
  eqs : ∀ p ∈ C.eqs, Typed E C.Γ p.1 ∧ Typed E C.Γ p.2
  mrk : ∀ v μ, C.mk v = some μ → (∀ p ∈ μ.prm, Typed E C.Γ p) ∧ ∀ p ∈ μ.cur, Typed E C.Γ p

variable (E H) in
/-- The guards hold at a valuation. -/
def GuardsOK {n : Nat} (Γ : Ctx ζ 0 0 n) (G : Guards ζ n) (γ : Fin n → M.Obj) : Prop :=
  ∀ p ∈ G, den E M H ν0 Γ p.1 γ = den E M H ν0 Γ p.2 γ

/-- A measure for every label: at the values of the parameters a relation on calls, that is, on
pairs of a member and its arguments. -/
abbrev Measure (M : StructModel.{u}) (L : Type) : Type u :=
  L → List M.Obj → Nat × List M.Obj → Nat × List M.Obj → Prop

variable (E H S) in
/-- What a realizer `w` of a variable with value `e : T` satisfies. An unmarked variable is realised
at its type. For a marked one, every call with `nargs` arguments that is smaller than the current
call computes a realizer. -/
def VarOK {L : Type} (R : Measure M L) {n : Nat} (Γ : Ctx ζ 0 0 n) (γ : Fin n → M.Obj)
    (T e : Expr ζ 0 n) (w : LBTerm) : Option (Mark ζ L n) → Prop
  | none => S.RelO (M.decode (den E M H ν0 Γ T γ)) (den E M H ν0 Γ e γ) w
  | some μ => ApL S μ.nargs (fun xs A y t =>
      R μ.lab (μ.prm.map fun p => den E M H ν0 Γ p γ) (μ.mem, xs)
        (μ.curMem, μ.cur.map fun p => den E M H ν0 Γ p γ) → Comp S A y t)
      (M.decode (den E M H ν0 Γ T γ)) (den E M H ν0 Γ e γ) w

variable (E H S) in
/-- **Realizers of the scope of a context.** -/
def RSubG {L : Type} (R : Measure M L) {m n : Nat} (C : Cx ζ L m n) (γ : Fin n → M.Obj)
    (w : Fin m → LBTerm) : Prop :=
  CtxVal E M H ν0 C.Γ γ ∧ GuardsOK E H C.Γ C.eqs γ ∧ ∀ v, Val ρ (w v) ∧
    ∃ T, (E[C.Γ] ⊢ C.s v : T) ∧ VarOK E H S R C.Γ γ T (C.s v) (w v) (C.mk v)

/-- The list that is substituted: the last variable first. -/
def rl {m : Nat} (w : Fin m → LBTerm) : List LBTerm := (List.ofFn w).reverse

variable (E H S) in
/-- `RSubG` as a predicate on realizer lists, for the case lemmas of `Er/Judgement.lean`. -/
def PG {L : Type} (R : Measure M L) {m n : Nat} (C : Cx ζ L m n) (γ : Fin n → M.Obj)
    (σ : List LBTerm) : Prop := ∃ w : Fin m → LBTerm, σ = rl w ∧ RSubG E H S R C γ w

theorem mem_rl {m : Nat} {w : Fin m → LBTerm} {t : LBTerm} : t ∈ rl w ↔ ∃ v, w v = t := by
  simp [rl, List.mem_ofFn]

theorem rl_closed {m : Nat} {w : Fin m → LBTerm} (h : ∀ v, Val ρ (w v)) :
    ∀ t ∈ rl w, closedn 0 t = true := fun t ht => by
  obtain ⟨v, rfl⟩ := mem_rl.1 ht; exact (h v).2

@[simp] theorem length_rl {m : Nat} (w : Fin m → LBTerm) : (rl w).length = m := by simp [rl]

theorem rl_get {m : Nat} (w : Fin m → LBTerm) (v : Fin m) (h : m - 1 - v.val < (rl w).length) :
    (rl w)[m - 1 - v.val] = w v := by
  have := v.isLt
  simp only [rl, List.getElem_reverse, List.getElem_ofFn, List.length_ofFn]
  congr 1
  apply Fin.ext
  simp only
  omega

theorem rl_append {m k : Nat} (w : Fin m → LBTerm) (ws : Fin k → LBTerm) :
    rl (Fin.append w ws) = rl ws ++ rl w := by
  simp [rl, List.ofFn_fin_append]

theorem rl_snoc {m : Nat} (w : Fin m → LBTerm) (x : LBTerm) :
    rl (Fin.snoc (α := fun _ => LBTerm) w x) = x :: rl w := by
  rw [rl, ofFn_snoc', List.reverse_append]
  rfl

theorem envOK_PG {L : Type} (R : Measure M L) {m n : Nat} (C : Cx ζ L m n) :
    EnvOK E H (PG E H S R C) C.Γ :=
  ⟨fun _ _ ⟨_, _, h⟩ => h.1, fun _ _ ⟨_, e, h⟩ => e ▸ rl_closed fun v => (h.2.2 v).1⟩

/-! ## Heads and oracles -/

/-- **The declarations of the constructors** of a program in the environment of λ□. -/
structure DeclOK {ζ : Sigs} (ρ : RParams) (N : Names ζ) (A : AllowG ζ) : Prop where
  fl : ρ.fl = defaultFlags
  ctor : ∀ {ι : IndSig} (η : Head ζ (.inductive ι)) (si : Fin ι.nsorts) (c : Fin (ι.nctors si))
    (z : ZPat ι.nlevels), A.ctor η z ∨ A.cas η z →
    ∃ b cd, ctorIsPropParsDecl ρ.lenv (N.ctor η si c).ind (N.ctor η si c).tag =
        some (b, (N.ctor η si c).npars, cd) ∧ cd.nargs = (N.ctor η si c).order.length ∧
      (A.cas η z → b = false)

variable (E H S) in
/-- **The laws of the blocks and quotients.** There is no law for recursors.

* `ctor`: the emitted constructor on realizers of the fields, with any values at the positions of the
  parameters, realises the node;
* `caseInv`: a realizer of an element of an inductive type of positive level is an emitted
  constructor on realizers of fields, the element is the constructor of these fields, and the indices
  are those of the constructor;
* `quotMk`, `quotLift`: as in `HeadCases`. -/
structure BlockLaws (N : Names ζ) (A : AllowG ζ) : Prop where
  decl : DeclOK ρ N A
  ctor : ∀ {n : Nat} {Γ : Ctx ζ 0 0 n} {γ : Fin n → M.Obj}, E[Γ] ⊢ ok → CtxVal E M H ν0 Γ γ →
    ∀ {ι : IndSig} (η : Head ζ (.inductive ι)) (si : Fin ι.nsorts) (c : Fin (ι.nctors si))
      (ls : Fin ι.nlevels → Level 0) (ps : Fin ι.nparams → Expr ζ 0 n)
      (fds : Fin (ι.ctors si c).nfields → Expr ζ 0 n)
      (recFds : Fin (ι.ctors si c).nrecFields → Expr ζ 0 n) (T : Expr ζ 0 n)
      (tps : List LBTerm) (ws : Fin (ι.ctors si c).nfields → LBTerm)
      (rs : Fin (ι.ctors si c).nrecFields → LBTerm),
      A.ctor η (zpat ls) → E[Γ] ⊢ .ctor η si c ls ps fds recFds : T →
      tps.length = (N.ctor η si c).npars → (∀ t ∈ tps, Val ρ t) →
      (∀ f T', E[Γ] ⊢ fds f : T' → Val ρ (ws f) ∧
        S.RelO (M.decode (den E M H ν0 Γ T' γ)) (den E M H ν0 Γ (fds f) γ) (ws f)) →
      (∀ f T', E[Γ] ⊢ recFds f : T' → Val ρ (rs f) ∧
        S.RelO (M.decode (den E M H ν0 Γ T' γ)) (den E M H ν0 Γ (recFds f) γ) (rs f)) →
      S.RelO (M.decode (den E M H ν0 Γ T γ)) (den E M H ν0 Γ (.ctor η si c ls ps fds recFds) γ)
        (ctorTerm (N.ctor η si c) tps (List.ofFn ws ++ List.ofFn rs))
  caseInv : ∀ {n : Nat} {Γ : Ctx ζ 0 0 n} {γ : Fin n → M.Obj}, E[Γ] ⊢ ok → CtxVal E M H ν0 Γ γ →
    ∀ {ι : IndSig} (η : Head ζ (.inductive ι)) (si : Fin ι.nsorts) (ls : Fin ι.nlevels → Level 0)
      (ps : Fin ι.nparams → Expr ζ 0 n) (is : Fin (ι.nindices si) → Expr ζ 0 n) (l : Level 0),
      A.cas η (zpat ls) → E[Γ] ⊢ .ind η si ls ps is : .sort l → l.eval ν0 ≠ 0 →
      ∀ (o : M.Obj) (w : LBTerm), Val ρ w →
      S.RelO (M.decode (den E M H ν0 Γ (.ind η si ls ps is) γ)) o w →
      ∃ (c : Fin (ι.nctors si)) (tps : List LBTerm) (ws : Fin (ι.ctors si c).nfields → LBTerm)
        (rs : Fin (ι.ctors si c).nrecFields → LBTerm) (fv : Fin (ι.ctors si c).nfields → M.Obj)
        (rv : Fin (ι.ctors si c).nrecFields → M.Obj),
        tps.length = (N.ctor η si c).npars ∧
        w = ctorTerm (N.ctor η si c) tps (List.ofFn ws ++ List.ofFn rs) ∧
        CtxVal E M H ν0 (Γ ++ ((E.get η).block.ctors si c).fieldTele η ls ps)
          (Fin.append (Fin.append γ fv) rv) ∧
        o = den E M H ν0 (Γ ++ ((E.get η).block.ctors si c).fieldTele η ls ps)
          (fieldNode η si c ls ps) (Fin.append (Fin.append γ fv) rv) ∧
        (∀ i, den E M H ν0 Γ (is i) γ =
          den E M H ν0 (Γ ++ ((E.get η).block.ctors si c).fieldTele η ls ps)
            (fieldIndex E η si c ls ps i) (Fin.append (Fin.append γ fv) rv)) ∧
        (∀ f T, E[Γ ++ ((E.get η).block.ctors si c).fieldTele η ls ps] ⊢
            (ι.ctors si c).fieldOrdinary f : T → Val ρ (ws f) ∧
          S.RelO (M.decode (den E M H ν0 (Γ ++ ((E.get η).block.ctors si c).fieldTele η ls ps) T
            (Fin.append (Fin.append γ fv) rv))) (fv f) (ws f)) ∧
        (∀ f T, E[Γ ++ ((E.get η).block.ctors si c).fieldTele η ls ps] ⊢
            (ι.ctors si c).fieldRecursive f : T → Val ρ (rs f) ∧
          S.RelO (M.decode (den E M H ν0 (Γ ++ ((E.get η).block.ctors si c).fieldTele η ls ps) T
            (Fin.append (Fin.append γ fv) rv))) (rv f) (rs f))
  quotMk : ∀ {n : Nat} {Γ : Ctx ζ 0 0 n} {P : (Fin n → M.Obj) → List LBTerm → Prop},
    EnvOK E H P Γ → E[Γ] ⊢ ok → ∀ (η : Head ζ .quot) (l : Level 0) (α r a T : Expr ζ 0 n)
      (ta : LBTerm), A.quot η → E[Γ] ⊢ .quotMk η l α r a : T →
      (∀ T', E[Γ] ⊢ a : T' → RealP E H S P Γ a T' ta) →
      RealP E H S P Γ (.quotMk η l α r a) T ta
  quotLift : ∀ {n : Nat} {Γ : Ctx ζ 0 0 n} {P : (Fin n → M.Obj) → List LBTerm → Prop},
    EnvOK E H P Γ → E[Γ] ⊢ ok → ∀ (η : Head ζ .quot) (l₁ l₂ : Level 0)
      (α r β f h a T : Expr ζ 0 n) (tf ta : LBTerm), A.quot η → l₂.eval ν0 ≠ 0 →
      E[Γ] ⊢ .quotLift η l₁ l₂ α r β f h a : T →
      (∀ T', E[Γ] ⊢ f : T' → RealP E H S P Γ f T' tf) →
      (∀ T', E[Γ] ⊢ a : T' → RealP E H S P Γ a T' ta) →
      RealP E H S P Γ (.quotLift η l₁ l₂ α r β f h a) T (.app tf ta)

variable (E H S) in
/-- **The laws of the heads**: those of the blocks, and an allowed constant is realised by the
constant of its name. The second is a theorem for the constants of an emitted program
(`headLaws_of_src`, `Er/Gen/Cert.lean`). -/
structure HeadLaws (N : Names ζ) (A : AllowG ζ) : Prop extends BlockLaws E H S N A where
  const : ∀ {n : Nat} {Γ : Ctx ζ 0 0 n} {γ : Fin n → M.Obj}, E[Γ] ⊢ ok → CtxVal E M H ν0 Γ γ →
    ∀ {kind : ConstKind} {nl : Nat} (η : Head ζ (.const kind nl)) (ls : Fin nl → Level 0)
      (T : Expr ζ 0 n), A.const η (zpat ls) → E[Γ] ⊢ .const η ls : T →
      Comp S (M.decode (den E M H ν0 Γ T γ)) (den E M H ν0 Γ (.const η ls) γ)
        (.const (N.cst η (zpat ls)))

variable (E H) in
/-- **Correctness of the oracles.** -/
structure SysOK {L : Type} (ρ : RParams) (R : Measure M L) (X : Sys ζ L) : Prop where
  pf : OracleOK E X.pf
  ty : TyOK E H X.ty
  /-- The conversion gives a typed term, and it keeps the value at every valuation at which the guards
  hold. The two types then have the same code (`ty_unique`). -/
  cv : ∀ {n : Nat} {Γ : Ctx ζ 0 0 n} {G : Guards ζ n} {a b T : Expr ζ 0 n}, E[Γ] ⊢ ok →
    X.Cv Γ G a b → E[Γ] ⊢ a : T → Typed E Γ b ∧ ∀ γ, CtxVal E M H ν0 Γ γ →
      GuardsOK E H Γ G γ → den E M H ν0 Γ a γ = den E M H ν0 Γ b γ
  ab : ∀ {n : Nat} {Γ : Ctx ζ 0 0 n} {G : Guards ζ n}, E[Γ] ⊢ ok → X.Ab Γ G →
    ∀ γ, CtxVal E M H ν0 Γ γ → ¬ GuardsOK E H Γ G γ
  sim : ∀ {m : Nat} {t t' : LBTerm}, X.Sim m t t' → ∀ w : Fin m → LBTerm, (∀ v, Val ρ (w v)) →
    ∀ v, Ev ρ (substl (rl w) t') v → Ev ρ (substl (rl w) t) v
  wf : ∀ l ps, WellFounded (R l ps)
  dc : ∀ {n : Nat} {Γ : Ctx ζ 0 0 n} {G : Guards ζ n} {μ : Mark ζ L n} {as : List (Expr ζ 0 n)},
    E[Γ] ⊢ ok → X.Dc Γ G μ as → ∀ γ, CtxVal E M H ν0 Γ γ → GuardsOK E H Γ G γ →
      R μ.lab (μ.prm.map fun p => den E M H ν0 Γ p γ) (μ.mem, as.map fun p => den E M H ν0 Γ p γ)
        (μ.curMem, μ.cur.map fun p => den E M H ν0 Γ p γ)

end NaturalModel.E4.Gen
