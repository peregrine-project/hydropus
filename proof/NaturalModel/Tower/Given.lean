import NaturalModel.Tower.NatFam
import NaturalModel.Tower.NatRun
import NaturalModel.Struct3.SK.GenPiTele

/-!
# Constants with a given realizer

`Certd.snocGiven`: a constant of any kind (axiom, opaque constant, definition, theorem) is a step of
a certified environment when its denotation has a given closed realizer `t` at every universe
argument where its type is no proposition. Its body, if any, is not looked at.

* `relO_forallE_iff`: the realizers at a `Π`-type of positive level.
* `natFnTy η B k`: the type `Nat → … → Nat → B` with `k` arguments. `comp_natFn`: a constant `c` of λ□
  that computes the operation `op` realises every element of this type whose values at literals
  are realised by the results of `op`.
* `Certd.snocNatOp`: the step for a constant `Nat → … → Nat → B` with a closed type `B`, an instance of
  `snocGiven`. The operations with the result type `Decidable (n = m)` have a type that depends on
  the arguments: they take `snocGiven` itself.
-/

set_option autoImplicit false

namespace NaturalModel.Struct3

open Metalean Metalean.StructSemantics EraseProof
open NaturalModel.SetModel.Real (RParams ErParams Ev)
open NaturalModel.Struct3.PropAx (EpSnoc)

universe u

section general

variable {M : StructModel.{u}} {ρ : RParams} {S : AsmStruct M (kleene.{u} ρ)}

/-- **A constant with a given realizer.** The premise `hv` speaks of the denotation `v` of the
constant only; `kind` is arbitrary. For a definition the model fixes `v`. For an axiom or an opaque
constant `v` is a choice of the model `hM'` (an entry `.opaque` stores the type only), so the
certificate does not say that `t` agrees with the body in the source: `Certd.snocOpaque` does. -/
theorem Certd.snocGiven {Q : QuotModel M} {Ind : IndInterp M} {ζ : Sigs} {E : Env ζ}
    {H : HeadSem ζ M} {Ep : ErParams ζ} {C : HeadClass ζ} (h : Certd S Q Ind E H Ep C)
    {kind : ConstKind} {nl : ℕ} {entry : Entry ζ (.const kind nl)} {v : SigSem M (.const kind nl)}
    (hE' : EnvWF (E.snoc entry)) (hM' : Models Q Ind (E.snoc entry) (H.snoc v)) {t : LBTerm}
    (ht : closedn 0 t = true)
    (hv : ∀ (ls : Fin nl → Level 0) (u : Level 0), E[.nil] ⊢ entry.constType{ls} : .sort u →
      u.eval ν0 ≠ 0 → Comp S (M.decode (den E M H ν0 .nil (entry.constType{ls}) Fin.elim0))
        (v fun i => (ls i).eval ν0) t) :
    Certd S Q Ind (E.snoc entry) (H.snoc v) (EpSnoc Ep t) (C.snoc True) :=
  h.snocConst hE' hM' ht (constRealC_snoc S hE' v hv)

variable {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ M} (hE : EnvWF E) (HS : HeadSound E M H ν0)
include hE HS

/-- **The realizers at a `Π`-type of positive level.** -/
theorem relO_forallE_iff {n : ℕ} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {t : Expr ζ 0 n}
    {t' : Expr ζ 0 (n + 1)} {l₁ l₂ : Level 0} (ht : E[Γ] ⊢ t : .sort l₁)
    (ht' : E[Γ.snoc t] ⊢ t' : .sort l₂) (hl : l₂.eval ν0 ≠ 0) {γ : Fin n → M.Obj}
    (hγ : CtxVal E M H ν0 Γ γ) {f : M.Obj}
    (hf : M.Mem f (M.decode (den E M H ν0 Γ (.forallE t t') γ))) (v : LBTerm) :
    S.RelO (M.decode (den E M H ν0 Γ (.forallE t t') γ)) f v ↔
      Val ρ v ∧ ∀ x vx, Val ρ vx → S.RelO (M.decode (den E M H ν0 Γ t γ)) x vx →
        CompR ρ (S.RelO (M.decode (den E M H ν0 (Γ.snoc t) t' (Fin.snoc (α := fun _ => M.Obj) γ x)))
          (M.app f x)) (.app v vx) := by
  have hΓt := hΓ.snoc ⟨_, ht⟩
  rw [den_forallE_eq hE hΓt ht', M.decode_tyVal] at hf ⊢
  refine (SK.relO_piTy_iff _ hl _ hf v).trans (and_congr Iff.rfl ⟨fun h => ?_, fun h => ?_⟩)
  · rintro x vx hvx ⟨y, rfl, hy⟩
    rw [decode_of_typ hE HS hΓt ht' (ctxVal_snoc hγ y)]
    exact h y vx hvx hy
  · intro y vy hvy hy
    have := h (M.enc _ y) vy hvy (S.relO_enc.2 hy)
    rwa [decode_of_typ hE HS hΓt ht' (ctxVal_snoc hγ y)] at this

/-- Membership of an application. -/
theorem mem_appM {n : ℕ} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {t : Expr ζ 0 n}
    {t' : Expr ζ 0 (n + 1)} {l₁ l₂ : Level 0} (ht : E[Γ] ⊢ t : .sort l₁)
    (ht' : E[Γ.snoc t] ⊢ t' : .sort l₂) {γ : Fin n → M.Obj} (hγ : CtxVal E M H ν0 Γ γ) {f a : M.Obj}
    (hf : M.Mem f (M.decode (den E M H ν0 Γ (.forallE t t') γ)))
    (ha : M.Mem a (M.decode (den E M H ν0 Γ t γ))) :
    M.Mem (M.app f a) (M.decode (den E M H ν0 (Γ.snoc t) t' (Fin.snoc (α := fun _ => M.Obj) γ a))) := by
  have hΓt := hΓ.snoc ⟨_, ht⟩
  obtain ⟨x, rfl⟩ := ha
  rw [den_forallE_eq hE hΓt ht', M.decode_tyVal] at hf
  rw [decode_of_typ hE HS hΓt ht' (ctxVal_snoc hγ x)]
  exact M.app_mem x hf

end general

end NaturalModel.Struct3

namespace NaturalModel.Struct3.SK.NT

open Metalean Metalean.StructSemantics EraseProof
open EraseProof.Test.NVL (nSig nBlock nBlock_map nBlock_wf mN mZ mS indN_typed mN_typed mZ_typed mS_typed)
open NaturalModel.SetModel.Real (RParams ErParams Final Ev)
open NaturalModel.Struct3.BlockKB (MR SR)
open NaturalModel.Struct3.PropAx (EpSnoc)
open NaturalModel.Struct3.Multi (QL)
open AsmNat (enc NatOp)

universe u

/-! ## Functions of numbers -/

/-- The type `Nat → … → Nat → B` with `k` arguments. -/
def natFnTy {ζ : Sigs} {ℓ : ℕ} (η : Head ζ (.inductive nSig)) : ℕ → {n : ℕ} → Expr ζ ℓ n → Expr ζ ℓ n
  | 0, _, B => B
  | k + 1, _, B => .forallE (mN η) (natFnTy η k B.wk)

/-- **The constant `c` of λ□ computes `op`**: its partial applications to numbers are values, and the
full application runs to the result, a value. -/
structure OpVal (ρ : RParams) (c : Kername) (op : NatOp) : Prop where
  part : ∀ xs : List ℕ, xs.length < op.ar → Val ρ (mkApps (.const c) (xs.map enc))
  full : ∀ xs : List ℕ, xs.length = op.ar → Ev ρ (mkApps (.const c) (xs.map enc)) (op.f xs).toLB
  res : ∀ xs : List ℕ, xs.length = op.ar → Val ρ (op.f xs).toLB

section model

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible) {ρ : RParams}
  {W : TreeRelK (MR hm hi ρ) LBTerm}

/-- The denotation of the literal `k`. -/
noncomputable def litV {ζ : Sigs} (E : Env ζ) (H : HeadSem ζ (MR hm hi ρ))
    (η : Head ζ (.inductive nSig)) (k : ℕ) : (MR hm hi ρ).Obj :=
  den E (MR hm hi ρ) H ν0 .nil (natLitM η k) Fin.elim0

/-- `o` applied to the literals `ys`. -/
noncomputable def appLitV {ζ : Sigs} (E : Env ζ) (H : HeadSem ζ (MR hm hi ρ))
    (η : Head ζ (.inductive nSig)) (o : (MR hm hi ρ).Obj) (ys : List ℕ) : (MR hm hi ρ).Obj :=
  ys.foldl (fun o y => (MR hm hi ρ).app o (litV hm hi E H η y)) o

/-- The term `b` applied to the literals `ys`. -/
def appLits {ζ : Sigs} {ℓ n : ℕ} (η : Head ζ (.inductive nSig)) (b : Expr ζ ℓ n) (ys : List ℕ) :
    Expr ζ ℓ n :=
  ys.foldl (fun e y => .app e (natLitM η y)) b

variable {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ (MR hm hi ρ)} {η : Head ζ (.inductive nSig)}

theorem den_lit {n : ℕ} (Γ : Ctx ζ 0 0 n) (γ : Fin n → (MR hm hi ρ).Obj) :
    ∀ k, den E (MR hm hi ρ) H ν0 Γ (natLitM η k) γ = litV hm hi E H η k
  | 0 => by
    simp only [litV, natLitM_zero, mZ, den_ctor]
    congr 1 <;> (funext i; exact i.elim0)
  | k + 1 => by
    have ih := den_lit Γ γ k
    simp only [litV, natLitM_succ, mS, den_ctor] at ih ⊢
    congr 1
    · funext i; exact i.elim0
    · funext i; exact i.elim0
    · funext i; fin_cases i; exact ih

theorem den_appLits (b : Expr ζ 0 0) (ys : List ℕ) :
    den E (MR hm hi ρ) H ν0 .nil (appLits η b ys) Fin.elim0 =
      appLitV hm hi E H η (den E (MR hm hi ρ) H ν0 .nil b Fin.elim0) ys := by
  induction ys generalizing b with
  | nil => rfl
  | cons y ys ih =>
    show den E (MR hm hi ρ) H ν0 .nil (appLits η (.app b (natLitM η y)) ys) Fin.elim0 = _
    rw [ih, den_app]
    rfl

variable (hE : EnvWF E) (HS : HeadSound E (MR hm hi ρ) H ν0) (h : NatAt hm hi W E H η)

include h in
theorem natFnTy_typed : ∀ (k : ℕ) {n : ℕ} {Γ : Ctx ζ 0 0 n} {B : Expr ζ 0 n} {l : Level 0},
    E[Γ] ⊢ ok → E[Γ] ⊢ B : .sort l → l.eval ν0 ≠ 0 →
      ∃ l' : Level 0, l'.eval ν0 ≠ 0 ∧ E[Γ] ⊢ natFnTy η k B : .sort l'
  | 0, _, _, _, l, _, hB, hl => ⟨l, hl, hB⟩
  | k + 1, _, Γ, B, l, hΓ, hB, hl => by
    have hN : E[Γ] ⊢ mN η : .sort (.succ .zero) := mN_typed h.1
    obtain ⟨l', hl', hT⟩ := natFnTy_typed k (B := B.wk) (hΓ.snoc ⟨_, hN⟩) (hB.wk _) hl
    exact ⟨.imax (.succ .zero) l', by simp only [Level.eval_imax]; exact ModelCore.imax_ne_zero hl',
      .forallEDF hN hT hT⟩

include hE HS h in
/-- **A constant of λ□ that computes `op` realises an element of `Nat → … → Nat → B`** whose values
at literals are realised by the results of `op`. -/
theorem comp_natFn {c : Kername} {op : NatOp} (hc : OpVal ρ c op) :
    ∀ (k : ℕ) {n : ℕ} {Γ : Ctx ζ 0 0 n} {B : Expr ζ 0 n} {l : Level 0} {γ : Fin n → (MR hm hi ρ).Obj}
      {o : (MR hm hi ρ).Obj} (xs : List ℕ), E[Γ] ⊢ ok → E[Γ] ⊢ B : .sort l → l.eval ν0 ≠ 0 →
      CtxVal E (MR hm hi ρ) H ν0 Γ γ → xs.length + k = op.ar →
      (MR hm hi ρ).Mem o ((MR hm hi ρ).decode (den E (MR hm hi ρ) H ν0 Γ (natFnTy η k B) γ)) →
      (∀ ys : List ℕ, ys.length = k →
        (SR hm hi ρ).RelO ((MR hm hi ρ).decode (den E (MR hm hi ρ) H ν0 Γ B γ))
          (appLitV hm hi E H η o ys) (op.f (xs ++ ys)).toLB) →
      Comp (SR hm hi ρ) ((MR hm hi ρ).decode (den E (MR hm hi ρ) H ν0 Γ (natFnTy η k B) γ)) o
        (mkApps (.const c) (xs.map enc))
  | 0, _, _, B, _, γ, o, xs, _, _, _, _, hlen, _, hr => by
    have hr := hr List.nil rfl
    rw [List.append_nil] at hr
    have hv := hc.res xs (by simpa using hlen)
    refine compR_fwd (fun r hr' => ?_) (compR_val ρ hv hr)
    obtain rfl := hv.1.2 r hr'
    exact hc.full xs (by simpa using hlen)
  | k + 1, _, Γ, B, _, γ, o, xs, hΓ, hB, hl, hγ, hlen, hmem, hr => by
    have hN : E[Γ] ⊢ mN η : .sort (.succ .zero) := mN_typed h.1
    have hΓ' := hΓ.snoc ⟨_, hN⟩
    obtain ⟨l', hl', hT⟩ := natFnTy_typed hm hi h k (B := B.wk) hΓ' (hB.wk _) hl
    have hv := hc.part xs (by omega)
    refine compR_val ρ hv ((relO_forallE_iff hE HS hΓ hN hT hl' hγ hmem _).2 ⟨hv, fun x vx _ hx => ?_⟩)
    have hxm := (SR hm hi ρ).relO_mem hx
    obtain ⟨a, rfl, rfl⟩ := (relO_nat hm hi hE HS h hΓ hγ).1 hx
    have IH := comp_natFn hc k (Γ := Γ.snoc (mN η)) (B := B.wk)
      (γ := Fin.snoc (α := fun _ => (MR hm hi ρ).Obj) γ (den E (MR hm hi ρ) H ν0 Γ (natLitM η a) γ))
      (o := (MR hm hi ρ).app o (den E (MR hm hi ρ) H ν0 Γ (natLitM η a) γ)) (xs ++ (a :: List.nil))
      hΓ' (hB.wk _) hl (by obtain ⟨y, hy⟩ := hxm; rw [← hy]; exact ctxVal_snoc hγ y)
      (by simp; omega) (mem_appM hE HS hΓ hN hT hγ hmem hxm)
      (fun ys hys => by
        have := hr (a :: ys) (by simp [hys])
        rw [den_wk hE hΓ ⟨_, hN⟩ hB, List.append_assoc]
        rw [den_lit]
        exact this)
    rw [List.map_append, List.map_cons, List.map_nil, NaturalModel.Asm.mkApps_snoc] at IH
    exact IH

end model

end NaturalModel.Struct3.SK.NT

namespace NaturalModel.Struct3.Certd

open Metalean Metalean.StructSemantics EraseProof
open EraseProof.Test.NVL (nSig nBlock nBlock_wf)
open NaturalModel.SetModel.Real (RParams ErParams)
open NaturalModel.Struct3.BlockKB (MR SR)
open NaturalModel.Struct3.SK NaturalModel.Struct3.SK.GP NaturalModel.Struct3.SK.NT
open NaturalModel.Struct3.PropAx (EpSnoc)
open AsmNat (enc NatOp)

universe u

variable {κ : ℕ → Cardinal.{u}} {hm : StrictMono κ} {hi : ∀ n, (κ n).IsInaccessible} {ρ : RParams}
  {Q : QuotModel (MR hm hi ρ)} {Ind : IndInterp (MR hm hi ρ)} {W : TreeRelK (MR hm hi ρ) LBTerm}
  {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ (MR hm hi ρ)} {Ep : ErParams ζ} {C : HeadClass ζ}

/-- **The operations of `Nat`** as constants with a given realizer: a constant of any kind and type
`Nat → … → Nat → B`, whose value at the literals `ys` is realised by the result of `op`, may be
erased to the λ□ constant `c` that computes `op`. -/
theorem snocNatOp (h : Certd (SR hm hi ρ) Q Ind E H Ep C) {η : Head ζ (.inductive nSig)}
    (hN : NatAt hm hi W E H η) {kind : ConstKind} {entry : Entry ζ (.const kind 0)}
    {v : SigSem (MR hm hi ρ) (.const kind 0)} (hE' : EnvWF (E.snoc entry))
    (hM' : Models Q Ind (E.snoc entry) (H.snoc v)) {c : Kername} {op : NatOp} (hc : OpVal ρ c op)
    {B : Expr ζ 0 0} {l : Level 0} (hB : E[.nil] ⊢ B : .sort l) (hl : l.eval ν0 ≠ 0)
    (hT : ∀ ls : Fin 0 → Level 0, entry.constType{ls} = natFnTy η op.ar B)
    (hmem : ∀ ν, (MR hm hi ρ).Mem (v ν) ((MR hm hi ρ).decode
      (den E (MR hm hi ρ) H ν0 .nil (natFnTy η op.ar B) Fin.elim0)))
    (hr : ∀ ν (ys : List ℕ), ys.length = op.ar →
      (SR hm hi ρ).RelO ((MR hm hi ρ).decode (den E (MR hm hi ρ) H ν0 .nil B Fin.elim0))
        (appLitV hm hi E H η (v ν) ys) (op.f ys).toLB) :
    Certd (SR hm hi ρ) Q Ind (E.snoc entry) (H.snoc v) (EpSnoc Ep (.const c)) (C.snoc True) :=
  h.snocGiven hE' hM' rfl fun ls u _ _ => by
    rw [hT ls]
    exact comp_natFn hm hi h.wf (h.sound ν0) hN hc op.ar List.nil .nil hB hl trivial (by simp) (hmem _)
      fun ys hys => by simpa using hr _ ys hys

/-- A result of an operation, given by a certified closed term `b` convertible to it. -/
theorem relO_of_run (h : Certd (SR hm hi ρ) Q Ind E H Ep C) {A : Allow ζ}
    (hA : ∀ (sig : Sig) (θ : Head ζ sig), A.head θ → C sig θ) {pf : ProofOracle ζ}
    (hpf : OracleOK E pf) {b B : Expr ζ 0 0} (hb : E[.nil] ⊢ b : B) (hu : Uses pf A Ctx.nil b)
    {w : LBTerm} (hw : NaturalModel.SetModel.Real.Ev ρ (erS Ep pf Ctx.nil b) w) :
    (SR hm hi ρ).RelO ((MR hm hi ρ).decode (den E (MR hm hi ρ) H ν0 .nil B Fin.elim0))
      (den E (MR hm hi ρ) H ν0 .nil b Fin.elim0) w :=
  ((h.real hA hpf hb hu).2 w hw).2

/-- **An operation given by a definition** `b`: enough that `b` at the literals `ys` is convertible to
a certified term `r ys` whose erasure runs to the result of `op`. The body `b` need not be
certified: it may use any axiom and any head. -/
theorem snocNatDef (h : Certd (SR hm hi ρ) Q Ind E H Ep C) {η : Head ζ (.inductive nSig)}
    (hN : NatAt hm hi W E H η) {T b : Expr ζ 0 0} (hE' : EnvWF (E.snoc (.def T b))) {c : Kername}
    {op : NatOp} (hc : OpVal ρ c op) {B : Expr ζ 0 0} {l : Level 0} (hB : E[.nil] ⊢ B : .sort l)
    (hl : l.eval ν0 ≠ 0) (hT : T = natFnTy η op.ar B) {A : Allow ζ}
    (hA : ∀ (sig : Sig) (θ : Head ζ sig), A.head θ → C sig θ) {pf : ProofOracle ζ}
    (hpf : OracleOK E pf) (r : List ℕ → Expr ζ 0 0)
    (hr : ∀ ys : List ℕ, ys.length = op.ar → E[.nil] ⊢ appLits η b ys ≡ r ys : B ∧
      Uses pf A Ctx.nil (r ys) ∧
      NaturalModel.SetModel.Real.Ev ρ (erS Ep pf Ctx.nil (r ys)) (op.f ys).toLB) :
    Certd (SR hm hi ρ) Q Ind (E.snoc (.def T b))
      (H.snoc (sig := .const .def 0) (defSem E (MR hm hi ρ) H b)) (EpSnoc Ep (.const c))
      (C.snoc True) := by
  subst hT
  have hb : E[.nil] ⊢ b : natFnTy η op.ar B := (entryWF_of_snoc hE').value
  have hid : ∀ (e : Expr ζ 0 0) (ls : Fin 0 → Level 0), e{ls} = e := fun e ls => by
    rw [show ls = fun i => .param i from funext fun i => i.elim0]; exact Expr.instL_param e
  have hv : ∀ ν, defSem E (MR hm hi ρ) H b ν = den E (MR hm hi ρ) H ν0 .nil b Fin.elim0 := fun ν => by
    rw [show ν = ν0 from funext fun i => i.elim0]; rfl
  refine h.snocNatOp hN hE' h.model.defn hc hB hl (hid _) (fun ν => ?_) fun ν ys hys => ?_
  · rw [hv]; exact (snd h.wf (h.sound ν0) .nil hb trivial).2
  · obtain ⟨h1, h2, h3⟩ := hr ys hys
    rw [hv, ← den_appLits, (snd h.wf (h.sound ν0) .nil h1 trivial).1]
    exact h.relO_of_run hA hpf h1.right h2 h3

end NaturalModel.Struct3.Certd

/-! ## The operations of the compiler -/

namespace NaturalModel.Tower

open EraseProof AsmNat LcnfProof.PassB.N
open LcnfProof.LBEnv.G0.N (AxResOK)
open NaturalModel.Struct3.SK.NT (OpVal)

/-- **Every operation of the table that the λ□ environment declares as an axiom** computes. -/
theorem opVal_strict {lenv : GlobalDeclarations} (h : AxResOK lenv) {c : Kername} {op : NatOp}
    (hop : natOpOf c = some op) (hl : lookupConst lenv c = some ⟨none⟩) (har : 0 < op.ar) :
    OpVal (ρNS lenv h) c op := by
  have hrun := opRun_strict h hop hl har
  have hself : ∀ xs : List ℕ, List.Forall₂ (fun a x => NaturalModel.SetModel.Real.Ev (ρNS lenv h) a (enc x))
      (xs.map enc) xs := by
    intro xs
    induction xs with
    | nil => exact .nil
    | cons x xs ih => exact .cons (evalS_enc x) ih
  have hR : RNatS c = some (op.ar, gS op) := by
    unfold RNatS
    rw [show natOps.find? (fun op => toKername op.name == c) = natOpOf c from rfl, hop]; rfl
  have hpart : ∀ xs : List ℕ, xs.length < op.ar →
      LBEvalS RNatS defaultFlags lenv (mkApps (.const c) (xs.map enc)) (mkApps (.const c) (xs.map enc)) := by
    intro xs
    induction xs using List.reverseRecOn with
    | nil => exact fun _ => .axConst hl hR har
    | append_singleton xs x ih =>
      intro hx
      simp only [List.length_append, List.length_cons, List.length_nil] at hx
      have := LBEvalS.axPartial (ih (by omega)) hl hR (by simpa using hx) (evalS_enc x)
      rw [List.map_append, List.map_cons, List.map_nil]
      rw [LcnfProof.Sim.mkApps_snoc] at this ⊢
      exact this
  have hcl : ∀ xs : List ℕ, closedn 0 (mkApps (.const c) (xs.map enc)) = true := fun xs =>
    NaturalModel.Struct3.NatI.closedn_mkApps' rfl fun a ha => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.1 ha
      exact enc_closed0 x
  refine ⟨fun xs hx => ⟨⟨hpart xs hx, fun _ hr => (hpart xs hx).toD.deterministic hr.toD ▸ rfl⟩, hcl xs⟩,
    fun xs hx => hrun _ xs hx (hself xs), fun xs hx => ?_⟩
  have hfin := LBEvalS.toD (evalS_idem (strictGood_RNatS h) (hrun _ xs hx (hself xs)))
  have hself' := evalS_idem (strictGood_RNatS h) (hrun _ xs hx (hself xs))
  refine ⟨⟨hself', fun _ hr => hr.toD.deterministic hself'.toD⟩, ?_⟩
  cases op.f xs with
  | nat n => exact enc_closed0 n
  | bool b => rfl
  | dec b => rfl

end NaturalModel.Tower
