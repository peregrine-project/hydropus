import NaturalModel.Er.Gen.MachProg

/-!
# A function of a client in the model

A function `g : ℕ → ℕ` that is not compiled with the program is the constant `io.g` of λ□ (`cK`). `RUg g` is the table `RU` of the operations on unary
numerals with one more entry, `g` at `cK`; the table `natOps` stays as it is.

* `strictGood_RUg`: the evaluation with `RUg g` is an evaluation system, so there is a model over it (`ρUg`).
* `comp_client`: a constant of λ□ that computes `g` on numerals realizes the function of the model that has the values of `g`. The model has it for every `g`.
* **`client_real`**: so `io.g` realizes `g` in the set model that `value_of_erG` builds, here over the evaluation with `RUg g`.

The machine evaluation (`RNatS`) and the walk through a program do not have the entry.
-/

set_option autoImplicit false

namespace NaturalModel.E4.Gen.Mach

open Lean Erasure EraseProof AsmNat LcnfProof.Sim LcnfProof.PassB.N
open Metalean (EnvWF Defeq Env Sigs Ctx Head Expr)
open Metalean.StructSemantics
open EraseProof.ProgModel.Gen
open EraseProof.Test.NVL (nSig nBlock mN mN_typed)
open NaturalModel.SetModel.Real (RParams Ev)
open NaturalModel.Struct3 NaturalModel.E4 NaturalModel.E4.Gen
open NaturalModel.Struct3.BlockKB (MR SR)
open NaturalModel.Struct3.Anon (an mapLenvA lookupConst_mapA)
open NaturalModel.Tower (StrictGood)
open NaturalModel.Tower.Cmp (vnum den_lit)

universe u

/-! ## The table with one more entry -/

/-- The constant of λ□ for the function of a client. -/
def cK : Kername := toKername `io.g

/-- `g` on unary numerals. -/
noncomputable def gC (g : ℕ → ℕ) : List LBTerm → Option LBTerm
  | .cons v .nil => (decU v).map fun k => numP (g k)
  | _ => none

/-- **The operations on unary numerals, and `g` at `io.g`.** -/
noncomputable def RUg (g : ℕ → ℕ) : Realizer := fun c => if c = cK then some (1, gC g) else RU c

theorem RUg_cK (g : ℕ → ℕ) : RUg g cK = some (1, gC g) := by unfold RUg; rw [ite_eq_left rfl]

theorem gC_numP (g : ℕ → ℕ) (k : ℕ) : gC g (List.cons (numP k) List.nil) = some (numP (g k)) := by
  show (decU (numP k)).map _ = _
  rw [decU_numP]; rfl

section table

variable {T : Prop} {LU L : GlobalDeclarations} {R : Realizer}

/-- Numerals are values, for every table. -/
theorem evR_numP (E : EnvUR T LU L) : ∀ n : ℕ, LBEvalS R defaultFlags LU (numP n) (numP n)
  | 0 => by
    obtain ⟨mib, oib, cb, h, -, -⟩ := E.nat0
    exact .atom (by simp [numP, lbAtom, h, defaultFlags])
  | n + 1 => by
    obtain ⟨mib, oib, cb, h, h1, h2⟩ := E.nat1
    exact .construct (xargs := List.nil) rfl h (.atom (by simp [lbAtom, h, defaultFlags])) (by simp [h1, h2]) (evR_numP E n)

/-- The results of the operations are values, for every table. -/
theorem evR_resU (E : EnvUR T LU L) : ∀ r : NatRes, ResOK LU r → LBEvalS R defaultFlags LU (resU r) (resU r) := by
  have hb : ∀ b : Bool, (∃ mib oib cb, lookupCtor LU boolInd (if b then 1 else 0) = some (mib, oib, cb) ∧ mib.npars + cb.nargs = 0) →
      LBEvalS R defaultFlags LU (boolT b) (boolT b) := by
    rintro b ⟨mib, oib, cb, hl', -⟩
    exact .atom (by simp [boolT, lbAtom, hl', defaultFlags])
  intro r hok
  cases r with
  | nat n => exact evR_numP E n
  | bool b => exact hb b hok
  | dec b =>
    obtain ⟨⟨mib, oib, cb, hl', hn⟩, hbo⟩ := hok
    have h0 : LBEvalS R defaultFlags LU (.construct decInd 0 List.nil) (EraseProof.mkApps (.construct decInd 0 List.nil) List.nil) :=
      .atom (by simp [lbAtom, hl', defaultFlags])
    have h1 := LBEvalS.construct rfl hl' h0 (by simp; omega) (.atom rfl : LBEvalS R defaultFlags LU .box .box)
    have h2 := LBEvalS.construct (xargs := .box :: List.nil) rfl hl' h1 (by simp; omega) (hb b hbo)
    exact LBEvalS.construct (xargs := .box :: boolT b :: List.nil) rfl hl' h2 (by simp; omega) (.atom rfl)

theorem strictGood_RUg (E : EnvUR T LU L) (g : ℕ → ℕ) : StrictGood (RUg g) defaultFlags LU := by
  intro c ar f vs r hl hR hf
  unfold RUg at hR
  split at hR
  · cases hR
    unfold gC at hf
    split at hf
    · obtain ⟨k, -, rfl⟩ := Option.map_eq_some_iff.1 hf
      exact evR_numP E _
    · cases hf
  · obtain ⟨op, hop, rfl, rfl⟩ := RU_inv hR
    obtain ⟨xs, rfl, hxl, rfl⟩ := gU_some hf
    exact evR_resU E _ (E.resU c op hl hop xs hxl)

/-- **The parameters of the model over the evaluation with `g`.** -/
@[reducible] noncomputable def ρUg (g : ℕ → ℕ) (LU : GlobalDeclarations) (h : StrictGood (RUg g) defaultFlags LU) : RParams :=
  { fl := defaultFlags, lenv := LU, pairV := fun a b => .app (.app .box a) b, nodeV := (runP LU).nodeV
    sys := EvSys.strict (RUg g) defaultFlags LU rfl h }

end table

/-! ## A constant that computes `g` realizes `g` -/

section model

variable {ζ : Sigs} {E : Env ζ} {M : StructModel.{u}} {H : HeadSem ζ M} {ρ : RParams} {S : AsmStruct M (kleene.{u} ρ)}

/-- The type `Nat → Nat`. -/
abbrev natFn (η : Head ζ (.inductive nSig)) : Expr ζ 0 0 := .forallE (mN η) (mN η)

/-- The numeral `k` realizes the value of `k`. -/
theorem relO_numG (hE : EnvWF E) (HS : HeadSound E M H ν0) {N : Names ζ} {A : AllowG ζ} (HB : BlockLaws E H S N A)
    {η : Head ζ (.inductive nSig)} (hn : (E.get η).block = nBlock) (hA : A.ctor η (zpat Fin.elim0)) (hN : NatNames N η)
    (hv : ∀ k, Val ρ (numG N η k)) :
    ∀ k, S.RelO (M.decode (den E M H ν0 .nil (mN η) Fin.elim0)) (vnum H η k) (numG N η k) := by
  have hlit : ∀ a, E[.nil] ⊢ (natLitM η a : Expr ζ 0 0) : mN η := NaturalModel.Struct3.SK.NT.natLit_typed hn
  intro k
  induction k with
  | zero =>
    have h := HB.ctor (Γ := .nil) (γ := Fin.elim0) .nil trivial η 0 0 Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0 (mN η) List.nil Fin.elim0 Fin.elim0 hA
      (hlit 0) hN.z.1.symm (fun _ h => by cases h) (fun f => f.elim0) (fun f => f.elim0)
    rw [← den_lit (E := E) (Γ := .nil) (γ := Fin.elim0) 0]
    have h' : S.RelO _ _ (ctorTerm (N.ctor η 0 0) List.nil _) := h
    unfold ctorTerm at h'
    rw [hN.z.2] at h'
    exact h'
  | succ k ih =>
    have h := HB.ctor (Γ := .nil) (γ := Fin.elim0) .nil trivial η 0 1 Fin.elim0 Fin.elim0 Fin.elim0 ![natLitM η k] (mN η) List.nil Fin.elim0
      (fun _ => numG N η k) hA (hlit (k + 1)) hN.s.1.symm (fun _ h => by cases h) (fun f => f.elim0) (fun f T' hT => by
        obtain rfl : f = 0 := Subsingleton.elim (α := Fin 1) _ _
        refine ⟨hv k, ?_⟩
        have hT' : E[.nil] ⊢ natLitM η k : T' := hT
        show S.RelO _ (den E M H ν0 .nil (natLitM η k) Fin.elim0) _
        rw [den_types_eq hE HS .nil hT' (hlit k) (γ := Fin.elim0) trivial, den_lit]
        exact ih)
    rw [← den_lit (E := E) (Γ := .nil) (γ := Fin.elim0) (k + 1)]
    have h' : S.RelO _ _ (ctorTerm (N.ctor η 0 1) List.nil _) := h
    unfold ctorTerm at h'
    rw [hN.s.2] at h'
    exact h'

/-- **A constant of λ□ that computes `g` realizes `g`**: the model has a function with the values of `g`, and the constant realizes it. -/
theorem comp_client (hE : EnvWF E) (HS : HeadSound E M H ν0) {N : Names ζ} {A : AllowG ζ} (HB : BlockLaws E H S N A)
    {η : Head ζ (.inductive nSig)} (hn : (E.get η).block = nBlock) (hA : A.ctor η (zpat Fin.elim0)) (hA' : A.cas η (zpat Fin.elim0))
    (hN : NatNames N η) (hv : ∀ k, Val ρ (numG N η k)) (hinj : ∀ j k, vnum H η j = vnum H η k → j = k) {g : ℕ → ℕ} {c : Kername}
    (hc : Val ρ (.const c)) (hr : ∀ k, Ev ρ (.app (.const c) (numG N η k)) (numG N η (g k))) :
    ∃ o : M.Obj, M.Mem o (M.decode (den E M H ν0 .nil (natFn η) Fin.elim0)) ∧ (∀ k, M.app o (vnum H η k) = vnum H η (g k)) ∧
      Comp S (M.decode (den E M H ν0 .nil (natFn η) Fin.elim0)) o (.const c) := by
  classical
  have hT : E[.nil] ⊢ (mN η : Expr ζ 0 0) : .sort (.succ .zero) := mN_typed hn
  have hT' : E[(Ctx.nil : Ctx ζ 0 0 0).snoc (mN η)] ⊢ (mN η : Expr ζ 0 1) : .sort (.succ .zero) := mN_typed hn
  have hΓ : E[(Ctx.nil : Ctx ζ 0 0 0).snoc (mN η)] ⊢ ok := (show E[(Ctx.nil : Ctx ζ 0 0 0)] ⊢ ok from .nil).snoc ⟨_, hT⟩
  have hγ : CtxVal E M H ν0 .nil Fin.elim0 := trivial
  have hmem : ∀ k, M.Mem (vnum H η k) (M.decode (den E M H ν0 .nil (mN η) Fin.elim0)) := fun k => by
    rw [← den_lit (E := E) (Γ := .nil) (γ := Fin.elim0) k]
    exact (snd hE HS .nil (NaturalModel.Struct3.SK.NT.natLit_typed hn k) trivial).2
  let body : M.Obj → M.Obj := fun x => if h : ∃ k, x = vnum H η k then vnum H η (g h.choose) else vnum H η 0
  have hbody : ∀ k, body (vnum H η k) = vnum H η (g k) := fun k => by
    have h : ∃ j, vnum H η k = vnum H η j := ⟨k, rfl⟩
    show dite _ _ _ = _
    rw [dite_eq_left h, ← hinj _ _ h.choose_spec]
  have hB : ∀ x : M.Elt (M.decode (den E M H ν0 .nil (mN η) Fin.elim0)), M.Mem (body (M.enc _ x)) ⟨(Metalean.Level.succ .zero : Metalean.Level 0).eval ν0,
      M.decodeAt _ (den E M H ν0 ((Ctx.nil : Ctx ζ 0 0 0).snoc (mN η)) (mN η) (Fin.snoc (α := fun _ => M.Obj) Fin.elim0 (M.enc _ x)))⟩ := fun x => by
    rw [← decode_of_typ hE HS hΓ hT' (ctxVal_snoc hγ x), den_mN (Γ := (Ctx.nil : Ctx ζ 0 0 0).snoc (mN η))]
    show M.Mem (dite _ _ _) _
    split <;> exact hmem _
  have ho : M.Mem (M.lam (M.decode (den E M H ν0 .nil (mN η) Fin.elim0)) ((Metalean.Level.succ .zero : Metalean.Level 0).eval ν0) body) (M.decode (den E M H ν0 .nil (natFn η) Fin.elim0)) := by
    rw [den_forallE_eq hE hΓ hT', M.decode_tyVal]
    exact M.lam_mem _ _ hB
  have happ : ∀ k, M.app (M.lam (M.decode (den E M H ν0 .nil (mN η) Fin.elim0)) ((Metalean.Level.succ .zero : Metalean.Level 0).eval ν0) body) (vnum H η k) = vnum H η (g k) := fun k => by
    obtain ⟨x, hx⟩ := hmem k
    rw [← hx, M.beta _ _ x hB, hx, hbody]
  refine ⟨_, ho, happ, compR_val ρ hc ((relO_forallE_iff hE HS .nil hT hT' (Nat.succ_ne_zero _) trivial ho _).2 ⟨hc, fun x vx hvx hx => ?_⟩)⟩
  obtain ⟨k, rfl, rfl⟩ := nat_canon hE HB hn hA' hN _ _ _ (Nat.le_refl _) hvx hx
  rw [happ, den_mN]
  refine compR_fwd (fun r h => ?_) (compR_val ρ (hv (g k)) (relO_numG hE HS HB hn hA hN hv (g k)))
  obtain rfl := NaturalModel.SetModel.Real.Ev.det h (hv (g k)).1.1
  exact hr k

end model

/-- **`io.g` realizes `g` in the model.** The premises are those of `value_of_erG` on the environment, and that λ□ declares `io.g` without a body. For every
`g` there are names `N` and a set model `M` of the environment, over the evaluation with `g` at `io.g`, with a function `o : Nat → Nat` that has the values of
`g` at the numerals and is realized by the constant `io.g`. The laws of the blocks hold in it, as in the model of `value_of_erG`. -/
theorem client_real {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible) {ζ : Sigs} {P : List ConstantInfo} {E : Env ζ}
    {B : Binds ζ} {T : Prop} {LU L : GlobalDeclarations} (EU : EnvUR T LU L) (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hQ : EqOK E B)
    (hTM : NaturalModel.Tower.Cmp.TowerModels hm hi E) {ηN : Head ζ (.inductive nSig)} (hNat : B ``Nat = some (.ind ηN 0))
    (hn : (E.get ηN).block = nBlock) {decls : List ConstantInfo} (hsub : SubEnv decls P) (hnat : natCk decls LU = true)
    (hcK : lookupConst LU cK = some ⟨none⟩) (S₀ : List At) (g : ℕ → ℕ) :
    ∃ (N : Names ζ) (nf : NameFam) (H : HeadSem ζ (MR hm hi (ρUg g (mapLenvA LU) (strictGood_RUg EU.mapA g)))), NamesOfG P B N ∧
      Models (Multi.QL hm hi _) (IndG hm hi nf) E H ∧ BlockLaws E H (SR hm hi _) N (declAllow (mapLenvA LU) N (KeptBy B S₀)) ∧
      ∃ o, (MR hm hi _).Mem o ((MR hm hi _).decode (den E _ H ν0 .nil (natFn ηN) Fin.elim0)) ∧
        (∀ k, (MR hm hi _).app o (den E _ H ν0 .nil (natLitM ηN k) Fin.elim0) = den E _ H ν0 .nil (natLitM ηN (g k)) Fin.elim0) ∧
        Comp (SR hm hi _) ((MR hm hi _).decode (den E _ H ν0 .nil (natFn ηN) Fin.elim0)) o (.const cK) := by
  obtain ⟨N, hN⟩ := exists_names henv
  have hnat' := hnat
  unfold natCk at hnat'
  split at hnat'
  case h_2 => cases hnat'
  rename_i iv hiv
  simp only [Bool.and_eq_true] at hnat'
  obtain ⟨⟨hid, hdf⟩, hdt⟩ := hnat'
  have hid := iidB_eq hid
  have hivP := OracleWhnf.findConst_sub hsub hiv
  have W := wenv_main henv hE hQ hN hsub (lenv := LU) (S := (.nil : List At))
  have hd := declaredBlock_mapA (declB_snd W hivP hNat hdf)
  have hd' := declaredBlock_mapA (declB_snd W hivP hNat hdt)
  obtain ⟨o0, ho0, hN0⟩ := lit_ctors W hNat hivP 0
  obtain ⟨o1, ho1, hN1⟩ := lit_ctors W hNat hivP 1
  obtain rfl : o0 = .nil := by
    obtain ⟨-, -, -, -, -, -, -, hp⟩ := ho0
    exact List.length_eq_zero_iff.1 (by rw [hp.length_eq]; rfl)
  obtain rfl : o1 = 0 :: .nil := by
    obtain ⟨-, -, -, -, -, -, -, hp⟩ := ho1
    exact List.perm_singleton.1 hp
  have hNN : NatNames N ηN := ⟨⟨congrArg CtorName.npars hN0, congrArg CtorName.order hN0⟩,
    ⟨congrArg CtorName.npars hN1, (congrArg CtorName.order hN1).trans rfl⟩⟩
  have hnum : ∀ k, numG N ηN k = numP k := by
    intro k
    induction k with
    | zero =>
      show LBTerm.construct (N.ctor ηN 0 0).ind (N.ctor ηN 0 0).tag List.nil = _
      rw [show N.ctor ηN 0 0 = _ from hN0]
      show LBTerm.construct (WCtx.iid iv) 0 List.nil = _
      rw [hid]; rfl
    | succ k ih =>
      show LBTerm.app (.construct (N.ctor ηN 0 1).ind (N.ctor ηN 0 1).tag List.nil) (numG N ηN k) = _
      rw [show N.ctor ηN 0 1 = _ from hN1, ih]
      show LBTerm.app (.construct (WCtx.iid iv) 1 List.nil) _ = _
      rw [hid]; rfl
  obtain ⟨nf, hnf⟩ := exists_nameFam E N.ctor
  obtain ⟨H, hM⟩ := hTM (LBCount.lift_mk_LBTerm_lt (hi 0)) (kleene.{u} (ρUg g (mapLenvA LU) (strictGood_RUg EU.mapA g))) (WG hm hi nf)
  have HB := blockLaws_of_models hm hi hE hM (declOK_declAllow (ρ := ρUg g (mapLenvA LU) (strictGood_RUg EU.mapA g)) rfl N (KeptBy B S₀))
    fun η _ _ => hnf η
  have HS : HeadSound E _ H ν0 := headSound_of_ok hE (hM.ok hE) ν0
  have hl : lookupConst (mapLenvA LU) cK = some ⟨none⟩ := by rw [lookupConst_mapA, hcK]; rfl
  have hc : LBEvalS (RUg g) defaultFlags (mapLenvA LU) (.const cK) (.const cK) := .axConst hl (RUg_cK g) Nat.one_pos
  obtain ⟨o, h1, h2, h3⟩ := comp_client hE HS HB hn hd' hd hNN (g := g) (c := cK)
    (fun k => by
      rw [hnum]
      exact ⟨⟨evR_numP EU.mapA k, fun w hw => NaturalModel.SetModel.Real.Ev.det hw (evR_numP EU.mapA k)⟩, numP_closed k⟩)
    (fun j k h => NaturalModel.Tower.Cmp.lit_inj hE hn ⟨_, _, _, H, hM⟩ j k ((den_lit j).trans (h.trans (den_lit k).symm)))
    ⟨⟨hc, fun w hw => NaturalModel.SetModel.Real.Ev.det hw hc⟩, rfl⟩
    fun k => by
      rw [hnum, hnum]
      exact LBEvalS.axFull (vs := List.nil) hc hl (RUg_cK g) rfl (evR_numP EU.mapA k) (gC_numP g k)
  exact ⟨N, nf, H, hN, hM, HB, o, h1, fun k => by rw [den_lit, den_lit]; exact h2 k, h3⟩

end NaturalModel.E4.Gen.Mach
