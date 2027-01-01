import Middle.LcnfCert.Eval

/-!
# Values at type codes

* `eval_fmap`: evaluation is kept when free variables are replaced by closed terms; `closeΩ_eval` its instance.
* `vrt_mu`: `VRT` at an inductive block, field by field, without the auxiliary relations `MuR` and `FldsR`.
* **`vrt_subst`**: substitution of type parameters is their interpretation.
* **`vrt_cand`**: every type code is a candidate: closed values only, and closed under the unwinding of fixpoints.
-/

open Lean Lean.Compiler.LCNF EraseProof
open LcnfProof LcnfProof.KlSim LcnfProof.KlSim.UnwindP NaturalModel.Unwind

set_option linter.unusedVariables false
set_option autoImplicit false

namespace LcnfGen

local notation "[]" => List.nil

/-! ## 1. Evaluation and closed terms for free variables -/

theorem headOf_ne_fvar {lenv : GlobalDeclarations} : ∀ {v r : LBTerm}, LBEval defaultFlags lenv v r →
    ∀ x, headOf v ≠ .fvar x
  | .app f a, _, h, x => by
    obtain ⟨⟨f', hf⟩, -⟩ := app_inv h
    exact headOf_ne_fvar hf x
  | .fvar y, _, h, x => by
    cases h with
    | atom h => simp [lbAtom] at h
  | .box, _, _, _ | .bvar _, _, _, _ | .lambda .., _, _, _ | .letIn .., _, _, _ | .const _, _, _, _
  | .construct .., _, _, _ | .case .., _, _, _ | .proj .., _, _, _ | .fix .., _, _, _ | .prim _, _, _, _ => by
    simp [headOf]

section Fmap
variable {g : FVarId → LBTerm}

theorem tag_fmap {t : LBTerm} (h : ∀ x, t ≠ .fvar x) : tagOf (fmap g t) = tagOf t := by
  cases t with
  | fvar x => exact absurd rfl (h x)
  | _ => rfl

theorem headOf_fmap : ∀ {t : LBTerm}, (∀ x, headOf t ≠ .fvar x) → headOf (fmap g t) = fmap g (headOf t)
  | .app f _, h => by simp only [fmap, headOf]; exact headOf_fmap (t := f) h
  | .fvar x, h => absurd rfl (h x)
  | .box, _ | .bvar _, _ | .lambda .., _ | .letIn .., _ | .const _, _ | .construct .., _ | .case .., _ | .proj .., _
  | .fix .., _ | .prim _, _ => rfl

theorem cunfold_fmapD (hg : ∀ x, closedn 0 (g x) = true) (D : List (@FixDef LBTerm)) (i : Nat) :
    cunfoldFix (fmapD g D) i = (cunfoldFix D i).map fun p => (p.1, fmap g p.2) := by
  have hs : fixSubst (fmapD g D) = (fixSubst D).map (fmap g) := by
    simp [fixSubst, length_fmapD, fmap]
  have hD : fmapD g D = D.map fun d => { d with body := fmap g d.body } := by
    clear hs
    induction D with
    | nil => rfl
    | cons d D ih => obtain ⟨n, b, r⟩ := d; simp [fmapD, ih]
  unfold cunfoldFix
  rw [hs, hD]
  simp only [List.getElem?_map, Option.map_map]
  cases D[i]? with
  | none => rfl
  | some d => simp [fmap_substl hg]

/-- **Evaluation is kept when free variables are replaced by closed terms**: no evaluation reads a free variable. -/
theorem eval_fmap {lenv : GlobalDeclarations} (hcl : LenvClosed lenv) (hg : ∀ x, closedn 0 (g x) = true) {t v : LBTerm}
    (h : LBEval defaultFlags lenv t v) : LBEval defaultFlags lenv (fmap g t) (fmap g v) := by
  induction h using LBEval.ind with
  | box _ _ ih₁ ih₂ => exact .box ih₁ ih₂
  | beta _ _ _ ih₁ ih₂ ih₃ => rw [fmap_csubst hg] at ih₃; exact .beta ih₁ ih₂ ih₃
  | zeta _ _ ih₁ ih₂ => rw [fmap_csubst hg] at ih₂; exact .zeta ih₁ ih₂
  | @iota _ ind c args pars cdecl brs br res h₁ _ h₃ h₄ h₅ h₆ _ ih₁ ih₂ =>
    rw [fmap_mkApps] at ih₁
    refine .iota (args := args.map (fmap g)) (br := (br.1, fmap g br.2)) h₁ ih₁ h₃ ?_ (by simpa using h₅) (by simpa using h₆) ?_
    · show (fmapB g brs)[c]? = _
      rw [fmapB_eq, List.getElem?_map, h₄]; rfl
    · rw [iotaRed, fmap_substl hg] at ih₂
      rw [iotaRed, ← List.map_drop, ← List.map_reverse]; exact ih₂
  | iotaBlock h₁ => cases h₁
  | @iotaSing _ _ _ _ n f _ h₁ _ h₃ h₄ _ ih₁ ih₂ =>
    subst h₄
    rw [fmap_substl hg, List.map_replicate] at ih₂
    exact .iotaSing (n := n) (f := fmap g f) h₁ ih₁ h₃ rfl ih₂
  | @fix _ mfix idx argsv _ _ fn _ h₁ _ _ h₄ _ ih₁ ih₂ ih₃ =>
    rw [fmap_mkApps] at ih₁
    refine .fix (mfix := fmapD g mfix) (fn := fmap g fn) h₁ ih₁ ih₂ ?_ ?_
    · rw [cunfold_fmapD hg, h₄]; simp
    · simp only [fmap, fmap_mkApps] at ih₃; exact ih₃
  | @fixValue _ mfix idx argsv _ _ narg fn h₁ _ _ h₄ h₅ ih₁ ih₂ =>
    rw [fmap_mkApps] at ih₁
    simp only [fmap, fmap_mkApps]
    exact .fixValue (fn := fmap g fn) h₁ ih₁ ih₂ (by rw [cunfold_fmapD hg, h₄]; rfl) (by simpa using h₅)
  | fix' h₁ => cases h₁
  | delta h₁ h₂ _ ih =>
    refine .delta h₁ h₂ ?_
    have e : fmap g _ = _ := (fmap_congr (g := g) (h := .fvar) _ fun x hx => by
      rw [(hcl _ _ _ h₁ h₂).2 x] at hx; cases hx).trans (fmap_fvar _)
    rw [e] at ih; exact ih
  | @proj _ args cdecl a _ p h₁ _ h₃ h₄ h₅ _ ih₁ ih₂ =>
    rw [fmap_mkApps] at ih₁
    exact .proj (args := args.map (fmap g)) (a := fmap g a) h₁ ih₁ h₃ (by simpa using h₄)
      (by rw [List.getElem?_map, h₅]; rfl) ih₂
  | projBlock h₁ => cases h₁
  | projProp h₁ _ h₃ ih₁ => exact .projProp h₁ ih₁ h₃
  | construct h₁ h₂ _ h₄ _ ih₁ ih₂ =>
    rw [fmap_mkApps] at ih₁
    simp only [fmap, fmap_mkApps]
    exact .construct h₁ h₂ ih₁ (by simpa using h₄) ih₂
  | constructBlock h₁ => cases h₁
  | @appCong f f' a a' hf h₂ _ ih₁ ih₂ =>
    refine .appCong ih₁ ?_ ih₂
    have hh := headOf_ne_fvar (LBEval.idem hf)
    have ht : tagOf (fmap g f') = tagOf f' := tag_fmap fun x e => hh x (by rw [e]; rfl)
    have hth : tagOf (headOf (fmap g f')) = tagOf (headOf f') := by rw [headOf_fmap hh, tag_fmap hh]
    simp only [isFixApp, isLambdaT_tag, isFixT_tag, isBoxT_tag, isConstructApp_tag, isPrimApp_tag] at h₂ ⊢
    rw [ht, hth]; exact h₂
  | prim => exact .prim
  | @atom t h =>
    refine .atom ?_
    cases t with
    | fvar x => simp [lbAtom] at h
    | construct i c args =>
      cases args with
      | nil => exact h
      | cons a as => simp [lbAtom] at h ⊢
    | _ => exact h

end Fmap

/-! ## 2. `closeΩ` -/

theorem omegaF_closed (x : FVarId) :
    closedn 0 (fsubF (((⟨.str .anonymous "_lbomega"⟩ : FVarId), omegaC) :: []) x) = true := by
  rw [fsubF_cons]
  split
  · rfl
  · rfl

/-- **An evaluation of an approximation is one with the diverging closed term in it.** -/
theorem closeΩ_eval {lenv : GlobalDeclarations} (hcl : LenvClosed lenv) {t v : LBTerm}
    (h : LBEval defaultFlags lenv t v) : LBEval defaultFlags lenv (closeΩ t) (closeΩ v) :=
  eval_fmap hcl omegaF_closed h

theorem closeΩ_noFV {t : LBTerm} (h : ∀ x, hasFVar x t = false) : closeΩ t = t := fsub_noFV h _

theorem closeΩ_mkApps (f : LBTerm) (as : List LBTerm) : closeΩ (mkApps f as) = mkApps (closeΩ f) (as.map closeΩ) :=
  fsub_mkApps _ f as

section Skel
variable {G : Nat → Nat → LBTerm} (hG : FixVal G)
include hG

/-- The shapes that a filled skeleton with `closeΩ` has at a variable. -/
theorem closeΩ_fill_fvar (x : FVarId) : (∃ D i, closeΩ (fill G (.fvar x)) = .fix D i) ∨
    closeΩ (fill G (.fvar x)) = omegaC ∨ ∃ y, closeΩ (fill G (.fvar x)) = .fvar y := by
  rcases fill_fvar hG x with ⟨_, _, D, i, _, _, e⟩ | e
  · rw [e]; exact .inl ⟨_, _, rfl⟩
  · rw [e]
    refine .inr ?_
    show closeΩ (.fvar x) = omegaC ∨ _
    unfold closeΩ
    rw [fsub_eq]
    simp only [fmap, fsubF_cons, fsubF_nil]
    split
    · exact .inl rfl
    · exact .inr ⟨_, rfl⟩

theorem skel_app {S f a : LBTerm} (h : closeΩ (fill G S) = .app f a) :
    ∃ Sf Sa, S = .app Sf Sa ∧ closeΩ (fill G Sf) = f ∧ closeΩ (fill G Sa) = a := by
  cases S with
  | app Sf Sa =>
    simp only [fill] at h
    have h' : LBTerm.app (closeΩ (fill G Sf)) (closeΩ (fill G Sa)) = .app f a := h
    simp only [LBTerm.app.injEq] at h'
    exact ⟨Sf, Sa, rfl, h'.1, h'.2⟩
  | fvar x => rcases closeΩ_fill_fvar hG x with ⟨_, _, e⟩ | e | ⟨_, e⟩ <;> rw [e] at h <;> cases h
  | _ => simp [fill, closeΩ, fsub, fmap] at h

theorem skel_box {S : LBTerm} (h : closeΩ (fill G S) = .box) : S = .box := by
  cases S with
  | box => rfl
  | fvar x => rcases closeΩ_fill_fvar hG x with ⟨_, _, e⟩ | e | ⟨_, e⟩ <;> rw [e] at h <;> cases h
  | _ => simp [fill, closeΩ, fsub, fmap] at h

theorem skel_construct {S : LBTerm} {i : InductiveId} {c : Nat} (h : closeΩ (fill G S) = .construct i c []) :
    S = .construct i c [] := by
  cases S with
  | construct i' c' as =>
    cases as with
    | nil => simpa [fill, fillL, closeΩ, fsub, fmap, fmapL] using h
    | cons a as => simp [fill, fillL, closeΩ, fsub, fmap, fmapL] at h
  | fvar x => rcases closeΩ_fill_fvar hG x with ⟨_, _, e⟩ | e | ⟨_, e⟩ <;> rw [e] at h <;> cases h
  | _ => simp [fill, closeΩ, fsub, fmap] at h

theorem skel_ctor {i : InductiveId} {c : Nat} (args : List LBTerm) : ∀ {S : LBTerm},
    closeΩ (fill G S) = mkApps (.construct i c []) args →
    ∃ Ss, S = mkApps (.construct i c []) Ss ∧ Ss.map (fun s => closeΩ (fill G s)) = args := by
  induction args using List.reverseRecOn with
  | nil => intro S h; exact ⟨[], skel_construct hG h, rfl⟩
  | append_singleton as a ih =>
    intro S h
    rw [mkApps_snoc] at h
    obtain ⟨Sf, Sa, rfl, e1, e2⟩ := skel_app hG h
    obtain ⟨Ss, rfl, e3⟩ := ih e1
    exact ⟨Ss ++ (Sa :: []), by rw [mkApps_snoc], by simp [e3, e2]⟩

theorem skel_numL {iid : InductiveId} : ∀ {n : Nat} {S : LBTerm}, closeΩ (fill G S) = LM.Init.numL iid n →
    S = LM.Init.numL iid n
  | 0, S, h => skel_construct hG h
  | n + 1, S, h => by
    obtain ⟨Sf, Sa, rfl, e1, e2⟩ := skel_app hG (f := .construct iid 1 []) (a := LM.Init.numL iid n) h
    rw [skel_construct hG e1, skel_numL e2]; rfl

end Skel

/-! ## 3. Constructor values -/

theorem eval_ctor_args {lenv : GlobalDeclarations} {ind : InductiveId} {c : Nat} : ∀ (as : List LBTerm) {vs : List LBTerm},
    LBEval defaultFlags lenv (mkApps (.construct ind c []) as) (mkApps (.construct ind c []) vs) →
    as.length = vs.length ∧ ∀ (i : Nat) a v, as[i]? = some a → vs[i]? = some v → LBEval defaultFlags lenv a v := by
  intro as
  induction as using List.reverseRecOn with
  | nil =>
    intro vs h
    have : vs = [] := by
      generalize he : mkApps (.construct ind c []) vs = r at h
      cases h with
      | constructBlock h => cases h
      | atom _ => exact ((mkApps_construct_inj (as := vs) (as' := []) he).2.2)
    subst this
    exact ⟨rfl, fun i a v h => by simp at h⟩
  | append_singleton as a ih =>
    intro vs h
    rw [mkApps_snoc] at h
    generalize he : mkApps (.construct ind c []) vs = r at h
    have key : ∀ {u : LBTerm}, LBEval defaultFlags lenv (mkApps (.construct ind c []) as) u →
        headOf u = .construct ind c [] := by
      intro u hu
      obtain ⟨vs, rfl⟩ := ctor_eval_inv _ hu
      rw [headOf_mkApps]; rfl
    cases h with
    | box h1 _ => cases key h1
    | beta h1 _ _ => cases key h1
    | fix _ h1 _ _ _ => have := key h1; rw [headOf_mkApps] at this; cases this
    | fixValue _ h1 _ _ _ => have := key h1; rw [headOf_mkApps] at this; cases this
    | fix' h => cases h
    | @construct _ _ _ _ _ _ us _ a' _ _ h1 _ h2 =>
      have := key h1
      rw [headOf_mkApps] at this
      cases this
      rw [← mkApps_snoc] at he
      obtain rfl := (mkApps_construct_inj he).2.2
      obtain ⟨hl, hg⟩ := ih h1
      refine ⟨by simp [hl], fun i b v hb hv => ?_⟩
      by_cases hi : i < as.length
      · rw [List.getElem?_append_left hi] at hb
        rw [List.getElem?_append_left (hl ▸ hi)] at hv
        exact hg i b v hb hv
      · have hi' : i = as.length := by
          have := (List.getElem?_eq_some_iff.mp hb).1
          simp at this; omega
        subst hi'
        rw [List.getElem?_append_right (Nat.le_refl _)] at hb
        rw [hl, List.getElem?_append_right (Nat.le_refl _)] at hv
        simp at hb hv
        subst hb hv; exact h2
    | appCong h1 h2 _ =>
      have := key h1
      simp [isConstructApp, this] at h2
    | atom h => simp [lbAtom] at h

/-- The arguments of a constructor value are values. -/
theorem kval_args {T : Tab} {ind : InductiveId} {c : Nat} {as : List LBTerm} (h : KVal T (mkApps (.construct ind c []) as)) :
    ∀ a ∈ as, KVal T a := by
  intro a ha
  obtain ⟨h1, h2, h3⟩ := h
  rw [closedn_mkApps, Bool.and_eq_true, List.all_eq_true] at h1
  obtain ⟨i, hi⟩ := List.getElem?_of_mem ha
  exact ⟨h1.2 a ha, fun y => (nofv_mkApps.mp (h2 y)).2 a ha, (eval_ctor_args as h3).2 i a a hi hi⟩

theorem kval_ctor {T : Tab} {ind : InductiveId} {c : Nat} {as : List LBTerm} {m : MutualInductiveBody}
    {i : OneInductiveBody} {cd : ConstructorBody} (hl : lookupCtor T.lenv ind c = some (m, i, cd))
    (hn : as.length ≤ m.npars + cd.nargs) (h : ∀ a ∈ as, KVal T a) : KVal T (mkApps (.construct ind c []) as) := by
  refine ⟨?_, fun y => ?_, ctor_self hl as hn fun a ha => (h a ha).2.2⟩
  · rw [closedn_mkApps, Bool.and_eq_true, List.all_eq_true]
    exact ⟨rfl, fun a ha => (h a ha).1⟩
  · exact nofv_mkApps.mpr ⟨rfl, fun a ha => (h a ha).2.1 y⟩

theorem kval_numL {T : Tab} (hT : TabOK T) (n : Nat) : KVal T (LM.Init.numL T.iid n) :=
  have h := VRelE.numL T n
  ⟨h.closed, h.noFV, h.self hT.nat⟩

theorem kval_box {T : Tab} : KVal T .box := ⟨rfl, fun _ => rfl, .atom rfl⟩

/-- Evaluation of a closed value. -/
theorem KVal.eq {T : Tab} {v r : LBTerm} (h : KVal T v) (hr : LBEval defaultFlags T.lenv v r) : r = v :=
  Test.LBEval.deterministic hr h.2.2

/-! ## 4. `VRT` at an inductive block -/

theorem sizeOf_field {bl : Block} {j : Nat} {cs : List (Name × List RT)} {n : Name} {Fs : List RT} {A : RT}
    (h1 : bl[j]? = some cs) (h2 : (n, Fs) ∈ cs) (h3 : A ∈ Fs) : sizeOf A < sizeOf bl := by
  have e1 := List.sizeOf_lt_of_mem (List.mem_of_getElem? h1)
  have e2 := List.sizeOf_lt_of_mem h2
  have e3 := List.sizeOf_lt_of_mem h3
  simp only [Prod.mk.sizeOf_spec] at e2
  omega

/-- A constructor of the sort `j` of the block and its arguments. -/
structure CtorAt (T : Tab) (bl : Block) (j : Nat) (name : Name) (Fs : List RT) (ind : InductiveId) (c np nf : Nat) : Prop where
  sort : ∃ cs, bl[j]? = some cs ∧ (name, Fs) ∈ cs
  notNat : ind ≠ T.iid
  cn : T.cn ind c = some name
  nz : name ≠ ``Nat.zero
  ns : name ≠ ``Nat.succ
  ctor : T.P.ctor? name = some (np, nf)
  len : Fs.length = np + nf
  look : ∃ m i cd, lookupCtor T.lenv ind c = some (m, i, cd) ∧ m.npars = np ∧ cd.nargs = nf ∧ i.propositional = false

theorem fldsR_iff {T : Tab} {I : RT → SemR} {bl : Block} : ∀ {Fs : List RT} {vs : List LBTerm} {ws : List Val},
    FldsR T I bl Fs vs ws ↔ vs.length = Fs.length ∧ ws.length = Fs.length ∧
      ∀ (i : Nat) A v w, Fs[i]? = some A → vs[i]? = some v → ws[i]? = some w →
        (∃ k, A = .self k ∧ MuR T I bl k v w) ∨ ((∀ k, A ≠ .self k) ∧ I A v w)
  | [], vs, ws => by
    constructor
    · intro h; cases h; exact ⟨rfl, rfl, fun i A v w h => by simp at h⟩
    · rintro ⟨h1, h2, -⟩
      rw [List.length_eq_zero_iff.mp h1, List.length_eq_zero_iff.mp h2]; exact .nil
  | A :: Fs, vs, ws => by
    constructor
    · intro h
      cases h with
      | self h hs =>
        obtain ⟨h1, h2, h3⟩ := fldsR_iff.mp hs
        refine ⟨by simp [h1], by simp [h2], fun i B v w e1 e2 e3 => ?_⟩
        cases i with
        | zero => cases e1; cases e2; cases e3; exact .inl ⟨_, rfl, h⟩
        | succ i => exact h3 i B v w e1 e2 e3
      | ty hn h hs =>
        obtain ⟨h1, h2, h3⟩ := fldsR_iff.mp hs
        refine ⟨by simp [h1], by simp [h2], fun i B v w e1 e2 e3 => ?_⟩
        cases i with
        | zero => cases e1; cases e2; cases e3; exact .inr ⟨hn, h⟩
        | succ i => exact h3 i B v w e1 e2 e3
    · rintro ⟨h1, h2, h3⟩
      match vs, ws, h1, h2 with
      | v :: vs, w :: ws, h1, h2 =>
        have hs : FldsR T I bl Fs vs ws := fldsR_iff.mpr ⟨by simpa using h1, by simpa using h2,
          fun i B v w e1 e2 e3 => h3 (i + 1) B v w e1 e2 e3⟩
        rcases h3 0 A v w rfl rfl rfl with ⟨k, rfl, h⟩ | ⟨hn, h⟩
        · exact .self h hs
        · exact .ty hn h hs

theorem fldTy_of_ne {bl : Block} {A : RT} (h : ∀ k, A ≠ .self k) : fldTy bl A = A := by
  cases A with
  | self k => exact absurd rfl (h k)
  | _ => rfl

/-- **`VRT` at a sort of a block**: a constructor of the sort with arguments related at the types of its fields. -/
theorem vrt_mu {T : Tab} {σ : Nat → SemR} {bl : Block} {j : Nat} {v : LBTerm} {w : Val} :
    VRT T σ (.mu bl j) v w ↔ ∃ name Fs ind c np nf args ws, CtorAt T bl j name Fs ind c np nf ∧
      v = mkApps (.construct ind c []) args ∧ w = .ctor name ws ∧ args.length = Fs.length ∧ ws.length = Fs.length ∧
      ∀ (i : Nat) A a u, Fs[i]? = some A → args[i]? = some a → ws[i]? = some u → VRT T σ (fldTy bl A) a u := by
  constructor
  · intro h
    simp only [VRT] at h
    cases h with
    | @ctor _ cs name Fs ind c np nf args ws m i cd h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hF =>
      obtain ⟨l1, l2, hf⟩ := fldsR_iff.mp hF
      refine ⟨name, Fs, ind, c, np, nf, args, ws, ⟨⟨cs, h1, h2⟩, h3, h4, h5, h6, h7, h8, m, i, cd, h9, h10, h11, h12⟩,
        rfl, rfl, l1, l2, fun i A a u e1 e2 e3 => ?_⟩
      rcases hf i A a u e1 e2 e3 with ⟨k, rfl, h⟩ | ⟨hn, h⟩
      · show VRT T σ (.mu bl k) a u
        simp only [VRT]; exact h
      · rw [fldTy_of_ne hn]
        rw [dite_eq_left (sizeOf_field h1 h2 (List.mem_of_getElem? e1))] at h
        exact h
  · rintro ⟨name, Fs, ind, c, np, nf, args, ws, ⟨⟨cs, h1, h2⟩, h3, h4, h5, h6, h7, h8, m, i, cd, h9, h10, h11, h12⟩,
      rfl, rfl, l1, l2, hf⟩
    simp only [VRT]
    refine .ctor h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 (fldsR_iff.mpr ⟨l1, l2, fun i A a u e1 e2 e3 => ?_⟩)
    have h := hf i A a u e1 e2 e3
    by_cases hk : ∃ k, A = .self k
    · obtain ⟨k, rfl⟩ := hk
      refine .inl ⟨k, rfl, ?_⟩
      have h' : VRT T σ (.mu bl k) a u := h
      simp only [VRT] at h'; exact h'
    · have hn : ∀ k, A ≠ .self k := fun k e => hk ⟨k, e⟩
      rw [fldTy_of_ne hn] at h
      exact .inr ⟨hn, by rw [dite_eq_left (sizeOf_field h1 h2 (List.mem_of_getElem? e1))]; exact h⟩

/-! ## 5. Substitution of type parameters -/

section RTSubst
variable {τ : Nat → RT}

theorem substL_eq : ∀ As : List RT, substL τ As = As.map (·.subst τ)
  | [] => rfl
  | A :: As => by simp [substL, substL_eq As]

theorem substC_eq : ∀ cs : List (Name × List RT), substC τ cs = cs.map fun p => (p.1, p.2.map (·.subst τ))
  | [] => rfl
  | (n, Fs) :: cs => by simp [substC, substC_eq cs, substL_eq]

theorem substB_get : ∀ (bl : Block) (j : Nat), (substB τ bl)[j]? = (bl[j]?).map (substC τ)
  | [], _ => rfl
  | cs :: bl, 0 => rfl
  | cs :: bl, j + 1 => by simpa [substB] using substB_get bl j

theorem fldTy_subst (hτ : ∀ i k, τ i ≠ .self k) (bl : Block) (A : RT) :
    fldTy (substB τ bl) (A.subst τ) = (fldTy bl A).subst τ := by
  cases A with
  | var i => exact fldTy_of_ne (hτ i)
  | _ => rfl

theorem ctorAt_subst {T : Tab} {bl : Block} {j : Nat} {name : Name} {Fs' : List RT} {ind : InductiveId} {c np nf : Nat} :
    CtorAt T (substB τ bl) j name Fs' ind c np nf ↔ ∃ Fs, Fs' = Fs.map (·.subst τ) ∧ CtorAt T bl j name Fs ind c np nf := by
  constructor
  · rintro ⟨⟨cs', h1, h2⟩, h3, h4, h5, h6, h7, h8, h9⟩
    rw [substB_get, Option.map_eq_some_iff] at h1
    obtain ⟨cs, h1, rfl⟩ := h1
    rw [substC_eq, List.mem_map] at h2
    obtain ⟨⟨n, Fs⟩, h2, e⟩ := h2
    cases e
    exact ⟨Fs, rfl, ⟨⟨cs, h1, h2⟩, h3, h4, h5, h6, h7, by simpa using h8, h9⟩⟩
  · rintro ⟨Fs, rfl, ⟨cs, h1, h2⟩, h3, h4, h5, h6, h7, h8, h9⟩
    refine ⟨⟨substC τ cs, by rw [substB_get, h1]; rfl, ?_⟩, h3, h4, h5, h6, h7, by simpa using h8, h9⟩
    rw [substC_eq]
    exact List.mem_map.mpr ⟨_, h2, rfl⟩

end RTSubst

theorem sizeOf_mem_val {ws : List Val} {name : Name} {i : Nat} {u : Val} (h : ws[i]? = some u) :
    sizeOf u < sizeOf (Val.ctor name ws) := by
  have := List.sizeOf_lt_of_mem (List.mem_of_getElem? h)
  simp only [Val.ctor.sizeOf_spec]; omega

/-- **Substitution of type parameters is their interpretation.** -/
theorem vrt_subst {T : Tab} {σ : Nat → SemR} {τ : Nat → RT} (hτ : ∀ i k, τ i ≠ .self k) (A : RT) (v : LBTerm) (w : Val) :
    VRT T σ (A.subst τ) v w ↔ VRT T (fun i => VRT T σ (τ i)) A v w := by
  induction hn : sizeOf A using Nat.strongRecOn generalizing A v w with
  | ind n ih =>
    subst hn
    cases A with
    | top => simp only [RT.subst, VRT]
    | erased => simp only [RT.subst, VRT]
    | nat => simp only [RT.subst, VRT]
    | self k => simp only [RT.subst, VRT]
    | var i => simp only [RT.subst, VRT]
    | arr a b =>
      have ha := fun v w => ih (sizeOf a) (by simp only [RT.arr.sizeOf_spec]; omega) a v w rfl
      have hb := fun v w => ih (sizeOf b) (by simp only [RT.arr.sizeOf_spec]; omega) b v w rfl
      simp only [RT.subst, VRT, ha, hb]
    | mu bl j =>
      have ih' := fun (B : RT) (hB : sizeOf B < sizeOf bl) =>
        ih (sizeOf B) (by simp only [RT.mu.sizeOf_spec]; omega) B
      clear ih
      induction hw : sizeOf w using Nat.strongRecOn generalizing j v w with
      | ind m ihw =>
        subst hw
        have hfld : ∀ {name Fs ind c np nf ws} (i : Nat) (A : RT) a u, CtorAt T bl j name Fs ind c np nf → w = .ctor name ws →
            Fs[i]? = some A → ws[i]? = some u →
            (VRT T σ ((fldTy bl A).subst τ) a u ↔ VRT T (fun i => VRT T σ (τ i)) (fldTy bl A) a u) := by
          intro name Fs ind c np nf ws i A a u hc e e1 e3
          by_cases hk : ∃ k, A = .self k
          · obtain ⟨k, rfl⟩ := hk
            exact ihw (sizeOf u) (by rw [e]; exact sizeOf_mem_val e3) a u k rfl
          · obtain ⟨cs, h1, h2⟩ := hc.sort
            rw [fldTy_of_ne fun k e => hk ⟨k, e⟩]
            exact ih' A (sizeOf_field h1 h2 (List.mem_of_getElem? e1)) a u rfl
        have e : (RT.mu bl j).subst τ = .mu (substB τ bl) j := by simp only [RT.subst]
        rw [e, vrt_mu, vrt_mu]
        constructor
        · rintro ⟨name, Fs', ind, c, np, nf, args, ws, hc, rfl, rfl, l1, l2, hf⟩
          obtain ⟨Fs, rfl, hc'⟩ := ctorAt_subst.mp hc
          refine ⟨name, Fs, ind, c, np, nf, args, ws, hc', rfl, rfl, by simpa using l1, by simpa using l2,
            fun i A a u e1 e2 e3 => ?_⟩
          have := hf i (A.subst τ) a u (by rw [List.getElem?_map, e1]; rfl) e2 e3
          rw [fldTy_subst hτ] at this
          exact (hfld i A a u hc' rfl e1 e3).mp this
        · rintro ⟨name, Fs, ind, c, np, nf, args, ws, hc, rfl, rfl, l1, l2, hf⟩
          refine ⟨name, _, ind, c, np, nf, args, ws, ctorAt_subst.mpr ⟨Fs, rfl, hc⟩, rfl, rfl, by simpa using l1,
            by simpa using l2, fun i A' a u e1 e2 e3 => ?_⟩
          rw [List.getElem?_map, Option.map_eq_some_iff] at e1
          obtain ⟨A, e1, rfl⟩ := e1
          rw [fldTy_subst hτ]
          exact (hfld i A a u hc rfl e1 e3).mpr (hf i A a u e1 e2 e3)

/-! ## 6. Every type code is a candidate -/

/-- One element of a finite list serves for all levels, when the property at a level gives it at the lower ones. -/
theorem exists_all_levels {α : Type} (P : Nat → α → Prop) (hP : ∀ k k' a, k' ≤ k → P k a → P k' a) :
    ∀ (l : List α), (∀ k, ∃ a ∈ l, P k a) → ∃ a ∈ l, ∀ k, P k a
  | [], h => by obtain ⟨_, ha, _⟩ := h 0; cases ha
  | a :: l, h => by
    by_cases ha : ∀ k, P k a
    · exact ⟨a, .head _, ha⟩
    · simp only [not_forall] at ha
      obtain ⟨k0, hk0⟩ := ha
      obtain ⟨b, hb, hbk⟩ := exists_all_levels P hP l fun k => by
        obtain ⟨b, hb, hbk⟩ := h (max k k0)
        rcases List.mem_cons.mp hb with rfl | hb
        · exact absurd (hP _ _ _ (Nat.le_max_right _ _) hbk) hk0
        · exact ⟨b, hb, hP _ _ _ (Nat.le_max_left _ _) hbk⟩
      exact ⟨b, .tail _ hb, hbk⟩

theorem vrt_val {T : Tab} (hT : TabOK T) {σ : Nat → SemR} (hσ : ∀ i, Cand T (σ i)) (A : RT) (v : LBTerm) (w : Val)
    (h : VRT T σ A v w) : KVal T v := by
  induction hn : sizeOf A using Nat.strongRecOn generalizing A v w with
  | ind n ih =>
    subst hn
    cases A with
    | top => simp only [VRT] at h; exact h
    | erased => simp only [VRT] at h; rw [h.1]; exact kval_box
    | nat => simp only [VRT] at h; obtain ⟨n, rfl, -⟩ := h; exact kval_numL hT n
    | self k => simp only [VRT] at h
    | var i => simp only [VRT] at h; exact (hσ i).val _ _ h
    | arr a b => simp only [VRT] at h; exact h.1
    | mu bl j =>
      have ih' := fun (B : RT) (hB : sizeOf B < sizeOf bl) =>
        ih (sizeOf B) (by simp only [RT.mu.sizeOf_spec]; omega) B
      clear ih
      induction hw : sizeOf w using Nat.strongRecOn generalizing j v w with
      | ind m ihw =>
        subst hw
        obtain ⟨name, Fs, ind, c, np, nf, args, ws, hc, rfl, rfl, l1, l2, hf⟩ := vrt_mu.mp h
        obtain ⟨m, i, cd, h9, h10, h11, -⟩ := hc.look
        refine kval_ctor h9 (by rw [l1, hc.len, h10, h11]) fun a ha => ?_
        obtain ⟨i, e2⟩ := List.getElem?_of_mem ha
        have hi : i < args.length := (List.getElem?_eq_some_iff.mp e2).1
        obtain ⟨A, e1⟩ : ∃ A, Fs[i]? = some A := ⟨_, List.getElem?_eq_getElem (by omega)⟩
        obtain ⟨u, e3⟩ : ∃ u, ws[i]? = some u := ⟨_, List.getElem?_eq_getElem (by omega)⟩
        have hr := hf i A a u e1 e2 e3
        by_cases hk : ∃ k, A = .self k
        · obtain ⟨k, rfl⟩ := hk
          exact ihw (sizeOf u) (sizeOf_mem_val e3) a u k hr rfl
        · obtain ⟨cs, h1, h2⟩ := hc.sort
          rw [fldTy_of_ne fun k e => hk ⟨k, e⟩] at hr
          exact ih' A (sizeOf_field h1 h2 (List.mem_of_getElem? e1)) a u hr rfl

theorem hge_noFV {v : LBTerm} (h : ∀ y, hasFVar y v = false) (k : Nat) : hge k v = true := hge_of_noFVar k v h

theorem fill_noFV (G : Nat → Nat → LBTerm) {v : LBTerm} (h : ∀ y, hasFVar y v = false) : fill G v = v :=
  fill_noHole G v fun k => hge_noFV h k

/-- The value of an application of closed values. -/
theorem kval_app {T : Tab} (hT : TabOK T) {f x r : LBTerm} (hf : KVal T f) (hx : KVal T x)
    (h : LBEval defaultFlags T.lenv (.app f x) r) : KVal T r := by
  refine ⟨NaturalModel.EraseSim2.LBEval.closed hT.closed rfl h ?_, fun y => eval_noFV hT.closed y h ?_, LBEval.idem h⟩
  · simp [closedn, hf.1, hx.1]
  · simp [hasFVar, hf.2.1 y, hx.2.1 y]

theorem vrt_adm {T : Tab} (hT : TabOK T) {σ : Nat → SemR} (hσ : ∀ i, Cand T (σ i)) (A : RT) : Adm T (VRT T σ A) := by
  intro defs v w hU hD hv hk
  induction hn : sizeOf A using Nat.strongRecOn generalizing A v w with
  | ind n ih =>
    subst hn
    have FA := fixVal_apxG defs
    cases A with
    | top => simp only [VRT]; exact hv
    | erased =>
      obtain ⟨S, -, e, h⟩ := hk 0
      simp only [VRT] at h ⊢
      obtain ⟨h1, h2⟩ := h
      rw [skel_box FA h1] at e
      exact ⟨e.symm, h2⟩
    | nat =>
      obtain ⟨S, -, e, h⟩ := hk 0
      simp only [VRT] at h ⊢
      obtain ⟨n, h1, h2⟩ := h
      rw [skel_numL FA h1, fill_noFV _ (kval_numL hT n).2.1] at e
      exact ⟨n, e.symm, h2⟩
    | self k => obtain ⟨S, -, -, h⟩ := hk 0; simp only [VRT] at h
    | var i =>
      simp only [VRT] at hk ⊢
      exact (hσ i).adm defs v w hU hD hv hk
    | arr a b =>
      simp only [VRT] at hk ⊢
      refine ⟨hv, fun x u hx r hr => ?_⟩
      have hxv := vrt_val hT hσ a x u hx
      obtain ⟨m, hm⟩ := simP hU hr
      have step : ∀ k, ∃ S', hge k S' = true ∧ fill (fixG defs) S' = r ∧
          ∃ n r', applyVal T.P n w (u :: []) = .ok r' ∧ VRT T σ b (closeΩ (fill (apxG defs) S')) r' := by
        intro k
        obtain ⟨S, h1, h2, h3⟩ := hk (k + m)
        obtain ⟨S', g1, g2, g3⟩ := hm k (.app S x) (by simp [hge, h1, hge_noFV hxv.2.1])
          (by simp only [fill, h2, fill_noFV _ hxv.2.1])
        refine ⟨S', g1, g2, h3.2 x u hx _ ?_⟩
        have := closeΩ_eval hT.closed g3
        simp only [fill, fill_noFV _ hxv.2.1] at this
        have e : closeΩ (.app (fill (apxG defs) S) x) = .app (closeΩ (fill (apxG defs) S)) x := by
          rw [show closeΩ (.app (fill (apxG defs) S) x) = .app (closeΩ (fill (apxG defs) S)) (closeΩ x) from rfl,
            closeΩ_noFV hxv.2.1]
        rw [e] at this; exact this
      obtain ⟨_, _, _, n0, r', hr', -⟩ := step 0
      refine ⟨n0, r', hr', ih (sizeOf b) (by simp only [RT.arr.sizeOf_spec]; omega) b r r' (kval_app hT hv hxv hr) (fun k => ?_) rfl⟩
      obtain ⟨S', g1, g2, n, r1, h1, h2⟩ := step k
      have e1 := applyVal_mono hr' (Nat.le_max_left n0 n)
      have e2 := applyVal_mono h1 (Nat.le_max_right n0 n)
      rw [e1] at e2
      cases e2
      exact ⟨S', g1, g2, h2⟩
    | mu bl j =>
      have ih' := fun (B : RT) (hB : sizeOf B < sizeOf bl) =>
        ih (sizeOf B) (by simp only [RT.mu.sizeOf_spec]; omega) B
      clear ih
      induction hw : sizeOf w using Nat.strongRecOn generalizing j v w with
      | ind m ihw =>
        subst hw
        -- the first level gives the constructor on both sides
        obtain ⟨S0, -, e0, h0⟩ := hk 0
        obtain ⟨name, Fs0, ind, c, np, nf, args0, ws, hc0, a0, rfl, l1, l2, -⟩ := vrt_mu.mp h0
        obtain ⟨Ss0, rfl, hS0⟩ := skel_ctor FA _ a0
        obtain ⟨cs, h1, -⟩ := hc0.sort
        rw [fill_mkApps] at e0
        have e0' : mkApps (.construct ind c []) (Ss0.map (fill (fixG defs))) = v := e0
        subst e0'
        have hlen : Ss0.length = ws.length := by
          have := congrArg List.length hS0
          simp only [List.length_map] at this; omega
        -- one list of field types for all levels
        have hall : ∃ F ∈ cs, ∀ k, F.1 = name ∧ CtorAt T bl j name F.2 ind c np nf ∧ ws.length = F.2.length ∧
            ∃ Ss : List LBTerm, Ss.length = F.2.length ∧ (∀ s ∈ Ss, hge k s = true) ∧
              Ss.map (fill (fixG defs)) = Ss0.map (fill (fixG defs)) ∧
              ∀ (i : Nat) A s u, F.2[i]? = some A → Ss[i]? = some s → ws[i]? = some u →
                VRT T σ (fldTy bl A) (closeΩ (fill (apxG defs) s)) u := by
          refine exists_all_levels _ ?_ cs fun k => ?_
          · rintro k k' F hkk ⟨p1, p2, p3, Ss, p4, p5, p6, p7⟩
            exact ⟨p1, p2, p3, Ss, p4, fun s hs => hge_mono hkk _ (p5 s hs), p6, p7⟩
          · obtain ⟨S, g1, g2, g3⟩ := hk k
            obtain ⟨name', Fs, ind', c', np', nf', args, ws', hc, a1, a2, l1', l2', hf⟩ := vrt_mu.mp g3
            cases a2
            obtain ⟨Ss, rfl, hSs⟩ := skel_ctor FA _ a1
            rw [fill_mkApps] at g2
            obtain ⟨rfl, rfl, hargs⟩ := mkApps_construct_inj (i := ind') (c := c') g2
            have hct := hc.ctor
            rw [hc0.ctor] at hct
            cases hct
            obtain ⟨cs', h1', h2'⟩ := hc.sort
            rw [h1] at h1'; cases h1'
            subst hSs
            refine ⟨(name, Fs), h2', rfl, hc, l2', Ss, by simpa using l1', ?_, hargs, fun i A s u e1 e2 e3 => ?_⟩
            · rw [hge_mkApps, Bool.and_eq_true, List.all_eq_true] at g1; exact g1.2
            · exact hf i A _ u e1 (by rw [List.getElem?_map, e2]; rfl) e3
        obtain ⟨⟨_, Fs⟩, hF, hall⟩ := hall
        obtain ⟨-, hc, l3, -⟩ := hall 0
        dsimp only at hc l3 hall
        refine vrt_mu.mpr ⟨name, Fs, ind, c, np, nf, _, ws, hc, rfl, rfl, by simp only [List.length_map]; omega, l3,
          fun i A a u e1 e2 e3 => ?_⟩
        have hav := kval_args hv a (List.mem_of_getElem? e2)
        have hlev : ∀ k, ∃ S, hge k S = true ∧ fill (fixG defs) S = a ∧
            VRT T σ (fldTy bl A) (closeΩ (fill (apxG defs) S)) u := by
          intro k
          obtain ⟨-, -, -, Ss, p4, p5, p6, p7⟩ := hall k
          rw [← p6, List.getElem?_map, Option.map_eq_some_iff] at e2
          obtain ⟨s, hs, rfl⟩ := e2
          exact ⟨s, p5 s (List.mem_of_getElem? hs), rfl, p7 i A s u e1 hs e3⟩
        by_cases hkk : ∃ k, A = .self k
        · obtain ⟨k, rfl⟩ := hkk
          exact ihw (sizeOf u) (sizeOf_mem_val e3) a u hav k hlev rfl
        · rw [fldTy_of_ne fun k e => hkk ⟨k, e⟩] at hlev ⊢
          obtain ⟨cs', h1', h2'⟩ := hc.sort
          exact ih' A (sizeOf_field h1' h2' (List.mem_of_getElem? e1)) a u hav hlev rfl

/-- **Every type code is a candidate**: closed values only, and closed under the unwinding of fixpoints. -/
theorem vrt_cand {T : Tab} (hT : TabOK T) {σ : Nat → SemR} (hσ : ∀ i, Cand T (σ i)) (A : RT) : Cand T (VRT T σ A) :=
  ⟨vrt_val hT hσ A, vrt_adm hT hσ A⟩

end LcnfGen
