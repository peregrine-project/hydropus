import Middle.LcnfCert.Lit.Mono
import Middle.LcnfCert.Lit.Let
import Middle.LcnfCert.Lit.Fix
import Middle.LcnfCert.Lit.Bin

/-!
# Bodies for the constants without a body

A run of the eraser in which some definitions are constants without a body gives a λ□ environment `L`. `setBodies bd L` has the bodies `bd` for
them. `ErasesDeps.addBodies`: if each new body is an erasure and all bodies use constants of a smaller rank only, then the erased dependencies in `L`
are erased dependencies in `setBodies bd L`, for the program in which these definitions have their bodies. The ranks are computed and checked
(`constsOK`); without them a chain of bodies could be infinite.

`envLit_setBodies`: two choices of the bodies, with the numerals and with compact terms for them, are related by `EnvLit`.
-/

open Lean Erasure EraseProof NaturalModel.LitSmall

namespace LcnfGen.Lit

local notation "[]" => List.nil

variable {F C : GlobalDeclarations} {i : InductiveId}

/-! ## More on `LitR` -/

mutual
theorem LitR.refl : ∀ t : LBTerm, LitR C i t t
  | .box => .box
  | .bvar n => .bvar n
  | .fvar x => .fvar x
  | .lambda _ b => .lambda (LitR.refl b)
  | .letIn _ v b => .letIn (LitR.refl v) (LitR.refl b)
  | .app f a => .app (LitR.refl f) (LitR.refl a)
  | .const k => .const k
  | .construct _ _ as => .construct (LitL.refl as)
  | .case _ d bs => .case (LitR.refl d) (LitB.refl bs)
  | .proj _ d => .proj (LitR.refl d)
  | .fix ds _ => .fix (LitD.refl ds)
  | .prim p => .prim p
theorem LitL.refl : ∀ as : List LBTerm, LitL C i as as
  | [] => .nil
  | a :: as => .cons (LitR.refl a) (LitL.refl as)
theorem LitB.refl : ∀ bs : List (List BinderName × LBTerm), LitB C i bs bs
  | [] => .nil
  | (_, b) :: bs => .cons (LitR.refl b) (LitB.refl bs)
theorem LitD.refl : ∀ ds : List (@FixDef LBTerm), LitD C i ds ds
  | [] => .nil
  | ⟨_, b, _⟩ :: ds => .cons (LitR.refl b) (LitD.refl ds)
end

theorem numL_noFVar (i : InductiveId) (y : FVarId) : ∀ k, hasFVar y (LM.Init.numL i k) = false
  | 0 => rfl
  | k + 1 => by simp [LM.Init.numL, hasFVar, hasFVarL, numL_noFVar i y k]

mutual
/-- `LitR` is kept when a free variable becomes a bound one. -/
theorem LitR.toBvar {x : FVarId} {t t' : LBTerm} : LitR C i t t' → ∀ k, LitR C i (_root_.toBvar x k t) (_root_.toBvar x k t')
  | .lit (k := n) e hs hf hv, k => by
    rw [e, TargetLift.toBvar_noFVar x _ k (numL_noFVar i x n), TargetLift.toBvar_noFVar x _ k (hf x)]
    exact .lit rfl hs hf hv
  | .box, _ => .box
  | .bvar n, _ => .bvar n
  | .fvar y, k => by
    simp only [_root_.toBvar]
    split
    · exact .bvar k
    · exact .fvar y
  | .const kn, _ => .const kn
  | .prim p, _ => .prim p
  | .lambda hb, k => .lambda (LitR.toBvar hb (k + 1))
  | .letIn hb hc, k => .letIn (LitR.toBvar hb k) (LitR.toBvar hc (k + 1))
  | .app hf ha, k => .app (LitR.toBvar hf k) (LitR.toBvar ha k)
  | .construct has, k => .construct (LitL.toBvar has k)
  | .case hd hbs, k => .case (LitR.toBvar hd k) (LitB.toBvar hbs k)
  | .proj hd, k => .proj (LitR.toBvar hd k)
  | .fix hds, k => by simp only [_root_.toBvar]; rw [← LitD.length hds]; exact .fix (LitD.toBvar hds _)
theorem LitL.toBvar {x : FVarId} {as as' : List LBTerm} : LitL C i as as' → ∀ k, LitL C i (toBvarList x k as) (toBvarList x k as')
  | .nil, _ => .nil
  | .cons ha has, k => .cons (LitR.toBvar ha k) (LitL.toBvar has k)
theorem LitB.toBvar {x : FVarId} {bs bs' : List (List BinderName × LBTerm)} : LitB C i bs bs' → ∀ k,
    LitB C i (toBvarAlts x k bs) (toBvarAlts x k bs')
  | .nil, _ => .nil
  | .cons hb hbs, k => .cons (LitR.toBvar hb _) (LitB.toBvar hbs k)
theorem LitD.toBvar {x : FVarId} {ds ds' : List (@FixDef LBTerm)} : LitD C i ds ds' → ∀ k,
    LitD C i (toBvarDefs x k ds) (toBvarDefs x k ds')
  | .nil, _ => .nil
  | .cons hb hds, k => .cons (LitR.toBvar hb k) (LitD.toBvar hds k)
end

/-! ## `constF` and `unwrapL` -/

section
variable {o : Option Kername} {x : FVarId}

mutual
theorem constF_csubst {a : LBTerm} (ha : constF o x a = a) : ∀ (t : LBTerm) (k : Nat),
    constF o x (csubst a k t) = csubst a k (constF o x t)
  | .const c, k => by
    simp only [csubst, constF]
    split <;> simp [csubst]
  | .lambda _ b, k => by simp [constF, csubst, constF_csubst ha b]
  | .letIn _ v b, k => by simp [constF, csubst, constF_csubst ha v, constF_csubst ha b]
  | .app f b, k => by simp [constF, csubst, constF_csubst ha f, constF_csubst ha b]
  | .construct _ _ as, k => by simp [constF, csubst, constFL_csubst ha as]
  | .case _ d bs, k => by simp [constF, csubst, constF_csubst ha d, constFB_csubst ha bs]
  | .proj _ d, k => by simp [constF, csubst, constF_csubst ha d]
  | .bvar n, k => by
    simp only [constF, csubst]
    split
    · exact ha
    · split <;> simp [constF]
  | .fix _ _, _ | .box, _ | .fvar _, _ | .prim _, _ => by simp [constF, csubst]
theorem constFL_csubst {a : LBTerm} (ha : constF o x a = a) : ∀ (as : List LBTerm) (k : Nat),
    constFL o x (csubstL a k as) = csubstL a k (constFL o x as)
  | [], _ => by simp [constFL, csubstL]
  | b :: as, k => by simp [constFL, csubstL, constF_csubst ha b, constFL_csubst ha as]
theorem constFB_csubst {a : LBTerm} (ha : constF o x a = a) : ∀ (bs : List (List BinderName × LBTerm)) (k : Nat),
    constFB o x (csubstB a k bs) = csubstB a k (constFB o x bs)
  | [], _ => by simp [constFB, csubstB]
  | (_, b) :: bs, k => by simp [constFB, csubstB, constF_csubst ha b, constFB_csubst ha bs]
end

theorem constF_numL (i : InductiveId) : ∀ k, constF o x (LM.Init.numL i k) = LM.Init.numL i k
  | 0 => rfl
  | k + 1 => by simp [LM.Init.numL, constF, constFL, constF_numL i k]

theorem constF_unwrapL {s : Nat → LBTerm} (hs : ∀ k, constF o x (s k) = s k) : ∀ (Ks : List Nat) {r u : LBTerm},
    unwrapL s Ks r = some u → unwrapL s Ks (constF o x r) = some (constF o x u)
  | [], _, _, h => by cases h; rfl
  | K :: Ks, r, u, h => by
    cases r with
    | letIn na v b =>
      show unwrapL s Ks (csubst (s K) 0 (constF o x b)) = _
      rw [← constF_csubst (hs K)]
      exact constF_unwrapL hs Ks h
    | _ => cases h

end

/-! ## The constants of a λ□ term -/

mutual
/-- Every constant of the term satisfies `p`. -/
def constsOK (p : Kername → Bool) : LBTerm → Bool
  | .const k => p k
  | .lambda _ b => constsOK p b
  | .letIn _ v b => constsOK p v && constsOK p b
  | .app f a => constsOK p f && constsOK p a
  | .construct _ _ as => constsOKL p as
  | .case _ d bs => constsOK p d && constsOKB p bs
  | .proj _ d => constsOK p d
  | .fix ds _ => constsOKD p ds
  | .box | .bvar _ | .fvar _ | .prim _ => true
/-- `constsOK` on argument lists. -/
def constsOKL (p : Kername → Bool) : List LBTerm → Bool
  | [] => true
  | a :: as => constsOK p a && constsOKL p as
/-- `constsOK` on case branches. -/
def constsOKB (p : Kername → Bool) : List (List BinderName × LBTerm) → Bool
  | [] => true
  | (_, b) :: bs => constsOK p b && constsOKB p bs
/-- `constsOK` on the bodies of a fixpoint. -/
def constsOKD (p : Kername → Bool) : List (@FixDef LBTerm) → Bool
  | [] => true
  | ⟨_, b, _⟩ :: ds => constsOK p b && constsOKD p ds
end

section
variable {p q : Kername → Bool}

theorem constsOKL_mem : ∀ {as : List LBTerm}, constsOKL p as = true → ∀ a ∈ as, constsOK p a = true
  | _ :: _, h, _, .head _ => by simp only [constsOKL, Bool.and_eq_true] at h; exact h.1
  | _ :: _, h, _, .tail _ hb => by simp only [constsOKL, Bool.and_eq_true] at h; exact constsOKL_mem h.2 _ hb

theorem constsOKB_mem : ∀ {bs : List (List BinderName × LBTerm)}, constsOKB p bs = true → ∀ b ∈ bs, constsOK p b.2 = true
  | (_, _) :: _, h, _, .head _ => by simp only [constsOKB, Bool.and_eq_true] at h; exact h.1
  | (_, _) :: _, h, _, .tail _ hb => by simp only [constsOKB, Bool.and_eq_true] at h; exact constsOKB_mem h.2 _ hb

theorem constsOKD_mem : ∀ {ds : List (@FixDef LBTerm)}, constsOKD p ds = true → ∀ d ∈ ds, constsOK p d.body = true
  | ⟨_, _, _⟩ :: _, h, _, .head _ => by simp only [constsOKD, Bool.and_eq_true] at h; exact h.1
  | ⟨_, _, _⟩ :: _, h, _, .tail _ hb => by simp only [constsOKD, Bool.and_eq_true] at h; exact constsOKD_mem h.2 _ hb

mutual
theorem constsOK_mono (hpq : ∀ k, p k = true → q k = true) : ∀ t : LBTerm, constsOK p t = true → constsOK q t = true
  | .const k, h => hpq k h
  | .lambda _ b, h => constsOK_mono hpq b h
  | .letIn _ v b, h => by
    simp only [constsOK, Bool.and_eq_true] at h ⊢; exact ⟨constsOK_mono hpq v h.1, constsOK_mono hpq b h.2⟩
  | .app f a, h => by
    simp only [constsOK, Bool.and_eq_true] at h ⊢; exact ⟨constsOK_mono hpq f h.1, constsOK_mono hpq a h.2⟩
  | .construct _ _ as, h => constsOKL_mono hpq as h
  | .case _ d bs, h => by
    simp only [constsOK, Bool.and_eq_true] at h ⊢; exact ⟨constsOK_mono hpq d h.1, constsOKB_mono hpq bs h.2⟩
  | .proj _ d, h => constsOK_mono hpq d h
  | .fix ds _, h => constsOKD_mono hpq ds h
  | .box, _ | .bvar _, _ | .fvar _, _ | .prim _, _ => rfl
theorem constsOKL_mono (hpq : ∀ k, p k = true → q k = true) : ∀ as : List LBTerm, constsOKL p as = true → constsOKL q as = true
  | [], _ => rfl
  | a :: as, h => by
    simp only [constsOKL, Bool.and_eq_true] at h ⊢; exact ⟨constsOK_mono hpq a h.1, constsOKL_mono hpq as h.2⟩
theorem constsOKB_mono (hpq : ∀ k, p k = true → q k = true) : ∀ bs : List (List BinderName × LBTerm), constsOKB p bs = true →
    constsOKB q bs = true
  | [], _ => rfl
  | (_, b) :: bs, h => by
    simp only [constsOKB, Bool.and_eq_true] at h ⊢; exact ⟨constsOK_mono hpq b h.1, constsOKB_mono hpq bs h.2⟩
theorem constsOKD_mono (hpq : ∀ k, p k = true → q k = true) : ∀ ds : List (@FixDef LBTerm), constsOKD p ds = true →
    constsOKD q ds = true
  | [], _ => rfl
  | ⟨_, b, _⟩ :: ds, h => by
    simp only [constsOKD, Bool.and_eq_true] at h ⊢; exact ⟨constsOK_mono hpq b h.1, constsOKD_mono hpq ds h.2⟩
end

mutual
theorem constsOK_csubst {a : LBTerm} (ha : constsOK p a = true) : ∀ (t : LBTerm) (k : Nat), constsOK p t = true →
    constsOK p (csubst a k t) = true
  | .const _, _, h => h
  | .lambda _ b, k, h => constsOK_csubst ha b (k + 1) h
  | .letIn _ v b, k, h => by
    simp only [csubst, constsOK, Bool.and_eq_true] at h ⊢; exact ⟨constsOK_csubst ha v k h.1, constsOK_csubst ha b _ h.2⟩
  | .app f b, k, h => by
    simp only [csubst, constsOK, Bool.and_eq_true] at h ⊢; exact ⟨constsOK_csubst ha f k h.1, constsOK_csubst ha b k h.2⟩
  | .construct _ _ as, k, h => constsOKL_csubst ha as k h
  | .case _ d bs, k, h => by
    simp only [csubst, constsOK, Bool.and_eq_true] at h ⊢; exact ⟨constsOK_csubst ha d k h.1, constsOKB_csubst ha bs k h.2⟩
  | .proj _ d, k, h => constsOK_csubst ha d k h
  | .fix ds _, k, h => constsOKD_csubst ha ds _ h
  | .bvar n, k, _ => by
    simp only [csubst]
    split
    · exact ha
    · split <;> rfl
  | .box, _, _ | .fvar _, _, _ | .prim _, _, _ => rfl
theorem constsOKL_csubst {a : LBTerm} (ha : constsOK p a = true) : ∀ (as : List LBTerm) (k : Nat), constsOKL p as = true →
    constsOKL p (csubstL a k as) = true
  | [], _, _ => rfl
  | b :: as, k, h => by
    simp only [csubstL, constsOKL, Bool.and_eq_true] at h ⊢; exact ⟨constsOK_csubst ha b k h.1, constsOKL_csubst ha as k h.2⟩
theorem constsOKB_csubst {a : LBTerm} (ha : constsOK p a = true) : ∀ (bs : List (List BinderName × LBTerm)) (k : Nat),
    constsOKB p bs = true → constsOKB p (csubstB a k bs) = true
  | [], _, _ => rfl
  | (_, b) :: bs, k, h => by
    simp only [csubstB, constsOKB, Bool.and_eq_true] at h ⊢; exact ⟨constsOK_csubst ha b _ h.1, constsOKB_csubst ha bs k h.2⟩
theorem constsOKD_csubst {a : LBTerm} (ha : constsOK p a = true) : ∀ (ds : List (@FixDef LBTerm)) (k : Nat),
    constsOKD p ds = true → constsOKD p (csubstD a k ds) = true
  | [], _, _ => rfl
  | ⟨_, b, _⟩ :: ds, k, h => by
    simp only [csubstD, constsOKD, Bool.and_eq_true] at h ⊢; exact ⟨constsOK_csubst ha b k h.1, constsOKD_csubst ha ds k h.2⟩
end

mutual
theorem constsOK_toBvar (x : FVarId) : ∀ (t : LBTerm) (k : Nat), constsOK p t = true → constsOK p (toBvar x k t) = true
  | .const _, _, h => h
  | .lambda _ b, k, h => constsOK_toBvar x b (k + 1) h
  | .letIn _ v b, k, h => by
    simp only [toBvar, constsOK, Bool.and_eq_true] at h ⊢; exact ⟨constsOK_toBvar x v k h.1, constsOK_toBvar x b _ h.2⟩
  | .app f b, k, h => by
    simp only [toBvar, constsOK, Bool.and_eq_true] at h ⊢; exact ⟨constsOK_toBvar x f k h.1, constsOK_toBvar x b k h.2⟩
  | .construct _ _ as, k, h => constsOKL_toBvar x as k h
  | .case (_, _) d bs, k, h => by
    simp only [toBvar, constsOK, Bool.and_eq_true] at h ⊢; exact ⟨constsOK_toBvar x d k h.1, constsOKB_toBvar x bs k h.2⟩
  | .proj _ d, k, h => constsOK_toBvar x d k h
  | .fix ds _, k, h => constsOKD_toBvar x ds _ h
  | .fvar y, k, _ => by
    simp only [toBvar]
    split <;> rfl
  | .box, _, _ | .bvar _, _, _ | .prim _, _, _ => rfl
theorem constsOKL_toBvar (x : FVarId) : ∀ (as : List LBTerm) (k : Nat), constsOKL p as = true → constsOKL p (toBvarList x k as) = true
  | [], _, _ => rfl
  | b :: as, k, h => by
    simp only [toBvarList, constsOKL, Bool.and_eq_true] at h ⊢; exact ⟨constsOK_toBvar x b k h.1, constsOKL_toBvar x as k h.2⟩
theorem constsOKB_toBvar (x : FVarId) : ∀ (bs : List (List BinderName × LBTerm)) (k : Nat),
    constsOKB p bs = true → constsOKB p (toBvarAlts x k bs) = true
  | [], _, _ => rfl
  | (_, b) :: bs, k, h => by
    simp only [toBvarAlts, constsOKB, Bool.and_eq_true] at h ⊢; exact ⟨constsOK_toBvar x b _ h.1, constsOKB_toBvar x bs k h.2⟩
theorem constsOKD_toBvar (x : FVarId) : ∀ (ds : List (@FixDef LBTerm)) (k : Nat),
    constsOKD p ds = true → constsOKD p (toBvarDefs x k ds) = true
  | [], _, _ => rfl
  | ⟨_, b, _⟩ :: ds, k, h => by
    simp only [toBvarDefs, constsOKD, Bool.and_eq_true] at h ⊢; exact ⟨constsOK_toBvar x b k h.1, constsOKD_toBvar x ds k h.2⟩
end

theorem constsOK_numL (i : InductiveId) : ∀ k, constsOK p (LM.Init.numL i k) = true
  | 0 => rfl
  | k + 1 => by simp [LM.Init.numL, constsOK, constsOKL, constsOK_numL i k]

theorem constsOK_unwrapL (i : InductiveId) : ∀ (Ks : List Nat) {r u : LBTerm}, constsOK p r = true →
    unwrapL (LM.Init.numL i) Ks r = some u → constsOK p u = true
  | [], _, _, h, hu => by cases hu; exact h
  | K :: Ks, r, u, h, hu => by
    cases r with
    | letIn na v b =>
      simp only [constsOK, Bool.and_eq_true] at h
      exact constsOK_unwrapL i Ks (constsOK_csubst (constsOK_numL i K) b 0 h.2) hu
    | _ => cases hu

end

/-! ## Environments with other bodies -/

/-- The declaration with the body that `bd` gives, if it is a constant. -/
def setBody (bd : Kername → Option LBTerm) : Kername × GlobalDecl → Kername × GlobalDecl
  | (kn, .constantDecl cb) => (kn, .constantDecl (match bd kn with | some b => ⟨some b⟩ | none => cb))
  | (kn, .inductiveDecl m) => (kn, .inductiveDecl m)

/-- The environment with the bodies that `bd` gives. -/
def setBodies (bd : Kername → Option LBTerm) (L : GlobalDeclarations) : GlobalDeclarations := L.map (setBody bd)

theorem setBody_fst (bd : Kername → Option LBTerm) (d : Kername × GlobalDecl) : (setBody bd d).1 = d.1 := by
  obtain ⟨kn, _ | _⟩ := d <;> rfl

theorem find_setBodies (bd : Kername → Option LBTerm) (L : GlobalDeclarations) (kn : Kername) :
    (setBodies bd L).find? (·.1 == kn) = (L.find? (·.1 == kn)).map (setBody bd) := by
  unfold setBodies
  rw [List.find?_map]
  congr 2
  funext d
  simp only [Function.comp_apply, setBody_fst]

theorem lookupInd_setBodies (bd : Kername → Option LBTerm) (L : GlobalDeclarations) (j : InductiveId) :
    lookupInd (setBodies bd L) j = lookupInd L j := by
  unfold lookupInd
  rw [find_setBodies]
  cases L.find? (·.1 == j.mutualBlockName) with
  | none => rfl
  | some d => obtain ⟨kn, _ | _⟩ := d <;> rfl

theorem lookupConst_setBodies (bd : Kername → Option LBTerm) (L : GlobalDeclarations) (kn : Kername) :
    lookupConst (setBodies bd L) kn =
      (lookupConst L kn).map fun cb => match bd kn with | some b => ⟨some b⟩ | none => cb := by
  unfold lookupConst
  rw [find_setBodies]
  cases h : L.find? (·.1 == kn) with
  | none => rfl
  | some d =>
    obtain ⟨kn', _ | _⟩ := d
    · have h1 := List.find?_some h
      have h1 : (kn' == kn) = true := h1
      have := StateLemmas.kername_eq_of_beq h1
      subst this; rfl
    · rfl

theorem NatCtors.setBodies {bd : Kername → Option LBTerm} {L : GlobalDeclarations} (h : NatCtors L i) : NatCtors (setBodies bd L) i := by
  have e : ∀ c, lookupCtor (LcnfGen.Lit.setBodies bd L) i c = lookupCtor L i c := fun c => by
    simp only [lookupCtor, lookupInd_setBodies]
  exact ⟨by rw [e]; exact h.zero, by rw [e]; exact h.succ⟩

theorem LenvClosed.setBodies {bd : Kername → Option LBTerm} {L : GlobalDeclarations} (h : LenvClosed L)
    (hb : ∀ kn b, bd kn = some b → closedn 0 b = true ∧ ∀ x, hasFVar x b = false) : LenvClosed (setBodies bd L) := by
  intro kn cb b hl hcb
  rw [lookupConst_setBodies, Option.map_eq_some_iff] at hl
  obtain ⟨cb₀, hl₀, rfl⟩ := hl
  cases hbd : bd kn with
  | none => rw [hbd] at hcb; exact h kn cb₀ b hl₀ hcb
  | some b' => rw [hbd] at hcb; cases hcb; exact hb kn b hbd

/-- The environment with numerals in its new bodies and the one with compact terms. -/
theorem envLit_setBodies {L : GlobalDeclarations} {bF bC : Kername → Option LBTerm} (hN : NatCtors L i)
    (h : ∀ kn, (bF kn = none ∧ bC kn = none) ∨ ∃ b b', bF kn = some b ∧ bC kn = some b' ∧ LitR (setBodies bC L) i b b') :
    EnvLit (setBodies bF L) (setBodies bC L) i where
  const kn cb b hl hcb := by
    rw [lookupConst_setBodies, Option.map_eq_some_iff] at hl
    obtain ⟨cb₀, hl₀, rfl⟩ := hl
    rw [lookupConst_setBodies, hl₀]
    rcases h kn with ⟨h1, h2⟩ | ⟨b₁, b₂, h1, h2, h3⟩
    · rw [h1] at hcb; rw [h2]
      exact ⟨_, b, rfl, hcb, .refl b⟩
    · rw [h1] at hcb; rw [h2]; cases hcb
      exact ⟨_, b₂, rfl, rfl, h3⟩
  ind j := by rw [lookupInd_setBodies, lookupInd_setBodies]
  num := hN.setBodies.num

/-! ## Erased dependencies -/

section
variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {σ σ' : EvalEnv}

theorem ErasesDeps.constF {o : Option Kername} {x : FVarId} {L : GlobalDeclarations} {t : LBTerm} (h : ErasesDeps E B σ L t) :
    ErasesDeps E B σ L (constF o x t) := by
  induction h with
  | box => exact .box
  | bvar => exact .bvar
  | fvar => exact .fvar
  | lambda _ ih => exact .lambda ih
  | letIn _ _ ihv ihb => exact .letIn ihv ihb
  | app _ _ ihf iha => exact .app ihf iha
  | const hc hl hd hbody _ =>
    simp only [EraseProof.constF]
    split
    · exact .fvar
    · exact .const hc hl hd hbody
  | construct hi hind _ ih =>
    refine .construct hi hind fun a' ha' => ?_
    rw [constFL_eq] at ha'
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ha'
    exact ih a ha
  | case hi hind _ _ ihd ihb =>
    refine .case hi hind ihd fun br hbr => ?_
    rw [constFB_eq] at hbr
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hbr
    exact ihb b hb
  | proj hi hind _ ihd => exact .proj hi hind ihd
  | fix h1 _ => exact .fix h1

/-- The dependencies of a numeral from those of `Nat.zero`. -/
theorem erasesDeps_numL {L : GlobalDeclarations} {iid : InductiveId} (h : ErasesDeps E B σ L (.construct iid 0 [])) :
    ∀ k, ErasesDeps E B σ L (LM.Init.numL iid k)
  | 0 => h
  | k + 1 => by
    refine .app ?_ (erasesDeps_numL h k)
    cases h with
    | construct hT hI _ => exact .construct hT hI (fun _ h => nomatch h)

theorem erasesDeps_unwrapL {L : GlobalDeclarations} {iid : InductiveId} (hz : ErasesDeps E B σ L (.construct iid 0 [])) :
    ∀ (Ks : List Nat) {r u : LBTerm}, ErasesDeps E B σ L r → unwrapL (LM.Init.numL iid) Ks r = some u → ErasesDeps E B σ L u
  | [], _, _, h, hu => by cases hu; exact h
  | K :: Ks, r, u, h, hu => by
    cases r with
    | letIn na v b =>
      cases h with
      | letIn _ hb => exact erasesDeps_unwrapL hz Ks (ErasesDeps.csubst (erasesDeps_numL hz K) hb) hu
    | _ => cases hu

/-- A body that erases a declaration in the environment with fewer bodies erases it with more, if the declaration itself has a body in both or in
neither. -/
theorem ErasesDecl.mono_ax (H : σ'.AxLe σ) {ci : ConstantInfo} {cb : ConstantBody} (hax : σ'.axiomatized ci = σ.axiomatized ci)
    (h : ErasesDecl E B σ' ci cb) : ErasesDecl E B σ ci cb := by
  unfold ErasesDecl at h ⊢
  split at h
  · exact h
  · rw [hax, H.pre] at h
    rcases h with h | ⟨h1, h2, b, h3, h4⟩ | ⟨h1, pre, ms, i, m, h2, h3, h4, h5, h6, h7, h8⟩
    · exact .inl h
    · exact .inr (.inl ⟨h1, h2, b, h3, h4.mono_ax H⟩)
    · exact .inr (.inr ⟨h1, pre, ms, i, m, h2, h3, h4.mono_ax H, h5, h6, fun m' hm' => (h7 m' hm').mono_ax H, h8⟩)

/-- **Erased dependencies when constants get their bodies.** `rank` bounds the chains of constants. -/
theorem ErasesDeps.addBodies (H : σ'.AxLe σ) {L : GlobalDeclarations} {bd : Kername → Option LBTerm} {rank : Kername → Nat}
    (hL : ∀ kn cb b, lookupConst L kn = some cb → bd kn = none → cb.cst_body = some b →
      constsOK (fun k => decide (rank k < rank kn)) b = true)
    (hax : ∀ c ci, findDecl σ.decls c = some ci → (lookupConst L (toKername c)).isSome = true → bd (toKername c) = none →
      σ'.axiomatized ci = σ.axiomatized ci)
    (hbd : ∀ c ci b, findDecl σ.decls c = some ci → bd (toKername c) = some b → ErasesDecl E B σ ci ⟨some b⟩ ∧
      ErasesDeps E B σ' L b ∧ constsOK (fun k => decide (rank k < rank (toKername c))) b = true) :
    ∀ (n : Nat) {t : LBTerm}, ErasesDeps E B σ' L t → constsOK (fun k => decide (rank k < n)) t = true →
      ErasesDeps E B σ (setBodies bd L) t := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ihn =>
  intro t h
  have hind : ∀ {T : Name}, ErasesInd E B σ' L T → ErasesInd E B σ (setBodies bd L) T :=
    fun h => ErasesInd.mono_ax H (fun j => (lookupInd_setBodies bd L j).symm) h
  induction h with
  | box => intro _; exact .box
  | bvar => intro _; exact .bvar
  | fvar => intro _; exact .fvar
  | lambda _ ih => intro hc; exact .lambda (ih hc)
  | letIn _ _ ihv ihb =>
    intro hc; simp only [constsOK, Bool.and_eq_true] at hc; exact .letIn (ihv hc.1) (ihb hc.2)
  | app _ _ ihf iha =>
    intro hc; simp only [constsOK, Bool.and_eq_true] at hc; exact .app (ihf hc.1) (iha hc.2)
  | @const c ci cb hc hl hd hbody ih =>
    intro hr
    have hr : rank (toKername c) < n := of_decide_eq_true hr
    have hc' : findDecl σ.decls c = some ci := H.decls ▸ hc
    cases hb : bd (toKername c) with
    | none =>
      refine .const (cb := cb) hc' (by rw [lookupConst_setBodies, hl, Option.map_some, hb])
        (ErasesDecl.mono_ax H (hax c ci hc' (by rw [hl]; rfl) hb) hd) fun b hb' => ih b hb' ?_
      exact constsOK_mono (fun k hk => decide_eq_true (Nat.lt_trans (of_decide_eq_true hk) hr)) _ (hL _ _ _ hl hb hb')
    | some b =>
      obtain ⟨h1, h2, h3⟩ := hbd c ci b hc' hb
      refine .const (cb := ⟨some b⟩) hc' (by rw [lookupConst_setBodies, hl, Option.map_some, hb]) h1 fun b' hb' => ?_
      cases hb'
      exact ihn _ hr h2 h3
  | construct hi hI _ ih =>
    intro hc
    exact .construct (H.indIdOf _ ▸ hi) (hind hI) fun a ha => ih a ha (constsOKL_mem hc a ha)
  | case hi hI _ _ ihd ihb =>
    intro hc; simp only [constsOK, Bool.and_eq_true] at hc
    exact .case (H.indIdOf _ ▸ hi) (hind hI) (ihd hc.1) fun b hb => ihb b hb (constsOKB_mem hc.2 b hb)
  | proj hi hI _ ihd => intro hc; exact .proj (H.indIdOf _ ▸ hi) (hind hI) (ihd hc)
  | fix _ ih => intro hc; exact .fix fun d hd => ih d hd (constsOKD_mem hc d hd)

end

end LcnfGen.Lit
