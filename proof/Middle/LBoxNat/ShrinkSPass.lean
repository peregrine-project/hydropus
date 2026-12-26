import Middle.LBoxNat.ShrinkSEval
import Middle.LBoxNat.Realizer
import Middle.Shrink.Pass

/-!
# Shrinking preserves the strict binary evaluation

`shr cfg lenv t` is related to `t` by `SS` when `t` and the bodies of `lenv` have no λ with the
binder `limbs` (`shr_ss`; the front's programs have none: a literal above `2^62` is
`Nat.add (Nat.shiftLeft d 62) e`). A round's environment is related by `EnvSS`
(`shrEnv_ss`). With `ss_evalR` for a well-formed realizer `R`: a round (`shrRound_evalV`), and `n`
rounds (`shrIter_evalV`), preserve the strict evaluation to an argument value (every `RArg I w`,
in particular the encoding of a number), for closed programs with closed bodies
whose stages have no binder `limbs` (`noLimbsProg`, a check on the program).
-/

open Lean EraseProof EraseProof.TargetSubst EraseProof.TargetLift
open LcnfProof.Sim (Realizer)
open LcnfProof.PassB.N (LBEvalS RNatS decS decS_enc)

namespace Middle.LBoxNat

open Middle (Cfg shr shrL shrB shrD shrDecl shrEnv shrRound shrIter mkApp mkLet mkCase substOK
  substOK_vlike inlineBody?_spec find?_shrEnv lookupConst_shrEnv lookupInd_shrEnv shrRound_closed
  shrEnv_bodiesClosed shr_sim BodiesClosed)

variable {R : Realizer} {lenv lenv' : GlobalDeclarations}

/-! ## No binder `limbs` in the bodies -/

/-- No constant body of `lenv` has a λ with the binder `limbs`. -/
def EnvNoLimbs (lenv : GlobalDeclarations) : Prop :=
  ∀ kn cb b, lookupConst lenv kn = some cb → cb.cst_body = some b → noLimbs b = true

/-- `EnvNoLimbs` as a check. -/
def envNoLimbsB (lenv : GlobalDeclarations) : Bool :=
  lenv.all fun d => match d.2 with
    | .constantDecl ⟨some b⟩ => noLimbs b
    | _ => true

theorem envNoLimbs_of_B {L : GlobalDeclarations} (h : envNoLimbsB L = true) : EnvNoLimbs L := by
  intro kn cb b hl hb
  unfold lookupConst at hl
  split at hl
  · rename_i k cb' hf
    cases hl
    have hm := List.mem_of_find?_eq_some hf
    have := List.all_eq_true.mp h _ hm
    obtain ⟨body⟩ := cb
    simp only at hb
    subst hb
    simpa using this
  · cases hl

/-- No binder `limbs` in the main term and the bodies. -/
def noLimbsProg (p : GlobalDeclarations × LBTerm) : Bool := noLimbs p.2 && envNoLimbsB p.1

/-! ## The function is related to its source -/

theorem substOK_vlikeS {b' c' : LBTerm} (h : substOK b' c' = true) : VLikeS R lenv' b' := by
  unfold substOK at h
  split at h
  · exact .inr (.inl ⟨_, rfl⟩)
  · exact .inl rfl
  · exact .inl rfl
  · exact .inl rfl
  · exact .inl rfl
  · exact .inl rfl
  · cases h

theorem ss_mkApp {f f' a a' : LBTerm} (hf : SS R lenv lenv' f f') (ha : SS R lenv lenv' a a') :
    SS R lenv lenv' (.app f a) (mkApp f' a') := by
  cases f' with
  | lambda na b =>
    simp only [mkApp]
    split
    · rename_i h
      exact .betaSubst hf ha (substOK_vlikeS h)
    · exact .betaLet hf ha
  | _ => exact .app hf ha

theorem ss_mkLet {na : BinderName} {b b' c c' : LBTerm} (hb : SS R lenv lenv' b b')
    (hc : SS R lenv lenv' c c') :
    SS R lenv lenv' (.letIn na b c) (mkLet na c b' c') := by
  unfold mkLet
  split
  · rename_i h
    exact .letSubst (substOK_vlikeS h) hb hc
  · split
    · rename_i h
      exact .letDead h hc
    · exact .letIn hb hc

theorem ss_mkCase {ip : InductiveId × Nat} {d d' : LBTerm} {bs bs' : List (List BinderName × LBTerm)}
    (hd : SS R lenv lenv' d d') (hb : SSB R lenv lenv' bs bs') :
    SS R lenv lenv' (.case ip d bs) (mkCase ip d' bs') := by
  unfold mkCase
  split
  · rename_i ind c
    split
    · rename_i b h
      exact .caseCtor hd hb h
    · exact .case hd hb
  · exact .case hd hb

mutual
theorem shr_ss (cfg : Cfg) (hL : EnvNoLimbs lenv) :
    ∀ t : LBTerm, noLimbs t = true → SS R lenv lenv' t (shr cfg lenv t)
  | .box, _ => .box
  | .bvar n, _ => .bvar n
  | .fvar x, _ => .fvar x
  | .lambda _ b, h => by
    simp only [noLimbs, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
    exact .lambda (shr_ss cfg hL b h.2) h.1
  | .letIn _ b c, h => by
    simp only [noLimbs, Bool.and_eq_true] at h
    exact ss_mkLet (shr_ss cfg hL b h.1) (shr_ss cfg hL c h.2)
  | .app f a, h => by
    simp only [noLimbs, Bool.and_eq_true] at h
    exact ss_mkApp (shr_ss cfg hL f h.1) (shr_ss cfg hL a h.2)
  | .const kn, _ => by
    simp only [shr]
    split
    · rename_i b h
      obtain ⟨cb, hl, hb, hc⟩ := inlineBody?_spec h
      exact .inline hl hb (SS.refl b (hL _ _ _ hl hb)) hc
    · exact .const kn
  | .construct _ _ as, h => .construct (shrL_ss cfg hL as (by simpa [noLimbs] using h))
  | .case _ d bs, h => by
    simp only [noLimbs, Bool.and_eq_true] at h
    exact ss_mkCase (shr_ss cfg hL d h.1) (shrB_ss cfg hL bs h.2)
  | .proj _ d, h => .proj (shr_ss cfg hL d (by simpa [noLimbs] using h))
  | .fix ds _, h => .fix (shrD_ss cfg hL ds (by simpa [noLimbs] using h))
  | .prim p, _ => .prim p
theorem shrL_ss (cfg : Cfg) (hL : EnvNoLimbs lenv) :
    ∀ as : List LBTerm, noLimbsL as = true → SSL R lenv lenv' as (shrL cfg lenv as)
  | [], _ => .nil
  | a :: as, h => by
    simp only [noLimbsL, Bool.and_eq_true] at h
    exact .cons (shr_ss cfg hL a h.1) (shrL_ss cfg hL as h.2)
theorem shrB_ss (cfg : Cfg) (hL : EnvNoLimbs lenv) : ∀ bs : List (List BinderName × LBTerm),
    noLimbsB bs = true → SSB R lenv lenv' bs (shrB cfg lenv bs)
  | [], _ => .nil
  | (_, b) :: bs, h => by
    simp only [noLimbsB, Bool.and_eq_true] at h
    exact .cons (shr_ss cfg hL b h.1) (shrB_ss cfg hL bs h.2)
theorem shrD_ss (cfg : Cfg) (hL : EnvNoLimbs lenv) : ∀ ds : List (@FixDef LBTerm),
    noLimbsD ds = true → SSD R lenv lenv' ds (shrD cfg lenv ds)
  | [], _ => .nil
  | ⟨_, b, _⟩ :: ds, h => by
    simp only [noLimbsD, Bool.and_eq_true] at h
    exact .cons (shr_ss cfg hL b h.1) (shrD_ss cfg hL ds h.2)
end

/-! ## The environment of a round -/

theorem shrEnv_axSame (cfg : Cfg) : AxSame lenv (shrEnv cfg lenv) := by
  intro c
  unfold lookupConst
  rw [find?_shrEnv]
  cases h : lenv.find? (·.1 == c) with
  | none => rfl
  | some d =>
    obtain ⟨k, d⟩ := d
    cases d with
    | inductiveDecl mib => rfl
    | constantDecl cb =>
      obtain ⟨body⟩ := cb
      cases body <;> rfl

theorem shrEnv_ss (cfg : Cfg) (hL : EnvNoLimbs lenv) : EnvSS R lenv (shrEnv cfg lenv) where
  const _ _ b hl hb := ⟨_, _, lookupConst_shrEnv cfg hl hb, rfl, shr_ss cfg hL b (hL _ _ _ hl hb)⟩
  ind i := lookupInd_shrEnv cfg i
  ax := shrEnv_axSame cfg

/-! ## Rounds over the strict binary semantics -/

/-- **A round preserves the strict evaluation to an argument value** (`RArg I w`: an encoding, a
primitive, `□`, or a constructor spine over these), for a well-formed realizer. -/
theorem shrRound_evalV [RealizerWF R] (cfg : Cfg) {I : InductiveId → Bool}
    {p : GlobalDeclarations × LBTerm} {w : LBTerm} (hw : RArg I w)
    (hcl : BodiesClosed p.1) (ht : closedn 0 p.2 = true) (hL : noLimbsProg p = true)
    (hv : LBEvalS R defaultFlags p.1 p.2 w) :
    LBEvalS R defaultFlags (shrRound cfg p).1 (shrRound cfg p).2 w := by
  simp only [noLimbsProg, Bool.and_eq_true] at hL
  have hE := envNoLimbs_of_B hL.2
  obtain ⟨v', ev, sv, -⟩ := ss_evalR hcl (shrEnv_ss cfg hE) hv ht (shr_ss cfg hE p.2 hL.1)
  rw [hw.ss_eq sv] at ev
  exact ev

/-- **`n` rounds preserve the strict evaluation to an argument value**, for a well-formed
realizer and a closed program with closed bodies whose first `n` stages have no binder `limbs`. -/
theorem shrIter_evalV [RealizerWF R] (cfg : Cfg) {I : InductiveId → Bool} : ∀ (n : Nat)
    {p : GlobalDeclarations × LBTerm} {w : LBTerm}, RArg I w → BodiesClosed p.1 →
    closedn 0 p.2 = true → (∀ i, i < n → noLimbsProg (shrIter cfg i p) = true) →
    LBEvalS R defaultFlags p.1 p.2 w →
    LBEvalS R defaultFlags (shrIter cfg n p).1 (shrIter cfg n p).2 w
  | 0, _, _, _, _, _, _, hv => hv
  | n + 1, p, _, hw, hcl, ht, hL, hv => by
    have hv' := shrRound_evalV cfg hw hcl ht (hL 0 (Nat.succ_pos _)) hv
    obtain ⟨h1, h2⟩ := shrRound_closed cfg hcl ht
    exact shrIter_evalV cfg n hw h1 h2 (fun i hi => hL (i + 1) (by omega)) hv'

/-- The encoding of a number is an argument value (of every `I`). -/
theorem rarg_enc {I : InductiveId → Bool} (v : Nat) : RArg I (AsmNat.enc v) := .dec (decS_enc v)

/-- **A round preserves the strict evaluation to the encoding of a number.** -/
theorem shrRound_evalR [RealizerWF R] (cfg : Cfg) {p : GlobalDeclarations × LBTerm} {v : Nat}
    (hcl : BodiesClosed p.1) (ht : closedn 0 p.2 = true) (hL : noLimbsProg p = true)
    (hv : LBEvalS R defaultFlags p.1 p.2 (AsmNat.enc v)) :
    LBEvalS R defaultFlags (shrRound cfg p).1 (shrRound cfg p).2 (AsmNat.enc v) :=
  shrRound_evalV cfg (rarg_enc (I := fun _ => false) v) hcl ht hL hv

/-- **`n` rounds preserve the strict evaluation to the encoding of a number**, for a well-formed
realizer and a closed program with closed bodies whose first `n` stages have no binder `limbs`. -/
theorem shrIter_evalR [RealizerWF R] (cfg : Cfg) : ∀ (n : Nat) {p : GlobalDeclarations × LBTerm}
    {v : Nat}, BodiesClosed p.1 → closedn 0 p.2 = true →
    (∀ i, i < n → noLimbsProg (shrIter cfg i p) = true) →
    LBEvalS R defaultFlags p.1 p.2 (AsmNat.enc v) →
    LBEvalS R defaultFlags (shrIter cfg n p).1 (shrIter cfg n p).2 (AsmNat.enc v) :=
  fun n {_ v} => shrIter_evalV cfg n (rarg_enc (I := fun _ => false) v)

/-- **A round preserves the strict evaluation to the encoding of a number** (`RNatS`). -/
theorem shrRound_evalS (cfg : Cfg) {p : GlobalDeclarations × LBTerm} {v : Nat}
    (hcl : BodiesClosed p.1) (ht : closedn 0 p.2 = true) (hL : noLimbsProg p = true)
    (hv : LBEvalS RNatS defaultFlags p.1 p.2 (AsmNat.enc v)) :
    LBEvalS RNatS defaultFlags (shrRound cfg p).1 (shrRound cfg p).2 (AsmNat.enc v) :=
  shrRound_evalR cfg hcl ht hL hv

/-- **`n` rounds preserve the strict evaluation to the encoding of a number**, for a closed
program with closed bodies whose first `n` stages have no binder `limbs`. -/
theorem shrIter_evalS (cfg : Cfg) : ∀ (n : Nat) {p : GlobalDeclarations × LBTerm} {v : Nat},
    BodiesClosed p.1 → closedn 0 p.2 = true →
    (∀ i, i < n → noLimbsProg (shrIter cfg i p) = true) →
    LBEvalS RNatS defaultFlags p.1 p.2 (AsmNat.enc v) →
    LBEvalS RNatS defaultFlags (shrIter cfg n p).1 (shrIter cfg n p).2 (AsmNat.enc v) :=
  fun n => shrIter_evalR cfg n

/-- The stages of `n` rounds without binder `limbs`, as a check. -/
def noLimbsStages (cfg : Cfg) (n : Nat) (p : GlobalDeclarations × LBTerm) : Bool :=
  (List.range n).all fun i => noLimbsProg (shrIter cfg i p)

theorem noLimbsStages_spec {cfg : Cfg} {n : Nat} {p : GlobalDeclarations × LBTerm}
    (h : noLimbsStages cfg n p = true) : ∀ i, i < n → noLimbsProg (shrIter cfg i p) = true :=
  fun i hi => List.all_eq_true.mp h i (List.mem_range.mpr hi)

end Middle.LBoxNat
