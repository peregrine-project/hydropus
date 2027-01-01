import Middle.LBoxNat.PgStages

/-!
# Shrinking with the strict rules and copy propagation

`shrW` is `shrV` (`Middle/Div/ShrVFun.lean`) whose substitution and dead-`let` removal also accept
a source variable (`VArg`: a syntactic value or a variable), as `shr` (`Middle/Shrink/Fun.lean`) does. In the
strict source the variable's value is re-evaluated where the target does not evaluate it; the
re-evaluation is bounded by the run-wide bound on the depth of the values
(`Middle/Div/ShrWSim.lean`). Correctness over the strict binary semantics: `shrW_ss`,
`shrWEnv_ss`, `shrWIter_stageV`.
-/

open Lean EraseProof EraseProof.TargetSubst EraseProof.TargetLift
open LcnfProof.Sim (Realizer)
open LcnfProof.PassB.N (LBEvalS RNatS)

namespace Middle.Div

open Middle (Cfg IsSynVal noOcc substOK inlineBody? inlineBody?_spec BodiesClosed shrinkCheck)
open Middle.LBoxNat (SS SSL SSB SSD VLikeS EnvSS AxSame RArg StageV RealizerWF noLimbs noLimbsL
  noLimbsB noLimbsD noLimbsProg EnvNoLimbs envNoLimbs_of_B ss_evalR)

/-! ## The smart constructors -/

/-- A term `shrW` substitutes or drops: a syntactic value or a variable. -/
def VArg (b : LBTerm) : Bool :=
  IsSynVal b || match b with
    | .bvar _ => true
    | _ => false

/-- A constant declared without a body in `lenv`. -/
def axConst (lenv : GlobalDeclarations) : LBTerm → Bool
  | .const kn => match lookupConst lenv kn with
    | some ⟨none⟩ => true
    | _ => false
  | _ => false

/-- The terms `shrW cfg lenv` substitutes or drops: `VArg`, and, when `cfg.substAx`, a constant
declared without a body. -/
def VArgE (cfg : Cfg) (lenv : GlobalDeclarations) (b : LBTerm) : Bool :=
  VArg b || (cfg.substAx && axConst lenv b)

/-- The target-side condition of a substitution: `substOK`, and, when `cfg.substAx`, a constant. -/
def substOKW (cfg : Cfg) (b' c' : LBTerm) : Bool :=
  substOK b' c' || (cfg.substAx && match b' with
    | .const _ => true
    | _ => false)

/-- `let` with the strict rules and copy propagation: substitution and removal only of a source
syntactic value or variable (or, when `cfg.substAx`, a constant without a body). -/
def mkLetW (cfg : Cfg) (lenv : GlobalDeclarations) (na : BinderName) (b c b' c' : LBTerm) :
    LBTerm :=
  if VArgE cfg lenv b && substOKW cfg b' c' then subst b' 0 c'
  else if VArgE cfg lenv b && noOcc 0 c then csubst .box 0 c'
  else .letIn na b' c'

/-- Application with the strict rules and copy propagation: β on a source λ, by substitution of a
source syntactic value or variable (or, when `cfg.substAx`, a constant without a body), or to
`let`. -/
def mkAppW (cfg : Cfg) (lenv : GlobalDeclarations) (f a f' a' : LBTerm) : LBTerm :=
  match f, f' with
  | .lambda _ _, .lambda na b' =>
    if VArgE cfg lenv a && substOKW cfg a' b' then subst a' 0 b' else .letIn na a' b'
  | _, _ => .app f' a'

/-- `case` on a source nullary constructor. -/
def mkCaseW (ip : InductiveId × Nat) (d d' : LBTerm) (bs' : List (List BinderName × LBTerm)) :
    LBTerm :=
  match d with
  | .construct _ c [] =>
    match bs'[c]? with
    | some ([], b) => b
    | _ => .case ip d' bs'
  | _ => .case ip d' bs'

mutual
/-- One bottom-up pass of shrink reduction with the strict rules, copy propagation and inlining. -/
def shrW (cfg : Cfg) (lenv : GlobalDeclarations) : LBTerm → LBTerm
  | .box => .box
  | .bvar n => .bvar n
  | .fvar x => .fvar x
  | .lambda na b => .lambda na (shrW cfg lenv b)
  | .letIn na b c => mkLetW cfg lenv na b c (shrW cfg lenv b) (shrW cfg lenv c)
  | .app f a => mkAppW cfg lenv f a (shrW cfg lenv f) (shrW cfg lenv a)
  | .const kn => match inlineBody? cfg lenv kn with
    | some b => b
    | none => .const kn
  | .construct i c as => .construct i c (shrWL cfg lenv as)
  | .case ip d bs => mkCaseW ip d (shrW cfg lenv d) (shrWB cfg lenv bs)
  | .proj p d => .proj p (shrW cfg lenv d)
  | .fix ds i => .fix (shrWD cfg lenv ds) i
  | .prim p => .prim p
/-- `shrW` on argument lists. -/
def shrWL (cfg : Cfg) (lenv : GlobalDeclarations) : List LBTerm → List LBTerm
  | [] => []
  | a :: as => shrW cfg lenv a :: shrWL cfg lenv as
/-- `shrW` on case branches. -/
def shrWB (cfg : Cfg) (lenv : GlobalDeclarations) :
    List (List BinderName × LBTerm) → List (List BinderName × LBTerm)
  | [] => []
  | (ns, b) :: bs => (ns, shrW cfg lenv b) :: shrWB cfg lenv bs
/-- `shrW` on fixpoint bodies. -/
def shrWD (cfg : Cfg) (lenv : GlobalDeclarations) : List (@FixDef LBTerm) → List (@FixDef LBTerm)
  | [] => []
  | ⟨nm, b, r⟩ :: ds => ⟨nm, shrW cfg lenv b, r⟩ :: shrWD cfg lenv ds
end

/-- `shrW` on a declaration. -/
def shrWDecl (cfg : Cfg) (lenv : GlobalDeclarations) : Kername × GlobalDecl → Kername × GlobalDecl
  | (kn, .constantDecl ⟨some b⟩) => (kn, .constantDecl ⟨some (shrW cfg lenv b)⟩)
  | d => d

/-- `shrW` on every constant body, with the source environment. -/
def shrWEnv (cfg : Cfg) (lenv : GlobalDeclarations) : GlobalDeclarations :=
  lenv.map (shrWDecl cfg lenv)

/-- One round on a program. -/
def shrWRound (cfg : Cfg) (p : GlobalDeclarations × LBTerm) : GlobalDeclarations × LBTerm :=
  (shrWEnv cfg p.1, shrW cfg p.1 p.2)

/-- `n` rounds. -/
def shrWIter (cfg : Cfg) : Nat → GlobalDeclarations × LBTerm → GlobalDeclarations × LBTerm
  | 0, p => p
  | n + 1, p => shrWIter cfg n (shrWRound cfg p)

variable {R : Realizer} {lenv lenv' : GlobalDeclarations}

theorem shrW_synVal (cfg : Cfg) {t : LBTerm} (h : VArg t = true) :
    VArg (shrW cfg lenv t) = true := by
  cases t with
  | construct i c args =>
    cases args with
    | nil => rfl
    | cons => simp [VArg, IsSynVal] at h
  | box | lambda | fix | prim | bvar => rfl
  | _ => simp [VArg, IsSynVal] at h

theorem vArg_vlikeS {v : LBTerm} (h : VArg v = true) : VLikeS R lenv' v := by
  unfold VArg at h
  cases hs : IsSynVal v
  · rw [hs, Bool.false_or] at h
    split at h
    · exact .inr (.inl ⟨_, rfl⟩)
    · cases h
  · exact .inl hs

theorem vArg_vlike {v : LBTerm} (h : VArg v = true) : Middle.VLike v := by
  unfold VArg at h
  cases hs : IsSynVal v
  · rw [hs, Bool.false_or] at h
    split at h
    · exact .inr (.inl ⟨_, rfl⟩)
    · cases h
  · exact .inl hs

theorem axConst_shrW (cfg : Cfg) {t : LBTerm} (h : axConst lenv t = true) :
    shrW cfg lenv t = t := by
  cases t with
  | const kn =>
    simp only [axConst] at h
    simp only [shrW, inlineBody?]
    split at h
    · rename_i e; rw [e]
    · cases h
  | _ => simp [axConst] at h

theorem shrW_vArgE (cfg : Cfg) {t : LBTerm} (h : VArgE cfg lenv t = true) :
    VArgE cfg lenv (shrW cfg lenv t) = true := by
  unfold VArgE at h ⊢
  rcases Bool.or_eq_true_iff.mp h with h | h
  · rw [shrW_synVal cfg h]; rfl
  · simp only [Bool.and_eq_true] at h
    rw [axConst_shrW cfg h.2, h.1, h.2]; simp

theorem axConst_spec {t : LBTerm} (h : axConst lenv t = true) :
    ∃ kn, t = .const kn ∧ lookupConst lenv kn = some ⟨none⟩ := by
  cases t with
  | const kn =>
    simp only [axConst] at h
    split at h
    · rename_i e; exact ⟨kn, rfl, e⟩
    · cases h
  | _ => simp [axConst] at h

/-- A constant without a body evaluates only to itself under the strict semantics. -/
theorem fixedS_axConst {kn : Kername} (h : lookupConst lenv' kn = some ⟨none⟩) :
    LBoxNat.FixedS R lenv' (.const kn) := by
  intro w hw
  cases hw with
  | delta hl hb _ => rw [h] at hl; cases hl; cases hb
  | atom _ => rfl
  | axConst _ _ _ => rfl

theorem vArgE_vlikeS {cfg : Cfg} (hax : LBoxNat.AxSame lenv lenv') {v : LBTerm}
    (h : VArgE cfg lenv v = true) : VLikeS R lenv' v := by
  unfold VArgE at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact vArg_vlikeS h
  · simp only [Bool.and_eq_true] at h
    obtain ⟨kn, rfl, hl⟩ := axConst_spec h.2
    have h1 := hax kn
    rw [hl] at h1
    have h2 : lookupConst lenv' kn = some ⟨none⟩ := by
      cases e : lookupConst lenv' kn with
      | none => rw [e] at h1; cases h1
      | some cb =>
        rw [e] at h1
        obtain ⟨b⟩ := cb
        cases b with
        | none => rfl
        | some b => simp at h1
    exact .inr (.inr ⟨rfl, fixedS_axConst h2⟩)

theorem shrWB_get (cfg : Cfg) : ∀ {bs : List (List BinderName × LBTerm)} {c : Nat}
    {br : List BinderName × LBTerm}, (shrWB cfg lenv bs)[c]? = some br →
    ∃ b, bs[c]? = some (br.1, b) ∧ br.2 = shrW cfg lenv b
  | [], _, _, h => by simp [shrWB] at h
  | (ns, b) :: bs, 0, br, h => by
    simp only [shrWB, List.getElem?_cons_zero, Option.some.injEq] at h
    subst h; exact ⟨b, rfl, rfl⟩
  | (ns, b) :: bs, c + 1, br, h => by
    simp only [shrWB, List.getElem?_cons_succ] at h
    simpa using shrWB_get cfg (bs := bs) h

/-! ## The function is related to its source by `SS` -/

theorem ss_mkLetW {cfg : Cfg} (hax : LBoxNat.AxSame lenv lenv') {na : BinderName}
    {b b' c c' : LBTerm} (hb : SS R lenv lenv' b b')
    (hc : SS R lenv lenv' c c') (hv : VArgE cfg lenv b = true → VArgE cfg lenv b' = true) :
    SS R lenv lenv' (.letIn na b c) (mkLetW cfg lenv na b c b' c') := by
  unfold mkLetW
  split
  · rename_i h
    simp only [Bool.and_eq_true] at h
    exact .letSubst (vArgE_vlikeS hax (hv h.1)) hb hc
  · split
    · rename_i _ h
      simp only [Bool.and_eq_true] at h
      exact .letDead h.2 hc
    · exact .letIn hb hc

theorem ss_mkAppW {cfg : Cfg} (hax : LBoxNat.AxSame lenv lenv') {f a f' a' : LBTerm}
    (hf : SS R lenv lenv' f f') (ha : SS R lenv lenv' a a')
    (hv : VArgE cfg lenv a = true → VArgE cfg lenv a' = true) :
    SS R lenv lenv' (.app f a) (mkAppW cfg lenv f a f' a') := by
  unfold mkAppW
  split
  · rename_i na b'
    split
    · rename_i h
      simp only [Bool.and_eq_true] at h
      exact .betaSubst hf ha (vArgE_vlikeS hax (hv h.1))
    · exact .betaLet hf ha
  · exact .app hf ha

theorem ss_mkCaseW {ip : InductiveId × Nat} {d d' : LBTerm}
    {bs bs' : List (List BinderName × LBTerm)} (hd : SS R lenv lenv' d d')
    (hdd : ∀ i c, d = .construct i c [] → d' = .construct i c [])
    (hb : SSB R lenv lenv' bs bs') : SS R lenv lenv' (.case ip d bs) (mkCaseW ip d d' bs') := by
  unfold mkCaseW
  split
  · rename_i ind c
    split
    · rename_i b h
      have e := hdd ind c rfl
      subst e
      exact .caseCtor hd hb h
    · exact .case hd hb
  · exact .case hd hb

mutual
theorem shrW_ss (cfg : Cfg) (hL : EnvNoLimbs lenv) (hax : LBoxNat.AxSame lenv lenv') :
    ∀ t : LBTerm, noLimbs t = true → SS R lenv lenv' t (shrW cfg lenv t)
  | .box, _ => .box
  | .bvar n, _ => .bvar n
  | .fvar x, _ => .fvar x
  | .lambda _ b, h => by
    simp only [noLimbs, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
    exact .lambda (shrW_ss cfg hL hax b h.2) h.1
  | .letIn _ b c, h => by
    simp only [noLimbs, Bool.and_eq_true] at h
    exact ss_mkLetW hax (shrW_ss cfg hL hax b h.1) (shrW_ss cfg hL hax c h.2) (shrW_vArgE cfg)
  | .app f a, h => by
    simp only [noLimbs, Bool.and_eq_true] at h
    exact ss_mkAppW hax (shrW_ss cfg hL hax f h.1) (shrW_ss cfg hL hax a h.2) (shrW_vArgE cfg)
  | .const kn, _ => by
    simp only [shrW]
    split
    · rename_i b h
      obtain ⟨cb, hl, hb, hc⟩ := inlineBody?_spec h
      exact .inline hl hb (SS.refl b (hL _ _ _ hl hb)) hc
    · exact .const kn
  | .construct _ _ as, h => .construct (shrWL_ss cfg hL hax as (by simpa [noLimbs] using h))
  | .case _ d bs, h => by
    simp only [noLimbs, Bool.and_eq_true] at h
    exact ss_mkCaseW (shrW_ss cfg hL hax d h.1) (fun i c e => by subst e; rfl)
      (shrWB_ss cfg hL hax bs h.2)
  | .proj _ d, h => .proj (shrW_ss cfg hL hax d (by simpa [noLimbs] using h))
  | .fix ds _, h => .fix (shrWD_ss cfg hL hax ds (by simpa [noLimbs] using h))
  | .prim p, _ => .prim p
theorem shrWL_ss (cfg : Cfg) (hL : EnvNoLimbs lenv) (hax : LBoxNat.AxSame lenv lenv') :
    ∀ as : List LBTerm, noLimbsL as = true → SSL R lenv lenv' as (shrWL cfg lenv as)
  | [], _ => .nil
  | a :: as, h => by
    simp only [noLimbsL, Bool.and_eq_true] at h
    exact .cons (shrW_ss cfg hL hax a h.1) (shrWL_ss cfg hL hax as h.2)
theorem shrWB_ss (cfg : Cfg) (hL : EnvNoLimbs lenv) (hax : LBoxNat.AxSame lenv lenv') : ∀ bs : List (List BinderName × LBTerm),
    noLimbsB bs = true → SSB R lenv lenv' bs (shrWB cfg lenv bs)
  | [], _ => .nil
  | (_, b) :: bs, h => by
    simp only [noLimbsB, Bool.and_eq_true] at h
    exact .cons (shrW_ss cfg hL hax b h.1) (shrWB_ss cfg hL hax bs h.2)
theorem shrWD_ss (cfg : Cfg) (hL : EnvNoLimbs lenv) (hax : LBoxNat.AxSame lenv lenv') : ∀ ds : List (@FixDef LBTerm),
    noLimbsD ds = true → SSD R lenv lenv' ds (shrWD cfg lenv ds)
  | [], _ => .nil
  | ⟨_, b, _⟩ :: ds, h => by
    simp only [noLimbsD, Bool.and_eq_true] at h
    exact .cons (shrW_ss cfg hL hax b h.1) (shrWD_ss cfg hL hax ds h.2)
end

/-! ## The environment of a round -/

theorem shrWDecl_fst (cfg : Cfg) (d : Kername × GlobalDecl) : (shrWDecl cfg lenv d).1 = d.1 := by
  unfold shrWDecl; split <;> rfl

theorem find?_shrWEnv (cfg : Cfg) (kn : Kername) :
    (shrWEnv cfg lenv).find? (·.1 == kn) = (lenv.find? (·.1 == kn)).map (shrWDecl cfg lenv) := by
  unfold shrWEnv
  rw [List.find?_map]
  have e : ((fun x : Kername × GlobalDecl => x.1 == kn) ∘ shrWDecl cfg lenv) =
      (fun x => x.1 == kn) := by
    funext d
    simp only [Function.comp_apply, shrWDecl_fst]
  rw [e]

theorem lookupConst_shrWEnv' (cfg : Cfg) (c : Kername) :
    lookupConst (shrWEnv cfg lenv) c =
      (lookupConst lenv c).map fun cb => ⟨cb.cst_body.map (shrW cfg lenv)⟩ := by
  unfold lookupConst
  rw [find?_shrWEnv]
  cases lenv.find? (·.1 == c) with
  | none => rfl
  | some d =>
    obtain ⟨kn, d⟩ := d
    cases d with
    | inductiveDecl _ => rfl
    | constantDecl cb => obtain ⟨b⟩ := cb; cases b <;> rfl

theorem lookupConst_shrWEnv (cfg : Cfg) {kn : Kername} {cb : ConstantBody} {b : LBTerm}
    (hl : lookupConst lenv kn = some cb) (hb : cb.cst_body = some b) :
    lookupConst (shrWEnv cfg lenv) kn = some ⟨some (shrW cfg lenv b)⟩ := by
  rw [lookupConst_shrWEnv', hl]
  obtain ⟨body⟩ := cb
  simp only at hb
  subst hb
  rfl

theorem lookupInd_shrWEnv (cfg : Cfg) (i : InductiveId) :
    lookupInd (shrWEnv cfg lenv) i = lookupInd lenv i := by
  unfold lookupInd
  rw [find?_shrWEnv]
  cases h : lenv.find? (·.1 == i.mutualBlockName) with
  | none => rfl
  | some d =>
    obtain ⟨k, d⟩ := d
    cases d with
    | inductiveDecl mib => rfl
    | constantDecl cb =>
      obtain ⟨body⟩ := cb
      cases body <;> rfl

theorem shrWEnv_axSame (cfg : Cfg) : AxSame lenv (shrWEnv cfg lenv) := by
  intro c
  rw [lookupConst_shrWEnv']
  cases lookupConst lenv c with
  | none => rfl
  | some cb => obtain ⟨b⟩ := cb; cases b <;> rfl

theorem shrWEnv_ss (cfg : Cfg) (hL : EnvNoLimbs lenv) : EnvSS R lenv (shrWEnv cfg lenv) where
  const _ _ b hl hb := ⟨_, _, lookupConst_shrWEnv cfg hl hb, rfl, shrW_ss cfg hL (shrWEnv_axSame cfg) b (hL _ _ _ hl hb)⟩
  ind i := lookupInd_shrWEnv cfg i
  ax := shrWEnv_axSame cfg

/-! ## Closedness -/

theorem closedn_mkLetW {cfg : Cfg} {na : BinderName} {b c b' c' : LBTerm} {k : Nat}
    (hb : closedn k b' = true) (hc : closedn (k + 1) c' = true) :
    closedn k (mkLetW cfg lenv na b c b' c') = true := by
  unfold mkLetW
  split
  · exact Middle.closedn_subst _ 0 k hc (Nat.zero_le _) (by rw [Nat.sub_zero]; exact hb)
  · split
    · exact closedn_csubst rfl _ k 0 hc (Nat.zero_le _)
    · simp only [EraseProof.closedn, Bool.and_eq_true]; exact ⟨hb, hc⟩

theorem closedn_mkAppW {cfg : Cfg} {f a f' a' : LBTerm} {k : Nat}
    (hf : closedn k f' = true) (ha : closedn k a' = true) :
    closedn k (mkAppW cfg lenv f a f' a') = true := by
  unfold mkAppW
  split
  · rename_i na b'
    simp only [EraseProof.closedn] at hf
    split
    · exact Middle.closedn_subst _ 0 k hf (Nat.zero_le _) (by rw [Nat.sub_zero]; exact ha)
    · simp only [EraseProof.closedn, Bool.and_eq_true]; exact ⟨ha, hf⟩
  · simp only [EraseProof.closedn, Bool.and_eq_true]; exact ⟨hf, ha⟩

theorem closedn_mkCaseW {ip : InductiveId × Nat} {d d' : LBTerm}
    {bs' : List (List BinderName × LBTerm)} {k : Nat} (hd : closedn k d' = true)
    (hbs : closednB k bs' = true) : closedn k (mkCaseW ip d d' bs') = true := by
  unfold mkCaseW
  split
  · split
    · rename_i b h
      simpa using Middle.closednB_get (lenv := []) hbs h
    · simp only [EraseProof.closedn, Bool.and_eq_true]; exact ⟨hd, hbs⟩
  · simp only [EraseProof.closedn, Bool.and_eq_true]; exact ⟨hd, hbs⟩

theorem shrWD_length (cfg : Cfg) : ∀ ds : List (@FixDef LBTerm), (shrWD cfg lenv ds).length = ds.length
  | [] => rfl
  | ⟨_, _, _⟩ :: ds => by simp only [shrWD, List.length_cons, shrWD_length cfg ds]

mutual
/-- **`shrW` preserves closedness.** -/
theorem shrW_closedn (cfg : Cfg) : ∀ (t : LBTerm) (k : Nat), closedn k t = true →
    closedn k (shrW cfg lenv t) = true
  | .box, _, h => h
  | .bvar _, _, h => h
  | .fvar _, _, h => h
  | .lambda _ b, k, h => by
    simp only [EraseProof.closedn] at h; simp only [shrW, EraseProof.closedn]
    exact shrW_closedn cfg b _ h
  | .letIn _ b c, k, h => by
    simp only [EraseProof.closedn, Bool.and_eq_true] at h
    exact closedn_mkLetW (shrW_closedn cfg b _ h.1) (shrW_closedn cfg c _ h.2)
  | .app f a, k, h => by
    simp only [EraseProof.closedn, Bool.and_eq_true] at h
    exact closedn_mkAppW (shrW_closedn cfg f _ h.1) (shrW_closedn cfg a _ h.2)
  | .const kn, k, _ => by
    simp only [shrW]
    split
    · rename_i b hb
      obtain ⟨_, _, _, hc⟩ := inlineBody?_spec hb
      exact closedn_mono _ 0 k hc (Nat.zero_le _)
    · rfl
  | .construct _ _ as, k, h => by
    simp only [EraseProof.closedn] at h; simp only [shrW, EraseProof.closedn]
    exact shrWL_closedn cfg as _ h
  | .case _ d bs, k, h => by
    simp only [EraseProof.closedn, Bool.and_eq_true] at h
    exact closedn_mkCaseW (shrW_closedn cfg d _ h.1) (shrWB_closedn cfg bs _ h.2)
  | .proj _ d, k, h => by
    simp only [EraseProof.closedn] at h; simp only [shrW, EraseProof.closedn]
    exact shrW_closedn cfg d _ h
  | .fix ds _, k, h => by
    simp only [EraseProof.closedn] at h; simp only [shrW, EraseProof.closedn]
    rw [shrWD_length cfg]; exact shrWD_closedn cfg ds _ h
  | .prim _, _, h => h
theorem shrWL_closedn (cfg : Cfg) : ∀ (as : List LBTerm) (k : Nat), closednL k as = true →
    closednL k (shrWL cfg lenv as) = true
  | [], _, h => h
  | a :: as, k, h => by
    simp only [closednL, Bool.and_eq_true] at h; simp only [shrWL, closednL, Bool.and_eq_true]
    exact ⟨shrW_closedn cfg a _ h.1, shrWL_closedn cfg as _ h.2⟩
theorem shrWB_closedn (cfg : Cfg) : ∀ (bs : List (List BinderName × LBTerm)) (k : Nat),
    closednB k bs = true → closednB k (shrWB cfg lenv bs) = true
  | [], _, h => h
  | (_, b) :: bs, k, h => by
    simp only [closednB, Bool.and_eq_true] at h; simp only [shrWB, closednB, Bool.and_eq_true]
    exact ⟨shrW_closedn cfg b _ h.1, shrWB_closedn cfg bs _ h.2⟩
theorem shrWD_closedn (cfg : Cfg) : ∀ (ds : List (@FixDef LBTerm)) (k : Nat),
    closednD k ds = true → closednD k (shrWD cfg lenv ds) = true
  | [], _, h => h
  | ⟨_, b, _⟩ :: ds, k, h => by
    simp only [closednD, Bool.and_eq_true] at h; simp only [shrWD, closednD, Bool.and_eq_true]
    exact ⟨shrW_closedn cfg b _ h.1, shrWD_closedn cfg ds _ h.2⟩
end

theorem shrWEnv_bodiesClosed (cfg : Cfg) (hcl : BodiesClosed lenv) :
    BodiesClosed (shrWEnv cfg lenv) := by
  intro kn cb b hl hb
  rw [lookupConst_shrWEnv'] at hl
  cases e : lookupConst lenv kn with
  | none => rw [e] at hl; cases hl
  | some cb0 =>
    rw [e] at hl
    obtain ⟨b0⟩ := cb0
    cases b0 with
    | none => simp at hl; subst hl; cases hb
    | some b0 =>
      simp only [Option.map_some, Option.some.injEq] at hl
      subst hl
      simp only [Option.some.injEq] at hb
      subst hb
      exact shrW_closedn cfg b0 0 (hcl _ _ _ e rfl)

/-- A round preserves the closedness of the term and of the bodies. -/
theorem shrWRound_closed (cfg : Cfg) {p : GlobalDeclarations × LBTerm} (hcl : BodiesClosed p.1)
    (ht : closedn 0 p.2 = true) :
    BodiesClosed (shrWRound cfg p).1 ∧ closedn 0 (shrWRound cfg p).2 = true :=
  ⟨shrWEnv_bodiesClosed cfg hcl, shrW_closedn cfg p.2 0 ht⟩

theorem bodiesClosedB_shrWEnv (cfg : Cfg) {lenv : GlobalDeclarations}
    (h : NaturalModel.LBEvalFuel.bodiesClosedB lenv = true) :
    NaturalModel.LBEvalFuel.bodiesClosedB (shrWEnv cfg lenv) = true := by
  unfold NaturalModel.LBEvalFuel.bodiesClosedB shrWEnv at *
  rw [List.all_map]
  refine List.all_eq_true.mpr fun e he => ?_
  have h1 := List.all_eq_true.mp h e he
  obtain ⟨kn, d⟩ := e
  cases d with
  | inductiveDecl _ => rfl
  | constantDecl cb =>
    obtain ⟨body⟩ := cb
    cases body with
    | none => rfl
    | some b =>
      simp only [Function.comp_apply, shrWDecl] at h1 ⊢
      exact shrW_closedn cfg b 0 h1

/-- A round preserves `shrinkCheck`. -/
theorem shrinkCheck_shrWRound (cfg : Cfg) {p : GlobalDeclarations × LBTerm}
    (h : shrinkCheck p = true) : shrinkCheck (shrWRound cfg p) = true := by
  simp only [shrinkCheck, Bool.and_eq_true] at h ⊢
  exact ⟨shrW_closedn cfg p.2 0 h.1, bodiesClosedB_shrWEnv cfg h.2⟩

/-! ## Rounds over the strict binary semantics -/

/-- **A round preserves the strict evaluation to an argument value**, for a well-formed
realizer. -/
theorem shrWRound_evalV [RealizerWF R] (cfg : Cfg) {I : InductiveId → Bool}
    {p : GlobalDeclarations × LBTerm} {w : LBTerm} (hw : RArg I w)
    (hcl : BodiesClosed p.1) (ht : closedn 0 p.2 = true) (hL : noLimbsProg p = true)
    (hv : LBEvalS R defaultFlags p.1 p.2 w) :
    LBEvalS R defaultFlags (shrWRound cfg p).1 (shrWRound cfg p).2 w := by
  simp only [noLimbsProg, Bool.and_eq_true] at hL
  have hE := envNoLimbs_of_B hL.2
  obtain ⟨v', ev, sv, -⟩ := ss_evalR hcl (shrWEnv_ss cfg hE) hv ht (shrW_ss cfg hE (shrWEnv_axSame cfg) p.2 hL.1)
  rw [hw.ss_eq sv] at ev
  exact ev

/-- The stages of `n` rounds without binder `limbs`, as a check. -/
def noLimbsStagesW (cfg : Cfg) (n : Nat) (p : GlobalDeclarations × LBTerm) : Bool :=
  (List.range n).all fun i => noLimbsProg (shrWIter cfg i p)

theorem noLimbsStagesW_spec {cfg : Cfg} {n : Nat} {p : GlobalDeclarations × LBTerm}
    (h : noLimbsStagesW cfg n p = true) : ∀ i, i < n → noLimbsProg (shrWIter cfg i p) = true :=
  fun i hi => List.all_eq_true.mp h i (List.mem_range.mpr hi)

theorem shrWIter_closed (cfg : Cfg) : ∀ (n : Nat) {p : GlobalDeclarations × LBTerm},
    BodiesClosed p.1 → closedn 0 p.2 = true →
    BodiesClosed (shrWIter cfg n p).1 ∧ closedn 0 (shrWIter cfg n p).2 = true
  | 0, _, hcl, ht => ⟨hcl, ht⟩
  | n + 1, p, hcl, ht => by
    obtain ⟨h1, h2⟩ := shrWRound_closed cfg hcl ht
    exact shrWIter_closed cfg n h1 h2

/-- **`n` rounds preserve the strict evaluation to an argument value.** -/
theorem shrWIter_evalV [RealizerWF R] (cfg : Cfg) {I : InductiveId → Bool} : ∀ (n : Nat)
    {p : GlobalDeclarations × LBTerm} {w : LBTerm}, RArg I w → BodiesClosed p.1 →
    closedn 0 p.2 = true → (∀ i, i < n → noLimbsProg (shrWIter cfg i p) = true) →
    LBEvalS R defaultFlags p.1 p.2 w →
    LBEvalS R defaultFlags (shrWIter cfg n p).1 (shrWIter cfg n p).2 w
  | 0, _, _, _, _, _, _, hv => hv
  | n + 1, p, _, hw, hcl, ht, hL, hv => by
    have hv' := shrWRound_evalV cfg hw hcl ht (hL 0 (Nat.succ_pos _)) hv
    obtain ⟨h1, h2⟩ := shrWRound_closed cfg hcl ht
    exact shrWIter_evalV cfg n hw h1 h2 (fun i hi => hL (i + 1) (by omega)) hv'

theorem shrWIter_stageV [RealizerWF R] {I : InductiveId → Bool} {cfg : Cfg} {n : Nat}
    {q : GlobalDeclarations × LBTerm} (h1 : shrinkCheck q = true)
    (h2 : noLimbsStagesW cfg n q = true) : StageV R I (shrWIter cfg n) q := by
  intro w hw hv
  simp only [shrinkCheck, Bool.and_eq_true] at h1
  exact shrWIter_evalV cfg n hw (NaturalModel.LBEvalFuel.bodiesClosed_of_B h1.2) h1.1
    (noLimbsStagesW_spec h2) hv

end Middle.Div
