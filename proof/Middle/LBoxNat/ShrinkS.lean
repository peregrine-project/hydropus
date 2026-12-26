import Middle.Shrink.Fun
import Middle.LBoxNat.EvalS

/-!
# The shrink relation over the strict binary semantics

`SS R lenv lenv' t t'`: the shrink relation `Sim lenv` (`Shrink/Sim.lean`) with three
changes for `LBEvalS R`:

* `VLikeS R lenv'`: the terms that `letSubst` and `betaSubst` substitute are syntactic values,
  variables, or closed terms whose every strict evaluation in the target environment returns
  them (`FixedS R lenv'`, in place of `LBFixed`, which is about `LBEval` in every environment and
  does not hold of a spine of a realised axiom);
* the congruence `lambda` relates only λs whose binder is not `limbs` (`isLimbs`): a λ with that
  binder is related only by `enc`, to itself, when it is a closed encoding of a number. So
  `SS` does not change whether a λ encodes a number (the β-rule of `LBEvalS` applies only to
  λs that encode none), and a value that the realizer decodes is related only to itself;
* `enc`: a closed limb spine (`encLit? ≠ none`) is related to itself.

`SS.refl` holds for terms without a λ with binder `limbs` (`noLimbs`; the front emits a literal
above `2^62` as `Nat.add (Nat.shiftLeft d 62) e`, not as a limb λ). `SS` is closed under the
closed substitution of related closed terms (`SS.csubst`) and preserves closedness
(`SS.closedn`).
-/

open Lean EraseProof EraseProof.TargetSubst EraseProof.TargetLift
open LcnfProof.Sim (Realizer)
open LcnfProof.PassB.N (LBEvalS encLit?)

namespace Middle.LBoxNat

open Middle (IsSynVal noOcc noOccL noOccB noOccD csubst_noOcc noOcc_csubst closednB_get csubstB_get
  IsSynVal.csubst)

/-- The binder `limbs` of the limb spines. -/
def isLimbs : BinderName → Bool
  | .named s => s == "limbs"
  | .anon => false

theorem encLit_isLimbs {na : BinderName} {b : LBTerm} (h : encLit? (.lambda na b) ≠ none) :
    isLimbs na = true := by
  cases na with
  | anon => exact absurd rfl h
  | named s =>
    simp only [LcnfProof.PassB.N.encLit?] at h
    split at h
    · rename_i hs; simp [isLimbs, hs]
    · exact absurd rfl h

theorem encLit_none_of {na : BinderName} {b : LBTerm} (h : isLimbs na = false) :
    encLit? (.lambda na b) = none := by
  cases e : encLit? (.lambda na b) with
  | none => rfl
  | some x => rw [encLit_isLimbs (by rw [e]; simp)] at h; cases h

mutual
/-- No λ has the binder `limbs`. -/
def noLimbs : LBTerm → Bool
  | .lambda na b => !isLimbs na && noLimbs b
  | .letIn _ b c => noLimbs b && noLimbs c
  | .app f a => noLimbs f && noLimbs a
  | .construct _ _ as => noLimbsL as
  | .case _ d bs => noLimbs d && noLimbsB bs
  | .proj _ d => noLimbs d
  | .fix ds _ => noLimbsD ds
  | _ => true
/-- `noLimbs` on argument lists. -/
def noLimbsL : List LBTerm → Bool
  | [] => true
  | a :: as => noLimbs a && noLimbsL as
/-- `noLimbs` on case branches. -/
def noLimbsB : List (List BinderName × LBTerm) → Bool
  | [] => true
  | (_, b) :: bs => noLimbs b && noLimbsB bs
/-- `noLimbs` on fixpoint bodies. -/
def noLimbsD : List (@FixDef LBTerm) → Bool
  | [] => true
  | ⟨_, b, _⟩ :: ds => noLimbs b && noLimbsD ds
end

/-- Every strict evaluation of `v` in `L` returns `v`. -/
def FixedS (R : Realizer) (L : GlobalDeclarations) (v : LBTerm) : Prop :=
  ∀ w, LBEvalS R defaultFlags L v w → w = v

/-- The terms that `letSubst` and `betaSubst` substitute (`VLike` with `FixedS` in the target
environment). -/
def VLikeS (R : Realizer) (lenv' : GlobalDeclarations) (v : LBTerm) : Prop :=
  IsSynVal v = true ∨ (∃ i, v = .bvar i) ∨ (closedn 0 v = true ∧ FixedS R lenv' v)

mutual
/-- The shrink relation (see the module docstring). -/
inductive SS (R : Realizer) (lenv lenv' : GlobalDeclarations) : LBTerm → LBTerm → Prop
  | box : SS R lenv lenv' .box .box
  | bvar (n : Nat) : SS R lenv lenv' (.bvar n) (.bvar n)
  | fvar (x : FVarId) : SS R lenv lenv' (.fvar x) (.fvar x)
  | lambda {na : BinderName} {b b' : LBTerm} : SS R lenv lenv' b b' → isLimbs na = false →
      SS R lenv lenv' (.lambda na b) (.lambda na b')
  | letIn {na : BinderName} {b b' c c' : LBTerm} : SS R lenv lenv' b b' → SS R lenv lenv' c c' →
      SS R lenv lenv' (.letIn na b c) (.letIn na b' c')
  | app {f f' a a' : LBTerm} : SS R lenv lenv' f f' → SS R lenv lenv' a a' → SS R lenv lenv' (.app f a) (.app f' a')
  | const (kn : Kername) : SS R lenv lenv' (.const kn) (.const kn)
  | construct {i : InductiveId} {c : Nat} {as as' : List LBTerm} : SSL R lenv lenv' as as' →
      SS R lenv lenv' (.construct i c as) (.construct i c as')
  | case {ip : InductiveId × Nat} {d d' : LBTerm} {bs bs' : List (List BinderName × LBTerm)} :
      SS R lenv lenv' d d' → SSB R lenv lenv' bs bs' → SS R lenv lenv' (.case ip d bs) (.case ip d' bs')
  | proj {p : ProjectionInfo} {d d' : LBTerm} : SS R lenv lenv' d d' → SS R lenv lenv' (.proj p d) (.proj p d')
  | fix {ds ds' : List (@FixDef LBTerm)} {i : Nat} : SSD R lenv lenv' ds ds' →
      SS R lenv lenv' (.fix ds i) (.fix ds' i)
  | prim (p : PrimVal) : SS R lenv lenv' (.prim p) (.prim p)
  | enc {na : BinderName} {b : LBTerm} : encLit? (.lambda na b) ≠ none →
      closedn 0 (.lambda na b) = true → SS R lenv lenv' (.lambda na b) (.lambda na b)
  | inline {c : Kername} {cb : ConstantBody} {b b' : LBTerm} : lookupConst lenv c = some cb →
      cb.cst_body = some b → SS R lenv lenv' b b' → closedn 0 b' = true → SS R lenv lenv' (.const c) b'
  | betaLet {na : BinderName} {f b' a a' : LBTerm} : SS R lenv lenv' f (.lambda na b') → SS R lenv lenv' a a' →
      SS R lenv lenv' (.app f a) (.letIn na a' b')
  | betaSubst {na : BinderName} {f b' a a' : LBTerm} : SS R lenv lenv' f (.lambda na b') → SS R lenv lenv' a a' →
      VLikeS R lenv' a' → SS R lenv lenv' (.app f a) (subst a' 0 b')
  | letSubst {na : BinderName} {b v' c c' : LBTerm} : VLikeS R lenv' v' →
      SS R lenv lenv' b v' → SS R lenv lenv' c c' → SS R lenv lenv' (.letIn na b c) (subst v' 0 c')
  | letDead {na : BinderName} {b c c' : LBTerm} : noOcc 0 c = true → SS R lenv lenv' c c' →
      SS R lenv lenv' (.letIn na b c) (csubst .box 0 c')
  | caseCtor {ip : InductiveId × Nat} {ind : InductiveId} {c : Nat} {d : LBTerm}
      {brs brs' : List (List BinderName × LBTerm)} {b' : LBTerm} :
      SS R lenv lenv' d (.construct ind c []) → SSB R lenv lenv' brs brs' → brs'[c]? = some ([], b') →
      SS R lenv lenv' (.case ip d brs) b'
/-- `SS` on argument lists. -/
inductive SSL (R : Realizer) (lenv lenv' : GlobalDeclarations) : List LBTerm → List LBTerm → Prop
  | nil : SSL R lenv lenv' [] []
  | cons {a a' : LBTerm} {as as' : List LBTerm} : SS R lenv lenv' a a' → SSL R lenv lenv' as as' →
      SSL R lenv lenv' (a :: as) (a' :: as')
/-- `SS` on case branches (same binders). -/
inductive SSB (R : Realizer) (lenv lenv' : GlobalDeclarations) :
    List (List BinderName × LBTerm) → List (List BinderName × LBTerm) → Prop
  | nil : SSB R lenv lenv' [] []
  | cons {ns : List BinderName} {b b' : LBTerm} {bs bs' : List (List BinderName × LBTerm)} :
      SS R lenv lenv' b b' → SSB R lenv lenv' bs bs' → SSB R lenv lenv' ((ns, b) :: bs) ((ns, b') :: bs')
/-- `SS` on fixpoint bodies (same names and recursive-argument indices). -/
inductive SSD (R : Realizer) (lenv lenv' : GlobalDeclarations) : List (@FixDef LBTerm) → List (@FixDef LBTerm) → Prop
  | nil : SSD R lenv lenv' [] []
  | cons {nm : BinderName} {b b' : LBTerm} {r : Nat} {ds ds' : List (@FixDef LBTerm)} :
      SS R lenv lenv' b b' → SSD R lenv lenv' ds ds' → SSD R lenv lenv' (⟨nm, b, r⟩ :: ds) (⟨nm, b', r⟩ :: ds')
end

variable {R : Realizer} {lenv lenv' : GlobalDeclarations}

/-! ## Reflexivity on terms without the binder `limbs` -/

mutual
theorem SS.refl : ∀ t : LBTerm, noLimbs t = true → SS R lenv lenv' t t
  | .box, _ => .box
  | .bvar n, _ => .bvar n
  | .fvar x, _ => .fvar x
  | .lambda na b, h => by
    simp only [noLimbs, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
    exact .lambda (SS.refl b h.2) h.1
  | .letIn _ b c, h => by
    simp only [noLimbs, Bool.and_eq_true] at h
    exact .letIn (SS.refl b h.1) (SS.refl c h.2)
  | .app f a, h => by
    simp only [noLimbs, Bool.and_eq_true] at h
    exact .app (SS.refl f h.1) (SS.refl a h.2)
  | .const kn, _ => .const kn
  | .construct _ _ as, h => .construct (SSL.refl as (by simpa [noLimbs] using h))
  | .case _ d bs, h => by
    simp only [noLimbs, Bool.and_eq_true] at h
    exact .case (SS.refl d h.1) (SSB.refl bs h.2)
  | .proj _ d, h => .proj (SS.refl d (by simpa [noLimbs] using h))
  | .fix ds _, h => .fix (SSD.refl ds (by simpa [noLimbs] using h))
  | .prim p, _ => .prim p
theorem SSL.refl : ∀ as : List LBTerm, noLimbsL as = true → SSL R lenv lenv' as as
  | [], _ => .nil
  | a :: as, h => by
    simp only [noLimbsL, Bool.and_eq_true] at h
    exact .cons (SS.refl a h.1) (SSL.refl as h.2)
theorem SSB.refl : ∀ bs : List (List BinderName × LBTerm), noLimbsB bs = true → SSB R lenv lenv' bs bs
  | [], _ => .nil
  | (_, b) :: bs, h => by
    simp only [noLimbsB, Bool.and_eq_true] at h
    exact .cons (SS.refl b h.1) (SSB.refl bs h.2)
theorem SSD.refl : ∀ ds : List (@FixDef LBTerm), noLimbsD ds = true → SSD R lenv lenv' ds ds
  | [], _ => .nil
  | ⟨_, b, _⟩ :: ds, h => by
    simp only [noLimbsD, Bool.and_eq_true] at h
    exact .cons (SS.refl b h.1) (SSD.refl ds h.2)
end

/-! ## Lengths and lookups -/

theorem SSL.length {as as' : List LBTerm} (h : SSL R lenv lenv' as as') : as.length = as'.length := by
  induction as generalizing as' with
  | nil => cases h; rfl
  | cons a as ih => cases h with | cons _ h' => simp [ih h']

theorem SSD.length {ds ds' : List (@FixDef LBTerm)} (h : SSD R lenv lenv' ds ds') :
    ds.length = ds'.length := by
  induction ds generalizing ds' with
  | nil => cases h; rfl
  | cons d ds ih => cases h with | cons _ h' => simp [ih h']

theorem SSL.get {as as' : List LBTerm} (h : SSL R lenv lenv' as as') {i : Nat} {a : LBTerm}
    (hi : as[i]? = some a) : ∃ a', as'[i]? = some a' ∧ SS R lenv lenv' a a' := by
  induction as generalizing as' i with
  | nil => simp at hi
  | cons x xs ih =>
    cases h with
    | cons hx hxs =>
      cases i with
      | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi; exact ⟨_, rfl, hx⟩
      | succ i => simp only [List.getElem?_cons_succ] at hi ⊢; exact ih hxs hi

theorem SSB.get {bs bs' : List (List BinderName × LBTerm)} (h : SSB R lenv lenv' bs bs') {i : Nat}
    {br : List BinderName × LBTerm} (hi : bs[i]? = some br) :
    ∃ b', bs'[i]? = some (br.1, b') ∧ SS R lenv lenv' br.2 b' := by
  induction bs generalizing bs' i with
  | nil => simp at hi
  | cons x xs ih =>
    cases h with
    | cons hx hxs =>
      cases i with
      | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi; exact ⟨_, rfl, hx⟩
      | succ i => simp only [List.getElem?_cons_succ] at hi ⊢; exact ih hxs hi

theorem SSD.get {ds ds' : List (@FixDef LBTerm)} (h : SSD R lenv lenv' ds ds') {i : Nat}
    {d : @FixDef LBTerm} (hi : ds[i]? = some d) :
    ∃ b', ds'[i]? = some ⟨d.name, b', d.principalArgIdx⟩ ∧ SS R lenv lenv' d.body b' := by
  induction ds generalizing ds' i with
  | nil => simp at hi
  | cons x xs ih =>
    cases h with
    | cons hx hxs =>
      cases i with
      | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi; exact ⟨_, rfl, hx⟩
      | succ i => simp only [List.getElem?_cons_succ] at hi ⊢; exact ih hxs hi

theorem SSL.append : ∀ {as as' bs bs' : List LBTerm}, SSL R lenv lenv' as as' → SSL R lenv lenv' bs bs' →
    SSL R lenv lenv' (as ++ bs) (as' ++ bs')
  | [], [], _, _, .nil, h' => h'
  | _ :: _, _ :: _, _, _, .cons ha h, h' => .cons ha (SSL.append h h')

theorem SSL.drop : ∀ {as as' : List LBTerm}, SSL R lenv lenv' as as' → ∀ n : Nat,
    SSL R lenv lenv' (as.drop n) (as'.drop n)
  | [], [], .nil, _ => by simp only [List.drop_nil]; exact .nil
  | _ :: _, _ :: _, .cons ha h, 0 => .cons ha h
  | _ :: _, _ :: _, .cons _ h, n + 1 => SSL.drop h n

theorem SSL.reverse : ∀ {as as' : List LBTerm}, SSL R lenv lenv' as as' →
    SSL R lenv lenv' as.reverse as'.reverse
  | [], [], .nil => .nil
  | _ :: _, _ :: _, .cons ha h => by
    simp only [List.reverse_cons]
    exact (SSL.reverse h).append (.cons ha .nil)

theorem SSL.mem : ∀ {as as' : List LBTerm}, SSL R lenv lenv' as as' → ∀ {a' : LBTerm}, a' ∈ as' →
    ∃ a ∈ as, SS R lenv lenv' a a'
  | [], [], .nil, _, ha => by simp at ha
  | a :: _, _ :: _, .cons hx h, _, ha => by
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨a, List.mem_cons_self, hx⟩
    · obtain ⟨b, hb, hs⟩ := SSL.mem h ha
      exact ⟨b, List.mem_cons_of_mem _ hb, hs⟩

theorem SSL.mem' : ∀ {as as' : List LBTerm}, SSL R lenv lenv' as as' → ∀ {a : LBTerm}, a ∈ as →
    ∃ a' ∈ as', SS R lenv lenv' a a'
  | [], [], .nil, _, ha => by simp at ha
  | _ :: _, a' :: _, .cons hx h, _, ha => by
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨a', List.mem_cons_self, hx⟩
    · obtain ⟨b, hb, hs⟩ := SSL.mem' h ha
      exact ⟨b, List.mem_cons_of_mem _ hb, hs⟩

/-- Related spines. -/
theorem SS.mkApps : ∀ {as as' : List LBTerm}, SSL R lenv lenv' as as' → ∀ {f f' : LBTerm},
    SS R lenv lenv' f f' → SS R lenv lenv' (EraseProof.mkApps f as) (EraseProof.mkApps f' as')
  | [], [], .nil, _, _, hf => hf
  | _ :: _, _ :: _, .cons ha h, _, _, hf => SS.mkApps h (.app hf ha)


/-! ## Closedness -/

mutual
/-- `SS` preserves closedness. -/
theorem SS.closedn {t t' : LBTerm} : SS R lenv lenv' t t' → ∀ k, closedn k t = true → closedn k t' = true
  | .box, _, h => h
  | .bvar _, _, h => h
  | .fvar _, _, h => h
  | .enc _ _, _, h => h
  | .lambda hb _, k, h => by
    simp only [EraseProof.closedn] at h ⊢; exact SS.closedn hb _ h
  | .letIn hb hc, k, h => by
    simp only [EraseProof.closedn, Bool.and_eq_true] at h ⊢
    exact ⟨SS.closedn hb _ h.1, SS.closedn hc _ h.2⟩
  | .app hf ha, k, h => by
    simp only [EraseProof.closedn, Bool.and_eq_true] at h ⊢
    exact ⟨SS.closedn hf _ h.1, SS.closedn ha _ h.2⟩
  | .const _, _, h => h
  | .construct has, k, h => by
    simp only [EraseProof.closedn] at h ⊢; exact SSL.closedn has _ h
  | .case hd hbs, k, h => by
    simp only [EraseProof.closedn, Bool.and_eq_true] at h ⊢
    exact ⟨SS.closedn hd _ h.1, SSB.closedn hbs _ h.2⟩
  | .proj hd, k, h => by
    simp only [EraseProof.closedn] at h ⊢; exact SS.closedn hd _ h
  | .fix hds, k, h => by
    simp only [EraseProof.closedn] at h ⊢
    rw [← SSD.length hds]; exact SSD.closedn hds _ h
  | .prim _, _, h => h
  | .inline _ _ _ hb', k, _ => closedn_mono _ 0 k hb' (Nat.zero_le _)
  | .betaLet hf ha, k, h => by
    simp only [EraseProof.closedn, Bool.and_eq_true] at h ⊢
    have := SS.closedn hf _ h.1
    simp only [EraseProof.closedn] at this
    exact ⟨SS.closedn ha _ h.2, this⟩
  | .betaSubst hf ha _, k, h => by
    simp only [EraseProof.closedn, Bool.and_eq_true] at h
    have := SS.closedn hf _ h.1
    simp only [EraseProof.closedn] at this
    exact closedn_subst _ 0 k this (Nat.zero_le _) (by rw [Nat.sub_zero]; exact SS.closedn ha _ h.2)
  | .letSubst _ hb hc, k, h => by
    simp only [EraseProof.closedn, Bool.and_eq_true] at h
    exact closedn_subst _ 0 k (SS.closedn hc _ h.2) (Nat.zero_le _)
      (by rw [Nat.sub_zero]; exact SS.closedn hb _ h.1)
  | .letDead _ hc, k, h => by
    simp only [EraseProof.closedn, Bool.and_eq_true] at h
    exact closedn_csubst rfl _ k 0 (SS.closedn hc _ h.2) (Nat.zero_le _)
  | .caseCtor _ hbs hbr, k, h => by
    simp only [EraseProof.closedn, Bool.and_eq_true] at h
    have := closednB_get (lenv := lenv) (SSB.closedn hbs _ h.2) hbr
    simpa using this
theorem SSL.closedn {as as' : List LBTerm} : SSL R lenv lenv' as as' → ∀ k, closednL k as = true →
    closednL k as' = true
  | .nil, _, h => h
  | .cons ha has, k, h => by
    simp only [closednL, Bool.and_eq_true] at h ⊢
    exact ⟨SS.closedn ha _ h.1, SSL.closedn has _ h.2⟩
theorem SSB.closedn {bs bs' : List (List BinderName × LBTerm)} : SSB R lenv lenv' bs bs' → ∀ k,
    closednB k bs = true → closednB k bs' = true
  | .nil, _, h => h
  | .cons hb hbs, k, h => by
    simp only [closednB, Bool.and_eq_true] at h ⊢
    exact ⟨SS.closedn hb _ h.1, SSB.closedn hbs _ h.2⟩
theorem SSD.closedn {ds ds' : List (@FixDef LBTerm)} : SSD R lenv lenv' ds ds' → ∀ k,
    closednD k ds = true → closednD k ds' = true
  | .nil, _, h => h
  | .cons hb hds, k, h => by
    simp only [closednD, Bool.and_eq_true] at h ⊢
    exact ⟨SS.closedn hb _ h.1, SSD.closedn hds _ h.2⟩
end

/-! ## Closed substitution -/

theorem VLikeS.csubst {u v : LBTerm} (hu : EraseProof.closedn 0 u = true)
    (hfx : IsSynVal u = true ∨ FixedS R lenv' u) (h : VLikeS R lenv' v) (k : Nat) :
    VLikeS R lenv' (EraseProof.csubst u k v) := by
  rcases h with h | ⟨i, rfl⟩ | ⟨hc, hf⟩
  · exact .inl (IsSynVal.csubst h k)
  · simp only [EraseProof.csubst]
    split
    · rcases hfx with h | h
      · exact .inl h
      · exact .inr (.inr ⟨hu, h⟩)
    · split
      · exact .inr (.inl ⟨_, rfl⟩)
      · exact .inr (.inl ⟨_, rfl⟩)
  · rw [csubst_closedn u v 0 k hc (Nat.zero_le _)]
    exact .inr (.inr ⟨hc, hf⟩)

mutual
/-- **`SS` is closed under the closed substitution of related closed terms.** -/
theorem SS.csubst {u u' : LBTerm} (hu : EraseProof.closedn 0 u = true) (hu' : EraseProof.closedn 0 u' = true)
    (hfx : IsSynVal u' = true ∨ FixedS R lenv' u') (huu : SS R lenv lenv' u u') {t t' : LBTerm} :
    SS R lenv lenv' t t' → ∀ k, SS R lenv lenv' (EraseProof.csubst u k t) (EraseProof.csubst u' k t')
  | .box, _ => .box
  | .bvar n, k => by
    simp only [EraseProof.csubst]
    split
    · exact huu
    · split
      · exact .bvar _
      · exact .bvar _
  | .fvar x, _ => .fvar x
  | .lambda hb hn, k => .lambda (SS.csubst hu hu' hfx huu hb (k + 1)) hn
  | .enc he hc, k => by
    rw [csubst_closedn u _ 0 k hc (Nat.zero_le _), csubst_closedn u' _ 0 k hc (Nat.zero_le _)]
    exact .enc he hc
  | .letIn hb hc, k => .letIn (SS.csubst hu hu' hfx huu hb k) (SS.csubst hu hu' hfx huu hc (k + 1))
  | .app hf ha, k => .app (SS.csubst hu hu' hfx huu hf k) (SS.csubst hu hu' hfx huu ha k)
  | .const kn, _ => .const kn
  | .construct has, k => .construct (SSL.csubst hu hu' hfx huu has k)
  | .case hd hbs, k => .case (SS.csubst hu hu' hfx huu hd k) (SSB.csubst hu hu' hfx huu hbs k)
  | .proj hd, k => .proj (SS.csubst hu hu' hfx huu hd k)
  | .fix hds, k => by
    simp only [EraseProof.csubst]
    rw [← SSD.length hds]
    exact .fix (SSD.csubst hu hu' hfx huu hds _)
  | .prim p, _ => .prim p
  | .inline hc hb hs hb', k => by
    simp only [EraseProof.csubst]
    rw [csubst_closedn u' _ 0 k hb' (Nat.zero_le _)]
    exact .inline hc hb hs hb'
  | .betaLet hf ha, k => .betaLet (SS.csubst hu hu' hfx huu hf k) (SS.csubst hu hu' hfx huu ha k)
  | .betaSubst hf ha hv, k => by
    simp only [EraseProof.csubst]
    rw [csubst_subst hu' _ _ 0 k (Nat.zero_le _), Nat.sub_zero]
    have h1 := SS.csubst hu hu' hfx huu hf k
    simp only [EraseProof.csubst] at h1
    exact .betaSubst h1 (SS.csubst hu hu' hfx huu ha k) (VLikeS.csubst hu' hfx hv k)
  | .letSubst hv hs hc, k => by
    simp only [EraseProof.csubst]
    rw [csubst_subst hu' _ _ 0 k (Nat.zero_le _), Nat.sub_zero]
    exact .letSubst (VLikeS.csubst hu' hfx hv k) (SS.csubst hu hu' hfx huu hs k)
      (SS.csubst hu hu' hfx huu hc (k + 1))
  | .letDead hn hc, k => by
    simp only [EraseProof.csubst]
    rw [csubst_comm hu' rfl _ 0 k (Nat.zero_le _)]
    exact .letDead (noOcc_csubst hu _ 0 k hn (Nat.zero_le _)) (SS.csubst hu hu' hfx huu hc (k + 1))
  | .caseCtor hd hbs hbr, k => by
    simp only [EraseProof.csubst]
    have h1 := SS.csubst hu hu' hfx huu hd k
    simp only [EraseProof.csubst, csubstL] at h1
    have h2 := csubstB_get (u := u') (k := k) hbr
    simp only [List.length_nil, Nat.add_zero] at h2
    exact .caseCtor h1 (SSB.csubst hu hu' hfx huu hbs k) h2
theorem SSL.csubst {u u' : LBTerm} (hu : EraseProof.closedn 0 u = true) (hu' : EraseProof.closedn 0 u' = true)
    (hfx : IsSynVal u' = true ∨ FixedS R lenv' u') (huu : SS R lenv lenv' u u') {as as' : List LBTerm} :
    SSL R lenv lenv' as as' → ∀ k, SSL R lenv lenv' (csubstL u k as) (csubstL u' k as')
  | .nil, _ => .nil
  | .cons ha has, k => .cons (SS.csubst hu hu' hfx huu ha k) (SSL.csubst hu hu' hfx huu has k)
theorem SSB.csubst {u u' : LBTerm} (hu : EraseProof.closedn 0 u = true) (hu' : EraseProof.closedn 0 u' = true)
    (hfx : IsSynVal u' = true ∨ FixedS R lenv' u') (huu : SS R lenv lenv' u u') {bs bs' : List (List BinderName × LBTerm)} :
    SSB R lenv lenv' bs bs' → ∀ k, SSB R lenv lenv' (csubstB u k bs) (csubstB u' k bs')
  | .nil, _ => .nil
  | .cons hb hbs, k => .cons (SS.csubst hu hu' hfx huu hb _) (SSB.csubst hu hu' hfx huu hbs k)
theorem SSD.csubst {u u' : LBTerm} (hu : EraseProof.closedn 0 u = true) (hu' : EraseProof.closedn 0 u' = true)
    (hfx : IsSynVal u' = true ∨ FixedS R lenv' u') (huu : SS R lenv lenv' u u') {ds ds' : List (@FixDef LBTerm)} :
    SSD R lenv lenv' ds ds' → ∀ k, SSD R lenv lenv' (csubstD u k ds) (csubstD u' k ds')
  | .nil, _ => .nil
  | .cons hb hds, k => .cons (SS.csubst hu hu' hfx huu hb k) (SSD.csubst hu hu' hfx huu hds k)
end

/-- `SS` is closed under `substl` of related closed terms. -/
theorem SS.substl : ∀ {us us' : List LBTerm}, SSL R lenv lenv' us us' →
    (∀ u ∈ us, EraseProof.closedn 0 u = true) → (∀ u ∈ us', EraseProof.closedn 0 u = true) →
    (∀ u ∈ us', IsSynVal u = true ∨ FixedS R lenv' u) →
    ∀ {t t' : LBTerm}, SS R lenv lenv' t t' → SS R lenv lenv' (EraseProof.substl us t) (EraseProof.substl us' t')
  | [], [], _, _, _, _, _, _, h => h
  | u :: us, u' :: us', .cons hu hus, hc, hc', hf, t, t', h => by
    show SS R lenv lenv' (EraseProof.substl us (EraseProof.csubst u 0 t))
      (EraseProof.substl us' (EraseProof.csubst u' 0 t'))
    exact SS.substl hus (fun v hv => hc v (List.mem_cons_of_mem _ hv))
      (fun v hv => hc' v (List.mem_cons_of_mem _ hv)) (fun v hv => hf v (List.mem_cons_of_mem _ hv))
      (SS.csubst (hc u List.mem_cons_self) (hc' u' List.mem_cons_self) (hf u' List.mem_cons_self) hu h 0)

end Middle.LBoxNat