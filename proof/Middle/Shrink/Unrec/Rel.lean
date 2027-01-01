import Middle.Shrink.Unrec.Fun

/-!
# A recursor without its induction hypotheses is a `case`: the relation

`UF t t'`: the congruence of λ□ with four more rules.

* `unfix`: a member of a block that calls no member of the block, with principal argument 0, is related to its body.
* `sat`: the same for a principal argument `k > 0`, applied to `k + 1` arguments.
* `natrec`: the fixpoint of `Nat.rec` applied to all its arguments, with a minor premise that does not use its induction hypothesis, is
  related to one step of the fixpoint.
* `dead`: `(λ p. λ ih. b) x e` is related to `(λ p. λ ih. b') x' □` when `b` does not mention `ih`. The programs do not have this form; the
  evaluation of the two sides of `natrec` reaches it.

`UF` is closed under the closed substitution of related closed terms (`UF.csubst`) and relates `t` to `ufT t` (`ufT_uf`).
-/

open Lean EraseProof EraseProof.TargetSubst EraseProof.TargetLift
open LcnfProof.Sim (Realizer)
open LcnfProof.PassB.N (encLit? decS)

namespace Middle.Unrec

open Middle (noOcc noOcc_csubst csubst_noOcc mkApps_snoc')
open Middle.LBoxNat (AxSame RArg RVal isLimbs encLit_isLimbs decS_some noLimbs noLimbsL noLimbsB
  noLimbsD EnvNoLimbs)

/-! ## `lowN` and `noOccN` -/

theorem lowN_closedn : ∀ (n : Nat) (b : LBTerm) (k : Nat), closedn (k + 1 + n) b = true →
    closedn (k + 1) (lowN n b) = true
  | 0, _, _, h => h
  | n + 1, b, k, h => lowN_closedn n _ k (closedn_csubst rfl b (k + 1 + n) 1 h (by omega))

theorem lowN_csubst {u : LBTerm} (hu : closedn 0 u = true) : ∀ (n : Nat) (b : LBTerm) (k : Nat),
    csubst u (k + 1) (lowN n b) = lowN n (csubst u (k + 1 + n) b)
  | 0, _, _ => rfl
  | n + 1, b, k => by
    simp only [lowN]
    rw [lowN_csubst hu n _ k, csubst_comm hu rfl b 1 (k + 1 + n) (by omega)]
    rfl

theorem noOccN_csubst {u : LBTerm} (hu : closedn 0 u = true) : ∀ (n : Nat) (b : LBTerm) (k : Nat),
    noOccN n b = true → noOccN n (csubst u (k + 1 + n) b) = true
  | 0, _, _, _ => rfl
  | n + 1, b, k, h => by
    simp only [noOccN, Bool.and_eq_true] at h ⊢
    refine ⟨noOcc_csubst hu b 1 (k + 1 + n) h.1 (by omega), ?_⟩
    have := noOccN_csubst hu n _ k h.2
    rw [csubst_comm hu rfl b 1 (k + 1 + n) (by omega)] at this
    exact this

/-- The substitution of a block's members in a body that does not mention them. -/
theorem substl_lam : ∀ (us : List LBTerm) (na : BinderName) (b : LBTerm), noOccN us.length b = true →
    substl us (.lambda na b) = .lambda na (lowN us.length b)
  | [], _, _, _ => rfl
  | u :: us, na, b, h => by
    simp only [List.length_cons, noOccN, Bool.and_eq_true] at h
    show substl us (.lambda na (csubst u 1 b)) = _
    rw [csubst_noOcc u .box b 1 h.1]
    exact substl_lam us na _ h.2

/-! ## `lamOK` and spines -/

theorem lamOK_csubst (u : LBTerm) : ∀ (k : Nat) {t : LBTerm} (j : Nat), lamOK k t = true → lamOK k (csubst u j t) = true
  | 0, .lambda _ _, _, h => h
  | k + 1, .lambda _ b, j, h => by
    simp only [lamOK, csubst, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, lamOK_csubst u k (j + 1) h.2⟩
  | 0, .box, _, h | 0, .bvar _, _, h | 0, .fvar _, _, h | 0, .letIn _ _ _, _, h | 0, .app _ _, _, h | 0, .const _, _, h
  | 0, .construct _ _ _, _, h | 0, .case _ _ _, _, h | 0, .proj _ _, _, h | 0, .fix _ _, _, h | 0, .prim _, _, h
  | _ + 1, .box, _, h | _ + 1, .bvar _, _, h | _ + 1, .fvar _, _, h | _ + 1, .letIn _ _ _, _, h | _ + 1, .app _ _, _, h
  | _ + 1, .const _, _, h | _ + 1, .construct _ _ _, _, h | _ + 1, .case _ _ _, _, h | _ + 1, .proj _ _, _, h
  | _ + 1, .fix _ _, _, h | _ + 1, .prim _, _, h => by simp [lamOK] at h

theorem lamOK_inv {k : Nat} {t : LBTerm} (h : lamOK k t = true) : ∃ na b, t = .lambda na b ∧ isLimbs na = false := by
  cases t <;> cases k <;> simp_all [lamOK]

theorem lamOK_lowN {k : Nat} {na : BinderName} : ∀ (n : Nat) {b : LBTerm}, lamOK k (.lambda na b) = true →
    lamOK k (.lambda na (lowN n b)) = true
  | 0, _, h => h
  | n + 1, _, h => lamOK_lowN n (lamOK_csubst .box k 0 h)

theorem closedn_mkAppsL {k : Nat} : ∀ (as : List LBTerm) (f : LBTerm),
    closedn k (mkApps f as) = (closedn k f && closednL k as)
  | [], f => by simp [mkApps, closednL]
  | a :: as, f => by rw [mkApps, closedn_mkAppsL as]; simp [closedn, closednL, Bool.and_assoc]

theorem csubst_mkAppsL (u : LBTerm) (k : Nat) : ∀ (as : List LBTerm) (f : LBTerm),
    csubst u k (mkApps f as) = mkApps (csubst u k f) (csubstL u k as)
  | [], _ => rfl
  | a :: as, f => csubst_mkAppsL u k as (.app f a)

theorem csubstL_length (u : LBTerm) (k : Nat) : ∀ as : List LBTerm, (csubstL u k as).length = as.length
  | [] => rfl
  | _ :: as => congrArg (· + 1) (csubstL_length u k as)

theorem spine_eq : ∀ f : LBTerm, ∃ as, f = mkApps (EraseProof.headOf f) as ∧ as.length = nargs f
  | .app f a => by
    obtain ⟨as, e, l⟩ := spine_eq f
    refine ⟨as ++ [a], ?_, by simp [nargs, l]⟩
    show _ = mkApps (EraseProof.headOf f) (as ++ [a])
    rw [mkApps_snoc', ← e]
  | .box | .bvar _ | .fvar _ | .lambda _ _ | .letIn _ _ _ | .const _ | .construct _ _ _ | .case _ _ _ | .proj _ _ | .fix _ _
  | .prim _ => ⟨[], rfl, rfl⟩

theorem openHead_mkApps : ∀ (as : List LBTerm) (f : LBTerm), openHead (mkApps f as) = mkApps (openHead f) as
  | [], _ => rfl
  | a :: as, f => openHead_mkApps as (.app f a)

/-- What `satOK` says. -/
theorem satOK_eq {f : LBTerm} (h : satOK f = true) : ∃ ds i nm na b k as, f = mkApps (.fix ds i) as ∧ 0 < k ∧ as.length = k ∧
    ds[i]? = some ⟨nm, .lambda na b, k⟩ ∧ lamOK k (.lambda na b) = true ∧ noOccN ds.length b = true := by
  obtain ⟨as, e, l⟩ := spine_eq f
  unfold satOK at h
  split at h
  · rename_i ds i hd
    split at h
    · rename_i he
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      rw [hd] at e
      exact ⟨_, _, _, _, _, _, _, e, h.1.1.1, l.trans h.1.1.2, he, h.1.2, h.2⟩
    · cases h
  · cases h

/-! ## The relation -/

mutual
/-- The congruence with `unfix`, `sat`, `natrec` and `dead`. A λ with the binder `limbs` is related only by `enc`. -/
inductive UF : LBTerm → LBTerm → Prop
  | box : UF .box .box
  | bvar (n : Nat) : UF (.bvar n) (.bvar n)
  | fvar (x : FVarId) : UF (.fvar x) (.fvar x)
  | lambda {na : BinderName} {b b' : LBTerm} : UF b b' → isLimbs na = false →
      UF (.lambda na b) (.lambda na b')
  | enc {na : BinderName} {b : LBTerm} : encLit? (.lambda na b) ≠ none →
      closedn 0 (.lambda na b) = true → UF (.lambda na b) (.lambda na b)
  | letIn {na : BinderName} {b b' c c' : LBTerm} : UF b b' → UF c c' →
      UF (.letIn na b c) (.letIn na b' c')
  | app {f f' a a' : LBTerm} : UF f f' → UF a a' → UF (.app f a) (.app f' a')
  | const (kn : Kername) : UF (.const kn) (.const kn)
  | construct {i : InductiveId} {c : Nat} {as as' : List LBTerm} : UFL as as' →
      UF (.construct i c as) (.construct i c as')
  | case {ip : InductiveId × Nat} {d d' : LBTerm} {bs bs' : List (List BinderName × LBTerm)} :
      UF d d' → UFB bs bs' → UF (.case ip d bs) (.case ip d' bs')
  | proj {p : ProjectionInfo} {d d' : LBTerm} : UF d d' → UF (.proj p d) (.proj p d')
  | fix {ds ds' : List (@FixDef LBTerm)} {i : Nat} : UFD ds ds' → UF (.fix ds i) (.fix ds' i)
  | prim (p : PrimVal) : UF (.prim p) (.prim p)
  | unfix {ds : List (@FixDef LBTerm)} {i : Nat} {nm na : BinderName} {b b' : LBTerm} :
      ds[i]? = some ⟨nm, .lambda na b, 0⟩ → isLimbs na = false → noOccN ds.length b = true → UF b b' →
      UF (.fix ds i) (.lambda na (lowN ds.length b'))
  | sat {ds ds' : List (@FixDef LBTerm)} {i k : Nat} {nm na : BinderName} {b b' F G a a' : LBTerm} {as as' : List LBTerm} :
      F = mkApps (.fix ds i) as → G = mkApps (.lambda na (lowN ds.length b')) as' → 0 < k → as.length = k →
      ds[i]? = some ⟨nm, .lambda na b, k⟩ → lamOK k (.lambda na b) = true → noOccN ds.length b = true → UFD ds ds' →
      ds'[i]? = some ⟨nm, .lambda na b', k⟩ → UFL as as' → UF a a' → UF (.app F a) (.app G a')
  | natrec {r : NRec} {F G m m' z z' b b' n n' : LBTerm} {na nc : BinderName} : F = r.fix → G = r.nofix →
      noLimbs r.fix = true → isLimbs na = false → isLimbs nc = false → noOcc 0 b = true →
      UF m m' → UF z z' → UF b b' → UF n n' →
      UF (.app (.app (.app (.app F m) z) (.lambda na (.lambda nc b))) n)
        (.app (.app (.app (.app G m') z') (.lambda na (.lambda nc b'))) n')
  | dead {x x' b b' e : LBTerm} {na nc : BinderName} : isLimbs na = false → isLimbs nc = false →
      noOcc 0 b = true → UF b b' → UF x x' →
      UF (.app (.app (.lambda na (.lambda nc b)) x) e) (.app (.app (.lambda na (.lambda nc b')) x') .box)
/-- `UF` on argument lists. -/
inductive UFL : List LBTerm → List LBTerm → Prop
  | nil : UFL [] []
  | cons {a a' : LBTerm} {as as' : List LBTerm} : UF a a' → UFL as as' → UFL (a :: as) (a' :: as')
/-- `UF` on case branches. -/
inductive UFB : List (List BinderName × LBTerm) → List (List BinderName × LBTerm) → Prop
  | nil : UFB [] []
  | cons {ns : List BinderName} {b b' : LBTerm} {bs bs' : List (List BinderName × LBTerm)} :
      UF b b' → UFB bs bs' → UFB ((ns, b) :: bs) ((ns, b') :: bs')
/-- `UF` on fixpoint bodies. -/
inductive UFD : List (@FixDef LBTerm) → List (@FixDef LBTerm) → Prop
  | nil : UFD [] []
  | cons {nm : BinderName} {b b' : LBTerm} {r : Nat} {ds ds' : List (@FixDef LBTerm)} :
      UF b b' → UFD ds ds' → UFD (⟨nm, b, r⟩ :: ds) (⟨nm, b', r⟩ :: ds')
end

/-! ## Lengths and lookups -/

theorem UFL.length : ∀ {as as' : List LBTerm}, UFL as as' → as.length = as'.length
  | _, _, .nil => rfl
  | _, _, .cons _ h => congrArg (· + 1) h.length

theorem UFD.length : ∀ {ds ds' : List (@FixDef LBTerm)}, UFD ds ds' → ds.length = ds'.length
  | _, _, .nil => rfl
  | _, _, .cons _ h => congrArg (· + 1) h.length

theorem UFL.get : ∀ {as as' : List LBTerm}, UFL as as' → ∀ {i : Nat} {a : LBTerm},
    as[i]? = some a → ∃ a', as'[i]? = some a' ∧ UF a a'
  | _, _, .nil, _, _, h => by simp at h
  | _, _, .cons ha _, 0, _, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h; exact ⟨_, rfl, ha⟩
  | _, _, .cons _ hs, i + 1, _, h => by
    simp only [List.getElem?_cons_succ] at h ⊢; exact hs.get h

theorem UFB.get : ∀ {bs bs' : List (List BinderName × LBTerm)}, UFB bs bs' → ∀ {i : Nat}
    {br : List BinderName × LBTerm}, bs[i]? = some br → ∃ b', bs'[i]? = some (br.1, b') ∧ UF br.2 b'
  | _, _, .nil, _, _, h => by simp at h
  | _, _, .cons ha _, 0, _, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h; exact ⟨_, rfl, ha⟩
  | _, _, .cons _ hs, i + 1, _, h => by
    simp only [List.getElem?_cons_succ] at h ⊢; exact hs.get h

theorem UFD.get : ∀ {ds ds' : List (@FixDef LBTerm)}, UFD ds ds' → ∀ {i : Nat} {d : @FixDef LBTerm},
    ds[i]? = some d → ∃ b', ds'[i]? = some ⟨d.name, b', d.principalArgIdx⟩ ∧ UF d.body b'
  | _, _, .nil, _, _, h => by simp at h
  | _, _, .cons ha _, 0, _, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h; exact ⟨_, rfl, ha⟩
  | _, _, .cons _ hs, i + 1, _, h => by
    simp only [List.getElem?_cons_succ] at h ⊢; exact hs.get h

theorem UFL.append : ∀ {as as' bs bs' : List LBTerm}, UFL as as' → UFL bs bs' →
    UFL (as ++ bs) (as' ++ bs')
  | _, _, _, _, .nil, h => h
  | _, _, _, _, .cons ha hs, h => .cons ha (hs.append h)

theorem UFL.drop : ∀ {as as' : List LBTerm}, UFL as as' → ∀ n, UFL (as.drop n) (as'.drop n)
  | _, _, h, 0 => h
  | _, _, .nil, _ + 1 => .nil
  | _, _, .cons _ h, n + 1 => h.drop n

theorem UFL.reverse : ∀ {as as' : List LBTerm}, UFL as as' → UFL as.reverse as'.reverse
  | _, _, .nil => .nil
  | _, _, .cons ha h => by
    simp only [List.reverse_cons]; exact h.reverse.append (.cons ha .nil)

theorem UF.mkApps : ∀ {as as' : List LBTerm}, UFL as as' → ∀ {f f' : LBTerm}, UF f f' →
    UF (mkApps f as) (mkApps f' as')
  | _, _, .nil, _, _, h => h
  | _, _, .cons ha hs, _, _, h => UF.mkApps hs (.app h ha)

theorem closednD_get : ∀ {ds : List (@FixDef LBTerm)} {k i : Nat} {d : @FixDef LBTerm},
    closednD k ds = true → ds[i]? = some d → closedn k d.body = true
  | [], _, _, _, _, h => by simp at h
  | d :: _, _, 0, _, hc, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp only [closednD, Bool.and_eq_true] at hc
    exact hc.1
  | _ :: ds, _, i + 1, _, hc, h => by
    simp only [closednD, Bool.and_eq_true] at hc
    exact closednD_get (ds := ds) hc.2 (by simpa using h)

theorem csubstD_length (u : LBTerm) : ∀ (ds : List (@FixDef LBTerm)) (k : Nat),
    (csubstD u k ds).length = ds.length
  | [], _ => rfl
  | _ :: ds, k => congrArg (· + 1) (csubstD_length u ds k)

theorem csubstD_get (u : LBTerm) : ∀ {ds : List (@FixDef LBTerm)} {k i : Nat} {d : @FixDef LBTerm},
    ds[i]? = some d → (csubstD u k ds)[i]? = some ⟨d.name, csubst u k d.body, d.principalArgIdx⟩
  | [], _, _, _, h => by simp at h
  | d :: _, _, 0, _, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h; rfl
  | _ :: ds, k, i + 1, _, h => by
    simp only [List.getElem?_cons_succ] at h
    exact csubstD_get u (ds := ds) (k := k) h

/-! ## The fixpoint of `Nat.rec` -/

theorem NRec.fix_closedn (r : NRec) (k : Nat) : closedn k r.fix = true := by
  simp [NRec.fix, NRec.fn, NRec.body, NRec.self, closedn, closednD, closednB]

theorem NRec.nofix_closedn (r : NRec) (k : Nat) : closedn k r.nofix = true := by
  simp [NRec.nofix, NRec.fn, NRec.body, closedn, closednB]

theorem NRec.fix_csubst (r : NRec) (u : LBTerm) (k : Nat) : csubst u k r.fix = r.fix :=
  csubst_closedn u _ 0 k (r.fix_closedn 0) (Nat.zero_le _)

theorem NRec.nofix_csubst (r : NRec) (u : LBTerm) (k : Nat) : csubst u k r.nofix = r.nofix :=
  csubst_closedn u _ 0 k (r.nofix_closedn 0) (Nat.zero_le _)

theorem nrOf_eq {t : LBTerm} {r : NRec} (h : nrOf t = some r) : t = r.fix := by
  unfold nrOf at h
  split at h
  · split at h
    · rename_i ht
      cases h
      exact LcnfProof.KlSim.teq_sound ht
    · cases h
  · cases h

/-- What `nrOK` says. -/
theorem nrOK_eq {f : LBTerm} {r : NRec} (h : nrOK f = some r) :
    ∃ m z na nc b, f = .app (.app (.app r.fix m) z) (.lambda na (.lambda nc b)) ∧
      isLimbs na = false ∧ isLimbs nc = false ∧ noOcc 0 b = true := by
  unfold nrOK at h
  split at h
  · split at h
    · rename_i hc
      simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hc
      obtain rfl := nrOf_eq h
      exact ⟨_, _, _, _, _, rfl, hc.1.1, hc.1.2, hc.2⟩
    · cases h
  · cases h

/-- What `ufOK` says. -/
theorem ufOK_eq {ds : List (@FixDef LBTerm)} {i : Nat} (h : ufOK ds i = true) :
    ∃ nm na b, ds[i]? = some ⟨nm, .lambda na b, 0⟩ ∧ isLimbs na = false ∧ noOccN ds.length b = true := by
  unfold ufOK at h
  split at h
  · rename_i he
    simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
    exact ⟨_, _, _, he, h.1, h.2⟩
  · cases h

/-- A block that `ufT` unfolds, from its related members. -/
theorem UFD.unfix {ds ds' : List (@FixDef LBTerm)} {i : Nat} (hd : UFD ds ds') (h : ufOK ds i = true) :
    UF (.fix ds i) (ufHead ds' i) := by
  obtain ⟨nm, na, b, he, hl, hn⟩ := ufOK_eq h
  obtain ⟨b', he', hb⟩ := hd.get he
  cases hb with
  | lambda hb _ =>
    simp only [ufHead, he']
    rw [← hd.length]
    exact .unfix he hl hn hb
  | enc he _ => rw [encLit_isLimbs he] at hl; cases hl

theorem uf_lambda_inv {na : BinderName} {b x : LBTerm} (h : UF (.lambda na b) x) (hl : isLimbs na = false) :
    ∃ b', x = .lambda na b' ∧ UF b b' := by
  cases h with
  | lambda hb _ => exact ⟨_, rfl, hb⟩
  | enc he _ => rw [encLit_isLimbs he] at hl; cases hl

/-- A fixpoint is related to a fixpoint, or it is unfolded. -/
theorem uf_fix_inv {ds : List (@FixDef LBTerm)} {i : Nat} {x : LBTerm} (h : UF (.fix ds i) x) :
    (∃ ds', x = .fix ds' i ∧ UFD ds ds') ∨
      ∃ nm na b b', ds[i]? = some ⟨nm, .lambda na b, 0⟩ ∧ x = .lambda na (lowN ds.length b') ∧
        isLimbs na = false ∧ noOccN ds.length b = true ∧ UF b b' := by
  cases h with
  | fix hd => exact .inl ⟨_, rfl, hd⟩
  | unfix he hl hn hb => exact .inr ⟨_, _, _, _, he, rfl, hl, hn, hb⟩

theorem nargs_mkApps : ∀ (as : List LBTerm) (h : LBTerm), nargs (mkApps h as) = nargs h + as.length
  | [], _ => rfl
  | a :: as, h => by
    show nargs (mkApps (.app h a) as) = _
    rw [nargs_mkApps as]; simp only [nargs, List.length_cons]; omega

/-- The heads that `sat`, `natrec` and `dead` do not change: not a λ, and a fixpoint only with at most as many arguments as its principal
argument index says. -/
def KeepHead (h : LBTerm) (n : Nat) : Prop :=
  match h with
  | .const _ | .construct _ _ _ => True
  | .fix ds i => ∃ k fn, cunfoldFix ds i = some (k, fn) ∧ n ≤ k
  | _ => False

theorem KeepHead.mono {h : LBTerm} {n m : Nat} (hk : KeepHead h n) (hm : m ≤ n) : KeepHead h m := by
  cases h <;> simp only [KeepHead] at hk ⊢
  obtain ⟨k, fn, e, hn⟩ := hk
  exact ⟨k, fn, e, by omega⟩

theorem uf_mkApps_inv {h : LBTerm} : ∀ (as : List LBTerm) {x : LBTerm}, KeepHead h as.length → UF (mkApps h as) x →
    ∃ h' as', x = mkApps h' as' ∧ UF h h' ∧ UFL as as' := by
  intro as
  induction as using List.reverseRecOn with
  | nil => intro x _ hx; exact ⟨x, [], rfl, hx, .nil⟩
  | append_singleton init a ih =>
    intro x hk hx
    have h0 : EraseProof.headOf h = h ∧ nargs h = 0 := by
      cases h <;> first | exact ⟨rfl, rfl⟩ | simp only [KeepHead] at hk
    rw [mkApps_snoc'] at hx
    generalize ef : EraseProof.mkApps h init = f at hx
    cases hx with
    | app hf ha =>
      subst ef
      obtain ⟨h', as', rfl, hh', hs⟩ := ih (hk.mono (by simp)) hf
      exact ⟨h', as' ++ [_], by rw [mkApps_snoc'], hh', hs.append (.cons ha .nil)⟩
    | sat hF _ _ hl he =>
      subst hF
      have e1 := congrArg EraseProof.headOf ef
      have e2 := congrArg nargs ef
      rw [nargs_mkApps, nargs_mkApps, h0.2] at e2
      rw [headOf_mkApps, headOf_mkApps, h0.1] at e1
      simp only [EraseProof.headOf, nargs] at e1 e2
      subst e1
      obtain ⟨k, fn, e, hn⟩ := hk
      simp only [cunfoldFix, he, Option.map_some, Option.some.injEq, Prod.mk.injEq] at e
      rw [List.length_append, List.length_singleton] at hn
      omega
    | natrec hF =>
      subst hF
      have e1 := congrArg EraseProof.headOf ef
      have e2 := congrArg nargs ef
      rw [nargs_mkApps, h0.2] at e2
      rw [headOf_mkApps, h0.1] at e1
      simp only [EraseProof.headOf, nargs, NRec.fix] at e1 e2
      subst e1
      obtain ⟨k, fn, e, hn⟩ := hk
      simp only [cunfoldFix, List.getElem?_cons_zero, Option.map_some, Option.some.injEq, Prod.mk.injEq] at e
      rw [List.length_append, List.length_singleton] at hn
      omega
    | dead =>
      have e1 := congrArg EraseProof.headOf ef
      rw [headOf_mkApps, h0.1] at e1
      simp only [EraseProof.headOf] at e1
      subst e1
      exact hk.elim

/-! ## The function is related to its source -/

/-- The application that `satOK` finds, from the related function. -/
theorem UF.openSat {f f' a a' : LBTerm} (hf : UF f f') (hs : satOK f = true) (ha : UF a a') :
    UF (.app f a) (.app (openHead f') a') := by
  obtain ⟨ds, i, nm, na, b, k, as, rfl, h0, hl, he, hlam, hn⟩ := satOK_eq hs
  obtain ⟨h', as', rfl, hh, has⟩ := uf_mkApps_inv as (h := .fix ds i)
    ⟨k, _, by simp only [cunfoldFix, he, Option.map_some]; rfl, Nat.le_of_eq hl⟩ hf
  rcases uf_fix_inv hh with ⟨ds', rfl, hd⟩ | ⟨_, _, _, _, he2, _⟩
  · obtain ⟨b0, he', hb⟩ := hd.get he
    obtain ⟨_, _, e, hna⟩ := lamOK_inv hlam
    cases e
    obtain ⟨b', rfl, -⟩ := uf_lambda_inv hb hna
    refine .sat rfl ?_ h0 hl he hlam hn hd he' has ha
    rw [openHead_mkApps, hd.length]
    simp only [openHead, ufHead, he']
  · rw [he] at he2
    simp only [Option.some.injEq, FixDef.mk.injEq] at he2
    omega

/-- `ufT` on the application that `nrOK` finds. -/
theorem ufT_natrec {r : NRec} {m z b : LBTerm} {na nc : BinderName} :
    setHead r.nofix (ufT (.app (.app (.app r.fix m) z) (.lambda na (.lambda nc b)))) =
      .app (.app (.app r.nofix (ufT m)) (ufT z)) (.lambda na (.lambda nc (ufT b))) := by
  simp [ufT, NRec.fix, NRec.fn, nrOK, setHead, satOK, nargs, EraseProof.headOf]

mutual
theorem ufT_uf : ∀ t : LBTerm, noLimbs t = true → UF t (ufT t)
  | .box, _ => .box
  | .bvar n, _ => .bvar n
  | .fvar x, _ => .fvar x
  | .lambda na b, h => by
    simp only [noLimbs, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
    exact .lambda (ufT_uf b h.2) h.1
  | .letIn na b c, h => by
    simp only [noLimbs, Bool.and_eq_true] at h
    exact .letIn (ufT_uf b h.1) (ufT_uf c h.2)
  | .app f a, h => by
    simp only [noLimbs, Bool.and_eq_true] at h
    have hf := ufT_uf f h.1
    have ha := ufT_uf a h.2
    rw [ufT]
    split
    · rename_i r hr
      obtain ⟨m, z, na, nc, b, rfl, h1, h2, h3⟩ := nrOK_eq hr
      have hn := h.1
      simp only [noLimbs, Bool.and_eq_true] at hn
      have e : ufT (.app (.app (.app r.fix m) z) (.lambda na (.lambda nc b))) =
          .app (.app (.app (ufT r.fix) (ufT m)) (ufT z)) (.lambda na (.lambda nc (ufT b))) := by
        simp [ufT, NRec.fix, NRec.fn, nrOK, satOK, nargs, EraseProof.headOf]
      rw [ufT_natrec]
      rw [e] at hf
      obtain ⟨h', as', e, -, hs⟩ := uf_mkApps_inv [m, z, .lambda na (.lambda nc b)] (h := r.fix) ⟨3, _, rfl, Nat.le_refl 3⟩ hf
      cases hs with
      | cons hm hs => cases hs with
        | cons hz hs => cases hs with
          | cons hs hnil =>
            cases hnil
            simp only [mkApps, LBTerm.app.injEq] at e
            obtain ⟨⟨⟨-, rfl⟩, rfl⟩, rfl⟩ := e
            obtain ⟨_, e1, hs⟩ := uf_lambda_inv hs h1
            cases e1
            obtain ⟨_, e2, hb⟩ := uf_lambda_inv hs h2
            cases e2
            exact .natrec rfl rfl hn.1.1.1 h1 h2 h3 hm hz hb ha
    · split
      · rename_i hs; exact hf.openSat hs ha
      · exact .app hf ha
  | .const kn, _ => .const kn
  | .construct _ _ as, h => .construct (ufL_uf as (by simpa [noLimbs] using h))
  | .case _ d bs, h => by
    simp only [noLimbs, Bool.and_eq_true] at h
    exact .case (ufT_uf d h.1) (ufB_uf bs h.2)
  | .proj _ d, h => .proj (ufT_uf d (by simpa [noLimbs] using h))
  | .fix ds i, h => by
    have hd := ufD_uf ds (by simpa [noLimbs] using h)
    simp only [ufT]
    split
    · rename_i hu; exact hd.unfix hu
    · exact .fix hd
  | .prim p, _ => .prim p
theorem ufL_uf : ∀ as : List LBTerm, noLimbsL as = true → UFL as (ufL as)
  | [], _ => .nil
  | a :: as, h => by
    simp only [noLimbsL, Bool.and_eq_true] at h
    exact .cons (ufT_uf a h.1) (ufL_uf as h.2)
theorem ufB_uf : ∀ bs : List (List BinderName × LBTerm), noLimbsB bs = true → UFB bs (ufB bs)
  | [], _ => .nil
  | (_, b) :: bs, h => by
    simp only [noLimbsB, Bool.and_eq_true] at h
    exact .cons (ufT_uf b h.1) (ufB_uf bs h.2)
theorem ufD_uf : ∀ ds : List (@FixDef LBTerm), noLimbsD ds = true → UFD ds (ufD ds)
  | [], _ => .nil
  | ⟨_, b, _⟩ :: ds, h => by
    simp only [noLimbsD, Bool.and_eq_true] at h
    exact .cons (ufT_uf b h.1) (ufD_uf ds h.2)
end

mutual
/-- A term without the binder `limbs` is related to itself. -/
theorem UF.refl : ∀ t : LBTerm, noLimbs t = true → UF t t
  | .box, _ => .box
  | .bvar n, _ => .bvar n
  | .fvar x, _ => .fvar x
  | .lambda na b, h => by
    simp only [noLimbs, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
    exact .lambda (UF.refl b h.2) h.1
  | .letIn na b c, h => by
    simp only [noLimbs, Bool.and_eq_true] at h
    exact .letIn (UF.refl b h.1) (UF.refl c h.2)
  | .app f a, h => by
    simp only [noLimbs, Bool.and_eq_true] at h
    exact .app (UF.refl f h.1) (UF.refl a h.2)
  | .const kn, _ => .const kn
  | .construct _ _ as, h => .construct (UFL.refl as (by simpa [noLimbs] using h))
  | .case _ d bs, h => by
    simp only [noLimbs, Bool.and_eq_true] at h
    exact .case (UF.refl d h.1) (UFB.refl bs h.2)
  | .proj _ d, h => .proj (UF.refl d (by simpa [noLimbs] using h))
  | .fix ds i, h => .fix (UFD.refl ds (by simpa [noLimbs] using h))
  | .prim p, _ => .prim p
theorem UFL.refl : ∀ as : List LBTerm, noLimbsL as = true → UFL as as
  | [], _ => .nil
  | a :: as, h => by
    simp only [noLimbsL, Bool.and_eq_true] at h
    exact .cons (UF.refl a h.1) (UFL.refl as h.2)
theorem UFB.refl : ∀ bs : List (List BinderName × LBTerm), noLimbsB bs = true → UFB bs bs
  | [], _ => .nil
  | (_, b) :: bs, h => by
    simp only [noLimbsB, Bool.and_eq_true] at h
    exact .cons (UF.refl b h.1) (UFB.refl bs h.2)
theorem UFD.refl : ∀ ds : List (@FixDef LBTerm), noLimbsD ds = true → UFD ds ds
  | [], _ => .nil
  | ⟨_, b, _⟩ :: ds, h => by
    simp only [noLimbsD, Bool.and_eq_true] at h
    exact .cons (UF.refl b h.1) (UFD.refl ds h.2)
end

/-! ## Closedness and closed substitution -/

mutual
theorem UF.closedn {t t' : LBTerm} : UF t t' → ∀ k, closedn k t = true → closedn k t' = true
  | .box, _, h => h
  | .bvar _, _, h => h
  | .fvar _, _, h => h
  | .enc _ _, _, h => h
  | .const _, _, h => h
  | .prim _, _, h => h
  | .lambda hb _, k, h => by simp only [EraseProof.closedn] at h ⊢; exact hb.closedn _ h
  | .letIn hb hc, k, h => by
    simp only [EraseProof.closedn, Bool.and_eq_true] at h ⊢
    exact ⟨hb.closedn _ h.1, hc.closedn _ h.2⟩
  | .app hf ha, k, h => by
    simp only [EraseProof.closedn, Bool.and_eq_true] at h ⊢
    exact ⟨hf.closedn _ h.1, ha.closedn _ h.2⟩
  | .construct has, k, h => by simp only [EraseProof.closedn] at h ⊢; exact has.closedn _ h
  | .case hd hbs, k, h => by
    simp only [EraseProof.closedn, Bool.and_eq_true] at h ⊢
    exact ⟨hd.closedn _ h.1, hbs.closedn _ h.2⟩
  | .proj hd, k, h => by simp only [EraseProof.closedn] at h ⊢; exact hd.closedn _ h
  | .fix hds, k, h => by
    simp only [EraseProof.closedn] at h ⊢; rw [← hds.length]; exact hds.closedn _ h
  | .unfix (ds := ds) he _ _ hb, k, h => by
    simp only [EraseProof.closedn] at h ⊢
    have := closednD_get h he
    simp only [EraseProof.closedn] at this
    have e : k + ds.length + 1 = k + 1 + ds.length := by omega
    rw [e] at this
    exact lowN_closedn _ _ k (hb.closedn _ this)
  | .sat (ds := ds) hF hG _ _ _ _ _ hd he' has ha, k, h => by
    subst hF hG
    simp only [EraseProof.closedn, closedn_mkAppsL, Bool.and_eq_true] at h ⊢
    have := closednD_get (hd.closedn _ h.1.1) he'
    simp only [EraseProof.closedn] at this
    have e : k + ds.length + 1 = k + 1 + ds.length := by omega
    rw [e] at this
    exact ⟨⟨lowN_closedn _ _ k this, has.closedn _ h.1.2⟩, ha.closedn _ h.2⟩
  | .natrec _ hG _ _ _ _ hm hz hb hn, k, h => by
    subst hG
    simp only [EraseProof.closedn, Bool.and_eq_true] at h ⊢
    exact ⟨⟨⟨⟨NRec.nofix_closedn _ k, hm.closedn _ h.1.1.1.2⟩, hz.closedn _ h.1.1.2⟩, hb.closedn _ h.1.2⟩,
      hn.closedn _ h.2⟩
  | .dead _ _ _ hb hx, k, h => by
    simp only [EraseProof.closedn, Bool.and_eq_true] at h ⊢
    exact ⟨⟨hb.closedn _ h.1.1, hx.closedn _ h.1.2⟩, trivial⟩
theorem UFL.closedn {as as' : List LBTerm} : UFL as as' → ∀ k, closednL k as = true →
    closednL k as' = true
  | .nil, _, h => h
  | .cons ha has, k, h => by
    simp only [closednL, Bool.and_eq_true] at h ⊢; exact ⟨ha.closedn _ h.1, has.closedn _ h.2⟩
theorem UFB.closedn {bs bs' : List (List BinderName × LBTerm)} : UFB bs bs' → ∀ k,
    closednB k bs = true → closednB k bs' = true
  | .nil, _, h => h
  | .cons hb hbs, k, h => by
    simp only [closednB, Bool.and_eq_true] at h ⊢; exact ⟨hb.closedn _ h.1, hbs.closedn _ h.2⟩
theorem UFD.closedn {ds ds' : List (@FixDef LBTerm)} : UFD ds ds' → ∀ k,
    closednD k ds = true → closednD k ds' = true
  | .nil, _, h => h
  | .cons hb hds, k, h => by
    simp only [closednD, Bool.and_eq_true] at h ⊢; exact ⟨hb.closedn _ h.1, hds.closedn _ h.2⟩
end

mutual
/-- `UF` is closed under the closed substitution of related closed terms. -/
theorem UF.csubst {u u' : LBTerm} (hu : EraseProof.closedn 0 u = true)
    (hu' : EraseProof.closedn 0 u' = true) (huu : UF u u') {t t' : LBTerm} :
    UF t t' → ∀ k, UF (EraseProof.csubst u k t) (EraseProof.csubst u' k t')
  | .box, _ => .box
  | .bvar n, k => by
    simp only [EraseProof.csubst]
    split
    · exact huu
    · split <;> exact .bvar _
  | .fvar x, _ => .fvar x
  | .const kn, _ => .const kn
  | .prim p, _ => .prim p
  | .enc he hc, k => by
    rw [csubst_closedn u _ 0 k hc (Nat.zero_le _), csubst_closedn u' _ 0 k hc (Nat.zero_le _)]
    exact .enc he hc
  | .lambda hb hn, k => .lambda (UF.csubst hu hu' huu hb (k + 1)) hn
  | .letIn hb hc, k => .letIn (UF.csubst hu hu' huu hb k) (UF.csubst hu hu' huu hc (k + 1))
  | .app hf ha, k => .app (UF.csubst hu hu' huu hf k) (UF.csubst hu hu' huu ha k)
  | .construct has, k => .construct (has.csubst hu hu' huu k)
  | .case hd hbs, k => .case (UF.csubst hu hu' huu hd k) (hbs.csubst hu hu' huu k)
  | .proj hd, k => .proj (UF.csubst hu hu' huu hd k)
  | .fix hds, k => by
    simp only [EraseProof.csubst]; rw [← hds.length]; exact .fix (hds.csubst hu hu' huu _)
  | .unfix (ds := ds) (b := b) he hl hn hb, k => by
    have e : k + 1 + ds.length = k + ds.length + 1 := by omega
    have hb' := UF.csubst hu hu' huu hb (k + ds.length + 1)
    have hn' := noOccN_csubst hu _ b k hn
    rw [e] at hn'
    have hr := UF.unfix (csubstD_get u (k := k + ds.length) he) hl (by rw [csubstD_length]; exact hn') hb'
    rw [csubstD_length, ← e, ← lowN_csubst hu'] at hr
    exact hr
  | .sat (ds := ds) (b := b) (b' := b') hF hG h0 hl he hlam hn hd he' has ha, k => by
    subst hF hG
    have e : k + 1 + ds.length = k + ds.length + 1 := by omega
    have hn' := noOccN_csubst hu _ b k hn
    rw [e] at hn'
    simp only [EraseProof.csubst]
    refine .sat (b := EraseProof.csubst u (k + ds.length + 1) b) (b' := EraseProof.csubst u' (k + ds.length + 1) b')
      (csubst_mkAppsL _ _ _ _) ?_ h0 ((csubstL_length _ _ _).trans hl) (csubstD_get u (k := k + ds.length) he)
      (lamOK_csubst u _ (k + ds.length) hlam) (by rw [csubstD_length]; exact hn') (hd.csubst hu hu' huu (k + ds.length))
      (csubstD_get u' (k := k + ds.length) he') (has.csubst hu hu' huu k) (UF.csubst hu hu' huu ha k)
    rw [csubst_mkAppsL, csubstD_length, ← e, ← lowN_csubst hu']
    rfl
  | .natrec (r := r) hF hG h1 h2 h3 h4 hm hz hb hn, k => by
    subst hF hG
    simp only [EraseProof.csubst]
    refine .natrec (r.fix_csubst u k) (r.nofix_csubst u' k) h1 h2 h3 ?_ (UF.csubst hu hu' huu hm k)
      (UF.csubst hu hu' huu hz k) (UF.csubst hu hu' huu hb _) (UF.csubst hu hu' huu hn k)
    exact noOcc_csubst hu _ 0 (k + 1) h4 (by omega)
  | .dead h2 h3 h4 hb hx, k => .dead h2 h3 (noOcc_csubst hu _ 0 (k + 1) h4 (by omega))
      (UF.csubst hu hu' huu hb _) (UF.csubst hu hu' huu hx k)
theorem UFL.csubst {u u' : LBTerm} (hu : EraseProof.closedn 0 u = true)
    (hu' : EraseProof.closedn 0 u' = true) (huu : UF u u') {as as' : List LBTerm} :
    UFL as as' → ∀ k, UFL (csubstL u k as) (csubstL u' k as')
  | .nil, _ => .nil
  | .cons ha has, k => .cons (UF.csubst hu hu' huu ha k) (has.csubst hu hu' huu k)
theorem UFB.csubst {u u' : LBTerm} (hu : EraseProof.closedn 0 u = true)
    (hu' : EraseProof.closedn 0 u' = true) (huu : UF u u') {bs bs' : List (List BinderName × LBTerm)} :
    UFB bs bs' → ∀ k, UFB (csubstB u k bs) (csubstB u' k bs')
  | .nil, _ => .nil
  | .cons hb hbs, k => .cons (UF.csubst hu hu' huu hb _) (hbs.csubst hu hu' huu k)
theorem UFD.csubst {u u' : LBTerm} (hu : EraseProof.closedn 0 u = true)
    (hu' : EraseProof.closedn 0 u' = true) (huu : UF u u') {ds ds' : List (@FixDef LBTerm)} :
    UFD ds ds' → ∀ k, UFD (csubstD u k ds) (csubstD u' k ds')
  | .nil, _ => .nil
  | .cons hb hds, k => .cons (UF.csubst hu hu' huu hb k) (hds.csubst hu hu' huu k)
end

theorem UF.lowN : ∀ (n : Nat) {b b' : LBTerm}, UF b b' → UF (lowN n b) (lowN n b')
  | 0, _, _, h => h
  | n + 1, _, _, h => UF.lowN n (UF.csubst rfl rfl .box h 1)

theorem UF.substl : ∀ {us us' : List LBTerm}, UFL us us' →
    (∀ u ∈ us, EraseProof.closedn 0 u = true) → ∀ {t t' : LBTerm}, UF t t' →
    UF (EraseProof.substl us t) (EraseProof.substl us' t')
  | _, _, .nil, _, _, _, h => h
  | _, _, .cons hu hus, hc, _, _, h =>
    have hc0 := hc _ List.mem_cons_self
    UF.substl hus (fun v hv => hc v (List.mem_cons_of_mem _ hv)) (UF.csubst hc0 (hu.closedn 0 hc0) hu h 0)

/-! ## Inversions -/

theorem uf_box_inv {x : LBTerm} (h : UF .box x) : x = .box := by cases h; rfl

theorem uf_prim_inv {p : PrimVal} {x : LBTerm} (h : UF (.prim p) x) : x = .prim p := by cases h; rfl

theorem uf_ctorApps_inv {i : InductiveId} {c : Nat} {as : List LBTerm} {x : LBTerm}
    (h : UF (mkApps (.construct i c []) as) x) :
    ∃ as', x = mkApps (.construct i c []) as' ∧ UFL as as' := by
  obtain ⟨h', as', rfl, hh, hs⟩ := uf_mkApps_inv as (by simp [KeepHead]) h
  cases hh with | construct hl => cases hl; exact ⟨as', rfl, hs⟩

theorem uf_constApps_inv {c : Kername} {as : List LBTerm} {x : LBTerm}
    (h : UF (mkApps (.const c) as) x) : ∃ as', x = mkApps (.const c) as' ∧ UFL as as' := by
  obtain ⟨h', as', rfl, hh, hs⟩ := uf_mkApps_inv as (by simp [KeepHead]) h
  cases hh with | const => exact ⟨as', rfl, hs⟩

/-! ## Realized values and arguments -/

theorem UFL.refl_of : ∀ {xs : List LBTerm}, (∀ x ∈ xs, UF x x) → UFL xs xs
  | [], _ => .nil
  | x :: _, h => .cons (h x (by simp)) (UFL.refl_of fun y hy => h y (by simp [hy]))

theorem rval_uf {I : InductiveId → Bool} {t : LBTerm} (h : RVal I t) : UF t t := by
  induction h with
  | prim p => exact .prim p
  | enc n =>
    have hd := LcnfProof.PassB.N.decS_enc n
    have hc := AsmNat.enc_closed n 0
    revert hd hc
    simp only [AsmNat.enc]
    split
    · exact fun _ _ => .prim _
    · intro hd hc
      simp only [AsmNat.limbVal] at hd hc ⊢
      exact .enc (fun e => by simp [decS, e] at hd) hc
  | box => exact .box
  | ctor _ _ ih => exact UF.mkApps (UFL.refl_of ih) (.construct .nil)

theorem UFL.eq_of : ∀ {xs xs' : List LBTerm}, UFL xs xs' → (∀ x ∈ xs, ∀ x', UF x x' → x' = x) → xs' = xs
  | _, _, .nil, _ => rfl
  | _, _, .cons ha h, hx => by
    rw [hx _ (by simp) _ ha, h.eq_of fun y hy => hx y (by simp [hy])]

/-- **`UF` relates an argument only to itself.** -/
theorem rarg_uf_eq {I : InductiveId → Bool} {w : LBTerm} (h : RArg I w) :
    ∀ {w' : LBTerm}, UF w w' → w' = w := by
  induction h with
  | dec hx =>
    intro w' hw
    rcases decS_some hx with ⟨b, rfl⟩ | ⟨na, b, rfl, he⟩
    · exact uf_prim_inv hw
    · cases hw with
      | lambda _ hl => rw [encLit_isLimbs (by rw [he]; simp)] at hl; cases hl
      | enc _ _ => rfl
  | box => exact uf_box_inv
  | prim p => exact uf_prim_inv
  | ctor _ _ ih =>
    intro w' hw
    obtain ⟨as', rfl, hl⟩ := uf_ctorApps_inv hw
    rw [hl.eq_of ih]

/-! ## Unfolding -/

/-- A block that is not unfolded: the members of related blocks are related. -/
theorem cunfoldFix_uf {ds ds' : List (@FixDef LBTerm)} {idx n : Nat} {fn : LBTerm}
    (hd : UFD ds ds') (hc : closednD (0 + ds.length) ds = true)
    (h : cunfoldFix ds idx = some (n, fn)) : ∃ fn', cunfoldFix ds' idx = some (n, fn') ∧ UF fn fn' := by
  simp only [cunfoldFix, Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨d, hdi, rfl, rfl⟩ := h
  obtain ⟨b', hb', hs⟩ := hd.get hdi
  refine ⟨EraseProof.substl (fixSubst ds') b', by simp [cunfoldFix, hb'], UF.substl ?_ ?_ hs⟩
  · simp only [fixSubst, ← hd.length]
    generalize (List.range ds.length).reverse = l
    induction l with
    | nil => exact .nil
    | cons _ _ ih => exact .cons (.fix hd) ih
  · intro t ht
    simp only [fixSubst, List.mem_map] at ht
    obtain ⟨i, -, rfl⟩ := ht
    simpa [EraseProof.closedn] using hc

/-- The unfolding of a member that calls no member: its body, without the block's variables. -/
theorem cunfoldFix_noOcc {ds : List (@FixDef LBTerm)} {i r : Nat} {nm na : BinderName} {b : LBTerm}
    (he : ds[i]? = some ⟨nm, .lambda na b, r⟩) (hn : noOccN ds.length b = true) :
    cunfoldFix ds i = some (r, .lambda na (lowN ds.length b)) := by
  have hl : (fixSubst ds).length = ds.length := by simp [fixSubst]
  simp only [cunfoldFix, he, Option.map_some]
  rw [substl_lam (fixSubst ds) na b (by rw [hl]; exact hn), hl]

/-! ## The program -/

/-- Related constant bodies, the same inductives, the same axioms. -/
structure EnvUF (lenv lenv' : GlobalDeclarations) : Prop where
  const : ∀ c cb b, lookupConst lenv c = some cb → cb.cst_body = some b →
    ∃ cb' b', lookupConst lenv' c = some cb' ∧ cb'.cst_body = some b' ∧ UF b b'
  ind : ∀ i, lookupInd lenv' i = lookupInd lenv i
  ax : AxSame lenv lenv'

variable {lenv lenv' : GlobalDeclarations}

theorem EnvUF.ctor (hE : EnvUF lenv lenv') (i : InductiveId) (c : Nat) :
    lookupCtor lenv' i c = lookupCtor lenv i c := by simp only [lookupCtor, hE.ind i]

theorem EnvUF.ctorParams (hE : EnvUF lenv lenv') (i : InductiveId) (c : Nat) :
    ctorIsPropParsDecl lenv' i c = ctorIsPropParsDecl lenv i c := by
  simp only [ctorIsPropParsDecl, hE.ctor i c]

theorem EnvUF.indParams (hE : EnvUF lenv lenv') (i : InductiveId) :
    indIsPropAndPars lenv' i = indIsPropAndPars lenv i := by simp only [indIsPropAndPars, hE.ind i]

theorem ufProg_env (hL : EnvNoLimbs lenv) : EnvUF lenv (PG.mapBodies ufT lenv) where
  const c cb b hl hb := by
    have hn := hL _ _ _ hl hb
    unfold lookupConst at hl ⊢
    unfold PG.mapBodies
    rw [PG.find?_mapDecl]
    revert hl
    cases lenv.find? (·.1 == c) with
    | none => intro h; cases h
    | some d =>
      obtain ⟨kn, d⟩ := d
      cases d with
      | inductiveDecl _ => intro h; cases h
      | constantDecl cb' =>
        intro h
        simp only [Option.some.injEq] at h
        subst h
        obtain ⟨body⟩ := cb'
        simp only at hb
        subst hb
        exact ⟨_, _, rfl, rfl, ufT_uf b hn⟩
  ind i := by
    unfold lookupInd PG.mapBodies
    rw [PG.find?_mapDecl]
    cases lenv.find? (·.1 == i.mutualBlockName) with
    | none => rfl
    | some d =>
      obtain ⟨kn, d⟩ := d
      cases d with
      | inductiveDecl _ => rfl
      | constantDecl cb => obtain ⟨b⟩ := cb; cases b <;> rfl
  ax c := by
    unfold lookupConst PG.mapBodies
    rw [PG.find?_mapDecl]
    cases lenv.find? (·.1 == c) with
    | none => rfl
    | some d =>
      obtain ⟨kn, d⟩ := d
      cases d with
      | inductiveDecl _ => rfl
      | constantDecl cb => obtain ⟨b⟩ := cb; cases b <;> rfl

end Middle.Unrec
