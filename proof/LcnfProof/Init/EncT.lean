import Asm.Nat.EvalD
import LcnfProof.PassBN.EvalS
import LcnfProof.Sim.Fragment

/-!
# The binary reading of λ□ terms

The simulation of the LCNF front represents a number by `natTerm`: a 63-bit integer `.prim ⟨.primInt, b⟩`, or `.fix [] n` from `2 ^ 63` on. The
binary route represents it by `enc n`: the integer itself up to `smallMax = 2 ^ 62 - 1`
and a closure over 63-bit limbs above. `encT t` replaces every number of `t` by the encoding of
its value and leaves every other node unchanged. Since `enc n` is closed, `encT` commutes with the
closed substitution of λ□ (`encT_csubst`), hence with `substl`, `iotaRed` and the unfolding of
fixpoints (`encT_iotaRed`, `cunfoldFix_encTD`), and it keeps the head shape of an application
whose head is not an integer (`encT_shape`).

`smallLits t`: every integer of `t` is at most `smallMax`; then `encT t = t` (`encT_of_small`).
`noLimbs t`: no λ of `t` binds the name `limbs` (the binder of the limb closures); then the
λ-abstractions of `t` are not encodings (`encLit?`), which the strict β-rule of `LBEvalS` needs.
-/

open Lean EraseProof LcnfProof LcnfProof.Sim AsmNat

namespace LcnfProof.Init

/-! ## The map -/

mutual
/-- Every 63-bit integer `b` of a term replaced by `enc b.toNat`. -/
def encT : LBTerm → LBTerm
  | .box => .box
  | .bvar n => .bvar n
  | .fvar x => .fvar x
  | .lambda na b => .lambda na (encT b)
  | .letIn na b b' => .letIn na (encT b) (encT b')
  | .app u v => .app (encT u) (encT v)
  | .const kn => .const kn
  | .construct i n args => .construct i n (encTL args)
  | .case ip c brs => .case ip (encT c) (encTB brs)
  | .proj p c => .proj p (encT c)
  | .fix [] n => enc n
  | .fix (d :: ds) i => .fix (encTD (d :: ds)) i
  | .prim ⟨.primInt, b⟩ => enc b.toNat
/-- `encT` on argument lists. -/
def encTL : List LBTerm → List LBTerm
  | [] => []
  | a :: as => encT a :: encTL as
/-- `encT` on case branches. -/
def encTB : List (List BinderName × LBTerm) → List (List BinderName × LBTerm)
  | [] => []
  | (ns, b) :: bs => (ns, encT b) :: encTB bs
/-- `encT` on fixpoint bodies. -/
def encTD : List (@FixDef LBTerm) → List (@FixDef LBTerm)
  | [] => []
  | ⟨nm, b, r⟩ :: ds => ⟨nm, encT b, r⟩ :: encTD ds
end

theorem encTL_eq : ∀ ts : List LBTerm, encTL ts = ts.map encT
  | [] => rfl
  | a :: as => by rw [encTL, encTL_eq as]; rfl

theorem encTB_length : ∀ bs : List (List BinderName × LBTerm), (encTB bs).length = bs.length
  | [] => rfl
  | (_, _) :: bs => by rw [encTB, List.length_cons, encTB_length bs]; rfl

theorem encTD_length : ∀ ds : List (@FixDef LBTerm), (encTD ds).length = ds.length
  | [] => rfl
  | ⟨_, _, _⟩ :: ds => by rw [encTD, List.length_cons, encTD_length ds]; rfl

theorem encTB_get : ∀ {bs : List (List BinderName × LBTerm)} {c : Nat}
    {br : List BinderName × LBTerm}, bs[c]? = some br → (encTB bs)[c]? = some (br.1, encT br.2)
  | [], _, _, h => by simp at h
  | (ns, b) :: bs, 0, br, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    rfl
  | (_, _) :: bs, c + 1, br, h => by
    simp only [List.getElem?_cons_succ] at h
    rw [encTB, List.getElem?_cons_succ]
    exact encTB_get h

theorem encTD_get : ∀ {ds : List (@FixDef LBTerm)} {i : Nat} {d : @FixDef LBTerm},
    ds[i]? = some d → (encTD ds)[i]? = some ⟨d.name, encT d.body, d.principalArgIdx⟩
  | [], _, _, h => by simp at h
  | ⟨nm, b, r⟩ :: ds, 0, d, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    rfl
  | ⟨_, _, _⟩ :: ds, i + 1, d, h => by
    simp only [List.getElem?_cons_succ] at h
    rw [encTD, List.getElem?_cons_succ]
    exact encTD_get h

theorem encTL_get : ∀ {ts : List LBTerm} {i : Nat} {a : LBTerm},
    ts[i]? = some a → (encTL ts)[i]? = some (encT a) := by
  intro ts i a h
  rw [encTL_eq, List.getElem?_map, h]
  rfl

theorem encT_mkApps : ∀ (t : LBTerm) (as : List LBTerm),
    encT (mkApps t as) = mkApps (encT t) (as.map encT)
  | _, [] => rfl
  | t, a :: as => by
    rw [mkApps, encT_mkApps (.app t a) as]
    rfl

theorem encT_natTerm (n : Nat) : encT (natTerm n) = enc n := by
  by_cases h : n < natBound
  · rw [natTerm_lt h]
    simp only [encT, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by simpa [natBound] using h)]
  · rw [natTerm_ge h, encT]

theorem encT_fix {defs : List (@FixDef LBTerm)} (h : defs ≠ []) (i : Nat) : encT (.fix defs i) = .fix (encTD defs) i := by
  cases defs with
  | nil => exact absurd rfl h
  | cons d ds => rw [encT]

/-- A fixpoint that unfolds is a member of a block that is not empty. -/
theorem ne_nil_of_cunfoldFix {defs : List (@FixDef LBTerm)} {i n : Nat} {fn : LBTerm} (h : cunfoldFix defs i = some (n, fn)) : defs ≠ [] := by
  rintro rfl
  simp [cunfoldFix] at h

/-! ## Substitution -/

theorem csubst_mkApps' (t : LBTerm) (k : Nat) :
    ∀ (f : LBTerm) (as : List LBTerm), csubst t k (mkApps f as) = mkApps (csubst t k f) (as.map (csubst t k))
  | _, [] => rfl
  | f, a :: as => by
    rw [mkApps, csubst_mkApps' t k (.app f a) as]
    simp [csubst, mkApps]

theorem csubst_mkApps_bvar0 (t : LBTerm) (k : Nat) :
    ∀ ds : List Nat, csubst t (k + 1) (mkApps (.bvar 0) (ds.map primN)) =
      mkApps (.bvar 0) (ds.map primN) := by
  intro ds
  rw [csubst_mkApps']
  simp only [csubst, List.map_map]
  have h1 : (if k + 1 = 0 then t else if k + 1 < 0 then LBTerm.bvar (0 - 1) else .bvar 0) =
      .bvar 0 := by simp
  rw [h1]
  congr 1

/-- The encodings are closed: a closed substitution leaves them unchanged. -/
theorem csubst_enc (t : LBTerm) (k n : Nat) : csubst t k (enc n) = enc n := by
  unfold enc
  split
  · rfl
  · simp only [limbVal, csubst]
    rw [csubst_mkApps_bvar0]

mutual
theorem encT_csubst (t : LBTerm) : ∀ (b : LBTerm) (k : Nat),
    encT (csubst t k b) = csubst (encT t) k (encT b)
  | .box, _ => rfl
  | .bvar n, k => by
    simp only [csubst, encT]
    split
    · rfl
    · split <;> rfl
  | .fvar _, _ => rfl
  | .lambda na b, k => by
    simp only [csubst, encT]
    rw [encT_csubst t b (k + 1)]
  | .letIn na b b', k => by
    simp only [csubst, encT]
    rw [encT_csubst t b k, encT_csubst t b' (k + 1)]
  | .app u v, k => by
    simp only [csubst, encT]
    rw [encT_csubst t u k, encT_csubst t v k]
  | .const _, _ => rfl
  | .construct i n args, k => by
    simp only [csubst, encT]
    rw [encTL_csubst t args k]
  | .case ip c brs, k => by
    simp only [csubst, encT]
    rw [encT_csubst t c k, encTB_csubst t brs k]
  | .proj p c, k => by
    simp only [csubst, encT]
    rw [encT_csubst t c k]
  | .fix [] i, k => by
    simp only [csubst, csubstD, encT]
    rw [csubst_enc]
  | .fix (d :: ds) i, k => by
    have h := encTD_csubst t (d :: ds) (k + (d :: ds).length)
    have hn : csubstD t (k + (d :: ds).length) (d :: ds) ≠ [] := by obtain ⟨_, _, _⟩ := d; simp [csubstD]
    rw [csubst, encT_fix hn, encT_fix (by simp), csubst, encTD_length, h]
  | .prim ⟨.primInt, b⟩, k => by
    simp only [csubst, encT]
    rw [csubst_enc]
theorem encTL_csubst (t : LBTerm) : ∀ (as : List LBTerm) (k : Nat),
    encTL (csubstL t k as) = csubstL (encT t) k (encTL as)
  | [], _ => rfl
  | a :: as, k => by
    simp only [csubstL, encTL]
    rw [encT_csubst t a k, encTL_csubst t as k]
theorem encTB_csubst (t : LBTerm) : ∀ (bs : List (List BinderName × LBTerm)) (k : Nat),
    encTB (csubstB t k bs) = csubstB (encT t) k (encTB bs)
  | [], _ => rfl
  | (ns, b) :: bs, k => by
    simp only [csubstB, encTB]
    rw [encT_csubst t b (k + ns.length), encTB_csubst t bs k]
theorem encTD_csubst (t : LBTerm) : ∀ (ds : List (@FixDef LBTerm)) (k : Nat),
    encTD (csubstD t k ds) = csubstD (encT t) k (encTD ds)
  | [], _ => rfl
  | ⟨nm, b, r⟩ :: ds, k => by
    simp only [csubstD, encTD]
    rw [encT_csubst t b k, encTD_csubst t ds k]
end

theorem encT_substl : ∀ (ts : List LBTerm) (b : LBTerm),
    encT (substl ts b) = substl (ts.map encT) (encT b)
  | [], _ => rfl
  | t :: ts, b => by
    simp only [substl, List.foldl_cons, List.map_cons] at *
    have := encT_substl ts (csubst t 0 b)
    simp only [substl] at this
    rw [this, encT_csubst]

theorem encT_iotaRed (pars : Nat) (args : List LBTerm) (br : List BinderName × LBTerm) :
    encT (iotaRed pars args br) = iotaRed pars (args.map encT) (br.1, encT br.2) := by
  simp only [iotaRed]
  rw [encT_substl, List.map_reverse, List.map_drop]

theorem fixSubst_encTD (defs : List (@FixDef LBTerm)) :
    fixSubst (encTD defs) = (fixSubst defs).map encT := by
  simp only [fixSubst, encTD_length, List.map_map]
  apply List.map_congr_left
  intro i hi
  have hd : defs ≠ [] := by
    rintro rfl
    simp at hi
  exact (encT_fix hd i).symm

theorem cunfoldFix_encTD {defs : List (@FixDef LBTerm)} {i n : Nat} {fn : LBTerm}
    (h : cunfoldFix defs i = some (n, fn)) : cunfoldFix (encTD defs) i = some (n, encT fn) := by
  simp only [cunfoldFix, Option.map_eq_some_iff] at h
  obtain ⟨d, hd, he⟩ := h
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  simp only [cunfoldFix, encTD_get hd, Option.map_some, Option.some.injEq, Prod.mk.injEq,
    true_and]
  rw [encT_substl, fixSubst_encTD]

/-! ## Shapes -/

theorem encT_headOf : ∀ {t : LBTerm}, isPrimApp t = false → isFixApp t = false → headOf (encT t) = encT (headOf t)
  | .app f _, h, h' => by
    simp only [isPrimApp, isFixApp, headOf] at h h' ⊢
    exact encT_headOf (t := f) (by simpa [isPrimApp] using h) (by simpa [isFixApp] using h')
  | .prim ⟨.primInt, _⟩, h, _ => by simp [isPrimApp, headOf] at h
  | .fix .., _, h => by simp [isFixApp, isFixT, headOf] at h
  | .box, _, _ | .bvar _, _, _ | .fvar _, _, _ | .lambda .., _, _ | .letIn .., _, _ | .const _, _, _
  | .construct .., _, _ | .case .., _, _ | .proj .., _, _ => rfl

theorem headOf_not_app : ∀ t : LBTerm, ∀ f a, headOf t ≠ .app f a
  | .app f' _, f, a => headOf_not_app f' f a
  | .box, _, _ | .bvar _, _, _ | .fvar _, _, _ | .lambda .., _, _ | .letIn .., _, _
  | .const _, _, _ | .construct .., _, _ | .case .., _, _ | .proj .., _, _ | .fix .., _, _
  | .prim _, _, _ => by simp [headOf]

/-- `encT` keeps the shape tests of the rule `appCong` on a term whose head is not an
integer or a fixpoint, and the head itself (for the realised axioms). -/
theorem encT_shape {t : LBTerm} (h : isPrimApp t = false) (h' : isFixApp t = false) :
    isLambdaT (encT t) = isLambdaT t ∧ isFixT (encT t) = isFixT t ∧
      isFixApp (encT t) = isFixApp t ∧ isBoxT (encT t) = isBoxT t ∧
      isConstructApp (encT t) = isConstructApp t ∧ isPrimApp (encT t) = false ∧
      headOf (encT t) = encT (headOf t) := by
  have hh := encT_headOf h h'
  have hp : ∀ p, headOf t ≠ .prim p := by
    intro p hp
    simp [isPrimApp, hp] at h
  have hf : ∀ ds i, headOf t ≠ .fix ds i := by
    intro ds i hf
    simp [isFixApp, isFixT, hf] at h'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hh⟩
  · cases t with
    | prim p => exact absurd rfl (hp p)
    | fix ds i => exact absurd rfl (hf ds i)
    | _ => rfl
  · cases t with
    | prim p => exact absurd rfl (hp p)
    | fix ds i => exact absurd rfl (hf ds i)
    | _ => rfl
  · simp only [isFixApp, hh]
    generalize hx : headOf t = x at hp hf
    cases x with
    | prim p => exact absurd rfl (hp p)
    | fix ds i => exact absurd rfl (hf ds i)
    | _ => rfl
  · cases t with
    | prim p => exact absurd rfl (hp p)
    | fix ds i => exact absurd rfl (hf ds i)
    | _ => rfl
  · simp only [isConstructApp, hh]
    generalize hx : headOf t = x at hp hf
    cases x with
    | prim p => exact absurd rfl (hp p)
    | fix ds i => exact absurd rfl (hf ds i)
    | _ => rfl
  · simp only [isPrimApp, hh]
    generalize hx : headOf t = x at hp hf
    cases x with
    | prim p => exact absurd rfl (hp p)
    | fix ds i => exact absurd rfl (hf ds i)
    | app f a => exact absurd hx (headOf_not_app t f a)
    | _ => rfl

theorem isRAxApp_encT {R : Realizer} {lenv : GlobalDeclarations} {t : LBTerm}
    (h : isPrimApp t = false) (h' : isFixApp t = false) : isRAxApp R lenv (encT t) = isRAxApp R lenv t := by
  unfold isRAxApp
  rw [(encT_shape h h').2.2.2.2.2.2]
  generalize hx : headOf t = x
  have hp : ∀ p, x ≠ .prim p := by
    intro p hp
    subst hp
    simp [isPrimApp, hx] at h
  have hf : ∀ ds i, x ≠ .fix ds i := by
    intro ds i hf
    subst hf
    simp [isFixApp, isFixT, hx] at h'
  cases x with
  | prim p => exact absurd rfl (hp p)
  | fix ds i => exact absurd rfl (hf ds i)
  | _ => rfl

/-- An atom is read as an atom, or it is a number. -/
theorem lbAtom_encT {fl : WcbvFlags} {lenv : GlobalDeclarations} :
    ∀ {t : LBTerm}, lbAtom fl lenv t = true → lbAtom fl lenv (encT t) = true ∨ ∃ n, encT t = enc n
  | .box, h | .lambda .., h | .fix (_ :: _) _, h => .inl h
  | .fix [] n, _ => .inr ⟨n, rfl⟩
  | .construct _ _ [], h => .inl h
  | .construct _ _ (_ :: _), h => by simp [lbAtom] at h
  | .bvar _, h | .fvar _, h | .letIn .., h | .app .., h | .const _, h | .case .., h
  | .proj .., h | .prim _, h => by simp [lbAtom] at h

/-! ## Small integers and the binder `limbs` -/

mutual
/-- Every 63-bit integer of the term is at most `smallMax`, and no fixpoint block is empty (the large numbers of `natTerm`). -/
def smallLits : LBTerm → Bool
  | .box | .bvar _ | .fvar _ | .const _ => true
  | .lambda _ b | .proj _ b => smallLits b
  | .letIn _ b b' | .app b b' => smallLits b && smallLits b'
  | .construct _ _ args => smallLitsL args
  | .case _ c brs => smallLits c && smallLitsB brs
  | .fix [] _ => false
  | .fix (d :: ds) _ => smallLitsD (d :: ds)
  | .prim ⟨.primInt, b⟩ => decide (b.toNat ≤ smallMax)
def smallLitsL : List LBTerm → Bool
  | [] => true
  | a :: as => smallLits a && smallLitsL as
def smallLitsB : List (List BinderName × LBTerm) → Bool
  | [] => true
  | (_, b) :: bs => smallLits b && smallLitsB bs
def smallLitsD : List (@FixDef LBTerm) → Bool
  | [] => true
  | ⟨_, b, _⟩ :: ds => smallLits b && smallLitsD ds
end

mutual
theorem encT_of_small : ∀ {t : LBTerm}, smallLits t = true → encT t = t
  | .box, _ | .bvar _, _ | .fvar _, _ | .const _, _ => rfl
  | .lambda na b, h => by
    simp only [smallLits] at h
    simp only [encT, encT_of_small h]
  | .proj p b, h => by
    simp only [smallLits] at h
    simp only [encT, encT_of_small h]
  | .letIn na b b', h => by
    simp only [smallLits, Bool.and_eq_true] at h
    simp only [encT, encT_of_small h.1, encT_of_small h.2]
  | .app b b', h => by
    simp only [smallLits, Bool.and_eq_true] at h
    simp only [encT, encT_of_small h.1, encT_of_small h.2]
  | .construct i n args, h => by
    simp only [smallLits] at h
    simp only [encT, encTL_of_small h]
  | .case ip c brs, h => by
    simp only [smallLits, Bool.and_eq_true] at h
    simp only [encT, encT_of_small h.1, encTB_of_small h.2]
  | .fix [] _, h => by simp [smallLits] at h
  | .fix (d :: ds) i, h => by
    simp only [smallLits] at h
    rw [encT, encTD_of_small h]
  | .prim ⟨.primInt, b⟩, h => by
    simp only [smallLits, decide_eq_true_eq] at h
    simp only [encT]
    rw [enc_small h]
    simp only [primN, BitVec.ofNat_toNat, BitVec.setWidth_eq]
theorem encTL_of_small : ∀ {as : List LBTerm}, smallLitsL as = true → encTL as = as
  | [], _ => rfl
  | a :: as, h => by
    simp only [smallLitsL, Bool.and_eq_true] at h
    simp only [encTL, encT_of_small h.1, encTL_of_small h.2]
theorem encTB_of_small : ∀ {bs : List (List BinderName × LBTerm)}, smallLitsB bs = true →
    encTB bs = bs
  | [], _ => rfl
  | (ns, b) :: bs, h => by
    simp only [smallLitsB, Bool.and_eq_true] at h
    simp only [encTB, encT_of_small h.1, encTB_of_small h.2]
theorem encTD_of_small : ∀ {ds : List (@FixDef LBTerm)}, smallLitsD ds = true → encTD ds = ds
  | [], _ => rfl
  | ⟨nm, b, r⟩ :: ds, h => by
    simp only [smallLitsD, Bool.and_eq_true] at h
    simp only [encTD, encT_of_small h.1, encTD_of_small h.2]
end

/-- The binder of the limb closures. -/
def isLimbs : BinderName → Bool
  | .named s => s == "limbs"
  | .anon => false

mutual
/-- No λ of the term binds the name `limbs`. -/
def noLimbs : LBTerm → Bool
  | .box | .bvar _ | .fvar _ | .const _ | .prim _ => true
  | .lambda na b => !isLimbs na && noLimbs b
  | .proj _ b => noLimbs b
  | .letIn _ b b' | .app b b' => noLimbs b && noLimbs b'
  | .construct _ _ args => noLimbsL args
  | .case _ c brs => noLimbs c && noLimbsB brs
  | .fix defs _ => noLimbsD defs
def noLimbsL : List LBTerm → Bool
  | [] => true
  | a :: as => noLimbs a && noLimbsL as
def noLimbsB : List (List BinderName × LBTerm) → Bool
  | [] => true
  | (_, b) :: bs => noLimbs b && noLimbsB bs
def noLimbsD : List (@FixDef LBTerm) → Bool
  | [] => true
  | ⟨_, b, _⟩ :: ds => noLimbs b && noLimbsD ds
end

theorem noLimbsL_iff : ∀ {ts : List LBTerm}, noLimbsL ts = true ↔ ∀ t ∈ ts, noLimbs t = true
  | [] => by simp [noLimbsL]
  | a :: as => by simp [noLimbsL, noLimbsL_iff (ts := as)]

theorem noLimbs_mkApps : ∀ {t : LBTerm} {as : List LBTerm},
    noLimbs (mkApps t as) = true ↔ noLimbs t = true ∧ ∀ a ∈ as, noLimbs a = true
  | t, [] => by simp [mkApps]
  | t, a :: as => by
    rw [mkApps, noLimbs_mkApps]
    simp only [noLimbs, Bool.and_eq_true, List.mem_cons, forall_eq_or_imp]
    tauto

mutual
theorem noLimbs_csubst {t : LBTerm} (ht : noLimbs t = true) : ∀ {b : LBTerm} {k : Nat},
    noLimbs b = true → noLimbs (csubst t k b) = true
  | .box, _, _ | .fvar _, _, _ | .const _, _, _ | .prim _, _, _ => rfl
  | .bvar n, k, _ => by
    simp only [csubst]
    split
    · exact ht
    · split <;> rfl
  | .lambda na b, k, h => by
    simp only [noLimbs, Bool.and_eq_true] at h
    simp only [csubst, noLimbs, Bool.and_eq_true]
    exact ⟨h.1, noLimbs_csubst ht h.2⟩
  | .proj p b, k, h => by
    simp only [noLimbs] at h
    simp only [csubst, noLimbs]
    exact noLimbs_csubst ht h
  | .letIn na b b', k, h => by
    simp only [noLimbs, Bool.and_eq_true] at h
    simp only [csubst, noLimbs, Bool.and_eq_true]
    exact ⟨noLimbs_csubst ht h.1, noLimbs_csubst ht h.2⟩
  | .app b b', k, h => by
    simp only [noLimbs, Bool.and_eq_true] at h
    simp only [csubst, noLimbs, Bool.and_eq_true]
    exact ⟨noLimbs_csubst ht h.1, noLimbs_csubst ht h.2⟩
  | .construct i n args, k, h => by
    simp only [noLimbs] at h
    simp only [csubst, noLimbs]
    exact noLimbsL_csubst ht h
  | .case ip c brs, k, h => by
    simp only [noLimbs, Bool.and_eq_true] at h
    simp only [csubst, noLimbs, Bool.and_eq_true]
    exact ⟨noLimbs_csubst ht h.1, noLimbsB_csubst ht h.2⟩
  | .fix defs i, k, h => by
    simp only [noLimbs] at h
    simp only [csubst, noLimbs]
    exact noLimbsD_csubst ht h
theorem noLimbsL_csubst {t : LBTerm} (ht : noLimbs t = true) : ∀ {as : List LBTerm} {k : Nat},
    noLimbsL as = true → noLimbsL (csubstL t k as) = true
  | [], _, _ => rfl
  | a :: as, k, h => by
    simp only [noLimbsL, Bool.and_eq_true] at h
    simp only [csubstL, noLimbsL, Bool.and_eq_true]
    exact ⟨noLimbs_csubst ht h.1, noLimbsL_csubst ht h.2⟩
theorem noLimbsB_csubst {t : LBTerm} (ht : noLimbs t = true) :
    ∀ {bs : List (List BinderName × LBTerm)} {k : Nat},
    noLimbsB bs = true → noLimbsB (csubstB t k bs) = true
  | [], _, _ => rfl
  | (ns, b) :: bs, k, h => by
    simp only [noLimbsB, Bool.and_eq_true] at h
    simp only [csubstB, noLimbsB, Bool.and_eq_true]
    exact ⟨noLimbs_csubst ht h.1, noLimbsB_csubst ht h.2⟩
theorem noLimbsD_csubst {t : LBTerm} (ht : noLimbs t = true) :
    ∀ {ds : List (@FixDef LBTerm)} {k : Nat},
    noLimbsD ds = true → noLimbsD (csubstD t k ds) = true
  | [], _, _ => rfl
  | ⟨nm, b, r⟩ :: ds, k, h => by
    simp only [noLimbsD, Bool.and_eq_true] at h
    simp only [csubstD, noLimbsD, Bool.and_eq_true]
    exact ⟨noLimbs_csubst ht h.1, noLimbsD_csubst ht h.2⟩
end

theorem noLimbs_substl : ∀ {ts : List LBTerm} {b : LBTerm}, (∀ t ∈ ts, noLimbs t = true) →
    noLimbs b = true → noLimbs (substl ts b) = true
  | [], _, _, hb => hb
  | t :: ts, b, ht, hb => by
    simp only [substl, List.foldl_cons]
    exact noLimbs_substl (ts := ts) (fun x hx => ht x (.tail _ hx))
      (noLimbs_csubst (ht t (.head _)) hb)

theorem noLimbsB_get : ∀ {bs : List (List BinderName × LBTerm)} {c : Nat}
    {br : List BinderName × LBTerm}, noLimbsB bs = true → bs[c]? = some br → noLimbs br.2 = true
  | [], _, _, _, h => by simp at h
  | (ns, b) :: bs, 0, br, hb, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp only [noLimbsB, Bool.and_eq_true] at hb
    exact hb.1
  | (_, _) :: bs, c + 1, br, hb, h => by
    simp only [List.getElem?_cons_succ] at h
    simp only [noLimbsB, Bool.and_eq_true] at hb
    exact noLimbsB_get hb.2 h

theorem noLimbsD_get : ∀ {ds : List (@FixDef LBTerm)} {i : Nat} {d : @FixDef LBTerm},
    noLimbsD ds = true → ds[i]? = some d → noLimbs d.body = true
  | [], _, _, _, h => by simp at h
  | ⟨nm, b, r⟩ :: ds, 0, d, hd, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp only [noLimbsD, Bool.and_eq_true] at hd
    exact hd.1
  | ⟨_, _, _⟩ :: ds, i + 1, d, hd, h => by
    simp only [List.getElem?_cons_succ] at h
    simp only [noLimbsD, Bool.and_eq_true] at hd
    exact noLimbsD_get hd.2 h

theorem noLimbs_iotaRed {pars : Nat} {args : List LBTerm} {br : List BinderName × LBTerm}
    (ha : ∀ a ∈ args, noLimbs a = true) (hb : noLimbs br.2 = true) :
    noLimbs (iotaRed pars args br) = true := by
  simp only [iotaRed]
  refine noLimbs_substl (fun t ht => ha t ?_) hb
  exact List.mem_of_mem_drop (List.mem_reverse.mp ht)

theorem noLimbs_cunfoldFix {defs : List (@FixDef LBTerm)} {i n : Nat} {fn : LBTerm}
    (hd : noLimbsD defs = true) (h : cunfoldFix defs i = some (n, fn)) : noLimbs fn = true := by
  simp only [cunfoldFix, Option.map_eq_some_iff] at h
  obtain ⟨d, hdi, he⟩ := h
  simp only [Prod.mk.injEq] at he
  obtain ⟨-, rfl⟩ := he
  refine noLimbs_substl ?_ (noLimbsD_get hd hdi)
  intro t ht
  simp only [fixSubst, List.mem_map, List.mem_reverse, List.mem_range] at ht
  obtain ⟨j, -, rfl⟩ := ht
  simpa [noLimbs] using hd

/-- A λ that binds another name than `limbs` is not an encoding. -/
theorem encLit?_of_not_limbs {na : BinderName} {b : LBTerm} (h : isLimbs na = false) :
    LcnfProof.PassB.N.encLit? (.lambda na b) = none := by
  cases na with
  | anon => rfl
  | named s =>
    simp only [isLimbs, beq_eq_false_iff_ne, ne_eq] at h
    simp [LcnfProof.PassB.N.encLit?, h]

end LcnfProof.Init
