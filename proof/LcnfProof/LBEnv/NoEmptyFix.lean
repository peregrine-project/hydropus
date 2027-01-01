import EraseProof.TargetFacts
import LcnfProof.LBEnv.FirstOrder

/-!
# First-order λ□ values with numbers of any size

The simulation of the LCNF front gives a number from `2 ^ 63` on as the fixpoint number `n` of an empty block (`natTerm`, `Sim/Fragment.lean`).
`FOTermN` is `FOTerm` with these values.

`fixNE t`: no fixpoint block of `t` is empty. λ□ evaluation keeps it (`LBEval.fixNE`), so a program without an empty block has no such number as
its value, and its first-order values are those of `FOTerm` (`FOTermN.toFO`).
-/

open Lean EraseProof

namespace LcnfProof.LBEnv

/-- First-order λ□ values: constructor trees, with `□`, primitive values and numbers from `2 ^ 63` on at the leaves. -/
inductive FOTermN : LBTerm → Prop
  | box : FOTermN .box
  | prim (p : PrimVal) : FOTermN (.prim p)
  | num (n : Nat) : FOTermN (.fix [] n)
  | ctor {ind : InductiveId} {c : Nat} {args : List LBTerm} :
      (∀ a ∈ args, FOTermN a) → FOTermN (mkApps (.construct ind c []) args)

theorem FOTerm.toN {t : LBTerm} (h : FOTerm t) : FOTermN t := by
  induction h with
  | box => exact .box
  | prim p => exact .prim p
  | ctor _ ih => exact .ctor ih

mutual
/-- No fixpoint block of the term is empty. -/
def fixNE : LBTerm → Bool
  | .box | .bvar _ | .fvar _ | .const _ | .prim _ => true
  | .lambda _ b => fixNE b
  | .proj _ b => fixNE b
  | .letIn _ b b' | .app b b' => fixNE b && fixNE b'
  | .construct _ _ args => fixNEL args
  | .case _ c brs => fixNE c && fixNEB brs
  | .fix defs _ => !defs.isEmpty && fixNED defs
def fixNEL : List LBTerm → Bool
  | [] => true
  | a :: as => fixNE a && fixNEL as
def fixNEB : List (List BinderName × LBTerm) → Bool
  | [] => true
  | (_, b) :: bs => fixNE b && fixNEB bs
def fixNED : List (@FixDef LBTerm) → Bool
  | [] => true
  | ⟨_, b, _⟩ :: ds => fixNE b && fixNED ds
end

/-- `fixNE` for the bodies of an environment. -/
def envFixNE (lenv : GlobalDeclarations) : Bool :=
  lenv.all fun p => match p.2 with
    | .constantDecl ⟨some b⟩ => fixNE b
    | _ => true

theorem envFixNE_get {lenv : GlobalDeclarations} (h : envFixNE lenv = true) {c : Kername} {d : ConstantBody} {b : LBTerm}
    (hl : lookupConst lenv c = some d) (hb : d.cst_body = some b) : fixNE b = true := by
  unfold lookupConst at hl
  split at hl
  · rename_i cb hf
    cases hl
    have := List.all_eq_true.mp h _ (List.mem_of_find?_eq_some hf)
    obtain ⟨cb⟩ := d
    simp only at hb
    subst hb
    exact this
  · cases hl

theorem fixNEL_iff : ∀ {ts : List LBTerm}, fixNEL ts = true ↔ ∀ t ∈ ts, fixNE t = true
  | [] => by simp [fixNEL]
  | a :: as => by simp [fixNEL, fixNEL_iff (ts := as)]

theorem fixNE_mkApps : ∀ {t : LBTerm} {as : List LBTerm},
    fixNE (mkApps t as) = true ↔ fixNE t = true ∧ ∀ a ∈ as, fixNE a = true
  | t, [] => by simp [mkApps]
  | t, a :: as => by
    rw [mkApps, fixNE_mkApps]
    simp only [fixNE, Bool.and_eq_true, List.mem_cons, forall_eq_or_imp, and_assoc]

theorem isEmpty_csubstD (t : LBTerm) (k : Nat) : ∀ ds : List (@FixDef LBTerm), (csubstD t k ds).isEmpty = ds.isEmpty
  | [] => rfl
  | ⟨_, _, _⟩ :: _ => rfl

mutual
theorem fixNE_csubst {t : LBTerm} (ht : fixNE t = true) : ∀ {b : LBTerm} {k : Nat},
    fixNE b = true → fixNE (csubst t k b) = true
  | .box, _, _ | .fvar _, _, _ | .const _, _, _ | .prim _, _, _ => rfl
  | .bvar n, k, _ => by
    simp only [csubst]
    split
    · exact ht
    · split <;> rfl
  | .lambda na b, k, h => by
    simp only [fixNE] at h
    simp only [csubst, fixNE]
    exact fixNE_csubst ht h
  | .proj p b, k, h => by
    simp only [fixNE] at h
    simp only [csubst, fixNE]
    exact fixNE_csubst ht h
  | .letIn na b b', k, h => by
    simp only [fixNE, Bool.and_eq_true] at h
    simp only [csubst, fixNE, Bool.and_eq_true]
    exact ⟨fixNE_csubst ht h.1, fixNE_csubst ht h.2⟩
  | .app b b', k, h => by
    simp only [fixNE, Bool.and_eq_true] at h
    simp only [csubst, fixNE, Bool.and_eq_true]
    exact ⟨fixNE_csubst ht h.1, fixNE_csubst ht h.2⟩
  | .construct i n args, k, h => by
    simp only [fixNE] at h
    simp only [csubst, fixNE]
    exact fixNEL_csubst ht h
  | .case ip c brs, k, h => by
    simp only [fixNE, Bool.and_eq_true] at h
    simp only [csubst, fixNE, Bool.and_eq_true]
    exact ⟨fixNE_csubst ht h.1, fixNEB_csubst ht h.2⟩
  | .fix defs i, k, h => by
    simp only [fixNE, Bool.and_eq_true] at h
    simp only [csubst, fixNE, Bool.and_eq_true, isEmpty_csubstD]
    exact ⟨h.1, fixNED_csubst ht h.2⟩
theorem fixNEL_csubst {t : LBTerm} (ht : fixNE t = true) : ∀ {as : List LBTerm} {k : Nat},
    fixNEL as = true → fixNEL (csubstL t k as) = true
  | [], _, _ => rfl
  | a :: as, k, h => by
    simp only [fixNEL, Bool.and_eq_true] at h
    simp only [csubstL, fixNEL, Bool.and_eq_true]
    exact ⟨fixNE_csubst ht h.1, fixNEL_csubst ht h.2⟩
theorem fixNEB_csubst {t : LBTerm} (ht : fixNE t = true) :
    ∀ {bs : List (List BinderName × LBTerm)} {k : Nat},
    fixNEB bs = true → fixNEB (csubstB t k bs) = true
  | [], _, _ => rfl
  | (ns, b) :: bs, k, h => by
    simp only [fixNEB, Bool.and_eq_true] at h
    simp only [csubstB, fixNEB, Bool.and_eq_true]
    exact ⟨fixNE_csubst ht h.1, fixNEB_csubst ht h.2⟩
theorem fixNED_csubst {t : LBTerm} (ht : fixNE t = true) :
    ∀ {ds : List (@FixDef LBTerm)} {k : Nat},
    fixNED ds = true → fixNED (csubstD t k ds) = true
  | [], _, _ => rfl
  | ⟨nm, b, r⟩ :: ds, k, h => by
    simp only [fixNED, Bool.and_eq_true] at h
    simp only [csubstD, fixNED, Bool.and_eq_true]
    exact ⟨fixNE_csubst ht h.1, fixNED_csubst ht h.2⟩
end

theorem fixNE_substl : ∀ {ts : List LBTerm} {b : LBTerm}, (∀ t ∈ ts, fixNE t = true) →
    fixNE b = true → fixNE (substl ts b) = true
  | [], _, _, hb => hb
  | t :: ts, b, ht, hb => by
    simp only [substl, List.foldl_cons]
    exact fixNE_substl (ts := ts) (fun x hx => ht x (.tail _ hx))
      (fixNE_csubst (ht t (.head _)) hb)

theorem fixNEB_get : ∀ {bs : List (List BinderName × LBTerm)} {c : Nat}
    {br : List BinderName × LBTerm}, fixNEB bs = true → bs[c]? = some br → fixNE br.2 = true
  | [], _, _, _, h => by simp at h
  | (ns, b) :: bs, 0, br, hb, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp only [fixNEB, Bool.and_eq_true] at hb
    exact hb.1
  | (_, _) :: bs, c + 1, br, hb, h => by
    simp only [List.getElem?_cons_succ] at h
    simp only [fixNEB, Bool.and_eq_true] at hb
    exact fixNEB_get hb.2 h

theorem fixNED_get : ∀ {ds : List (@FixDef LBTerm)} {i : Nat} {d : @FixDef LBTerm},
    fixNED ds = true → ds[i]? = some d → fixNE d.body = true
  | [], _, _, _, h => by simp at h
  | ⟨nm, b, r⟩ :: ds, 0, d, hd, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp only [fixNED, Bool.and_eq_true] at hd
    exact hd.1
  | ⟨_, _, _⟩ :: ds, i + 1, d, hd, h => by
    simp only [List.getElem?_cons_succ] at h
    simp only [fixNED, Bool.and_eq_true] at hd
    exact fixNED_get hd.2 h

theorem fixNE_iotaRed {pars : Nat} {args : List LBTerm} {br : List BinderName × LBTerm}
    (ha : ∀ a ∈ args, fixNE a = true) (hb : fixNE br.2 = true) :
    fixNE (iotaRed pars args br) = true := by
  simp only [iotaRed]
  refine fixNE_substl (fun t ht => ha t ?_) hb
  exact List.mem_of_mem_drop (List.mem_reverse.mp ht)

theorem fixNE_cunfoldFix {defs : List (@FixDef LBTerm)} {j i n : Nat} {fn : LBTerm}
    (hd : fixNE (.fix defs j) = true) (h : cunfoldFix defs i = some (n, fn)) : fixNE fn = true := by
  simp only [cunfoldFix, Option.map_eq_some_iff] at h
  obtain ⟨d, hdi, he⟩ := h
  simp only [Prod.mk.injEq] at he
  obtain ⟨-, rfl⟩ := he
  simp only [fixNE, Bool.and_eq_true] at hd
  refine fixNE_substl ?_ (fixNED_get hd.2 hdi)
  intro t ht
  simp only [fixSubst, List.mem_map, List.mem_reverse, List.mem_range] at ht
  obtain ⟨j, -, rfl⟩ := ht
  simp only [fixNE, Bool.and_eq_true]
  exact hd

/-- **λ□ evaluation makes no empty fixpoint block.** -/
theorem LBEval.fixNE {fl : WcbvFlags} (hfl : fl.with_constructor_as_block = false) {lenv : GlobalDeclarations} (hE : envFixNE lenv = true) :
    ∀ {t v : LBTerm}, LBEval fl lenv t v → fixNE t = true → fixNE v = true := by
  intro t v h
  induction h using EraseProof.LBEval.ind with
  | box => intro _; rfl
  | beta _ _ _ ih1 ih2 ih3 =>
    intro ht
    simp only [LBEnv.fixNE, Bool.and_eq_true] at ht
    exact ih3 (fixNE_csubst (ih2 ht.2) (by simpa [LBEnv.fixNE] using ih1 ht.1))
  | zeta _ _ ih1 ih2 =>
    intro ht
    simp only [LBEnv.fixNE, Bool.and_eq_true] at ht
    exact ih2 (fixNE_csubst (ih1 ht.1) ht.2)
  | iota _ _ _ hbr _ _ _ ih1 ih2 =>
    intro ht
    simp only [LBEnv.fixNE, Bool.and_eq_true] at ht
    exact ih2 (fixNE_iotaRed (fixNE_mkApps.mp (ih1 ht.1)).2 (fixNEB_get ht.2 hbr))
  | iotaSing _ _ _ hbrs _ _ ih2 =>
    intro ht
    subst hbrs
    simp only [LBEnv.fixNE, fixNEB, Bool.and_eq_true] at ht
    exact ih2 (fixNE_substl (fun t ht' => by rw [(List.mem_replicate.mp ht').2]; rfl) ht.2.1)
  | fix _ _ _ hu _ ih1 ih2 ih3 =>
    intro ht
    simp only [LBEnv.fixNE, Bool.and_eq_true] at ht
    have h1 := fixNE_mkApps.mp (ih1 ht.1)
    refine ih3 ?_
    simp only [LBEnv.fixNE, Bool.and_eq_true]
    exact ⟨fixNE_mkApps.mpr ⟨fixNE_cunfoldFix h1.1 hu, h1.2⟩, ih2 ht.2⟩
  | fixValue _ _ _ _ _ ih1 ih2 =>
    intro ht
    simp only [LBEnv.fixNE, Bool.and_eq_true] at ht ⊢
    exact ⟨ih1 ht.1, ih2 ht.2⟩
  | fix' _ _ hu _ _ ih1 ih2 ih3 =>
    intro ht
    simp only [LBEnv.fixNE, Bool.and_eq_true] at ht
    refine ih3 ?_
    simp only [LBEnv.fixNE, Bool.and_eq_true]
    exact ⟨fixNE_cunfoldFix (ih1 ht.1) hu, ih2 ht.2⟩
  | delta hl hb _ ih => intro _; exact ih (envFixNE_get hE hl hb)
  | proj _ _ _ _ hget _ ih1 ih2 =>
    intro ht
    simp only [LBEnv.fixNE] at ht
    exact ih2 ((fixNE_mkApps.mp (ih1 ht)).2 _ (List.mem_of_getElem? hget))
  | projProp => intro _; rfl
  | construct _ _ _ _ _ ih1 ih2 =>
    intro ht
    simp only [LBEnv.fixNE, Bool.and_eq_true] at ht ⊢
    exact ⟨ih1 ht.1, ih2 ht.2⟩
  | appCong _ _ _ ih1 ih2 =>
    intro ht
    simp only [LBEnv.fixNE, Bool.and_eq_true] at ht ⊢
    exact ⟨ih1 ht.1, ih2 ht.2⟩
  | prim => exact id
  | atom => exact id
  | iotaBlock h => rw [hfl] at h; cases h
  | projBlock h => rw [hfl] at h; cases h
  | constructBlock h => rw [hfl] at h; cases h

/-- A first-order value without an empty block is one of `FOTerm`. -/
theorem FOTermN.toFO {t : LBTerm} (h : FOTermN t) : fixNE t = true → FOTerm t := by
  induction h with
  | box => intro _; exact .box
  | prim p => intro _; exact .prim p
  | num n => intro h; simp [fixNE] at h
  | ctor _ ih => intro h; exact .ctor fun a ha => ih a ha ((fixNE_mkApps.mp h).2 a ha)

end LcnfProof.LBEnv
