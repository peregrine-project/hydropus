import Middle.ComposeK.EtaOps.Sat

/-!
# `etaOps` is the identity on expanded input

A realised operation applied to at least its arity is left unchanged by the pass, so a program
whose main term and stored bodies satisfy `satT` (pass B's expandedness, MetaRocq's `isEtaExp`)
is its own image: `etaOps_id`.

* `etaAr_le_axAr`: the arity of the expansion is at most that of the operation, and `0` at a
  constant that is not realised.
* `etaA_satT`, `etaA_satS`: `etaA` fixes a term with `satT` (applied to any number of arguments)
  and a term with `satS k` applied to at least `k` arguments.
* `etaOps_id`: `satT` of the main term and `satLB` of the environment give `etaOps p = p`.

Counterpart: Peregrine/MetaRocq `EEtaExpand.v`, where `eta_expand` is the identity on
`isEtaExp` terms (the lemma that expanded input is not changed).
-/

open Lean EraseProof Pipeline.Spec
open LcnfProof.PassB LcnfProof.PassB.N
open Middle.SatLBInst Middle.Feat.Clo

namespace Middle.EtaOps

variable {lenv : GlobalDeclarations}

theorem etaAr_le_axAr (lenv : GlobalDeclarations) (c : Kername) : etaAr lenv c ≤ axAr c := by
  unfold etaAr axAr
  cases natOpOf c with
  | none => exact Nat.le_refl 0
  | some op =>
    simp only
    split
    · exact Nat.le_refl _
    · exact Nat.zero_le _

theorem etaAr_none {c : Kername} (h : natOpOf c = none) : etaAr lenv c = 0 := by
  simp [etaAr, h]

theorem etaA_app_of {n : Nat} {f a : LBTerm} (hf : etaA lenv (n + 1) f = f)
    (ha : etaA lenv 0 a = a) : etaA lenv n (.app f a) = .app f a := by
  simp only [etaA, hf, ha]

mutual
theorem etaA_satT : ∀ (n : Nat) (t : LBTerm), satT t = true → etaA lenv n t = t
  | n, .const c, h => by
    simp only [satT, Option.isNone_iff_eq_none] at h
    simp only [etaA, etaAr_none h, Nat.not_lt_zero, ↓reduceIte]
  | n, .app f a, h => by
    simp only [satT, Bool.and_eq_true] at h
    exact etaA_app_of (etaA_satS 1 (n + 1) f (by omega) h.1) (etaA_satT 0 a h.2)
  | _, .lambda _ b, h => by
    simp only [satT, Bool.and_eq_true] at h
    simp only [etaA, etaA_satT 0 b h.2]
  | _, .letIn _ b c, h => by
    simp only [satT, Bool.and_eq_true] at h
    simp only [etaA, etaA_satT 0 b h.1, etaA_satT 0 c h.2]
  | _, .construct _ _ as, h => by
    simp only [satT] at h
    simp only [etaA, etaAL_satL as h]
  | _, .case _ d bs, h => by
    simp only [satT, Bool.and_eq_true] at h
    simp only [etaA, etaA_satT 0 d h.1, etaAB_satB bs h.2]
  | _, .proj _ d, h => by
    simp only [satT] at h
    simp only [etaA, etaA_satT 0 d h]
  | _, .fix ds _, h => by
    simp only [satT] at h
    simp only [etaA, etaAD_satD ds h]
  | _, .box, _ => rfl
  | _, .bvar _, _ => rfl
  | _, .fvar _, _ => rfl
  | _, .prim _, _ => rfl
theorem etaA_satS : ∀ (k n : Nat) (t : LBTerm), k ≤ n → satS k t = true → etaA lenv n t = t
  | k, n, .const c, hk, h => by
    simp only [satS, decide_eq_true_eq] at h
    have : ¬ n < etaAr lenv c := by have := etaAr_le_axAr lenv c; omega
    simp only [etaA, this, ↓reduceIte]
  | k, n, .app f a, hk, h => by
    simp only [satS, Bool.and_eq_true] at h
    exact etaA_app_of (etaA_satS (k + 1) (n + 1) f (by omega) h.1) (etaA_satT 0 a h.2)
  | _, _, .lambda _ b, _, h => by
    simp only [satS, Bool.and_eq_true] at h
    simp only [etaA, etaA_satT 0 b h.2]
  | _, _, .letIn _ b c, _, h => by
    simp only [satS, Bool.and_eq_true] at h
    simp only [etaA, etaA_satT 0 b h.1, etaA_satT 0 c h.2]
  | _, _, .construct _ _ as, _, h => by
    simp only [satS] at h
    simp only [etaA, etaAL_satL as h]
  | _, _, .case _ d bs, _, h => by
    simp only [satS, Bool.and_eq_true] at h
    simp only [etaA, etaA_satT 0 d h.1, etaAB_satB bs h.2]
  | _, _, .proj _ d, _, h => by
    simp only [satS] at h
    simp only [etaA, etaA_satT 0 d h]
  | _, _, .fix ds _, _, h => by
    simp only [satS] at h
    simp only [etaA, etaAD_satD ds h]
  | _, _, .box, _, _ => rfl
  | _, _, .bvar _, _, _ => rfl
  | _, _, .fvar _, _, _ => rfl
  | _, _, .prim _, _, _ => rfl
theorem etaAL_satL : ∀ as : List LBTerm, satL as = true → etaAL lenv as = as
  | [], _ => rfl
  | a :: as, h => by
    simp only [satL, Bool.and_eq_true] at h
    simp only [etaAL, etaA_satT 0 a h.1, etaAL_satL as h.2]
theorem etaAB_satB : ∀ bs : List (List BinderName × LBTerm), satB bs = true → etaAB lenv bs = bs
  | [], _ => rfl
  | (_, b) :: bs, h => by
    simp only [satB, Bool.and_eq_true] at h
    simp only [etaAB, etaA_satT 0 b h.1, etaAB_satB bs h.2]
theorem etaAD_satD : ∀ ds : List (@FixDef LBTerm), satD ds = true → etaAD lenv ds = ds
  | [], _ => rfl
  | ⟨_, b, _⟩ :: ds, h => by
    simp only [satD, Bool.and_eq_true] at h
    simp only [etaAD, etaA_satT 0 b h.1, etaAD_satD ds h.2]
end

theorem mapBodiesE_id (f : LBTerm → LBTerm) : ∀ l : GlobalDeclarations,
    (∀ e ∈ l, ∀ b, e.2 = .constantDecl ⟨some b⟩ → f b = b) → mapBodiesE f l = l
  | [], _ => rfl
  | (kn, d) :: l, h => by
    have ih := mapBodiesE_id f l (fun e he => h e (List.mem_cons_of_mem _ he))
    unfold mapBodiesE at ih ⊢
    rw [List.map_cons, ih]
    congr 1
    cases d with
    | constantDecl cb =>
      obtain ⟨ob⟩ := cb
      cases ob with
      | none => rfl
      | some b => simp [h (kn, _) List.mem_cons_self b rfl]
    | inductiveDecl _ => rfl

/-- **`etaOps` is the identity on expanded input**: a program whose main term satisfies `satT`
and whose stored bodies satisfy `satT` (`satLB`) is unchanged. Counterpart: `eta_expand` on
`isEtaExp` terms (Peregrine/MetaRocq `EEtaExpand.v`). -/
theorem etaOps_id {p : LProg} (ht : satT p.2 = true) (hl : satLB p.1 = true) : etaOps p = p := by
  obtain ⟨lenv, t⟩ := p
  have h1 : etaA lenv 0 t = t := etaA_satT 0 t ht
  have h2 : mapBodiesE (etaA lenv 0) lenv = lenv := by
    refine mapBodiesE_id _ lenv (fun e he b hb => etaA_satT 0 b ?_)
    have := List.all_eq_true.mp hl e he
    rw [hb] at this
    exact this
  show (mapBodiesE (etaA lenv 0) lenv, etaA lenv 0 t) = (lenv, t)
  rw [h1, h2]

end Middle.EtaOps
