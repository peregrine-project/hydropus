import Middle.Feat.Clo.Card2

/-!
# η-expansion of the realised axioms before pass B: saturation

The η-expansion `etaA lenv 0` (`Middle/SatLBInst/Eta.lean`) makes every occurrence of a realised
axiom saturated, which pass B's condition `satT` requires.

* `satT_etaA`: if `etaOK lenv t` (`limbsOK` at every λ, and every realised constant is an axiom
  of `lenv`; decidable), then `satT` holds of `etaA lenv 0 t`.
* `satLB_etaAxEnv`: the same for the stored bodies of an environment.
* `etaAr_of`: at a realised axiom of `lenv`, the arity used by the expansion is that of the
  operation.

Counterpart: MetaRocq's `isEtaExp` holds of the result of MetaRocq's `eta_expand` (MetaRocq's
`EEtaExpanded.v`).
-/

open Lean EraseProof

namespace Middle.Feat.Clo

open LcnfProof.PassB LcnfProof.PassB.N Middle.SatLBInst
open LcnfProof.LBEnv.G0 (ReprG)

/-! ## Saturation after η-expansion -/

/-- The realised axioms have arity `1` or `2`. -/
theorem natOps_ar : (AsmNat.natOps.all fun op => op.ar == 1 || op.ar == 2) = true := by
  decide +kernel

theorem natOpOf_ar {c : Kername} {op : AsmNat.NatOp} (h : natOpOf c = some op) :
    op.ar = 1 ∨ op.ar = 2 := by
  have hm : op ∈ AsmNat.natOps := List.mem_of_find?_eq_some h
  have := List.all_eq_true.mp natOps_ar op hm
  simpa using this

theorem axAr_of {c : Kername} {op : AsmNat.NatOp} (h : natOpOf c = some op) : axAr c = op.ar := by
  simp [axAr, h]

theorem etaAr_of {lenv : GlobalDeclarations} {c : Kername} {op : AsmNat.NatOp}
    (h : natOpOf c = some op) (hl : (lookupConst lenv c).any (·.cst_body.isNone) = true) :
    etaAr lenv c = op.ar := by
  simp [etaAr, h, hl]

/-- The η-expansion of a realised axiom of arity `1` or `2` satisfies `satT`. -/
theorem satT_etaP {c : Kername} {op : AsmNat.NatOp} (h : natOpOf c = some op) :
    satT (etaP c List.nil op.ar) = true := by
  rcases natOpOf_ar h with ha | ha <;> rw [ha] <;>
    simp [etaP, lams, bvs, EraseProof.mkApps, satT, satH, limbsOK, axAr_of h, ha]

/-- The arity of η-expansion at a constant allowed by `etaOK`: `0` exactly for a constant that
is not realised. -/
theorem etaOK_const {lenv : GlobalDeclarations} {c : Kername}
    (h : ((natOpOf c).isNone || (lookupConst lenv c).any (·.cst_body.isNone)) = true) :
    (natOpOf c = none ∧ etaAr lenv c = 0) ∨
      ∃ op, natOpOf c = some op ∧ etaAr lenv c = op.ar ∧ axAr c = op.ar := by
  cases hop : natOpOf c with
  | none => exact Or.inl ⟨rfl, by simp [etaAr, hop]⟩
  | some op =>
    rw [hop] at h
    simp only [Option.isNone_some, Bool.false_or] at h
    exact Or.inr ⟨op, rfl, etaAr_of hop h, axAr_of hop⟩

/-- A near-spine has no constant: η-expansion leaves it unchanged. -/
theorem etaA_nearSpine {lenv : GlobalDeclarations} :
    ∀ (b : LBTerm) (n : Nat), nearSpine b = true → etaA lenv n b = b
  | .bvar 0, _, _ => rfl
  | .app f (.prim p), n, h => by
    simp only [nearSpine] at h
    simp only [etaA, etaA_nearSpine f (n + 1) h]
  | .app f (.bvar (j + 1)), n, h => by
    simp only [nearSpine] at h
    simp only [etaA, etaA_nearSpine f (n + 1) h]

theorem etaA_eq_prim {lenv : GlobalDeclarations} {a : LBTerm} {n : Nat} {p : PrimVal}
    (h : etaA lenv n a = .prim p) : a = .prim p := by
  cases a with
  | const c =>
    simp only [etaA] at h
    split at h
    · obtain ⟨k, hk⟩ : ∃ k, etaAr lenv c = k + 1 := ⟨etaAr lenv c - 1, by omega⟩
      rw [hk, etaP_succ] at h; cases h
    · cases h
  | prim => simpa [etaA] using h
  | _ => simp [etaA] at h

theorem etaA_eq_bvar {lenv : GlobalDeclarations} {a : LBTerm} {n j : Nat}
    (h : etaA lenv n a = .bvar j) : a = .bvar j := by
  cases a with
  | const c =>
    simp only [etaA] at h
    split at h
    · obtain ⟨k, hk⟩ : ∃ k, etaAr lenv c = k + 1 := ⟨etaAr lenv c - 1, by omega⟩
      rw [hk, etaP_succ] at h; cases h
    · cases h
  | bvar => simpa [etaA] using h
  | _ => simp [etaA] at h

/-- η-expansion creates no near-spine. -/
theorem nearSpine_etaA {lenv : GlobalDeclarations} :
    ∀ (b : LBTerm) (n : Nat), nearSpine (etaA lenv n b) = true → nearSpine b = true
  | .bvar j, n, h => by simpa [etaA] using h
  | .app f a, n, h => by
    simp only [etaA] at h
    cases ha : etaA lenv 0 a with
    | prim p =>
      rw [ha] at h
      simp only [nearSpine] at h
      rw [etaA_eq_prim ha]
      exact nearSpine_etaA f (n + 1) h
    | bvar j =>
      rw [ha] at h
      cases j with
      | zero => simp [nearSpine] at h
      | succ j =>
        simp only [nearSpine] at h
        rw [etaA_eq_bvar ha]
        exact nearSpine_etaA f (n + 1) h
    | _ => rw [ha] at h; simp [nearSpine] at h
  | .const c, n, h => by
    simp only [etaA] at h
    split at h
    · obtain ⟨k, hk⟩ : ∃ k, etaAr lenv c = k + 1 := ⟨etaAr lenv c - 1, by omega⟩
      rw [hk, etaP_succ] at h; simp [nearSpine] at h
    · simp [nearSpine] at h
  | .box, _, h | .fvar _, _, h | .prim _, _, h | .lambda _ _, _, h | .letIn _ _ _, _, h
  | .construct _ _ _, _, h | .case _ _ _, _, h | .proj _ _, _, h | .fix _ _, _, h => by
    simp [etaA, nearSpine] at h

theorem limbsOK_etaA {lenv : GlobalDeclarations} (na : BinderName) (b : LBTerm) :
    limbsOK na (etaA lenv 0 b) = limbsOK na b := by
  by_cases hn : nearSpine b = true
  · rw [etaA_nearSpine b 0 hn]
  · have hn' : nearSpine (etaA lenv 0 b) = false := by
      cases h : nearSpine (etaA lenv 0 b)
      · rfl
      · exact absurd (nearSpine_etaA b 0 h) hn
    simp only [Bool.not_eq_true] at hn
    cases na <;> simp [limbsOK, hn, hn']

/-- At a node that is neither a constant nor an application, η-expansion ignores the number of
arguments. -/
theorem etaA_other {lenv : GlobalDeclarations} {x : LBTerm} (hc : ∀ c, x ≠ .const c)
    (ha : ∀ f a, x ≠ .app f a) (n : Nat) : etaA lenv n x = etaA lenv 0 x := by
  cases x with
  | const c => exact absurd rfl (hc c)
  | app f a => exact absurd rfl (ha f a)
  | _ => rfl

/-- `satH` at an application whose head is not a constant. -/
theorem satH_app_of {F A : LBTerm} (hF : ∀ c, F ≠ .const c) : satH (.app F A) = (satH F && satT A) := by
  cases F with
  | const c => exact absurd rfl (hF c)
  | _ => rfl

theorem etaP_ne_const {c : Kername} {ws : List LBTerm} {k : Nat} (hk : 0 < k) (d : Kername) :
    etaP c ws k ≠ .const d := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [etaP_succ]; intro h; cases h

mutual
/-- **`satT` after η-expansion.** -/
theorem satT_etaA {lenv : GlobalDeclarations} :
    ∀ t : LBTerm, etaOK lenv t = true → satT (etaA lenv 0 t) = true
  | .box, _ | .bvar _, _ | .fvar _, _ | .prim _, _ => rfl
  | .const c, h => by
    simp only [etaOK] at h
    simp only [etaA]
    rcases etaOK_const h with ⟨hn, he⟩ | ⟨op, hop, he, -⟩
    · rw [he]; simp [satT, hn]
    · rw [he]
      have : 0 < op.ar := by rcases natOpOf_ar hop with h | h <;> omega
      simp only [this, ↓reduceIte]
      exact satT_etaP hop
  | .lambda na b, h => by
    simp only [etaOK, Bool.and_eq_true] at h
    simp only [etaA, satT, limbsOK_etaA, h.1, satT_etaA b h.2, Bool.and_self]
  | .letIn _ b b', h => by
    simp only [etaOK, Bool.and_eq_true] at h
    simp only [etaA, satT, satT_etaA b h.1, satT_etaA b' h.2, Bool.and_self]
  | .construct _ _ args, h => by
    simp only [etaOK] at h
    simp only [etaA, satT, satL_etaAL args h]
  | .case _ d brs, h => by
    simp only [etaOK, Bool.and_eq_true] at h
    simp only [etaA, satT, satT_etaA d h.1, satB_etaAB brs h.2, Bool.and_self]
  | .proj _ d, h => by
    simp only [etaOK] at h
    simp only [etaA, satT, satT_etaA d h]
  | .fix defs _, h => by
    simp only [etaOK] at h
    simp only [etaA, satT, satD_etaAD defs h]
  | .app (.const c) a, h => by
    simp only [etaOK, Bool.and_eq_true] at h
    obtain ⟨hc, ha⟩ := h
    simp only [etaA, satT, satT_etaA a ha, Bool.and_true]
    rcases etaOK_const hc with ⟨hn', he⟩ | ⟨op, hop, he, hax⟩
    · rw [he]; simp [satH, hn']
    · rw [he]
      split
      · exact satH_of_satT (satT_etaP hop)
      · rename_i hlt
        have : op.ar = 1 := by rcases natOpOf_ar hop with h | h <;> omega
        simp [satH, hax, this]
  | .app (.app f1 a1) a, h => by
    simp only [etaOK, Bool.and_eq_true] at h
    have ih := satH_appT (.app f1 a1) 1 (by simp only [etaOK, Bool.and_eq_true]; exact h.1) ⟨_, _, rfl⟩
    simp only [etaA] at ih ⊢
    simp only [satT, ih, satT_etaA a h.2, Bool.and_self]
  | .app (.lambda na b) a, h => by
    replace h := (Bool.and_eq_true (etaOK lenv (.lambda na b)) (etaOK lenv a)).mp h
    simp only [etaA, satT, satT_etaA a h.2, Bool.and_true]
    have hf := satT_etaA _ h.1
    simp only [etaA] at hf
    exact satH_of_satT hf
  | .app (.letIn na b b') a, h => by
    replace h := (Bool.and_eq_true (etaOK lenv (.letIn na b b')) (etaOK lenv a)).mp h
    simp only [etaA, satT, satT_etaA a h.2, Bool.and_true]
    have hf := satT_etaA _ h.1
    simp only [etaA] at hf
    exact satH_of_satT hf
  | .app (.construct i k args) a, h => by
    replace h := (Bool.and_eq_true (etaOK lenv (.construct i k args)) (etaOK lenv a)).mp h
    simp only [etaA, satT, satT_etaA a h.2, Bool.and_true]
    have hf := satT_etaA _ h.1
    simp only [etaA] at hf
    exact satH_of_satT hf
  | .app (.case ip d brs) a, h => by
    replace h := (Bool.and_eq_true (etaOK lenv (.case ip d brs)) (etaOK lenv a)).mp h
    simp only [etaA, satT, satT_etaA a h.2, Bool.and_true]
    have hf := satT_etaA _ h.1
    simp only [etaA] at hf
    exact satH_of_satT hf
  | .app (.proj p d) a, h => by
    replace h := (Bool.and_eq_true (etaOK lenv (.proj p d)) (etaOK lenv a)).mp h
    simp only [etaA, satT, satT_etaA a h.2, Bool.and_true]
    have hf := satT_etaA _ h.1
    simp only [etaA] at hf
    exact satH_of_satT hf
  | .app (.fix defs i) a, h => by
    replace h := (Bool.and_eq_true (etaOK lenv (.fix defs i)) (etaOK lenv a)).mp h
    simp only [etaA, satT, satT_etaA a h.2, Bool.and_true]
    have hf := satT_etaA _ h.1
    simp only [etaA] at hf
    exact satH_of_satT hf
  | .app (.box) a, h => by
    replace h := (Bool.and_eq_true (etaOK lenv (.box)) (etaOK lenv a)).mp h
    simp only [etaA, satT, satT_etaA a h.2, Bool.and_true]
    have hf := satT_etaA _ h.1
    simp only [etaA] at hf
    exact satH_of_satT hf
  | .app (.bvar j) a, h => by
    replace h := (Bool.and_eq_true (etaOK lenv (.bvar j)) (etaOK lenv a)).mp h
    simp only [etaA, satT, satT_etaA a h.2, Bool.and_true]
    have hf := satT_etaA _ h.1
    simp only [etaA] at hf
    exact satH_of_satT hf
  | .app (.fvar x) a, h => by
    replace h := (Bool.and_eq_true (etaOK lenv (.fvar x)) (etaOK lenv a)).mp h
    simp only [etaA, satT, satT_etaA a h.2, Bool.and_true]
    have hf := satT_etaA _ h.1
    simp only [etaA] at hf
    exact satH_of_satT hf
  | .app (.prim q) a, h => by
    replace h := (Bool.and_eq_true (etaOK lenv (.prim q)) (etaOK lenv a)).mp h
    simp only [etaA, satT, satT_etaA a h.2, Bool.and_true]
    have hf := satT_etaA _ h.1
    simp only [etaA] at hf
    exact satH_of_satT hf
/-- `satH` of an application applied to `n` further arguments. -/
theorem satH_appT {lenv : GlobalDeclarations} :
    ∀ (t : LBTerm) (n : Nat), etaOK lenv t = true → (∃ f a, t = .app f a) →
      satH (etaA lenv n t) = true
  | .app (.const c) a, n, h, _ => by
    simp only [etaOK, Bool.and_eq_true] at h
    obtain ⟨hf, ha⟩ := h
    simp only [etaA]
    rcases etaOK_const hf with ⟨hn', he⟩ | ⟨op, hop, he, hax⟩
    · rw [he]; simp [satH, hn', satT_etaA a ha]
    · rw [he]
      split
      · rename_i hlt
        rw [satH_app_of (etaP_ne_const (by omega)), satH_of_satT (satT_etaP hop), satT_etaA a ha,
          Bool.and_self]
      · rcases natOpOf_ar hop with h1 | h1 <;> simp [satH, hax, h1, satT_etaA a ha]
  | .app (.app f1 a1) a, n, h, _ => by
    simp only [etaOK, Bool.and_eq_true] at h
    have ih := satH_appT (.app f1 a1) (n + 1) (by simp only [etaOK, Bool.and_eq_true]; exact h.1)
      ⟨_, _, rfl⟩
    simp only [etaA] at ih ⊢
    simp only [satH, ih, satT_etaA a h.2, Bool.and_self]
  | .app (.lambda na b) a, n, h, _ => by
    replace h := (Bool.and_eq_true (etaOK lenv (.lambda na b)) (etaOK lenv a)).mp h
    have hf := satT_etaA _ h.1
    simp only [etaA] at hf ⊢
    rw [satH_app_of (by intro c h; cases h), satH_of_satT hf, satT_etaA a h.2, Bool.and_self]
  | .app (.letIn na b b') a, n, h, _ => by
    replace h := (Bool.and_eq_true (etaOK lenv (.letIn na b b')) (etaOK lenv a)).mp h
    have hf := satT_etaA _ h.1
    simp only [etaA] at hf ⊢
    rw [satH_app_of (by intro c h; cases h), satH_of_satT hf, satT_etaA a h.2, Bool.and_self]
  | .app (.construct i k args) a, n, h, _ => by
    replace h := (Bool.and_eq_true (etaOK lenv (.construct i k args)) (etaOK lenv a)).mp h
    have hf := satT_etaA _ h.1
    simp only [etaA] at hf ⊢
    rw [satH_app_of (by intro c h; cases h), satH_of_satT hf, satT_etaA a h.2, Bool.and_self]
  | .app (.case ip d brs) a, n, h, _ => by
    replace h := (Bool.and_eq_true (etaOK lenv (.case ip d brs)) (etaOK lenv a)).mp h
    have hf := satT_etaA _ h.1
    simp only [etaA] at hf ⊢
    rw [satH_app_of (by intro c h; cases h), satH_of_satT hf, satT_etaA a h.2, Bool.and_self]
  | .app (.proj p d) a, n, h, _ => by
    replace h := (Bool.and_eq_true (etaOK lenv (.proj p d)) (etaOK lenv a)).mp h
    have hf := satT_etaA _ h.1
    simp only [etaA] at hf ⊢
    rw [satH_app_of (by intro c h; cases h), satH_of_satT hf, satT_etaA a h.2, Bool.and_self]
  | .app (.fix defs i) a, n, h, _ => by
    replace h := (Bool.and_eq_true (etaOK lenv (.fix defs i)) (etaOK lenv a)).mp h
    have hf := satT_etaA _ h.1
    simp only [etaA] at hf ⊢
    rw [satH_app_of (by intro c h; cases h), satH_of_satT hf, satT_etaA a h.2, Bool.and_self]
  | .app (.box) a, n, h, _ => by
    replace h := (Bool.and_eq_true (etaOK lenv (.box)) (etaOK lenv a)).mp h
    have hf := satT_etaA _ h.1
    simp only [etaA] at hf ⊢
    rw [satH_app_of (by intro c h; cases h), satH_of_satT hf, satT_etaA a h.2, Bool.and_self]
  | .app (.bvar j) a, n, h, _ => by
    replace h := (Bool.and_eq_true (etaOK lenv (.bvar j)) (etaOK lenv a)).mp h
    have hf := satT_etaA _ h.1
    simp only [etaA] at hf ⊢
    rw [satH_app_of (by intro c h; cases h), satH_of_satT hf, satT_etaA a h.2, Bool.and_self]
  | .app (.fvar x) a, n, h, _ => by
    replace h := (Bool.and_eq_true (etaOK lenv (.fvar x)) (etaOK lenv a)).mp h
    have hf := satT_etaA _ h.1
    simp only [etaA] at hf ⊢
    rw [satH_app_of (by intro c h; cases h), satH_of_satT hf, satT_etaA a h.2, Bool.and_self]
  | .app (.prim q) a, n, h, _ => by
    replace h := (Bool.and_eq_true (etaOK lenv (.prim q)) (etaOK lenv a)).mp h
    have hf := satT_etaA _ h.1
    simp only [etaA] at hf ⊢
    rw [satH_app_of (by intro c h; cases h), satH_of_satT hf, satT_etaA a h.2, Bool.and_self]
  | .box, _, _, ⟨_, _, h⟩ | .bvar _, _, _, ⟨_, _, h⟩ | .fvar _, _, _, ⟨_, _, h⟩
  | .prim _, _, _, ⟨_, _, h⟩ | .const _, _, _, ⟨_, _, h⟩ | .lambda _ _, _, _, ⟨_, _, h⟩
  | .letIn _ _ _, _, _, ⟨_, _, h⟩ | .construct _ _ _, _, _, ⟨_, _, h⟩ | .case _ _ _, _, _, ⟨_, _, h⟩
  | .proj _ _, _, _, ⟨_, _, h⟩ | .fix _ _, _, _, ⟨_, _, h⟩ => by cases h
theorem satL_etaAL {lenv : GlobalDeclarations} :
    ∀ ts : List LBTerm, etaOKL lenv ts = true → satL (etaAL lenv ts) = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [etaOKL, Bool.and_eq_true] at h
    simp only [etaAL, satL, satT_etaA t h.1, satL_etaAL ts h.2, Bool.and_self]
theorem satB_etaAB {lenv : GlobalDeclarations} :
    ∀ bs : List (List BinderName × LBTerm), etaOKB lenv bs = true → satB (etaAB lenv bs) = true
  | [], _ => rfl
  | (_, b) :: bs, h => by
    simp only [etaOKB, Bool.and_eq_true] at h
    simp only [etaAB, satB, satT_etaA b h.1, satB_etaAB bs h.2, Bool.and_self]
theorem satD_etaAD {lenv : GlobalDeclarations} :
    ∀ ds : List (@FixDef LBTerm), etaOKD lenv ds = true → satD (etaAD lenv ds) = true
  | [], _ => rfl
  | ⟨nm, b, r⟩ :: ds, h => by
    simp only [etaOKD, Bool.and_eq_true] at h
    simp only [etaAD, satD, satT_etaA b h.1, satD_etaAD ds h.2, Bool.and_self]
end

/-- **`satT_etaAx`.** -/
theorem satT_etaAx : satT_etaAx_Stmt := fun _ t h => satT_etaA t h

/-- **`satLB` of the η-expanded environment.** -/
theorem satLB_etaAxEnv : satLB_etaAxEnv_Stmt := by
  intro lenv h
  unfold satLB etaAxEnv mapBodiesE
  rw [List.all_map]
  apply List.all_eq_true.mpr
  intro e he
  have := List.all_eq_true.mp h e he
  obtain ⟨kn, d⟩ := e
  cases d with
  | constantDecl cb =>
    obtain ⟨b⟩ := cb
    cases b with
    | none => rfl
    | some b => exact satT_etaA b this
  | inductiveDecl _ => rfl

/-! ## The arity is the builtin table's -/

theorem find?_filterMap {α β : Type} (f : α → Option β) (p : β → Bool) :
    ∀ l : List α, (l.filterMap f).find? p = (l.find? fun x => (f x).any p).bind f
  | [] => rfl
  | x :: l => by
    cases hx : f x with
    | none => simp [hx, find?_filterMap f p l]
    | some y =>
      cases hp : p y
      · simp [hx, hp, find?_filterMap f p l]
      · simp [hx, hp]

/-- **The arity of η-expansion is the builtin table's.** -/
theorem etaAr_tbl : etaAr_tbl_Stmt := by
  intro lenv c h
  cases hop : natOpOf c with
  | none => simp [etaAr, hop] at h
  | some op =>
    have he : etaAr lenv c = op.ar := by
      by_cases hl : (lookupConst lenv c).any (·.cst_body.isNone) = true
      · exact etaAr_of hop hl
      · exfalso; apply h; simp [etaAr, hop, hl]
    rw [he]
    have hf : natOpOf c = (Middle.Feat.Builtin.builtinTbl.find? fun e =>
        e.src.any fun o => toKername o.name == c).bind (·.src) := by
      unfold natOpOf
      rw [Middle.Feat.Builtin.natOps_eq_tbl, find?_filterMap]
    rw [hf] at hop
    cases hfe : Middle.Feat.Builtin.builtinTbl.find? (fun e =>
        e.src.any fun o => toKername o.name == c) with
    | none => rw [hfe] at hop; cases hop
    | some e =>
      rw [hfe] at hop
      have hm := List.mem_of_find?_eq_some hfe
      obtain ⟨-, har, -⟩ := Middle.Feat.Builtin.tbl_src e hm op hop
      simp [tblAr, hfe, har]

/-! ## Evaluation -/

/-- **`etaAx_correct`.** -/
theorem etaAx_correct : etaAx_correct_Stmt := by
  intro lenv t v hcl hRg hRg' hc h
  exact er_eval hcl (bodiesClosed_mapBodiesE hcl) (eEnv_mapBodiesE lenv) hRg hRg' h hc
    (ER_etaA 0 t)

/-! ## The value relation -/

/-- **`passB_value_eta`.** -/
theorem passB_value_eta : passB_value_eta_Stmt := by
  refine ⟨fun lenv lenv' rv v v' he hr => ⟨v', hr, he⟩, fun lenv lenv' rv n => ⟨?_, ?_⟩⟩
  · rintro ⟨v', hr, he⟩
    rw [he.enc_inv] at hr
    exact hr
  · intro hr
    exact ⟨_, hr, ER.refl _⟩

/-! ## The route -/

/-- **The route λ□ → λpure with `etaAx` before pass B.** -/
theorem lbox_to_pure_nat_eta : lbox_to_pure_nat_eta_Stmt := by
  intro lenv t v out h hk hout
  obtain ⟨hcl, hc, hRg, hRg'⟩ := etaSide_of_natChecks (lenv := lenv) (tb := t) hk
  obtain ⟨v', ev, sv⟩ := etaAx_correct lenv t v hcl hRg hRg' hc h
  obtain ⟨hD, n, w, rv, he, hr, hw⟩ := lbox_to_pure_nat ev hk hout
  exact ⟨v', hD, sv, n, w, rv, he, ⟨v', hr, sv⟩, hw⟩

/-! ## Witness: the instance closure of `+` on `Nat` -/

/-- An environment in which `Nat.add` is an axiom. -/
def lenvAdd : GlobalDeclarations :=
  List.cons (toKername ``Nat.add, .constantDecl ⟨none⟩) List.nil

/-- `Add.mk Nat.add` (parameters erased), refuted by `satT` (`satT_instAddNat_false`), satisfies
`satT` after η-expansion. -/
theorem satT_instAddNat_eta (ind : InductiveId) :
    satT (etaAx lenvAdd
      (.construct ind 0 (List.cons .box (List.cons (.const (toKername ``Nat.add)) List.nil)))) =
      true :=
  satT_etaAx _ _ (by simp only [etaOK, etaOKL]; decide +kernel)

end Middle.Feat.Clo
