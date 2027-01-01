import Middle.LcnfCert.Decl

/-!
# The functions of the checker on terms

What the functions of `Cert.lean` on types and terms compute: `rtEq`, `allFV`, `replT`, `absV`, `spine`, `atPath`, `subAt`.
`exists_new` gives a name that is not in a term.
-/

open Lean Lean.Compiler.LCNF EraseProof
open LcnfProof LcnfProof.KlSim LcnfProof.KlSim.UnwindP NaturalModel.Unwind

set_option linter.unusedVariables false
set_option autoImplicit false

namespace LcnfGen

local notation "[]" => List.nil

/-! ## 1. Types -/

mutual
theorem rtEq_sound : ∀ {A B : RT}, rtEq A B = true → A = B
  | .top, B, h => by cases B <;> simp [rtEq] at h ⊢
  | .erased, B, h => by cases B <;> simp [rtEq] at h ⊢
  | .nat, B, h => by cases B <;> simp [rtEq] at h ⊢
  | .var i, B, h => by cases B <;> simp [rtEq] at h ⊢; exact h
  | .self i, B, h => by cases B <;> simp [rtEq] at h ⊢; exact h
  | .arr a b, B, h => by
    cases B <;> simp only [rtEq, Bool.and_eq_true, Bool.false_eq_true] at h
    rw [rtEq_sound h.1, rtEq_sound h.2]
  | .mu bl i, B, h => by
    cases B <;> simp only [rtEq, Bool.and_eq_true, Bool.false_eq_true, beq_iff_eq] at h
    rw [h.1, rtEqB_sound h.2]
theorem rtEqL_sound : ∀ {As Bs : List RT}, rtEqL As Bs = true → As = Bs
  | [], Bs, h => by cases Bs <;> simp [rtEqL] at h ⊢
  | A :: As, Bs, h => by
    cases Bs <;> simp only [rtEqL, Bool.and_eq_true, Bool.false_eq_true] at h
    rw [rtEq_sound h.1, rtEqL_sound h.2]
theorem rtEqC_sound : ∀ {As Bs : List (Name × List RT)}, rtEqC As Bs = true → As = Bs
  | [], Bs, h => by cases Bs <;> simp [rtEqC] at h ⊢
  | (n, a) :: As, Bs, h => by
    cases Bs with
    | nil => simp [rtEqC] at h
    | cons b Bs =>
      obtain ⟨m, b⟩ := b
      simp only [rtEqC, Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1.1, rtEqL_sound h.1.2, rtEqC_sound h.2]
theorem rtEqB_sound : ∀ {As Bs : Block}, rtEqB As Bs = true → As = Bs
  | [], Bs, h => by cases Bs <;> simp [rtEqB] at h ⊢
  | A :: As, Bs, h => by
    cases Bs <;> simp only [rtEqB, Bool.and_eq_true, Bool.false_eq_true] at h
    rw [rtEqC_sound h.1, rtEqB_sound h.2]
end

theorem optRT_sound {o : Option RT} {A : RT} (h : (o == some A) = true) : o = some A := by
  cases o with
  | none => cases h
  | some B => exact congrArg some (rtEq_sound h)

theorem typeIn_mem {Δ : List (FVarId × RT)} {x : FVarId} {A : RT} (h : typeIn Δ x = some A) : (x, A) ∈ Δ := by
  unfold typeIn at h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨⟨y, B⟩, hp, rfl⟩ := h
  have h1 := List.find?_some hp
  rw [fv_beq_iff] at h1
  subst h1
  exact List.mem_of_find?_eq_some hp

theorem stripArr_sound : ∀ {n : Nat} {B A : RT} {As : List RT}, stripArr n B = some (As, A) → B = arrs As A ∧ As.length = n
  | 0, B, A, As, h => by simp only [stripArr, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩
  | n + 1, B, A, As, h => by
    cases B <;> simp only [stripArr, Option.map_eq_some_iff, reduceCtorEq] at h
    obtain ⟨⟨As', A'⟩, h1, h2⟩ := h
    simp only [Prod.mk.injEq] at h2
    obtain ⟨rfl, rfl⟩ := h2
    obtain ⟨rfl, rfl⟩ := stripArr_sound h1
    exact ⟨rfl, rfl⟩

/-! ## 2. Free variables -/

mutual
theorem allFV_sound {p : FVarId → Bool} {y : FVarId} : ∀ {t : LBTerm}, allFV p t = true → hasFVar y t = true → p y = true
  | .box, _, h | .bvar _, _, h | .const _, _, h | .prim _, _, h => by simp [hasFVar] at h
  | .fvar x, h, h' => by simp only [hasFVar] at h'; rw [(fv_beq_iff y x).mp h']; exact h
  | .lambda _ b, h, h' => allFV_sound (t := b) h h'
  | .letIn _ b b', h, h' => by
    simp only [allFV, Bool.and_eq_true] at h; simp only [hasFVar, Bool.or_eq_true] at h'
    exact h'.elim (allFV_sound h.1) (allFV_sound h.2)
  | .app u v, h, h' => by
    simp only [allFV, Bool.and_eq_true] at h; simp only [hasFVar, Bool.or_eq_true] at h'
    exact h'.elim (allFV_sound h.1) (allFV_sound h.2)
  | .construct _ _ as, h, h' => allFVL_sound (as := as) h h'
  | .case _ c brs, h, h' => by
    simp only [allFV, Bool.and_eq_true] at h; simp only [hasFVar, Bool.or_eq_true] at h'
    exact h'.elim (allFV_sound h.1) (allFVB_sound h.2)
  | .proj _ c, h, h' => allFV_sound (t := c) h h'
  | .fix ds _, h, h' => allFVD_sound (ds := ds) h h'
theorem allFVL_sound {p : FVarId → Bool} {y : FVarId} : ∀ {as : List LBTerm}, allFVL p as = true → hasFVarL y as = true →
    p y = true
  | [], _, h => by simp [hasFVarL] at h
  | a :: as, h, h' => by
    simp only [allFVL, Bool.and_eq_true] at h; simp only [hasFVarL, Bool.or_eq_true] at h'
    exact h'.elim (allFV_sound h.1) (allFVL_sound h.2)
theorem allFVB_sound {p : FVarId → Bool} {y : FVarId} : ∀ {bs : List (List BinderName × LBTerm)}, allFVB p bs = true →
    hasFVarB y bs = true → p y = true
  | [], _, h => by simp [hasFVarB] at h
  | (_, b) :: bs, h, h' => by
    simp only [allFVB, Bool.and_eq_true] at h; simp only [hasFVarB, Bool.or_eq_true] at h'
    exact h'.elim (allFV_sound h.1) (allFVB_sound h.2)
theorem allFVD_sound {p : FVarId → Bool} {y : FVarId} : ∀ {ds : List (@FixDef LBTerm)}, allFVD p ds = true →
    hasFVarD y ds = true → p y = true
  | [], _, h => by simp [hasFVarD] at h
  | ⟨_, b, _⟩ :: ds, h, h' => by
    simp only [allFVD, Bool.and_eq_true] at h; simp only [hasFVarD, Bool.or_eq_true] at h'
    exact h'.elim (allFV_sound h.1) (allFVD_sound h.2)
end

mutual
/-- The free variables of a term are in a list. -/
theorem fv_list : ∀ t : LBTerm, ∃ l : List FVarId, ∀ y, hasFVar y t = true → y ∈ l
  | .box | .bvar _ | .const _ | .prim _ => ⟨[], fun _ h => by simp [hasFVar] at h⟩
  | .fvar x => ⟨x :: [], fun y h => by simp only [hasFVar] at h; rw [(fv_beq_iff y x).mp h]; exact .head _⟩
  | .lambda _ b => fv_list b
  | .letIn _ b b' => by
    obtain ⟨l, h1⟩ := fv_list b; obtain ⟨l', h2⟩ := fv_list b'
    exact ⟨l ++ l', fun y h => by
      simp only [hasFVar, Bool.or_eq_true] at h; exact List.mem_append.mpr (h.imp (h1 y) (h2 y))⟩
  | .app b b' => by
    obtain ⟨l, h1⟩ := fv_list b; obtain ⟨l', h2⟩ := fv_list b'
    exact ⟨l ++ l', fun y h => by
      simp only [hasFVar, Bool.or_eq_true] at h; exact List.mem_append.mpr (h.imp (h1 y) (h2 y))⟩
  | .construct _ _ as => fvL_list as
  | .case _ c brs => by
    obtain ⟨l, h1⟩ := fv_list c; obtain ⟨l', h2⟩ := fvB_list brs
    exact ⟨l ++ l', fun y h => by
      simp only [hasFVar, Bool.or_eq_true] at h; exact List.mem_append.mpr (h.imp (h1 y) (h2 y))⟩
  | .proj _ c => fv_list c
  | .fix ds _ => fvD_list ds
theorem fvL_list : ∀ as : List LBTerm, ∃ l : List FVarId, ∀ y, hasFVarL y as = true → y ∈ l
  | [] => ⟨[], fun _ h => by simp [hasFVarL] at h⟩
  | a :: as => by
    obtain ⟨l, h1⟩ := fv_list a; obtain ⟨l', h2⟩ := fvL_list as
    exact ⟨l ++ l', fun y h => by
      simp only [hasFVarL, Bool.or_eq_true] at h; exact List.mem_append.mpr (h.imp (h1 y) (h2 y))⟩
theorem fvB_list : ∀ as : List (List BinderName × LBTerm), ∃ l : List FVarId, ∀ y, hasFVarB y as = true → y ∈ l
  | [] => ⟨[], fun _ h => by simp [hasFVarB] at h⟩
  | (_, a) :: as => by
    obtain ⟨l, h1⟩ := fv_list a; obtain ⟨l', h2⟩ := fvB_list as
    exact ⟨l ++ l', fun y h => by
      simp only [hasFVarB, Bool.or_eq_true] at h; exact List.mem_append.mpr (h.imp (h1 y) (h2 y))⟩
theorem fvD_list : ∀ as : List (@FixDef LBTerm), ∃ l : List FVarId, ∀ y, hasFVarD y as = true → y ∈ l
  | [] => ⟨[], fun _ h => by simp [hasFVarD] at h⟩
  | ⟨_, a, _⟩ :: as => by
    obtain ⟨l, h1⟩ := fv_list a; obtain ⟨l', h2⟩ := fvD_list as
    exact ⟨l ++ l', fun y h => by
      simp only [hasFVarD, Bool.or_eq_true] at h; exact List.mem_append.mpr (h.imp (h1 y) (h2 y))⟩
end

/-- **A new name.** -/
theorem exists_new (t : LBTerm) : ∃ z, hasFVar z t = false := by
  classical
  obtain ⟨l, hl⟩ := fv_list t
  have hinj : Function.Injective (fun n : Nat => (⟨.num .anonymous n⟩ : FVarId)) := by
    intro a b h; simpa using h
  have : Infinite FVarId := Infinite.of_injective _ hinj
  obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset l.toFinset
  refine ⟨z, ?_⟩
  cases hb : hasFVar z t
  · rfl
  · exact absurd (List.mem_toFinset.mpr (hl z hb)) hz

/-! ## 3. Substitution of one name -/

theorem fsub_nil (t : LBTerm) : fsub [] t = t := fmap_fvar t

theorem fsub1_not {z : FVarId} {t : LBTerm} (h : hasFVar z t = false) (u : LBTerm) : fsub ((z, u) :: []) t = t := by
  rw [fsub_cons_not h, fsub_nil]

theorem fsub1_notB {z : FVarId} {bs : List (List BinderName × LBTerm)} (h : hasFVarB z bs = false) (u : LBTerm) :
    fmapB (fsubF ((z, u) :: [])) bs = bs := by
  have h1 : hasFVar z (.case (default, 0) .box bs) = false := by simp only [hasFVar, Bool.false_or]; exact h
  have h2 := fsub1_not h1 u
  rw [fsub_case] at h2
  injection h2

/-- `fsub [(x, x)]` is the identity. -/
theorem fsub1_self (x : FVarId) (t : LBTerm) : fsub ((x, .fvar x) :: []) t = t := by
  have : fsub ((x, .fvar x) :: []) t = fsub [] t := by
    rw [fsub_eq, fsub_eq]
    refine fmap_congr t fun y _ => ?_
    rw [fsubF_cons]
    split
    · rename_i h; rw [(fv_beq_iff x y).mp h]; rfl
    · rfl
  rw [this, fsub_nil]

theorem fsub1_fvar {z y : FVarId} {u : LBTerm} (h : (y == z) = false) : fsub ((z, u) :: []) (.fvar y) = .fvar y :=
  fsub1_not (by simp only [hasFVar]; cases hb : (z == y); · rfl
                rw [(fv_beq_iff z y).mp hb, (fv_beq_iff y y).mpr rfl] at h; exact h.symm ▸ rfl) u

theorem nofv_fsub1 {z : FVarId} {u : LBTerm} (h : hasFVar z u = false) (t : LBTerm) : hasFVar z (fsub ((z, u) :: []) t) = false := by
  rw [fsub_eq]
  refine hasFVar_fmap t fun x _ => ?_
  rw [fsubF_cons]
  split
  · exact h
  · rename_i hx
    show (z == x) = false
    simpa using hx

/-! ## 4. The term in place of a closed term -/

mutual
/-- With a new name `z`, `replT s z t` is a term with `t` as its instance at `s`. -/
theorem replT_self {s : LBTerm} {z : FVarId} : ∀ {t : LBTerm}, hasFVar z t = false → fsub ((z, s) :: []) (replT s z t) = t
  | t, h => by
    unfold replT
    split
    · rename_i e; rw [teq_sound e]; exact fsub_here z s []
    · cases t with
      | box | bvar _ | const _ | prim _ => rfl
      | fvar y => exact fsub1_not h s
      | lambda na b => exact congrArg (LBTerm.lambda na) (replT_self (t := b) h)
      | letIn na b b' =>
        simp only [hasFVar, Bool.or_eq_false_iff] at h
        rw [fsub_letIn, replT_self h.1, replT_self h.2]
      | app b b' =>
        simp only [hasFVar, Bool.or_eq_false_iff] at h
        rw [fsub_app, replT_self h.1, replT_self h.2]
      | construct i n as => exact congrArg (LBTerm.construct i n) (replTL_self (as := as) h)
      | case ip c bs =>
        simp only [hasFVar, Bool.or_eq_false_iff] at h
        rw [fsub_case, replT_self h.1, replTB_self h.2]
      | proj p c => exact congrArg (LBTerm.proj p) (replT_self (t := c) h)
      | fix ds i => exact congrArg (LBTerm.fix · i) (replTD_self (ds := ds) h)
theorem replTL_self {s : LBTerm} {z : FVarId} : ∀ {as : List LBTerm}, hasFVarL z as = false →
    fmapL (fsubF ((z, s) :: [])) (replTL s z as) = as
  | [], _ => rfl
  | a :: as, h => by
    simp only [hasFVarL, Bool.or_eq_false_iff] at h
    simp only [replTL, fmapL, ← fsub_eq, replT_self h.1, replTL_self h.2]
theorem replTB_self {s : LBTerm} {z : FVarId} : ∀ {as : List (List BinderName × LBTerm)}, hasFVarB z as = false →
    fmapB (fsubF ((z, s) :: [])) (replTB s z as) = as
  | [], _ => rfl
  | (_, a) :: as, h => by
    simp only [hasFVarB, Bool.or_eq_false_iff] at h
    simp only [replTB, fmapB, ← fsub_eq, replT_self h.1, replTB_self h.2]
theorem replTD_self {s : LBTerm} {z : FVarId} : ∀ {ds : List (@FixDef LBTerm)}, hasFVarD z ds = false →
    fmapD (fsubF ((z, s) :: [])) (replTD s z ds) = ds
  | [], _ => rfl
  | ⟨_, a, _⟩ :: as, h => by
    simp only [hasFVarD, Bool.or_eq_false_iff] at h
    simp only [replTD, fmapD, ← fsub_eq, replT_self h.1, replTD_self h.2]
end

mutual
/-- `replT s x t` is the instance at `x` of the term with the new name. -/
theorem replT_new {s : LBTerm} {z x : FVarId} : ∀ {t : LBTerm}, hasFVar z t = false →
    fsub ((z, .fvar x) :: []) (replT s z t) = replT s x t
  | t, h => by
    unfold replT
    split
    · exact fsub_here z _ []
    · cases t with
      | box | bvar _ | const _ | prim _ => rfl
      | fvar y => exact fsub1_not h _
      | lambda na b => exact congrArg (LBTerm.lambda na) (replT_new (t := b) h)
      | letIn na b b' =>
        simp only [hasFVar, Bool.or_eq_false_iff] at h
        rw [fsub_letIn, replT_new h.1, replT_new h.2]
      | app b b' =>
        simp only [hasFVar, Bool.or_eq_false_iff] at h
        rw [fsub_app, replT_new h.1, replT_new h.2]
      | construct i n as => exact congrArg (LBTerm.construct i n) (replTL_new (as := as) h)
      | case ip c bs =>
        simp only [hasFVar, Bool.or_eq_false_iff] at h
        rw [fsub_case, replT_new h.1, replTB_new h.2]
      | proj p c => exact congrArg (LBTerm.proj p) (replT_new (t := c) h)
      | fix ds i => exact congrArg (LBTerm.fix · i) (replTD_new (ds := ds) h)
theorem replTL_new {s : LBTerm} {z x : FVarId} : ∀ {as : List LBTerm}, hasFVarL z as = false →
    fmapL (fsubF ((z, .fvar x) :: [])) (replTL s z as) = replTL s x as
  | [], _ => rfl
  | a :: as, h => by
    simp only [hasFVarL, Bool.or_eq_false_iff] at h
    simp only [replTL, fmapL, ← fsub_eq, replT_new h.1, replTL_new h.2]
theorem replTB_new {s : LBTerm} {z x : FVarId} : ∀ {as : List (List BinderName × LBTerm)}, hasFVarB z as = false →
    fmapB (fsubF ((z, .fvar x) :: [])) (replTB s z as) = replTB s x as
  | [], _ => rfl
  | (_, a) :: as, h => by
    simp only [hasFVarB, Bool.or_eq_false_iff] at h
    simp only [replTB, fmapB, ← fsub_eq, replT_new h.1, replTB_new h.2]
theorem replTD_new {s : LBTerm} {z x : FVarId} : ∀ {ds : List (@FixDef LBTerm)}, hasFVarD z ds = false →
    fmapD (fsubF ((z, .fvar x) :: [])) (replTD s z ds) = replTD s x ds
  | [], _ => rfl
  | ⟨_, a, _⟩ :: as, h => by
    simp only [hasFVarD, Bool.or_eq_false_iff] at h
    simp only [replTD, fmapD, ← fsub_eq, replT_new h.1, replTD_new h.2]
end

/-! ## 5. A variable becomes an index -/

theorem absVD_len (y : FVarId) (d : Nat) : ∀ ds : List (@FixDef LBTerm), (absVD y d ds).length = ds.length
  | [] => rfl
  | ⟨_, _, _⟩ :: ds => by simp [absVD, absVD_len y d ds]

mutual
theorem absV_spec {y : FVarId} : ∀ (b : LBTerm) (k : Nat), closedn k b = true → closedn (k + 1) (absV y k b) = true ∧
    hasFVar y (absV y k b) = false ∧ csubst (.fvar y) k (absV y k b) = b
  | .box, _, _ | .const _, _, _ | .prim _, _, _ => ⟨rfl, rfl, rfl⟩
  | .bvar n, k, h => by
    simp only [closedn, decide_eq_true_eq] at h
    refine ⟨by simp only [absV, closedn, decide_eq_true_eq]; omega, rfl, ?_⟩
    simp only [absV, csubst]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  | .fvar x, k, _ => by
    simp only [absV]
    split
    · rename_i e
      rw [(fv_beq_iff x y).mp e]
      exact ⟨by simp [closedn], rfl, by simp [csubst]⟩
    · rename_i e
      refine ⟨rfl, ?_, rfl⟩
      show (y == x) = false
      cases hb : (y == x)
      · rfl
      · rw [(fv_beq_iff y x).mp hb, (fv_beq_iff x x).mpr rfl] at e; exact absurd rfl e
  | .lambda na b, k, h => by
    obtain ⟨h1, h2, h3⟩ := absV_spec (y := y) b (k + 1) h
    exact ⟨h1, h2, congrArg (LBTerm.lambda na) h3⟩
  | .letIn na b b', k, h => by
    simp only [closedn, Bool.and_eq_true] at h
    obtain ⟨h1, h2, h3⟩ := absV_spec (y := y) b k h.1
    obtain ⟨g1, g2, g3⟩ := absV_spec (y := y) b' (k + 1) h.2
    exact ⟨by simp [absV, closedn, h1, g1], by simp [absV, hasFVar, h2, g2], by simp [absV, csubst, h3, g3]⟩
  | .app b b', k, h => by
    simp only [closedn, Bool.and_eq_true] at h
    obtain ⟨h1, h2, h3⟩ := absV_spec (y := y) b k h.1
    obtain ⟨g1, g2, g3⟩ := absV_spec (y := y) b' k h.2
    exact ⟨by simp [absV, closedn, h1, g1], by simp [absV, hasFVar, h2, g2], by simp [absV, csubst, h3, g3]⟩
  | .construct i n as, k, h => by
    obtain ⟨h1, h2, h3⟩ := absVL_spec (y := y) as k h
    exact ⟨h1, h2, congrArg (LBTerm.construct i n) h3⟩
  | .case ip c bs, k, h => by
    simp only [closedn, Bool.and_eq_true] at h
    obtain ⟨h1, h2, h3⟩ := absV_spec (y := y) c k h.1
    obtain ⟨g1, g2, g3⟩ := absVB_spec (y := y) bs k h.2
    exact ⟨by simp [absV, closedn, h1, g1], by simp [absV, hasFVar, h2, g2], by simp [absV, csubst, h3, g3]⟩
  | .proj p c, k, h => by
    obtain ⟨h1, h2, h3⟩ := absV_spec (y := y) c k h
    exact ⟨h1, h2, congrArg (LBTerm.proj p) h3⟩
  | .fix ds i, k, h => by
    obtain ⟨h1, h2, h3⟩ := absVD_spec (y := y) ds (k + ds.length) h
    refine ⟨?_, h2, ?_⟩
    · simp only [absV, closedn, absVD_len]
      rw [show k + 1 + ds.length = k + ds.length + 1 by omega]; exact h1
    · simp only [absV, csubst, absVD_len, h3]
theorem absVL_spec {y : FVarId} : ∀ (as : List LBTerm) (k : Nat), closednL k as = true → closednL (k + 1) (absVL y k as) = true ∧
    hasFVarL y (absVL y k as) = false ∧ csubstL (.fvar y) k (absVL y k as) = as
  | [], _, _ => ⟨rfl, rfl, rfl⟩
  | a :: as, k, h => by
    simp only [closednL, Bool.and_eq_true] at h
    obtain ⟨h1, h2, h3⟩ := absV_spec (y := y) a k h.1
    obtain ⟨g1, g2, g3⟩ := absVL_spec (y := y) as k h.2
    exact ⟨by simp [absVL, closednL, h1, g1], by simp [absVL, hasFVarL, h2, g2], by simp [absVL, csubstL, h3, g3]⟩
theorem absVB_spec {y : FVarId} : ∀ (as : List (List BinderName × LBTerm)) (k : Nat), closednB k as = true →
    closednB (k + 1) (absVB y k as) = true ∧ hasFVarB y (absVB y k as) = false ∧ csubstB (.fvar y) k (absVB y k as) = as
  | [], _, _ => ⟨rfl, rfl, rfl⟩
  | (ns, a) :: as, k, h => by
    simp only [closednB, Bool.and_eq_true] at h
    obtain ⟨h1, h2, h3⟩ := absV_spec (y := y) a (k + ns.length) h.1
    obtain ⟨g1, g2, g3⟩ := absVB_spec (y := y) as k h.2
    refine ⟨?_, by simp [absVB, hasFVarB, h2, g2], by simp [absVB, csubstB, h3, g3]⟩
    simp only [absVB, closednB, Bool.and_eq_true]
    exact ⟨by rw [show k + 1 + ns.length = k + ns.length + 1 by omega]; exact h1, g1⟩
theorem absVD_spec {y : FVarId} : ∀ (ds : List (@FixDef LBTerm)) (k : Nat), closednD k ds = true →
    closednD (k + 1) (absVD y k ds) = true ∧ hasFVarD y (absVD y k ds) = false ∧ csubstD (.fvar y) k (absVD y k ds) = ds
  | [], _, _ => ⟨rfl, rfl, rfl⟩
  | ⟨_, a, _⟩ :: as, k, h => by
    simp only [closednD, Bool.and_eq_true] at h
    obtain ⟨h1, h2, h3⟩ := absV_spec (y := y) a k h.1
    obtain ⟨g1, g2, g3⟩ := absVD_spec (y := y) as k h.2
    exact ⟨by simp [absVD, closednD, h1, g1], by simp [absVD, hasFVarD, h2, g2], by simp [absVD, csubstD, h3, g3]⟩
end

/-! ## 6. Head and arguments -/

theorem spine_mkApps : ∀ (t : LBTerm) (as : List LBTerm), mkApps (LcnfGen.spine t as).1 (LcnfGen.spine t as).2 = mkApps t as
  | .app f a, as => spine_mkApps f (a :: as)
  | .box, _ | .bvar _, _ | .fvar _, _ | .lambda .., _ | .letIn .., _ | .const _, _ | .construct .., _ | .case .., _ | .proj .., _
  | .fix .., _ | .prim _, _ => rfl

theorem spine_eq {t h : LBTerm} {as : List LBTerm} (e : LcnfGen.spine t [] = (h, as)) : t = mkApps h as := by
  have := spine_mkApps t []
  rw [e] at this; exact this.symm

/-! ## 7. Paths -/

/-- **The subterm at a path is at a strict position**, and `atPath` replaces it. `z` is any name that is not in the term. -/
theorem subAt_spec {z : FVarId} : ∀ {p : List Dir} {t s : LBTerm}, subAt p t = some s → hasFVar z t = false →
    ∃ E, StrictAt z E ∧ t = fsub ((z, s) :: []) E ∧ (∀ f, atPath p f t = (f s).map fun u => fsub ((z, u) :: []) E) ∧
      hasFVar z s = false ∧ (closedn 0 t = true → closedn 0 E = true ∧ closedn 1 (fsub ((z, .bvar 0) :: []) E) = true ∧
        csubst (.fvar z) 0 (fsub ((z, .bvar 0) :: []) E) = E)
  | [], t, s, h, hz => by
    simp only [subAt, Option.some.injEq] at h
    subst h
    refine ⟨.fvar z, .here, (fsub_here z t []).symm, fun f => ?_, hz, fun _ => ⟨rfl, ?_, ?_⟩⟩
    · simp only [atPath]
      cases f t with
      | none => rfl
      | some u => simp only [Option.map_some]; rw [fsub_here z u []]
    · rw [fsub_here]; rfl
    · rw [fsub_here]; simp [csubst]
  | .appL :: p, t, s, h, hz => by
    cases t <;> simp only [subAt, reduceCtorEq] at h
    rename_i u v
    simp only [hasFVar, Bool.or_eq_false_iff] at hz
    obtain ⟨E, h1, h2, h3, h4, h5⟩ := subAt_spec h hz.1
    refine ⟨.app E v, .appL h1 hz.2, by rw [fsub_app, fsub1_not hz.2, ← h2], fun f => ?_, h4, fun hc => ?_⟩
    · simp only [atPath, h3, Option.map_map]
      congr 1; funext w; simp only [Function.comp, fsub_app, fsub1_not hz.2]
    · simp only [closedn, Bool.and_eq_true] at hc
      obtain ⟨g1, g2, g3⟩ := h5 hc.1
      rw [fsub_app, fsub1_not hz.2]
      refine ⟨by simp [closedn, g1, hc.2], by simp [closedn, g2, TargetLift.closedn_mono v 0 1 hc.2 (by omega)], ?_⟩
      simp only [csubst, g3, TargetSubst.csubst_closedn _ v 0 0 hc.2 (Nat.le_refl _)]
  | .appR :: p, t, s, h, hz => by
    cases t <;> simp only [subAt, reduceCtorEq] at h
    rename_i u v
    simp only [hasFVar, Bool.or_eq_false_iff] at hz
    obtain ⟨E, h1, h2, h3, h4, h5⟩ := subAt_spec h hz.2
    refine ⟨.app u E, .appR hz.1 h1, by rw [fsub_app, fsub1_not hz.1, ← h2], fun f => ?_, h4, fun hc => ?_⟩
    · simp only [atPath, h3, Option.map_map]
      congr 1; funext w; simp only [Function.comp, fsub_app, fsub1_not hz.1]
    · simp only [closedn, Bool.and_eq_true] at hc
      obtain ⟨g1, g2, g3⟩ := h5 hc.2
      rw [fsub_app, fsub1_not hz.1]
      refine ⟨by simp [closedn, g1, hc.1], by simp [closedn, g2, TargetLift.closedn_mono u 0 1 hc.1 (by omega)], ?_⟩
      simp only [csubst, g3, TargetSubst.csubst_closedn _ u 0 0 hc.1 (Nat.le_refl _)]
  | .letB :: p, t, s, h, hz => by
    cases t <;> simp only [subAt, reduceCtorEq] at h
    rename_i na b c
    simp only [hasFVar, Bool.or_eq_false_iff] at hz
    obtain ⟨E, h1, h2, h3, h4, h5⟩ := subAt_spec h hz.1
    refine ⟨.letIn na E c, .letIn h1 hz.2, by rw [fsub_letIn, fsub1_not hz.2, ← h2], fun f => ?_, h4, fun hc => ?_⟩
    · simp only [atPath, h3, Option.map_map]
      congr 1; funext w; simp only [Function.comp, fsub_letIn, fsub1_not hz.2]
    · simp only [closedn, Bool.and_eq_true] at hc
      obtain ⟨g1, g2, g3⟩ := h5 hc.1
      rw [fsub_letIn, fsub1_not hz.2]
      refine ⟨by simp [closedn, g1, hc.2], by simp [closedn, g2, TargetLift.closedn_mono c 1 2 hc.2 (by omega)], ?_⟩
      simp only [csubst, g3, TargetSubst.csubst_closedn _ c 1 1 hc.2 (Nat.le_refl _)]
  | .scrut :: p, t, s, h, hz => by
    cases t <;> simp only [subAt, reduceCtorEq] at h
    rename_i ip d brs
    simp only [hasFVar, Bool.or_eq_false_iff] at hz
    obtain ⟨E, h1, h2, h3, h4, h5⟩ := subAt_spec h hz.1
    refine ⟨.case ip E brs, .case h1 hz.2, by rw [fsub_case, fsub1_notB hz.2, ← h2], fun f => ?_, h4, fun hc => ?_⟩
    · simp only [atPath, h3, Option.map_map]
      congr 1; funext w; simp only [Function.comp, fsub_case, fsub1_notB hz.2]
    · simp only [closedn, Bool.and_eq_true] at hc
      obtain ⟨g1, g2, g3⟩ := h5 hc.1
      have hb0 : closedn 0 (.case (default, 0) .box brs) = true := by simp [closedn, hc.2]
      have hb1 := TargetLift.closedn_mono _ 0 1 hb0 (by omega)
      have hb2 := TargetSubst.csubst_closedn (.fvar z) _ 0 0 hb0 (Nat.le_refl _)
      simp only [closedn, Bool.true_and] at hb1
      simp only [csubst, LBTerm.case.injEq, true_and] at hb2
      rw [fsub_case, fsub1_notB hz.2]
      refine ⟨by simp [closedn, g1, hc.2], by simp [closedn, g2, hb1], ?_⟩
      simp only [csubst, g3, hb2]
  | .proj :: p, t, s, h, hz => by
    cases t <;> simp only [subAt, reduceCtorEq] at h
    rename_i q d
    obtain ⟨E, h1, h2, h3, h4, h5⟩ := subAt_spec h (show hasFVar z d = false from hz)
    refine ⟨.proj q E, .proj h1, by rw [fsub_proj, ← h2], fun f => ?_, h4, fun hc => ?_⟩
    · simp only [atPath, h3, Option.map_map]
      congr 1
    · obtain ⟨g1, g2, g3⟩ := h5 hc
      rw [fsub_proj]
      exact ⟨g1, g2, by simp only [csubst, g3]⟩

theorem atPath_sub {f : LBTerm → Option LBTerm} : ∀ {p : List Dir} {t t' : LBTerm}, atPath p f t = some t' → ∃ s, subAt p t = some s
  | [], t, _, _ => ⟨t, rfl⟩
  | .appL :: p, t, t', h | .appR :: p, t, t', h | .letB :: p, t, t', h | .scrut :: p, t, t', h | .proj :: p, t, t', h => by
    cases t <;> simp only [atPath, reduceCtorEq, Option.map_eq_some_iff] at h
    obtain ⟨u, hu, -⟩ := h
    exact atPath_sub (p := p) hu

end LcnfGen
