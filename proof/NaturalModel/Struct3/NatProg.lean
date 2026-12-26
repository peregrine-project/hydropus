import NaturalModel.Struct3.NatRec
import NaturalModel.Struct3.MetaStruct
import NaturalModel.LBEvalFuel.MachineSound

open Metalean.OldSet

/-!
# Closedness of iterated λ□ applications

`closedn_mkApps'`: `mkApps f as` is closed at `k` if `f` and every argument in `as` are.
-/

namespace NaturalModel.Struct3.NatI

open Metalean Metalean.StructSemantics EraseProof
open EraseProof.Test.NVL (nSig nBlock nBlock_wf mN mZ mS indN_typed mN_typed mZ_typed mS_typed)
open NaturalModel.SetModel.Real (RParams ErParams Final Ev)

universe u

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)

theorem closedn_mkApps' {k : Nat} : ∀ {f : LBTerm} {as : List LBTerm},
    closedn k f = true → (∀ a ∈ as, closedn k a = true) → closedn k (mkApps f as) = true
  | _, [], hf, _ => hf
  | f, a :: as, hf, ha => by
    rw [mkApps]
    refine closedn_mkApps' ?_ (fun b hb => ha b (List.mem_cons_of_mem _ hb))
    simp only [closedn, Bool.and_eq_true]
    exact ⟨hf, ha a List.mem_cons_self⟩

theorem hcN : EpN.Closed where
  cst _ := rfl
  ctor _ _ _ k args h := closedn_mkApps' rfl h
  recr _ _ k ms m hms hm := closedn_mkApps' (TargetLift.closedn_mono _ 0 _ rfl (Nat.zero_le _))
    (fun a ha => by
      rcases List.mem_append.mp ha with h | h
      · exact hms a h
      · rw [List.mem_singleton] at h; exact h ▸ hm)

/-- The constructors and the recursor of `Nat`. -/
def AN : Allow ζN := ⟨fun _ => False, fun _ => True, fun _ => True, fun _ => False⟩

theorem OCNat : OpenCases EN (HN hm hi) (SN hm hi) EpN (canonPf EN) AN where
  const ht _ := oc_const_none wfN (HSN hm hi) (canonPf_ok wfN) (fun _ h => h) ht
  delta ht ihv := oc_delta_none wfN (HSN hm hi) (canonPf_ok wfN) (fun _ h => h) ht ihv
  quotMk hα hr ha _ _ :=
    oc_quotMk_none wfN (HSN hm hi) (canonPf_ok wfN) (fun _ h => h) (Defeq.quotMkDF hα hr ha)
  quotLift hα hr hβ hf hh ha _ _ _ :=
    oc_quotLift_none wfN (HSN hm hi) (canonPf_ok wfN) (fun _ h => h)
      (Defeq.quotLiftDF hα hr hβ hf hh ha)
  ctor := by
    intro n Γ ι η s c ls ps₁ ps₂ fds₁ fds₂ recFds₁ recFds₂ _ _ hd _ _ ihrec _ _ _
    cases η with
    | here =>
      intro hΓ
      obtain rfl : s = 0 := Subsingleton.elim _ _
      obtain rfl : ls = Fin.elim0 := funext fun i => i.elim0
      obtain rfl : ps₁ = Fin.elim0 := funext fun i => i.elim0
      obtain rfl : ps₂ = Fin.elim0 := funext fun i => i.elim0
      have hT : ∀ f, (((EN.get ηN).block.ctors 0 c).recursive f).instantiatedType ηN Fin.elim0
          Fin.elim0 (Fin.append Fin.elim0 fds₁) = mN ηN := by
        intro f; rw [hnN]; fin_cases c
        · exact f.elim0
        · fin_cases f
          simp! [RecField.instantiatedType, RecField.instantiatedIndices,
            RecField.instantiatedTelescope, Ctx.pi, mN]
      have hI : (Expr.ind ηN 0 Fin.elim0 Fin.elim0
          (((EN.get ηN).block.ctors 0 c).targetIndex Fin.elim0 Fin.elim0 fds₁) : Expr ζN 0 n) =
          mN ηN := by
        unfold mN; congr 1; funext i; exact i.elim0
      refine ⟨fun hu => ?_, fun hu => ?_⟩ <;> rw [Uses] at hu <;>
        rcases hu with hp | ⟨-, -, hur⟩
      · exact real_pf wfN (HSN hm hi) (canonPf_ok wfN) hΓ hd.left hp
      · rw [hI]
        refine real_ctorN hm hi hΓ ?_ (fun f => ?_)
        · rw [← hI]; exact hd.left
        · have h := (ihrec f hΓ).1 (hur f); rw [hT f] at h; exact h
      · exact real_pf wfN (HSN hm hi) (canonPf_ok wfN) hΓ hd.right hp
      · rw [hI]
        refine real_ctorN hm hi hΓ ?_ (fun f => ?_)
        · rw [← hI]; exact hd.right
        · have h := (ihrec f hΓ).2 (hur f); rw [hT f] at h; exact h
    | there η => exact nomatch η
  recr := by
    intro n Γ ι η s ls l ps₁ ps₂ ms₁ ms₂ mins₁ mins₂ is₁ is₂ maj₁ maj₂ hal hps hms hmins his hmaj
      hres _ _ ihmins _ ihmaj
    have hd := Defeq.recrDF hal hps hms hmins his hmaj hres
    cases η with
    | here =>
      intro hΓ
      refine ⟨fun hu => ?_, fun hu => ?_⟩ <;> rw [Uses] at hu <;>
        rcases hu with hp | ⟨-, humins, humaj⟩
      · exact real_pf wfN (HSN hm hi) (canonPf_ok wfN) hΓ hd.left hp
      · exact real_recrN hm hi hΓ (fun s => (hms s).left) hmaj.left hres.left hd.left
          (fun s c => (hmins s c).left) hmaj.left (fun s c => (ihmins s c hΓ).1 (humins s c))
          ((ihmaj hΓ).1 humaj)
      · exact real_pf wfN (HSN hm hi) (canonPf_ok wfN) hΓ hd.right hp
      · exact real_recrN hm hi hΓ (fun s => (hms s).left) hmaj.left hres.left hd.symm
          (fun s c => (hmins s c).symm) hmaj.symm (fun s c => (ihmins s c hΓ).2 (humins s c))
          ((ihmaj hΓ).2 humaj)
    | there η => exact nomatch η

/-! ## The program -/

open EraseProof.Test.NVL (motN motN_typed recAllowedN)
open EraseProof.Test.NV1 (typed_of_eq var_of_get)

/-- `fun _ : Nat => Nat`. -/
def mvNN {n : Nat} : Expr ζN 0 n := .lam (mN ηN) (mN ηN)
/-- `fun n (ih : Nat) => Nat.succ ih`. -/
def sucN : Expr ζN 0 0 := .lam (mN ηN) (.lam (mN ηN) (mS ηN #1))
/-- The literal `2`. -/
def twoN {n : Nat} : Expr ζN 0 n := mS ηN (mS ηN (mZ ηN))
/-- The minor premises. -/
def minsQ : (t : Fin 1) → Fin (nSig.nctors t) → Expr ζN 0 0 :=
  fun _ c => if c.val = 0 then mZ ηN else sucN

/-- `Nat.rec (motive := fun _ => Nat) Nat.zero (fun _ ih => Nat.succ ih) 2`. -/
def tNat : Expr ζN 0 0 :=
  .recr ηN 0 Fin.elim0 (.succ .zero) Fin.elim0 (fun _ => mvNN) minsQ Fin.elim0 twoN

section Input
variable {n : Nat} {Γ : Ctx ζN 0 0 n}

theorem mN_inst (a : Expr ζN 0 n) : (mN ηN : Expr ζN 0 (n + 1)).inst a = mN ηN := by
  unfold mN; simp only [Expr.inst, Expr.subst]; congr 1 <;> funext i <;> exact i.elim0

theorem mvNN_beta {a : Expr ζN 0 n} (ha : EN[Γ] ⊢ a : mN ηN) :
    EN[Γ] ⊢ .app mvNN a ≡ mN ηN : .sort (.succ .zero) := by
  have h := Defeq.beta (t := mN ηN) (e' := mN ηN) (t' := .sort (.succ .zero)) (mN_typed hnN)
    .sortDF (mN_typed hnN) ha .sortDF (by rw [mN_inst]; exact mN_typed hnN)
  rw [mN_inst] at h
  exact h

theorem mvNN_typed : EN[Γ] ⊢ mvNN : motN ηN (.succ .zero) :=
  .lamDF (mN_typed hnN) .sortDF .sortDF (mN_typed hnN) (mN_typed hnN)

theorem twoN_typed : EN[Γ] ⊢ twoN : mN ηN := mS_typed hnN (mS_typed hnN (mZ_typed hnN))

end Input

theorem minTyN_defeq :
    EN[.nil] ⊢ .forallE (mN ηN) (.forallE (.app mvNN #0) (.app mvNN (mS ηN #0))) ≡
      .forallE (mN ηN) (.forallE (mN ηN) (mN ηN)) :
      .sort (.imax (.succ .zero) (.imax (.succ .zero) (.succ .zero))) := by
  have h1 : EN[(#t[mN ηN] : Ctx ζN 0 0 1)] ⊢ ok := .snoc .nil ⟨_, mN_typed hnN⟩
  have hv : EN[(#t[mN ηN] : Ctx ζN 0 0 1)] ⊢ #0 : mN ηN := var_of_get h1 ⟨0, by decide⟩ (by rsimp)
  have hβ0 := mvNN_beta hv
  have h2 : EN[(#t[mN ηN, .app mvNN #0] : Ctx ζN 0 0 2)] ⊢ ok := .snoc h1 ⟨_, hβ0.left⟩
  have h2' : EN[(#t[mN ηN, mN ηN] : Ctx ζN 0 0 2)] ⊢ ok := .snoc h1 ⟨_, mN_typed hnN⟩
  have hβ1 : EN[(#t[mN ηN, .app mvNN #0] : Ctx ζN 0 0 2)] ⊢ .app mvNN (mS ηN #0) ≡ mN ηN :
      .sort (.succ .zero) :=
    mvNN_beta (mS_typed hnN (var_of_get h2 ⟨0, by decide⟩ (by rsimp)))
  have hβ2 : EN[(#t[mN ηN, mN ηN] : Ctx ζN 0 0 2)] ⊢ .app mvNN (mS ηN #0) ≡ mN ηN :
      .sort (.succ .zero) :=
    mvNN_beta (mS_typed hnN (var_of_get h2' ⟨0, by decide⟩ (by rsimp)))
  have hin : EN[(#t[mN ηN] : Ctx ζN 0 0 1)] ⊢ .forallE (.app mvNN #0) (.app mvNN (mS ηN #0)) ≡
      .forallE (mN ηN) (mN ηN) : .sort (.imax (.succ .zero) (.succ .zero)) :=
    .forallEDF hβ0 hβ1 hβ2
  exact .forallEDF (mN_typed hnN) hin hin

theorem sucN_typed : EN[.nil] ⊢ sucN : .forallE (mN ηN) (.forallE (mN ηN) (mN ηN)) := by
  have h1 : EN[(#t[mN ηN] : Ctx ζN 0 0 1)] ⊢ ok := .snoc .nil ⟨_, mN_typed hnN⟩
  have h2 : EN[(#t[mN ηN, mN ηN] : Ctx ζN 0 0 2)] ⊢ ok := .snoc h1 ⟨_, mN_typed hnN⟩
  have hv : EN[(#t[mN ηN, mN ηN] : Ctx ζN 0 0 2)] ⊢ #1 : mN ηN :=
    var_of_get h2 ⟨1, by decide⟩ (by rsimp)
  have hin : EN[(#t[mN ηN] : Ctx ζN 0 0 1)] ⊢ .lam (mN ηN) (mS ηN #1) : .forallE (mN ηN) (mN ηN) :=
    .lamDF (mN_typed hnN) (mN_typed hnN) (mN_typed hnN) (mS_typed hnN hv) (mS_typed hnN hv)
  exact .lamDF (mN_typed hnN) (.forallEDF (mN_typed hnN) (mN_typed hnN) (mN_typed hnN))
    (.forallEDF (mN_typed hnN) (mN_typed hnN) (mN_typed hnN)) hin hin

theorem tNat_typed : EN[.nil] ⊢ tNat : mN ηN := by
  have h := Defeq.recrDF (E := EN) (Γ := .nil) (η := ηN) (s := 0) (ls := Fin.elim0)
    (l := .succ .zero) (ps₁ := Fin.elim0) (ps₂ := Fin.elim0) (ms₁ := fun _ => mvNN)
    (ms₂ := fun _ => mvNN) (mins₁ := minsQ) (mins₂ := minsQ) (is₁ := Fin.elim0) (is₂ := Fin.elim0)
    (maj₁ := twoN) (maj₂ := twoN) (recAllowedN hnN) (fun p => Fin.elim0 p) ?_ ?_
    (fun i => Fin.elim0 i) twoN_typed ?_
  · have h' := typed_of_eq h (T' := .app mvNN twoN) (by rsimp)
    exact .defeqDF (mvNN_beta twoN_typed) h'
  · intro s; fin_cases s; rw [hnN]; exact typed_of_eq mvNN_typed (by rsimp [motN])
  · intro s c; fin_cases s; fin_cases c <;> rw [hnN]
    · exact typed_of_eq (.defeqDF (mvNN_beta (mZ_typed hnN)).symm (mZ_typed hnN))
        (by rsimp [mvNN, minsQ])
    · exact typed_of_eq (.defeqDF minTyN_defeq.symm sucN_typed) (by rsimp [mvNN, minsQ])
  · exact .appDF (mN_typed hnN) .sortDF mvNN_typed twoN_typed .sortDF

/-! ## Uses, erasure, run -/

theorem uses_tNat : Uses (canonPf EN) AN Ctx.nil tNat := by
  unfold tNat
  rw [Uses]
  refine Or.inr ⟨trivial, fun s c => ?_, ?_⟩
  · fin_cases s; fin_cases c
    · show Uses _ _ _ (mZ ηN); unfold mZ; rw [Uses]
      exact Or.inr ⟨trivial, fun f => f.elim0, fun f => f.elim0⟩
    · show Uses _ _ _ sucN; unfold sucN
      rw [Uses]; refine Or.inr ?_
      rw [Uses]; refine Or.inr ?_
      unfold mS; rw [Uses]
      refine Or.inr ⟨trivial, fun f => f.elim0, fun f => ?_⟩
      fin_cases f
      show Uses _ _ _ (Expr.var _); rw [Uses]; trivial
  · unfold twoN mS; rw [Uses]
    refine Or.inr ⟨trivial, fun f => f.elim0, fun f => ?_⟩
    fin_cases f
    show Uses _ _ _ (Expr.ctor ηN 0 1 _ _ _ _); rw [Uses]
    refine Or.inr ⟨trivial, fun f => f.elim0, fun f => ?_⟩
    fin_cases f
    show Uses _ _ _ (mZ ηN); unfold mZ; rw [Uses]
    exact Or.inr ⟨trivial, fun f => f.elim0, fun f => f.elim0⟩

theorem pfN_false {n : Nat} {Γ : Ctx ζN 0 0 n} {e T : Expr ζN 0 n} {l : Level 0}
    (hΓ : EN[Γ] ⊢ ok) (he : EN[Γ] ⊢ e : T) (hT : EN[Γ] ⊢ T : .sort l) (hl : l.eval ν0 ≠ 0) :
    canonPf EN Γ e = false := by
  simpa using ((canonPf_ok wfN) _ _ _ _ hΓ he hT).not.2 hl

theorem erS_ctorN0 {n : Nat} {Γ : Ctx ζN 0 0 n} (hΓ : EN[Γ] ⊢ ok) :
    erS EpN (canonPf EN) Γ (mZ ηN) = .construct iidN 0 List.nil := by
  have h := pfN_false hΓ (mZ_typed hnN) (mN_typed hnN) (by simp)
  unfold mZ at h ⊢
  rw [erS, boxIf_of_not h]
  rfl

theorem erS_ctorN1 {n : Nat} {Γ : Ctx ζN 0 0 n} (hΓ : EN[Γ] ⊢ ok) {a : Expr ζN 0 n}
    (ha : EN[Γ] ⊢ a : mN ηN) :
    erS EpN (canonPf EN) Γ (mS ηN a) = .app (.construct iidN 1 List.nil) (erS EpN (canonPf EN) Γ a) := by
  have h := pfN_false hΓ (mS_typed hnN ha) (mN_typed hnN) (by simp)
  unfold mS at h ⊢
  rw [erS, boxIf_of_not h]
  rfl

theorem erS_tNat : erS EpN (canonPf EN) .nil tNat =
    .app (.app (.app recHN (.construct iidN 0 List.nil))
      (.lambda .anon (.lambda .anon (.app (.construct iidN 1 List.nil) (.bvar 0)))))
      (.app (.construct iidN 1 List.nil) (.app (.construct iidN 1 List.nil)
        (.construct iidN 0 List.nil))) := by
  have hΓ0 : EN[(Ctx.nil : Ctx ζN 0 0 0)] ⊢ ok := .nil
  have h0 := pfN_false hΓ0 tNat_typed (mN_typed hnN) (by simp)
  unfold tNat at h0 ⊢
  rw [erS, boxIf_of_not h0]
  have h1 : EN[(#t[mN ηN] : Ctx ζN 0 0 1)] ⊢ ok := .snoc .nil ⟨_, mN_typed hnN⟩
  have h2 : EN[(#t[mN ηN, mN ηN] : Ctx ζN 0 0 2)] ⊢ ok := .snoc h1 ⟨_, mN_typed hnN⟩
  have hv : EN[(#t[mN ηN, mN ηN] : Ctx ζN 0 0 2)] ⊢ #1 : mN ηN :=
    var_of_get h2 ⟨1, by decide⟩ (by rsimp)
  have hPi : EN[(Ctx.nil : Ctx ζN 0 0 0)] ⊢ .forallE (mN ηN) (.forallE (mN ηN) (mN ηN)) :
      .sort (.imax (.succ .zero) (.imax (.succ .zero) (.succ .zero))) :=
    .forallEDF (mN_typed hnN) (.forallEDF (mN_typed hnN) (mN_typed hnN) (mN_typed hnN))
      (.forallEDF (mN_typed hnN) (mN_typed hnN) (mN_typed hnN))
  have hs0 := pfN_false hΓ0 sucN_typed hPi (by simp [Level.eval_imax, Nat.imax])
  have hin : EN[(#t[mN ηN] : Ctx ζN 0 0 1)] ⊢ .lam (mN ηN) (mS ηN #1) : .forallE (mN ηN) (mN ηN) :=
    .lamDF (mN_typed hnN) (mN_typed hnN) (mN_typed hnN) (mS_typed hnN hv) (mS_typed hnN hv)
  have hs1 := pfN_false h1 hin (.forallEDF (mN_typed hnN) (mN_typed hnN) (mN_typed hnN))
    (by simp [Level.eval_imax, Nat.imax])
  have hv0 := pfN_false h2 hv (mN_typed hnN) (by simp)
  have hsuc : erS EpN (canonPf EN) Ctx.nil sucN =
      .lambda .anon (.lambda .anon (.app (.construct iidN 1 List.nil) (.bvar 0))) := by
    unfold sucN at hs0 ⊢
    rw [erS_lam, boxIf_of_not hs0, erS_lam, boxIf_of_not hs1, erS_ctorN1 h2 hv, erS_var,
      boxIf_of_not hv0]
    rfl
  simp only [List.ofFn_succ, List.ofFn_zero, List.flatten_cons, List.flatten_nil, List.append_nil,
    Fin.succ_zero_eq_one]
  show mkApps recHN (erS EpN (canonPf EN) Ctx.nil (mZ ηN) :: erS EpN (canonPf EN) Ctx.nil sucN ::
    erS EpN (canonPf EN) Ctx.nil twoN :: List.nil) = _
  rw [erS_ctorN0 hΓ0, hsuc]
  unfold twoN
  rw [erS_ctorN1 hΓ0 (mS_typed hnN (mZ_typed hnN)), erS_ctorN1 hΓ0 (mZ_typed hnN), erS_ctorN0 hΓ0]
  rfl

/-- The λ□ value of `2`. -/
abbrev v2 : LBTerm :=
  .app (.construct iidN 1 List.nil) (.app (.construct iidN 1 List.nil) (.construct iidN 0 List.nil))

/-- The erasure of the program evaluates to `2` (checked by the kernel). -/
theorem tNat_eval : Ev ρN (erS EpN (canonPf EN) .nil tNat) v2 := by
  rw [erS_tNat]
  exact NaturalModel.LBEvalFuel.lbEvalEnv_sound (n := 1000) rfl

/-- **First-order realizers of `Nat` at `2`**: a value of `Nat` realised by `v2` is `⟦2⟧`. -/
theorem hfo_two (o : (MN hm hi).Obj)
    (ho : (SN hm hi).RelO ((MN hm hi).decode
      (den EN (MN hm hi) (HN hm hi) ν0 Ctx.nil (mN ηN) Fin.elim0)) o v2) :
    o = den EN (MN hm hi) (HN hm hi) ν0 Ctx.nil twoN Fin.elim0 := by
  have hΓ0 : EN[(Ctx.nil : Ctx ζN 0 0 0)] ⊢ ok := .nil
  unfold mN at ho
  rw [decode_indN hm hi] at ho
  obtain ⟨y, hy, hr⟩ := ho
  have hw := real_tree hm hi (hs_all hm hi _ _ _) (hs_all hm hi _ _ _)
    ((SmN hm hi).codeEquiv (hs_all hm hi _ _ _) y) (w := v2)
    (by rw [Equiv.symm_apply_apply]; exact (SN hm hi).relO_enc.2 hr)
  have hty1 : EN[(Ctx.nil : Ctx ζN 0 0 0)] ⊢ (.ctor ηN 0 1 Fin.elim0 Fin.elim0 Fin.elim0
      ![mS ηN (mZ ηN)] : Expr ζN 0 0) : mN ηN := twoN_typed
  have hty2 : EN[(Ctx.nil : Ctx ζN 0 0 0)] ⊢ (.ctor ηN 0 1 Fin.elim0 Fin.elim0 Fin.elim0
      ![mZ ηN] : Expr ζN 0 0) : mN ηN := mS_typed hnN (mZ_typed hnN)
  obtain ⟨xi1, hs1, t1, ht1, -, hrec1, -⟩ := ctor_valueN hm hi hΓ0 hty1 (γ := Fin.elim0) trivial
  obtain ⟨xi1', hs1', t1c, hv1, henc1⟩ := hrec1 0
  obtain ⟨xi2, hs2, t2, ht2, -, hrec2, -⟩ := ctor_valueN hm hi hΓ0 hty2 (γ := Fin.elim0) trivial
  obtain ⟨xi2', hs2', t2c, hv2, henc2⟩ := hrec2 0
  obtain ⟨xi3, hs3, t3, ht3, h03, -, -⟩ := ctor_valueN hm hi hΓ0 (mZ_typed hnN) (γ := Fin.elim0)
    trivial
  -- the zero tree
  have e2c : encN hm hi t2c = encN hm hi t3 := by
    have h : den EN (MN hm hi) (HN hm hi) ν0 Ctx.nil (mZ ηN) Fin.elim0 = _ := hv2
    unfold mZ at h
    exact encN_of_enc2 hm hi (funext fun i => i.elim0) (funext fun i => i.elim0)
      (args_eq hm hi Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0 _ _).2.2 hs2' hs3 t2c t3
      (h.symm.trans ht3)
  have e1c : encN hm hi t1c = encN hm hi t2 := by
    have h : den EN (MN hm hi) (HN hm hi) ν0 Ctx.nil (mS ηN (mZ ηN)) Fin.elim0 = _ := hv1
    unfold mS at h
    exact encN_of_enc2 hm hi (funext fun i => i.elim0) (funext fun i => i.elim0)
      (args_eq hm hi Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0 _ _).2.2 hs1' hs2 t1c t2
      (h.symm.trans ht2)
  have e1 : encN hm hi t1 = encN hm hi ((SmN hm hi).codeEquiv (hs_all hm hi _ _ _) y) := by
    rw [henc1, e1c, henc2, e2c, h03 rfl, ← hw]
  have hden : den EN (MN hm hi) (HN hm hi) ν0 Ctx.nil twoN Fin.elim0 = _ := ht1
  rw [hden, enc_of_encN2 hm hi (funext fun i => i.elim0) (funext fun i => i.elim0)
    (args_eq hm hi Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0 _ _).2.2 hs1 (hs_all hm hi _ _ _) t1 _ e1,
    Equiv.symm_apply_apply, hy]

/-- **The canonical recursor of `Nat`, non-vacuity**: from the run of the erasure,
`⟦Nat.rec (motive := fun _ => Nat) Nat.zero (fun _ ih => Nat.succ ih) 2⟧ = ⟦2⟧`. The tower is
the only hypothesis. -/
theorem vdecide_nat :
    den EN (MN hm hi) (HN hm hi) ν0 Ctx.nil tNat Fin.elim0 =
      den EN (MN hm hi) (HN hm hi) ν0 Ctx.nil twoN Fin.elim0 :=
  vdecide_struct wfN (HSN hm hi) (canonPf_ok wfN) hcN (OCNat hm hi) tNat_typed uses_tNat
    (hfo_two hm hi) tNat_eval

/-! ## Adequacy for `Nat` -/

/-- The numeral `k` in Metalean. -/
def litN : ℕ → Expr ζN 0 0
  | 0 => mZ ηN
  | k + 1 => mS ηN (litN k)

/-- The numeral `k` in λ□. -/
def litV : ℕ → LBTerm
  | 0 => .construct iidN 0 List.nil
  | k + 1 => .app (.construct iidN 1 List.nil) (litV k)

theorem litN_typed : ∀ k, EN[.nil] ⊢ litN k : mN ηN
  | 0 => mZ_typed hnN
  | k + 1 => mS_typed hnN (litN_typed k)

/-- The encoding of a tree is a numeral. -/
theorem encN_lit {us : Fin 0 → ℕ} {pv : Fin 0 → (MN hm hi).Obj} :
    ∀ {x : IdxSet (MN hm hi) nSig} (t : TreeN hm hi us pv x), ∃ k, encN hm hi t = litV k
  | _, .sup x ⟨⟨0, hc⟩, fv, hfv⟩ ch => ⟨0, by erw [encN_zero hm hi _ _ rfl]; rfl⟩
  | _, .sup x ⟨⟨1, hc⟩, fv, hfv⟩ ch => by
    obtain ⟨b⟩ := pos_nonempty hm hi (a := ⟨⟨1, hc⟩, fv, hfv⟩) rfl
    obtain ⟨k, hk⟩ := encN_lit (ch b)
    exact ⟨k + 1, by erw [encN_succ hm hi _ _ b, hk]; rfl⟩

/-- The value of the numeral `k` is a tree encoded by the λ□ numeral `k`. -/
theorem lit_tree : ∀ k, ∃ (xi : IdxSet (MN hm hi) nSig)
    (hs : (SmN hm hi).Small 0 (TreeN hm hi (fun i => ((Fin.elim0 : Fin 0 → Level 0) i).eval ν0)
      (fun p => den EN (MN hm hi) (HN hm hi) ν0 Ctx.nil ((Fin.elim0 : Fin 0 → Expr ζN 0 0) p)
        Fin.elim0) xi)) (t : TreeN hm hi _ _ xi),
    den EN (MN hm hi) (HN hm hi) ν0 Ctx.nil (litN k) Fin.elim0 =
      (MN hm hi).enc ⟨1, (SmN hm hi).code hs⟩ (((SmN hm hi).codeEquiv hs).symm t) ∧
    encN hm hi t = litV k
  | 0 => by
    obtain ⟨xi, hs, t, ht, h0, -, -⟩ := ctor_valueN hm hi .nil (mZ_typed hnN) (γ := Fin.elim0) trivial
    exact ⟨xi, hs, t, ht, h0 rfl⟩
  | k + 1 => by
    have hty : EN[(Ctx.nil : Ctx ζN 0 0 0)] ⊢ (.ctor ηN 0 1 Fin.elim0 Fin.elim0 Fin.elim0
        ![litN k] : Expr ζN 0 0) : mN ηN := litN_typed (k + 1)
    obtain ⟨xi, hs, t, ht, -, hrec, -⟩ := ctor_valueN hm hi .nil hty (γ := Fin.elim0) trivial
    obtain ⟨xi', hs', tc, hv, henc⟩ := hrec 0
    obtain ⟨xk, hsk, tk, htk, hek⟩ := lit_tree k
    have hv' : den EN (MN hm hi) (HN hm hi) ν0 Ctx.nil (litN k) Fin.elim0 = _ := hv
    have e := encN_of_enc2 hm hi (funext fun i => i.elim0) (funext fun i => i.elim0)
      (args_eq hm hi Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0 _ _).2.2 hs' hsk tc tk
      (hv'.symm.trans htk)
    exact ⟨xi, hs, t, ht, by rw [henc, e, hek]; rfl⟩

/-- **First-order realizers of `Nat`**: a value of `Nat` realised by the λ□ numeral `k` is
`⟦k⟧`. -/
theorem hfo_lit (k : ℕ) (o : (MN hm hi).Obj)
    (ho : (SN hm hi).RelO ((MN hm hi).decode
      (den EN (MN hm hi) (HN hm hi) ν0 Ctx.nil (mN ηN) Fin.elim0)) o (litV k)) :
    o = den EN (MN hm hi) (HN hm hi) ν0 Ctx.nil (litN k) Fin.elim0 := by
  unfold mN at ho
  rw [decode_indN hm hi] at ho
  obtain ⟨y, hy, hr⟩ := ho
  have hw := real_tree hm hi (hs_all hm hi _ _ _) (hs_all hm hi _ _ _)
    ((SmN hm hi).codeEquiv (hs_all hm hi _ _ _) y) (w := litV k)
    (by rw [Equiv.symm_apply_apply]; exact (SN hm hi).relO_enc.2 hr)
  obtain ⟨xi, hs, t, ht, he⟩ := lit_tree hm hi k
  rw [ht, enc_of_encN2 hm hi (funext fun i => i.elim0) (funext fun i => i.elim0)
    (args_eq hm hi Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0 _ _).2.2 hs (hs_all hm hi _ _ _) t _
    (he.trans hw), Equiv.symm_apply_apply, hy]

/-- **Adequacy for `Nat`**: a closed term of type `Nat` whose kept nodes are constructors and
recursors of `Nat` has an erasure that evaluates, its results are λ□ numerals, and the numeral
denotes the value of the term. The tower is the only hypothesis. -/
theorem nat_adequacy {t : Expr ζN 0 0} (hty : EN[.nil] ⊢ t : mN ηN)
    (hu : Uses (canonPf EN) AN Ctx.nil t) :
    (∃ w, Ev ρN (erS EpN (canonPf EN) Ctx.nil t) w) ∧
      ∀ w, Ev ρN (erS EpN (canonPf EN) Ctx.nil t) w → ∃ k, w = litV k ∧
        den EN (MN hm hi) (HN hm hi) ν0 Ctx.nil t Fin.elim0 =
          den EN (MN hm hi) (HN hm hi) ν0 Ctx.nil (litN k) Fin.elim0 := by
  have C := ((real_fundamental wfN (HSN hm hi) (canonPf_ok wfN) hcN (OCNat hm hi) hty) .nil).1 hu
    Fin.elim0 List.nil rfl
  refine ⟨C.1, fun w hw => ?_⟩
  obtain ⟨-, hr⟩ := C.2 w hw
  have hr' := hr
  unfold mN at hr'
  rw [decode_indN hm hi] at hr'
  obtain ⟨y, hy, hry⟩ := hr'
  have hwt := real_tree hm hi (hs_all hm hi _ _ _) (hs_all hm hi _ _ _)
    ((SmN hm hi).codeEquiv (hs_all hm hi _ _ _) y) (w := w)
    (by rw [Equiv.symm_apply_apply]; exact (SN hm hi).relO_enc.2 hry)
  obtain ⟨k, hk⟩ := encN_lit hm hi ((SmN hm hi).codeEquiv (hs_all hm hi _ _ _) y)
  refine ⟨k, hwt.trans hk, hfo_lit hm hi k _ ?_⟩
  rw [← hwt.trans hk]
  exact hr

end NaturalModel.Struct3.NatI
