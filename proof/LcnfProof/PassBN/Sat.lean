import LcnfProof.PassBN.Strict

/-!
# Syntactic conditions for the λ□ → λ□env step with realised axioms

`satT t`: every realised axiom (`natOpOf c ≠ none`) of `t` is applied to at least as many arguments
as its arity (`satS k` is the condition on the head of an application spine, with the `k` arguments
that follow it); a `λ` with the binder `limbs` whose body is an application of `bvar 0` to `primInt`s and
indices (`nearSpine`) has `primInt`s only (`limbsOK`), so that substitution does not turn it into
an encoding. `SatV`: the λ□env values whose closures have `satT` bodies.
-/

open Lean EraseProof LcnfProof.LBEnv AsmNat

namespace LcnfProof.PassB.N

/-- `bvar 0 a₁ … aₖ` with each `aᵢ` a `primInt` or an index other than `0`. -/
def nearSpine : LBTerm → Bool
  | .bvar 0 => true
  | .app f (.prim _) => nearSpine f
  | .app f (.bvar (_ + 1)) => nearSpine f
  | _ => false

/-- The binder `limbs` binds only limb spines among the near-spines. -/
def limbsOK : BinderName → LBTerm → Bool
  | .named s, b => s != "limbs" || !nearSpine b || (spine b).isSome
  | .anon, _ => true

/-- The arity of a realised axiom (`0` otherwise). -/
def axAr (c : Kername) : Nat :=
  match natOpOf c with
  | some op => op.ar
  | none => 0

/-- Every operation of the table takes at least one argument. -/
theorem natOps_pos : (natOps.all fun op => decide (0 < op.ar)) = true := by decide +kernel

theorem natOpOf_pos {c : Kername} {op : NatOp} (h : natOpOf c = some op) : 0 < op.ar := by
  simpa using List.all_eq_true.mp natOps_pos op (List.mem_of_find?_eq_some h)

theorem axAr_pos {c : Kername} {op : NatOp} (h : natOpOf c = some op) : 0 < axAr c := by
  simpa [axAr, h] using natOpOf_pos h

mutual
/-- Realised axioms only saturated; `limbsOK` at every `λ`. -/
def satT : LBTerm → Bool
  | .box | .bvar _ | .fvar _ | .prim _ => true
  | .const c => (natOpOf c).isNone
  | .lambda na b => limbsOK na b && satT b
  | .letIn _ b b' => satT b && satT b'
  | .app f a => satS 1 f && satT a
  | .construct _ _ args => satL args
  | .case _ d brs => satT d && satB brs
  | .proj _ d => satT d
  | .fix defs _ => satD defs
/-- `satT` at a position with `k` further arguments: a realised axiom of arity at most `k` is
allowed there. -/
def satS : Nat → LBTerm → Bool
  | _, .box | _, .bvar _ | _, .fvar _ | _, .prim _ => true
  | k, .const c => decide (axAr c ≤ k)
  | _, .lambda na b => limbsOK na b && satT b
  | _, .letIn _ b b' => satT b && satT b'
  | k, .app f a => satS (k + 1) f && satT a
  | _, .construct _ _ args => satL args
  | _, .case _ d brs => satT d && satB brs
  | _, .proj _ d => satT d
  | _, .fix defs _ => satD defs
def satL : List LBTerm → Bool
  | [] => true
  | t :: ts => satT t && satL ts
def satB : List (List BinderName × LBTerm) → Bool
  | [] => true
  | (_, b) :: bs => satT b && satB bs
def satD : List (@FixDef LBTerm) → Bool
  | [] => true
  | d :: ds => satT d.body && satD ds
end

/-- Every constant body of `lenv` satisfies `satT`. -/
def SatL (lenv : GlobalDeclarations) : Prop :=
  ∀ kn decl body, lookupConst lenv kn = some decl → decl.cst_body = some body → satT body = true

/-- λ□env values whose code satisfies `satT`. -/
inductive SatV : EVal → Prop
  | box : SatV .box
  | prim (p : PrimVal) : SatV (.prim p)
  | clos {ρ : List EVal} {na : BinderName} {b : LBTerm} :
      (∀ v ∈ ρ, SatV v) → satT (.lambda na b) = true → SatV (.clos ρ na b)
  | cfix {ρ : List EVal} {mfix : List (@FixDef LBTerm)} {idx : Nat} :
      (∀ v ∈ ρ, SatV v) → satD mfix = true → SatV (.cfix ρ mfix idx)
  | con {ind : InductiveId} {c : Nat} {vs : List EVal} :
      (∀ v ∈ vs, SatV v) → SatV (.con ind c vs)

theorem axAr_none {c : Kername} (h : natOpOf c = none) : axAr c = 0 := by simp [axAr, h]

/-- More further arguments preserve `satS`. -/
theorem satS_mono : ∀ {t : LBTerm} {j k : Nat}, j ≤ k → satS j t = true → satS k t = true
  | .const c, j, k, hjk, h => by
    simp only [satS, decide_eq_true_eq] at h ⊢; omega
  | .app f a, j, k, hjk, h => by
    simp only [satS, Bool.and_eq_true] at h ⊢
    exact ⟨satS_mono (Nat.succ_le_succ hjk) h.1, h.2⟩
  | .box, _, _, _, _ | .bvar _, _, _, _, _ | .fvar _, _, _, _, _ | .prim _, _, _, _, _ => rfl
  | .lambda _ _, _, _, _, h | .letIn _ _ _, _, _, _, h | .construct _ _ _, _, _, _, h
  | .case _ _ _, _, _, _, h | .proj _ _, _, _, _, h | .fix _ _, _, _, _, h => by
    simpa only [satS] using h

/-- `satT` implies `satS` with any number of further arguments. -/
theorem satS_of_satT : ∀ {t : LBTerm} {k : Nat}, satT t = true → satS k t = true
  | .const c, k, h => by
    simp only [satT, Option.isNone_iff_eq_none] at h
    simp [satS, axAr_none h]
  | .app f a, k, h => by
    simp only [satT, satS, Bool.and_eq_true] at h ⊢
    exact ⟨satS_mono (by omega) h.1, h.2⟩
  | .box, _, _ | .bvar _, _, _ | .fvar _, _, _ | .prim _, _, _ => rfl
  | .lambda _ _, _, h | .letIn _ _ _, _, h | .construct _ _ _, _, h
  | .case _ _ _, _, h | .proj _ _, _, h | .fix _ _, _, h => by
    simpa only [satT, satS] using h

/-- `satS` on a term with `satS` at its head applied to arguments with `satT`. -/
theorem satS_mkApps (as : List LBTerm) : ∀ {h : LBTerm} {k : Nat},
    satS (k + as.length) h = true → (∀ a ∈ as, satT a = true) →
      satS k (mkApps h as) = true := by
  induction as with
  | nil => intro h k hh _; simpa [mkApps] using hh
  | cons a as ih =>
    intro h k hh ha
    simp only [mkApps]
    refine ih ?_ (fun b hb => ha b (List.mem_cons_of_mem _ hb))
    simp only [satS, Bool.and_eq_true]
    exact ⟨satS_mono (by simp only [List.length_cons]; omega) hh, ha a List.mem_cons_self⟩

/-- `satT` on an application spine with at least one argument. -/
theorem satT_mkApps {h : LBTerm} {as : List LBTerm} (hne : as ≠ [])
    (hh : satS as.length h = true) (ha : ∀ a ∈ as, satT a = true) :
    satT (mkApps h as) = true := by
  induction as using List.reverseRecOn with
  | nil => exact absurd rfl hne
  | append_singleton as a _ =>
    rw [NaturalModel.LBEvalFuel.mkApps_append_single]
    simp only [satT, Bool.and_eq_true]
    refine ⟨satS_mkApps as (satS_mono (by simp; omega) hh) fun b hb => ha b (by simp [hb]),
      ha a (by simp)⟩

/-- **The terms that `satS` allows beyond `satT`**: a realised axiom applied to fewer arguments than
its arity, which the further arguments complete. -/
theorem satS_cases : ∀ {t : LBTerm} {k : Nat}, satS k t = true →
    satT t = true ∨ ∃ c as, t = mkApps (.const c) as ∧ (natOpOf c).isSome = true ∧
      as.length < axAr c ∧ axAr c ≤ as.length + k ∧ ∀ a ∈ as, satT a = true
  | .const c, k, h => by
    simp only [satS, decide_eq_true_eq] at h
    cases hop : natOpOf c with
    | none => left; simp [satT, hop]
    | some op =>
      by_cases h0 : axAr c = 0
      · exact absurd h0 (Nat.pos_iff_ne_zero.mp (axAr_pos hop))
      · right
        exact ⟨c, [], rfl, by simp [hop], by simp; omega, by simpa using h, by simp⟩
  | .app f a, k, h => by
    simp only [satS, Bool.and_eq_true] at h
    rcases satS_cases h.1 with hf | ⟨c, as, rfl, hn, hlt, hle, has⟩
    · left; simp only [satT, Bool.and_eq_true]; exact ⟨satS_of_satT hf, h.2⟩
    · have hall : ∀ b ∈ as ++ [a], satT b = true := by
        intro b hb
        rcases List.mem_append.mp hb with hb | hb
        · exact has b hb
        · rw [List.mem_singleton.mp hb]; exact h.2
      rw [← NaturalModel.LBEvalFuel.mkApps_append_single]
      by_cases he : axAr c = as.length + 1
      · left
        exact satT_mkApps (by simp) (by simp [satS, he]) hall
      · right
        exact ⟨c, as ++ [a], rfl, hn, by simp; omega, by simp; omega, hall⟩
  | .box, _, _ | .bvar _, _, _ | .fvar _, _, _ | .prim _, _, _ => Or.inl rfl
  | .lambda _ _, _, h | .letIn _ _ _, _, h | .construct _ _ _, _, h
  | .case _ _ _, _, h | .proj _ _, _, h | .fix _ _, _, h => by
    left; simpa only [satT, satS] using h

theorem satL_mem : ∀ {ts : List LBTerm}, satL ts = true → ∀ t ∈ ts, satT t = true
  | [], _, _, h => by cases h
  | t :: ts, h, u, hu => by
    simp only [satL, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hu with rfl | hu
    · exact h.1
    · exact satL_mem h.2 u hu

theorem satB_get : ∀ {brs : List (List BinderName × LBTerm)} {i : Nat}
    {br : List BinderName × LBTerm}, satB brs = true → brs[i]? = some br → satT br.2 = true
  | [], _, _, _, h => by simp at h
  | (_, b) :: bs, 0, br, hs, h => by
    simp only [satB, Bool.and_eq_true] at hs
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h; exact hs.1
  | _ :: bs, i + 1, br, hs, h => by
    simp only [satB, Bool.and_eq_true] at hs
    exact satB_get hs.2 (by simpa using h)

theorem satD_get : ∀ {ds : List (@FixDef LBTerm)} {i : Nat} {d : @FixDef LBTerm},
    satD ds = true → ds[i]? = some d → satT d.body = true
  | [], _, _, _, h => by simp at h
  | d :: ds, 0, d', hs, h => by
    simp only [satD, Bool.and_eq_true] at hs
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h; exact hs.1
  | _ :: ds, i + 1, d', hs, h => by
    simp only [satD, Bool.and_eq_true] at hs
    exact satD_get hs.2 (by simpa using h)

theorem satT_mkApps_prims (ds : List Nat) :
    ∀ h : LBTerm, satT h = true → satT (mkApps h (ds.map primN)) = true := by
  induction ds with
  | nil => intro h hh; simpa [mkApps] using hh
  | cons d ds ih =>
    intro h hT
    simp only [List.map_cons, mkApps]
    apply ih
    simp [satT, satS_of_satT hT, primN]

theorem nearSpine_mkApps_prims (ds : List Nat) :
    ∀ h : LBTerm, nearSpine h = true → nearSpine (mkApps h (ds.map primN)) = true := by
  induction ds with
  | nil => intro h hh; simpa [mkApps] using hh
  | cons d ds ih =>
    intro h hh
    simp only [List.map_cons, mkApps]
    exact ih _ (by simp [nearSpine, primN, hh])

/-- The encodings satisfy `SatV`. -/
theorem satV_encV (n : Nat) : SatV (encV n) := by
  unfold encV
  split
  · exact .prim _
  · refine .clos (by simp) ?_
    have hs : spine (mkApps (.bvar 0) ((limbs n).map primN)) = some (limbs n) := by
      rw [spine_mkApps _ _ (fun d hd => limbs_lt hd)]
      simp [spine]
    simp only [satT, limbVal, limbBinder, limbsOK, hs, Option.isSome_some, Bool.or_true,
      Bool.true_and]
    exact satT_mkApps_prims _ _ rfl

theorem satV_resV (r : NatRes) : SatV (resV r) := by
  cases r with
  | nat n => exact satV_encV n
  | bool b => exact .con (by simp)
  | dec b =>
    refine .con ?_
    intro v hv
    simp only [resV, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact .box
    · exact .con (by simp)
    · exact .box

end LcnfProof.PassB.N
