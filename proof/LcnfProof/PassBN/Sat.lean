import LcnfProof.PassBN.Strict

/-!
# Syntactic conditions for the λ□ → λ□env step with realised axioms

`satT t`: every realised axiom (`natOpOf c ≠ none`) of `t` is the head of an application with as
many arguments as its arity, or of one with fewer whose result is applied further
(`satH`); a `λ` with the binder `limbs` whose body is an application of `bvar 0` to `primInt`s and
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

mutual
/-- Realised axioms only saturated; `limbsOK` at every `λ`. -/
def satT : LBTerm → Bool
  | .box | .bvar _ | .fvar _ | .prim _ => true
  | .const c => (natOpOf c).isNone
  | .lambda na b => limbsOK na b && satT b
  | .letIn _ b b' => satT b && satT b'
  | .app f a => satH f && satT a
  | .construct _ _ args => satL args
  | .case _ d brs => satT d && satB brs
  | .proj _ d => satT d
  | .fix defs _ => satD defs
/-- `satT` at the head of an application: a realised axiom of arity `1`, or of arity `2` applied to
one argument, is allowed there. -/
def satH : LBTerm → Bool
  | .box | .bvar _ | .fvar _ | .prim _ => true
  | .const c => (natOpOf c).isNone || axAr c == 1
  | .lambda na b => limbsOK na b && satT b
  | .letIn _ b b' => satT b && satT b'
  | .app (.const c) a => ((natOpOf c).isNone || axAr c == 1 || axAr c == 2) && satT a
  | .app f a => satH f && satT a
  | .construct _ _ args => satL args
  | .case _ d brs => satT d && satB brs
  | .proj _ d => satT d
  | .fix defs _ => satD defs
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

/-- `satT` implies `satH`. -/
theorem satH_of_satT : ∀ {t : LBTerm}, satT t = true → satH t = true
  | .box, _ | .bvar _, _ | .fvar _, _ | .prim _, _ => rfl
  | .const c, h => by simp only [satT] at h; simp [satH, h]
  | .lambda _ _, h => by simpa [satT, satH] using h
  | .letIn _ _ _, h => by simpa [satT, satH] using h
  | .app (.const c) a, h => by
    simp only [satT, satH, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h ⊢
    obtain ⟨h1 | h1, h2⟩ := h
    · exact ⟨Or.inl (Or.inl h1), h2⟩
    · exact ⟨Or.inl (Or.inr h1), h2⟩
  | .app (.app f a') a, h => by simpa [satT, satH] using h
  | .app (.lambda _ _) a, h | .app .box a, h | .app (.bvar _) a, h | .app (.fvar _) a, h
  | .app (.prim _) a, h | .app (.letIn _ _ _) a, h | .app (.construct _ _ _) a, h
  | .app (.case _ _ _) a, h | .app (.proj _ _) a, h | .app (.fix _ _) a, h => by
    simpa [satT, satH] using h
  | .construct _ _ _, h => by simpa [satT, satH] using h
  | .case _ _ _, h => by simpa [satT, satH] using h
  | .proj _ _, h => by simpa [satT, satH] using h
  | .fix _ _, h => by simpa [satT, satH] using h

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
    ∀ h : LBTerm, satH h = true → satT h = true → satT (mkApps h (ds.map primN)) = true := by
  induction ds with
  | nil => intro h _ hh; simpa [mkApps] using hh
  | cons d ds ih =>
    intro h hH hT
    simp only [List.map_cons, mkApps]
    apply ih
    · cases h <;> simp_all [satH, satT, primN]
    · simp [satT, hH, primN]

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
    exact satT_mkApps_prims _ _ rfl rfl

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
