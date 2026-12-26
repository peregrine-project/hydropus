import Middle.LBoxNat.RealizerRoute

/-!
# A second well-formed realizer

`RExt` realises `Nat.lcm`, `Nat.min` and `Nat.max` on the encodings of `RNatS` (the binary
encodings `enc n`, decoded by `decS`) and otherwise is `RNatS`. (`Nat.pow` and `Nat.gcd` are
among `RNatS`'s operations, `AsmNat.natOps`.)

* `RNatOps ops`: the strict realizer of a table of `Nat` operations (`RNatS = RNatOps natOps`,
  `rfl`); it is well-formed for every table (`instRealizerWFRNatOps`), and has the check
  `fun _ => true` when every operation of the table returns a number (`RNatOpsNat`).
* `orR R₁ R₂`: `R₁`, else `R₂`; it is well-formed when both are
  (`resInd` the union) and has the check `good₁ && good₂`. Its `RGood` uses that a realised value
  evaluates to itself under one realizer exactly when it does under another
  (`RVal.self_transfer`: the rules that a value's self-evaluation uses do not consult the
  realizer).
* `RExt := orR (RNatOps extOps) RNatS`; `natKeep` keeps its result blocks.

Instance: `lcm 4 6 + max 2 7` (value 19) through the generic evaluation theorem of the λ□ passes `m4ProgK` (`ext_m4`), with
`m5CheckR RExt natKeep 3` and the evaluation of the input by kernel runs.
-/

open Lean EraseProof
open LcnfProof.Sim (Realizer)
open LcnfProof.PassB.N (LBEvalS RNatS decS gS evalS evalS_sound)
open AsmNat (NatOp NatRes op2)

namespace Middle.LBoxNat

open Middle (mkApps_snoc')

/-! ## Self-evaluation of realised values does not depend on the realizer -/

theorem ctorSpine_self_transfer {R R' : Realizer} {L : GlobalDeclarations} {i : InductiveId}
    {c : Nat} : ∀ (xs : List LBTerm),
    (∀ x ∈ xs, LBEvalS R defaultFlags L x x → LBEvalS R' defaultFlags L x x) →
    LBEvalS R defaultFlags L (mkApps (.construct i c List.nil) xs) (mkApps (.construct i c List.nil) xs) →
    LBEvalS R' defaultFlags L (mkApps (.construct i c List.nil) xs) (mkApps (.construct i c List.nil) xs) := by
  intro xs
  induction xs using List.reverseRecOn with
  | nil =>
    intro _ h
    change LBEvalS R defaultFlags L (.construct i c List.nil) (.construct i c List.nil) at h
    change LBEvalS R' defaultFlags L (.construct i c List.nil) (.construct i c List.nil)
    cases h with
    | atom ha => exact .atom ha
  | append_singleton init x ih =>
    intro hx h
    rw [mkApps_snoc'] at h ⊢
    have key : ∀ w, LBEvalS R defaultFlags L (.app (mkApps (.construct i c List.nil) init) x) w →
        w = .app (mkApps (.construct i c List.nil) init) x →
        LBEvalS R' defaultFlags L (.app (mkApps (.construct i c List.nil) init) x) w := by
      intro w hw ew
      cases hw with
      | box h₁ =>
        obtain ⟨ys, e, -⟩ := evalS_ctor_spine init _ h₁
        have := congrArg EraseProof.headOf e
        simp [headOf_mkApps, EraseProof.headOf] at this
      | beta h₁ =>
        obtain ⟨ys, e, -⟩ := evalS_ctor_spine init _ h₁
        have := congrArg EraseProof.headOf e
        simp [headOf_mkApps, EraseProof.headOf] at this
      | fix _ h₁ =>
        obtain ⟨ys, e, -⟩ := evalS_ctor_spine init _ h₁
        have := congrArg EraseProof.headOf e
        simp [headOf_mkApps, EraseProof.headOf] at this
      | fixValue _ h₁ =>
        obtain ⟨ys, e, -⟩ := evalS_ctor_spine init _ h₁
        have := congrArg EraseProof.headOf e
        simp [headOf_mkApps, EraseProof.headOf] at this
      | fix' _ h₁ =>
        obtain ⟨ys, e, -⟩ := evalS_ctor_spine init _ h₁
        cases ys using List.reverseRecOn with
        | nil => cases e
        | append_singleton _ _ _ => rw [mkApps_snoc'] at e; cases e
      | construct g hl h₃ hlt h₅ =>
        simp only [LBTerm.app.injEq] at ew
        obtain ⟨e1, rfl⟩ := ew
        obtain ⟨rfl, rfl, rfl⟩ := Middle.PG.mkApps_ctor_inj e1
        exact .construct g hl (ih (fun y hy => hx y (List.mem_append_left _ hy)) h₃) hlt
          (hx _ (by simp) h₅)
      | appCong h₁ h₂ =>
        obtain ⟨ys, rfl, -⟩ := evalS_ctor_spine init _ h₁
        simp [isConstructApp, headOf_mkApps, EraseProof.headOf] at h₂
      | atom ha => simp [lbAtom] at ha
      | axPartial h₁ =>
        obtain ⟨ys, e, -⟩ := evalS_ctor_spine init _ h₁
        exact absurd e.symm mkApps_ctor_ne_constApps
      | axFull h₁ =>
        obtain ⟨ys, e, -⟩ := evalS_ctor_spine init _ h₁
        exact absurd e.symm mkApps_ctor_ne_constApps
    exact key _ h rfl

/-- **A realised value evaluates to itself under one realizer exactly when under another.** -/
theorem RVal.self_transfer {R R' : Realizer} {I : InductiveId → Bool} {L : GlobalDeclarations}
    {r : LBTerm} (hv : RVal I r) (h : LBEvalS R defaultFlags L r r) :
    LBEvalS R' defaultFlags L r r := by
  induction hv with
  | prim p => exact .prim
  | enc n =>
    simp only [AsmNat.enc]
    split
    · exact .prim
    · exact .atom rfl
  | box => exact .atom rfl
  | @ctor i c xs _ _ ih => exact ctorSpine_self_transfer xs (fun x hx => ih x hx) h

theorem RVal.mono {I J : InductiveId → Bool} (hIJ : ∀ i, I i = true → J i = true) {r : LBTerm}
    (hv : RVal I r) : RVal J r := by
  induction hv with
  | prim p => exact .prim p
  | enc n => exact .enc n
  | box => exact .box
  | ctor hi _ ih => exact .ctor (hIJ _ hi) ih

/-! ## The alternative of two realizers -/

/-- `R₁`, else `R₂`. -/
def orR (R₁ R₂ : Realizer) : Realizer := fun c =>
  match R₁ c with
  | some r => some r
  | none => R₂ c

theorem orR_cases {R₁ R₂ : Realizer} {c : Kername} {x : Nat × (List LBTerm → Option LBTerm)}
    (h : orR R₁ R₂ c = some x) : R₁ c = some x ∨ (R₁ c = none ∧ R₂ c = some x) := by
  unfold orR at h
  split at h
  · rename_i r e; cases h; exact .inl e
  · rename_i e; exact .inr ⟨e, h⟩

instance instRealizerWFOrR (R₁ R₂ : Realizer) [W₁ : RealizerWF R₁] [W₂ : RealizerWF R₂] :
    RealizerWF (orR R₁ R₂) where
  resInd i := W₁.resInd i || W₂.resInd i
  argInd i := W₁.argInd i || W₂.argInd i
  args hc hg w hw := by
    rcases orR_cases hc with e | ⟨-, e⟩
    · exact (W₁.args e hg w hw).mono fun i h => by simp [h]
    · exact (W₂.args e hg w hw).mono fun i h => by simp [h]
  res hc hg := by
    rcases orR_cases hc with e | ⟨-, e⟩
    · exact (W₁.res e hg).mono fun i h => by simp [h]
    · exact (W₂.res e hg).mono fun i h => by simp [h]

instance instRealizerCheckOrR (R₁ R₂ : Realizer) [C₁ : RealizerCheck R₁] [C₂ : RealizerCheck R₂] :
    RealizerCheck (orR R₁ R₂) where
  good L := C₁.good L && C₂.good L
  good_sound {L} h := by
    simp only [Bool.and_eq_true] at h
    intro c ar g vs r hl hc hg
    rcases orR_cases hc with e | ⟨-, e⟩
    · exact (C₁.res e hg).self_transfer (C₁.good_sound h.1 c ar g vs r hl e hg)
    · exact (C₂.res e hg).self_transfer (C₂.good_sound h.2 c ar g vs r hl e hg)
  good_congr hi hA := by rw [C₁.good_congr hi hA, C₂.good_congr hi hA]

/-! ## Tables of `Nat` operations -/

/-- The strict realizer of a table of `Nat` operations (`RNatS` is `RNatOps natOps`). -/
def RNatOps (ops : List NatOp) : Realizer := fun c =>
  (ops.find? fun op => toKername op.name == c).map fun op => (op.ar, gS op)

theorem rNatS_eq : RNatS = RNatOps AsmNat.natOps := rfl

theorem rNatOps_res {ops : List NatOp} {c : Kername} {ar : Nat}
    {g : List LBTerm → Option LBTerm} {ws : List LBTerm} {r : LBTerm}
    (hc : RNatOps ops c = some (ar, g)) (hg : g ws = some r) :
    ∃ op ∈ ops, ∃ xs, ws.mapM decS = some xs ∧ r = (op.f xs).toLB := by
  unfold RNatOps at hc
  simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hc
  obtain ⟨op, hf, -, rfl⟩ := hc
  unfold gS at hg
  split at hg
  · simp only [Option.map_eq_some_iff] at hg
    obtain ⟨xs, hxs, rfl⟩ := hg
    exact ⟨op, List.mem_of_find?_eq_some hf, xs, hxs, rfl⟩
  · cases hg

/-- **Every table of `Nat` operations is well-formed.** -/
instance instRealizerWFRNatOps (ops : List NatOp) : RealizerWF (RNatOps ops) where
  resInd := natRInd
  argInd _ := false
  args hc hg := by
    obtain ⟨-, -, xs, hxs, -⟩ := rNatOps_res hc hg
    exact mapM_decS_rarg hxs
  res hc hg := by
    obtain ⟨op, -, xs, -, rfl⟩ := rNatOps_res hc hg
    exact natRes_rval _

/-- Every operation of the table returns a number. -/
def NatResOps (ops : List NatOp) : Prop := ∀ op ∈ ops, ∀ xs, ∃ n, op.f xs = .nat n

/-- The realizer of a table whose operations return numbers (its results are encodings, which
evaluate to themselves in every environment). -/
structure RNatOpsNat (ops : List NatOp) : Prop where
  nat : NatResOps ops

theorem enc_selfR {R : Realizer} {L : GlobalDeclarations} (n : Nat) :
    LBEvalS R defaultFlags L (AsmNat.enc n) (AsmNat.enc n) := by
  simp only [AsmNat.enc]
  split
  · exact .prim
  · exact .atom rfl

/-- The check `fun _ => true` of a table whose operations return numbers. -/
@[instance_reducible] def checkNatOps (ops : List NatOp) (h : NatResOps ops) : RealizerCheck (RNatOps ops) where
  good _ := true
  good_sound {L} _ := by
    intro c ar g vs r _ hc hg
    obtain ⟨op, hop, xs, -, rfl⟩ := rNatOps_res hc hg
    obtain ⟨n, hn⟩ := h op hop xs
    rw [hn]
    exact enc_selfR n
  good_congr _ _ := rfl

/-! ## The extension -/

def opLcm : NatOp := op2 ``Nat.lcm fun a b => .nat (Nat.lcm a b)
def opMin : NatOp := op2 ``Nat.min fun a b => .nat (Nat.min a b)
def opMax : NatOp := op2 ``Nat.max fun a b => .nat (Nat.max a b)

/-- The operations of the extension. -/
def extOps : List NatOp := opLcm :: opMin :: opMax :: List.nil

theorem extOps_nat : NatResOps extOps := by
  intro op hop xs
  simp only [extOps, List.mem_cons, List.not_mem_nil, or_false] at hop
  rcases hop with rfl | rfl | rfl <;>
    (simp only [opLcm, opMin, opMax, op2]; split <;> exact ⟨_, rfl⟩)

instance instRealizerCheckExtOps : RealizerCheck (RNatOps extOps) := checkNatOps extOps extOps_nat

/-- **The extended realizer**: `Nat.lcm`, `Nat.min`, `Nat.max`, then `RNatS`. -/
def RExt : Realizer := orR (RNatOps extOps) RNatS

instance instRealizerCheckRExt : RealizerCheck RExt := instRealizerCheckOrR _ _

theorem keepsRes_RExt : KeepsRes RExt natKeep := by
  intro i h
  change ((natRInd i || natRInd i) || (false || false)) = true at h
  rw [Bool.or_self, Bool.or_self, Bool.or_false] at h
  exact h

/-! ## An instance program: `lcm 4 6 + max 2 7` -/

namespace Inst

/-- The environment: three axioms. -/
def LX : GlobalDeclarations :=
  (toKername ``Nat.add, .constantDecl ⟨none⟩) :: (toKername ``Nat.lcm, .constantDecl ⟨none⟩) ::
    (toKername ``Nat.max, .constantDecl ⟨none⟩) :: List.nil

/-- The main term `Nat.add (Nat.lcm 4 6) (Nat.max 2 7)`. -/
def tX : LBTerm :=
  AsmNat.app2 ``Nat.add (AsmNat.app2 ``Nat.lcm (AsmNat.primN 4) (AsmNat.primN 6))
    (AsmNat.app2 ``Nat.max (AsmNat.primN 2) (AsmNat.primN 7))

theorem evX : evalS RExt 20 LX tX = some (AsmNat.enc 19) := by krfl

/-- The program evaluates strictly to `enc 19` under `RExt`. -/
theorem evRX : EvR RExt (LX, tX) 19 := evalS_sound evX

/-- `RNatS` does not realise `Nat.lcm`: the program has no value under `RNatS` at this fuel. -/
theorem evX_RNatS : evalS RNatS 20 LX tX = none := by krfl

theorem m5CheckX : m5CheckR RExt natKeep 3 (LX, tX) = true := by decide +kernel

theorem m4X_isSome : (m4ProgK natKeep 3 (LX, tX)).isSome = true := by decide +kernel

/-- **`lcm 4 6 + max 2 7` through the generic λ□ theorem**: the output of the λ□ passes
`m4ProgK natKeep 3` evaluates strictly to `enc 19` under `RExt`. -/
theorem ext_m4 {pq' : GlobalDeclarations × LBTerm} (hm : m4ProgK natKeep 3 (LX, tX) = some pq') :
    EvR RExt pq' 19 :=
  m4ProgK_evalR keepsRes_RExt hm m5CheckX evRX

/-- The output of the λ□ passes exists and evaluates to `enc 19`. -/
theorem ext_m4' : ∃ pq', m4ProgK natKeep 3 (LX, tX) = some pq' ∧ EvR RExt pq' 19 := by
  cases h : m4ProgK natKeep 3 (LX, tX) with
  | none => have e := m4X_isSome; rw [h] at e; cases e
  | some pq' => exact ⟨pq', rfl, ext_m4 h⟩

end Inst

end Middle.LBoxNat
