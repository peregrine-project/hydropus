import Pipeline.Spec.Machine
import Pipeline.Spec.Wf
import Middle.FrontProg.Rel
import LcnfProof.Init.Bridge

/-!
# The `Nat` cases of the `.machine` erasure, target side

A forward simulation for the erasure (MetaRocq's `erases_correct`, `E/ErasureCorrectness.v:51`)
from `SrcEvalM` to `LBEvalS RNatS defaultFlags` has three cases that are particular to
`nat := .machine`: the literal, the operation of the kernel table on literals and `Nat.casesOn` on a
literal. This module proves their target side: given the λ□ results that the induction hypotheses provide for the premises of the
source rule, the erased term of the rule (`ErasesM.litSmall`, `litBig`, `litVal`, the rules
`const`/`app` at a table constant, `casesNat`) evaluates under `LBEvalS RNatS` to the erasure of
the source value.

* `evalS_lit_small`, `evalS_limbSplit`: a literal; above `machineMaxLiteral` the eraser emits the
  limb split `Nat.add (Nat.shiftLeft hi 62) lo`, whose evaluation costs two realised operations
  and yields `enc k`.
* `evalS_kernelConst`, `evalS_kernelPart`, `evalS_kernelFull`: a table operation of any arity on
  arguments that evaluate to the encodings of `xs` evaluates to `(op.f xs).toLB`.
* `evalS_casesNat_zero`, `evalS_casesNat_succ`: `casesNatT` on a discriminant that evaluates to
  `enc 0` (resp. `enc (k + 1)`) continues with the zero branch (resp. the successor branch applied
  to `enc k`).

The module does not treat the inversion of `ErasesM` at these source forms, a successor alternative
that is a special spine, or the relation of the source result to the target result.
-/

open Lean Erasure EraseProof AsmNat
open LcnfProof.PassB.N

namespace Pipeline.Spec

variable {fl : WcbvFlags} {lenv : GlobalDeclarations}

/-! ## The kernel table in the realizer -/

theorem kernelOp?_spec {c : Name} {op : NatOp} (h : kernelOp? c = some op) :
    op ∈ kernelOps ∧ op.name = c := by
  unfold kernelOp? at h
  exact ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

/-- Every operation of the table has an argument. -/
theorem kernelOps_ar : ∀ op ∈ kernelOps, 0 < op.ar := by decide

/-- The strict realizer implements each operation of the kernel table by its function. -/
theorem rNatS_kernelOp : ∀ op ∈ kernelOps, RNatS (toKername op.name) = some (op.ar, gS op) := by
  intro op h
  simp only [kernelOps, natOpsK, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
    or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-! ## Values -/

/-- An encoding evaluates only to itself. -/
theorem evalS_enc_eq {R : LcnfProof.Sim.Realizer} {k : Nat} {w : LBTerm}
    (h : LBEvalS R fl lenv (enc k) w) : w = enc k := by
  unfold enc at h ⊢
  split at h
  · rename_i hk
    rw [ite_eq_left_iff.mpr (fun h => absurd hk h)]
    unfold primN at h ⊢
    cases h <;> rfl
  · rename_i hk
    simp only [hk, ↓reduceIte]
    unfold limbVal at h ⊢
    cases h; rfl

/-- **The literal, up to `machineMaxLiteral`** (`ErasesM.litSmall`): the `primInt` is `enc k`. -/
theorem evalS_lit_small {R : LcnfProof.Sim.Realizer} {k : Nat} (h : k ≤ machineMaxLiteral) :
    LBEvalS R fl lenv (primN k) (enc k) := by
  have e : enc k = primN k := by simp [enc, smallMax, h]
  rw [e]; exact .prim

/-! ## The operations of the kernel table -/

/-- The realizer on the encodings of as many numbers as the arity. -/
theorem gS_enc {op : NatOp} {xs : List Nat} (hl : xs.length = op.ar) :
    gS op (xs.map enc) = some (op.f xs).toLB := by
  simp [gS, hl, LcnfProof.Init.mapM_decS_enc xs]

/-- A constant of the kernel table, an axiom of the environment, is a value. -/
theorem evalS_kernelConst {c : Name} {op : NatOp} (hk : kernelOp? c = some op)
    (hax : lookupConst lenv (toKername c) = some ⟨none⟩) :
    LBEvalS RNatS fl lenv (.const (toKername c)) (mkApps (.const (toKername c)) List.nil) := by
  obtain ⟨hm, rfl⟩ := kernelOp?_spec hk
  exact .axConst hax (rNatS_kernelOp op hm) (kernelOps_ar op hm)

/-- One more argument of a table constant, below the arity. -/
theorem evalS_kernelPart {c : Name} {op : NatOp} (hk : kernelOp? c = some op)
    (hax : lookupConst lenv (toKername c) = some ⟨none⟩) {f a : LBTerm} {xs : List Nat} {x : Nat}
    (hl : xs.length + 1 < op.ar)
    (hf : LBEvalS RNatS fl lenv f (mkApps (.const (toKername c)) (xs.map enc)))
    (ha : LBEvalS RNatS fl lenv a (enc x)) :
    LBEvalS RNatS fl lenv (.app f a) (mkApps (.const (toKername c)) ((xs ++ [x]).map enc)) := by
  obtain ⟨hm, rfl⟩ := kernelOp?_spec hk
  rw [List.map_append, List.map_singleton]
  exact .axPartial hf hax (rNatS_kernelOp op hm) (by simpa using hl) ha

/-- **An operation of the kernel table, of any arity, at its last argument**: the application
evaluates to the operation's result. -/
theorem evalS_kernelFull {c : Name} {op : NatOp} (hk : kernelOp? c = some op)
    (hax : lookupConst lenv (toKername c) = some ⟨none⟩) {f a : LBTerm} {xs : List Nat} {x : Nat}
    (hl : xs.length + 1 = op.ar)
    (hf : LBEvalS RNatS fl lenv f (mkApps (.const (toKername c)) (xs.map enc)))
    (ha : LBEvalS RNatS fl lenv a (enc x)) :
    LBEvalS RNatS fl lenv (.app f a) (op.f (xs ++ [x])).toLB := by
  obtain ⟨hm, rfl⟩ := kernelOp?_spec hk
  refine .axFull hf hax (rNatS_kernelOp op hm) (by simpa using hl) ha ?_
  have h := gS_enc (op := op) (xs := xs ++ [x]) (by simpa using hl)
  rwa [List.map_append, List.map_singleton] at h

/-- The instance at two arguments, for the operations that the eraser itself writes (`Nat.add`,
`Nat.sub`, `Nat.beq`, `Nat.shiftLeft`). -/
theorem evalS_kernelOp2 {c : Name} {op : NatOp} (hk : kernelOp? c = some op) (har : op.ar = 2)
    (hax : lookupConst lenv (toKername c) = some ⟨none⟩) {a b : LBTerm} {x y : Nat}
    (ha : LBEvalS RNatS fl lenv a (enc x)) (hb : LBEvalS RNatS fl lenv b (enc y)) :
    LBEvalS RNatS fl lenv (app2K c a b) (op.f ([x, y])).toLB :=
  evalS_kernelFull (xs := [x]) hk hax (by simp [har])
    (evalS_kernelPart (xs := List.nil) hk hax (by simp [har]) (evalS_kernelConst hk hax) ha) hb

/-- The source result of a number operation erases to its λ□ result (`ErasesM.litVal`). -/
theorem resExpr_erasesM_nat {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ}
    {lps : List Name} {σ : EvalEnv} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n}
    {Δ : MLCtx ζ lps.length n} {m : Nat} :
    ErasesM E B lps σ Γ Δ (.lit (.natVal m)) (NatRes.nat m).toLB :=
  .litVal

/-! ## The literal above `machineMaxLiteral` -/

theorem limbSplit_eq (k : Nat) : (k >>> natLimbBits) <<< natLimbBits + k % 2 ^ natLimbBits = k := by
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, natLimbBits]
  have := Nat.div_add_mod k (2 ^ 62)
  rw [Nat.mul_comm] at this
  omega

theorem natOp_add_toLB (x y : Nat) : (opAdd.f ([x, y])).toLB = enc (x + y) := rfl

theorem natOp_shiftLeft_toLB (x y : Nat) : (opShiftLeft.f ([x, y])).toLB = enc (x <<< y) := rfl

/-- **The literal above `machineMaxLiteral`** (`ErasesM.litBig`): the erasure of the limb split
`Nat.add (Nat.shiftLeft hi 62) lo`, whose parts evaluate to the encodings of `k >>> 62`, `62` and
`k % 2 ^ 62`, evaluates to `enc k`, through the realised `Nat.shiftLeft` and `Nat.add`. -/
theorem evalS_limbSplit {k : Nat}
    (hadd : lookupConst lenv (toKername ``Nat.add) = some ⟨none⟩)
    (hshl : lookupConst lenv (toKername ``Nat.shiftLeft) = some ⟨none⟩) {thi tb tlo : LBTerm}
    (hhi : LBEvalS RNatS fl lenv thi (enc (k >>> natLimbBits)))
    (hb : LBEvalS RNatS fl lenv tb (enc natLimbBits))
    (hlo : LBEvalS RNatS fl lenv tlo (enc (k % 2 ^ natLimbBits))) :
    LBEvalS RNatS fl lenv (app2K ``Nat.add (app2K ``Nat.shiftLeft thi tb) tlo) (enc k) := by
  have h1 := evalS_kernelOp2 (c := ``Nat.shiftLeft) (op := opShiftLeft) rfl rfl hshl hhi hb
  rw [natOp_shiftLeft_toLB] at h1
  have h2 := evalS_kernelOp2 (c := ``Nat.add) (op := opAdd) rfl rfl hadd h1 hlo
  rwa [natOp_add_toLB, limbSplit_eq] at h2

/-! ## `Nat.casesOn` on a literal -/

/-- What the `.machine` erasure of `Nat.casesOn` needs of the environment: `Nat.beq` and
`Nat.sub` axioms, `Bool` declared as the eraser registers it. -/
structure CasesEnvS (fl : WcbvFlags) (lenv : GlobalDeclarations) : Prop where
  block : fl.with_constructor_as_block = false
  beq : lookupConst lenv (toKername ``Nat.beq) = some ⟨none⟩
  sub : lookupConst lenv (toKername ``Nat.sub) = some ⟨none⟩
  bool : ∀ b : Bool, ∃ cdecl, ctorIsPropParsDecl lenv boolInd (if b then 1 else 0) =
    some (false, 0, cdecl) ∧ cdecl.nargs = 0

theorem csubst_app2K (u : LBTerm) (j : Nat) (c : Name) (a b : LBTerm) :
    csubst u j (app2K c a b) = app2K c (csubst u j a) (csubst u j b) := rfl

theorem csubst_primN (u : LBTerm) (j n : Nat) : csubst u j (primN n) = primN n := rfl

/-- The `case` on `Nat.beq n 0` after the `let` of `casesNatT`. -/
theorem evalS_casesNat_body (H : CasesEnvS defaultFlags lenv) {nn : BinderName} {d z s r : LBTerm}
    {n : Nat} (hd : LBEvalS RNatS defaultFlags lenv d (enc n))
    (hr : LBEvalS RNatS defaultFlags lenv (if n = 0 then z
      else .app s (app2K ``Nat.sub (enc n) (primN 1))) r) :
    LBEvalS RNatS defaultFlags lenv (casesNatT nn d (lbLift 1 0 z) (lbLift 1 0 s)) r := by
  have hbeq := evalS_kernelOp2 (c := ``Nat.beq) (op := opBeq) rfl rfl H.beq
    (Middle.LBoxNat.enc_self n) (evalS_lit_small (lenv := lenv) (fl := defaultFlags) (k := 0)
      (by decide))
  unfold casesNatT
  refine .zeta hd ?_
  simp only [csubst, csubstB, app2K, csubst_primN, List.length_nil, Nat.add_zero,
    Middle.FrontProg.csubst_lbLift_self]
  cases n with
  | zero =>
    obtain ⟨cd, hc, hn⟩ := H.bool true
    refine .iota (xargs := []) (br := ([], z)) H.block (by simpa [app2K, opBeq, op2, NatRes.toLB, boolT, mkApps] using hbeq) hc rfl
      (by simp [hn]) rfl ?_
    simpa [iotaRed, substl] using hr
  | succ k =>
    obtain ⟨cd, hc, hn⟩ := H.bool false
    refine .iota (xargs := []) (br := ([], .app s (app2K ``Nat.sub (enc (k + 1)) (primN 1))))
      H.block (by simpa [app2K, opBeq, op2, NatRes.toLB, boolT, mkApps] using hbeq) hc rfl (by simp [hn]) rfl ?_
    simpa [iotaRed, substl] using hr

/-- An application whose argument evaluates to an encoding evaluates as the application to the
encoding (the encoding evaluates only to itself, `evalS_enc_eq`). -/
theorem evalS_app_arg {R : LcnfProof.Sim.Realizer} {f a r : LBTerm} {k : Nat}
    (ha : LBEvalS R fl lenv a (enc k)) (h : LBEvalS R fl lenv (.app f (enc k)) r) :
    LBEvalS R fl lenv (.app f a) r := by
  cases h with
  | box h1 h2 => exact .box h1 ((evalS_enc_eq h2) ▸ ha)
  | beta h1 h2 h3 h4 => exact .beta h1 h2 ((evalS_enc_eq h3) ▸ ha) h4
  | fix h0 h1 h2 h3 h4 => exact .fix h0 h1 ((evalS_enc_eq h2) ▸ ha) h3 h4
  | fixValue h0 h1 h2 h3 h4 =>
    obtain rfl := evalS_enc_eq h2
    exact .fixValue h0 h1 ha h3 h4
  | fix' h0 h1 h2 h3 h4 => exact .fix' h0 h1 h2 ((evalS_enc_eq h3) ▸ ha) h4
  | construct h0 h1 h2 h3 h4 =>
    obtain rfl := evalS_enc_eq h4
    exact .construct h0 h1 h2 h3 ha
  | appCong h1 h2 h3 =>
    obtain rfl := evalS_enc_eq h3
    exact .appCong h1 h2 ha
  | atom h1 => simp [lbAtom] at h1
  | axPartial h1 h2 h3 h4 h5 =>
    obtain rfl := evalS_enc_eq h5
    exact .axPartial h1 h2 h3 h4 ha
  | axFull h1 h2 h3 h4 h5 h6 =>
    obtain rfl := evalS_enc_eq h5
    exact .axFull h1 h2 h3 h4 ha h6

/-- **`Nat.casesOn` on `0`** (`ErasesM.casesNat`, source rule `casesLitZero`): the discriminant
evaluates to `enc 0` and the zero branch to `r`. -/
theorem evalS_casesNat_zero (H : CasesEnvS defaultFlags lenv) {nn : BinderName} {d z s r : LBTerm}
    (hd : LBEvalS RNatS defaultFlags lenv d (enc 0)) (hz : LBEvalS RNatS defaultFlags lenv z r) :
    LBEvalS RNatS defaultFlags lenv (casesNatT nn d (lbLift 1 0 z) (lbLift 1 0 s)) r :=
  evalS_casesNat_body H hd (by simpa using hz)

/-- **`Nat.casesOn` on `k + 1`** (`ErasesM.casesNat`, source rule `casesLitSucc`): the
discriminant evaluates to `enc (k + 1)` and the successor branch applied to `enc k` to `r`;
`Nat.sub (k + 1) 1` is evaluated by the realizer. -/
theorem evalS_casesNat_succ (H : CasesEnvS defaultFlags lenv) {nn : BinderName}
    {d z s r : LBTerm} {k : Nat} (hd : LBEvalS RNatS defaultFlags lenv d (enc (k + 1)))
    (hs : LBEvalS RNatS defaultFlags lenv (.app s (enc k)) r) :
    LBEvalS RNatS defaultFlags lenv (casesNatT nn d (lbLift 1 0 z) (lbLift 1 0 s)) r := by
  have hsub := evalS_kernelOp2 (c := ``Nat.sub) (op := opSub) rfl rfl H.sub
    (Middle.LBoxNat.enc_self (k + 1)) (evalS_lit_small (lenv := lenv) (fl := defaultFlags) (k := 1)
      (by decide))
  have e : (opSub.f ([k + 1, 1])).toLB = enc k := by simp [opSub, op2, NatRes.toLB]
  rw [e] at hsub
  exact evalS_casesNat_body H hd (by simpa using evalS_app_arg hsub hs)

end Pipeline.Spec
