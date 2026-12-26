import PureVeir.Proof.SimCfgCases.CompleteKnot
import Middle.Contract.RunReach
import Middle.Contract.CompositeCfgRun
import Middle.Inline.InlPass
import Middle.InstSpec.Prune
import Middle.M4.CompositeD
import Middle.InstSpec.Chain
import Middle.FrontProg.Front
import Middle.Contract.Composite

/-!
# The checked tail of the route: refusal of programs whose checks fail

The correctness theorems of the route take decidable checks as hypotheses. `tailE l pq` runs the
last part of the route on the λ□ program `pq`: pass B with `Nat` builtins, the λpure passes and the
emitter. It computes the checks `natChecks` and `emitCheckN` and returns an error (`RouteErr`), and
no module, when a check or a pass fails. `tailE_ok`: an emitted module comes with these checks and
with the success of pass B and of the emitter.
-/

open Lean Lean.Compiler.LCNF Erasure EraseProof AsmNat
open Veir Veir.Data PureVeir.Compiler PureVeir.Proof
open Pipeline E2E.NatW E2E.NatE2E
open LcnfProof.PassB.N (LBEvalS RNatS evalS evalS_sound)

namespace Middle.RouteFix

/-! ## Canonical encodings of numbers -/

/-- The number `x` of a λ□ value that is the canonical encoding `enc x`: a `primInt` up to
`smallMax`, or a limb spine with binder `limbs` whose limbs are those of a number above
`smallMax`. -/
def encOf? : LBTerm → Option Nat
  | .prim ⟨.primInt, b⟩ => if b.toNat ≤ smallMax then some b.toNat else none
  | .lambda (.named s) body =>
    if s = "limbs" then
      match AsmNat.spine body with
      | some ds => if AsmNat.limbs (AsmNat.toNat ds) = ds ∧ smallMax < AsmNat.toNat ds then
          some (AsmNat.toNat ds) else none
      | none => none
    else none
  | _ => none

theorem mkApps_snoc (t a : LBTerm) (xs : List LBTerm) :
    EraseProof.mkApps t (xs ++ List.cons a List.nil) = .app (EraseProof.mkApps t xs) a := by
  induction xs generalizing t with
  | nil => rfl
  | cons x xs ih => exact ih (.app t x)

theorem primVal_eq {a : LBTerm} {d : Nat} (h : primVal? a = some d) : a = primN d := by
  cases a with
  | prim p =>
    obtain ⟨tg, bv⟩ := p
    cases tg
    simp only [primVal?, Option.some.injEq] at h
    subst h
    simp only [primN, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  | _ => simp [primVal?] at h

/-- A spine of `primInt`s is the application of `bvar 0` to the limbs. -/
theorem spine_eq : ∀ {b : LBTerm} {ds : List Nat}, AsmNat.spine b = some ds →
    b = EraseProof.mkApps (.bvar 0) (ds.map primN)
  | .bvar 0, ds, h => by simp only [AsmNat.spine, Option.some.injEq] at h; subst h; rfl
  | .app f a, ds, h => by
    simp only [AsmNat.spine] at h
    split at h
    · rename_i ds' d hf ha
      simp only [Option.some.injEq] at h
      subst h
      rw [List.map_append, List.map_cons, List.map_nil, mkApps_snoc, ← spine_eq hf, primVal_eq ha]
    · cases h
  | .bvar (_ + 1), _, h => by simp [AsmNat.spine] at h
  | .box, _, h | .fvar _, _, h | .lambda _ _, _, h | .letIn _ _ _, _, h | .const _, _, h
  | .construct _ _ _, _, h | .case _ _ _, _, h | .proj _ _, _, h | .fix _ _, _, h
  | .prim _, _, h => by simp [AsmNat.spine] at h

/-- **`encOf?` reads only canonical encodings.** -/
theorem encOf?_eq {w : LBTerm} {x : Nat} (h : encOf? w = some x) : w = enc x := by
  match w, h with
  | .prim ⟨.primInt, b⟩, h =>
    simp only [encOf?] at h
    split at h
    · rename_i hb
      simp only [Option.some.injEq] at h
      subst h
      rw [enc_small hb]
      simp only [primN, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    · cases h
  | .lambda (.named s) body, h =>
    simp only [encOf?] at h
    split at h
    · rename_i hs
      subst hs
      split at h
      · rename_i ds hds
        split at h
        · rename_i hc
          simp only [Option.some.injEq] at h
          subst h
          rw [enc_large hc.2, hc.1, limbVal, spine_eq hds]
          rfl
        · cases h
      · cases h
    · cases h

theorem encOf?_enc (x : Nat) : encOf? (enc x) = some x := by
  by_cases hx : x ≤ smallMax
  · rw [enc_small hx]
    have : x < 2 ^ 63 := by rw [smallMax_eq] at hx; omega
    simp only [encOf?, primN, BitVec.toNat_ofNat, Nat.mod_eq_of_lt this, hx, ↓reduceIte]
  · have hx' : machineMaxLiteral < x := by
      have h' : ¬ x ≤ machineMaxLiteral := hx
      omega
    rw [enc_large hx']
    have hs : smallMax < x := hx'
    simp only [limbVal, limbBinder, encOf?, ↓reduceIte,
      AsmNat.spine_mkApps _ _ (fun _ h => AsmNat.limbs_lt h), AsmNat.spine, Option.map_some,
      List.nil_append, AsmNat.toNat_limbs, hs, and_true, true_and]

/-! ## Errors -/

/-- The stage or check at which the checked route refuses a program. -/
inductive RouteErr where
  /-- The λ□ passes returned no program. -/
  | lbox
  /-- A decidable check of the composite is false (its name). -/
  | check (name : String)
  /-- Pass B failed. -/
  | passB (e : LcnfProof.PassB.PassBError)
  /-- The emitter or VeIR's parser failed. -/
  | emit (e : E2E.EmitErr)

def RouteErr.toString : RouteErr → String
  | .lbox => "λ□ passes: no program"
  | .check n => s!"check {n} is false"
  | .passB _ => "pass B failed"
  | .emit (.emit e) => s!"emitter: {e}"
  | .emit (.parse e) => s!"VeIR parser: {e.take 200}"

instance : ToString RouteErr := ⟨RouteErr.toString⟩

/-! ## The tail: `natChecks`, pass B, the λpure passes, the emitter, `emitCheckN` -/

/-- Pass B with `Nat` builtins, the λpure passes and the emitter on the λ□ program `pq`, with the
checks `natChecks` (before pass B) and `emitCheckN l` (after the emitter): the λpure declarations
and the VeIR program, or the refusal. -/
def tailE (l : Nat) (pq : GlobalDeclarations × LBTerm) :
    Except RouteErr (Array (Decl .impure) × VProgN) :=
  if LcnfProof.PassB.N.natChecks pq.1 pq.2 = false then .error (.check "natChecks") else
  match LcnfProof.PassB.N.passBOut pq.1 pq.2 with
  | .error e => .error (.passB e)
  | .ok out =>
    match emitCompileN (M4.m4Ds out.decls) with
    | .error e => .error (.emit e)
    | .ok q =>
      if emitCheckN l (M4.m4Ds out.decls) = false then .error (.check "emitCheckN")
      else .ok (M4.m4Ds out.decls, q)

/-- For every program that the tail emits, `natChecks` and `emitCheckN` hold, and pass B and the
emitter succeed. -/
theorem tailE_ok {l : Nat} {pq : GlobalDeclarations × LBTerm} {ds : Array (Decl .impure)}
    {q : VProgN} (h : tailE l pq = .ok (ds, q)) :
    ∃ out, LcnfProof.PassB.N.natChecks pq.1 pq.2 = true ∧
      LcnfProof.PassB.N.passBOut pq.1 pq.2 = .ok out ∧ ds = M4.m4Ds out.decls ∧
      emitCompileN ds = .ok q ∧ emitCheckN l ds = true := by
  unfold tailE at h
  split at h
  · cases h
  · rename_i hk
    split at h
    · cases h
    · rename_i out hout
      split at h
      · cases h
      · rename_i q' hq
        split at h
        · cases h
        · rename_i he
          simp only [Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨out, by simpa using hk, hout, rfl, hq, by simpa using he⟩

end Middle.RouteFix

namespace Middle.Inline

open Middle.RouteFix (RouteErr)

end Middle.Inline

namespace Middle.RouteFix

/-! ## the λ□ passes with `Nat`'s λ□ passes (`m4Prog`, `frontCheckS`) -/

/-- **The checked route with the λ□ passes with `Nat`'s λ□ passes**: `frontCheckS` of the front's output, the λ□
passes `m4Prog n`, and the tail `tailE l`. -/
def routeM4E (l n : Nat) (p : GlobalDeclarations × LBTerm) :
    Except RouteErr (Array (Decl .impure) × VProgN) :=
  if LBoxNat.frontCheckS p = false then .error (.check "frontCheckS") else
  match M4.m4Prog n p with
  | none => .error .lbox
  | some pq' => tailE l pq'

/-- **Every module `routeM4E` emits comes with the checks of `veir_m5_of_front`.** -/
theorem routeM4E_ok {l n : Nat} {p : GlobalDeclarations × LBTerm} {ds : Array (Decl .impure)}
    {q : VProgN} (h : routeM4E l n p = .ok (ds, q)) :
    ∃ pq' out, M4.m4Prog n p = some pq' ∧ LBoxNat.frontCheckS p = true ∧
      LcnfProof.PassB.N.natChecks pq'.1 pq'.2 = true ∧
      LcnfProof.PassB.N.passBOut pq'.1 pq'.2 = .ok out ∧ ds = M4.m4Ds out.decls ∧
      emitCompileN ds = .ok q ∧ emitCheckN l ds = true := by
  unfold routeM4E at h
  split at h
  · cases h
  · rename_i hc
    split at h
    · cases h
    · rename_i pq' hm
      obtain ⟨out, hk, hout, hds, hq, he⟩ := tailE_ok h
      exact ⟨pq', out, hm, by simpa using hc, hk, hout, hds, hq, he⟩

/-- **The checked route under the runtime contract** (`tail_c`). -/
theorem routeM4E_contract (C : Contract.RuntimeContract) {l n : Nat} {lenv : GlobalDeclarations}
    {tb : LBTerm} {ds : Array (Decl .impure)} {q : VProgN} {v : Nat}
    (hfront : LBEvalS RNatS defaultFlags lenv tb (enc v)) (h : routeM4E l n (lenv, tb) = .ok (ds, q)) :
    Contract.VeirNumC C l ds q v := by
  obtain ⟨pq', out, hm, hc, hk, hout, rfl, hq, he⟩ := routeM4E_ok h
  obtain ⟨_, hdp⟩ := LBoxNat.m4Prog_dp hm
  exact Contract.tail_c C l hk hout hq he
    (LBoxNat.m4Prog_evalS hm (LBoxNat.m5Check_of_front hc hdp) hfront)

/-! ## The λ□ passes of `InstSpec` (`m6Prog`, evaluation checks) -/

/-- The evaluation checks of `veir_m6_of_front`, decided: the input and the output of the λ□
passes evaluate within the fuel `k` to canonical encodings of the same number. -/
def evalCheck (k : Nat) (p pq' : GlobalDeclarations × LBTerm) : Option Nat :=
  match evalS RNatS k p.1 p.2, evalS RNatS k pq'.1 pq'.2 with
  | some w0, some w1 =>
    match encOf? w0, encOf? w1 with
    | some x0, some x1 => if x0 = x1 then some x0 else none
    | _, _ => none
  | _, _ => none

theorem evalCheck_some {k : Nat} {p pq' : GlobalDeclarations × LBTerm} {x : Nat}
    (h : evalCheck k p pq' = some x) :
    evalS RNatS k p.1 p.2 = some (enc x) ∧ evalS RNatS k pq'.1 pq'.2 = some (enc x) := by
  unfold evalCheck at h
  split at h
  · rename_i w0 w1 h0 h1
    split at h
    · rename_i x0 x1 e0 e1
      split at h
      · rename_i hx
        simp only [Option.some.injEq] at h
        subst h hx
        rw [h0, h1, encOf?_eq e0, encOf?_eq e1]
        exact ⟨rfl, rfl⟩
      · cases h
    · cases h
  · cases h

/-- **`veir_m6_of_front` for any λ□ passes**: only the evaluation checks `hS`, `hL` relate the
passes' result `pq'` to the front's program (`veir_m6_of_front` does not use its `hm`). -/
theorem veir_of_evalChecks (rt : LeanRt) (l k : Nat) {lenv : GlobalDeclarations} {tb : LBTerm}
    {pq' : GlobalDeclarations × LBTerm} {out : LcnfProof.PassB.PassBOut} {q : VProgN} {v : Nat}
    (hfront : LBEvalS RNatS defaultFlags lenv tb (enc v))
    (hS : (evalS RNatS k lenv tb).isSome = true)
    (hL : evalS RNatS k pq'.1 pq'.2 = evalS RNatS k lenv tb)
    (hk : LcnfProof.PassB.N.natChecks pq'.1 pq'.2 = true)
    (hout : LcnfProof.PassB.N.passBOut pq'.1 pq'.2 = .ok out)
    (hq : emitCompileN (M4.m4Ds out.decls) = .ok q) (he : emitCheckN l (M4.m4Ds out.decls) = true) :
    M4.VeirNum rt l (M4.m4Ds out.decls) q v := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hS
  have e : w = enc v := AsmNat.LBEvalD.deterministic (evalS_sound hw).toD hfront.toD
  subst e
  rw [← hL] at hw
  exact M4.tail_m4 rt l hk hout hq he (evalS_sound hw)

end Middle.RouteFix
