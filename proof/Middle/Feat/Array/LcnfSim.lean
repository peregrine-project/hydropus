import Middle.Feat.Array.Lcnf
import LcnfProof.Sim.Builtins
import LcnfProof.Sim.Simulation

/-!
# The `Array` builtins in the LCNF front's simulation

The forward simulation of the LCNF front (`LcnfProof.Sim.simulation`) is stated for
every program `P` and realizer `R`; what it needs of a builtin is the field `prim` of `GlobalsOk`:
its head is an axiom that `R` implements with the builtin's arity, and on arguments related by the
value relation `V` the realizer returns a term related to the builtin's result. The front's own
instance (`GlobalsEnv.globalsOk`) is for the `Nat` builtins and the realizer `natRealizer`.

This file discharges that obligation for every `Array` operation of the realiser table, with the
LCNF builtin read off the table (`gFOVS`: `Lcnf.lean`'s `gFOV` with the realizer's signature
checks) and the kernel front's realizer `RAI sig` (`gFO`):

* `NsAgree Γ ns`: the named signature agrees with the program's constructors (`ctorTab`, `Γ.C`),
  as the eraser registers them.
* `toLB_of_V`: a value related by `V` to a λ□ term, read as a first-order value in the signature,
  is related to that value's λ□ encoding (the term is the encoding).
* `V_toV`: the LCNF value of a first-order value in the signature is related by `V` to its λ□
  encoding.
* `prim_V`: the realizer's function on related arguments returns a term related to the builtin's
  result (the last conjunct of the field `prim` of `GlobalsOkX`).
* `progA`, `RA`, `GlobalsEnvA.globalsOk`: the program with the `Array` builtins appended to the
  `Nat` builtins of `progOfComps`, the realizer `RAI` before `natRealizer`, and `GlobalsOk` for
  them: the simulation theorem applies to programs with `Array` operations.
-/

open Lean Lean.Compiler.LCNF EraseProof Erasure Erasure.FromLCNF
open LcnfProof (Val Prog ctorTab natTerm natBound natPrims63 builtinNames progOfComps declParams
  readback resultBounded natPrims_isSome_iff)
open LcnfProof.Sim

namespace Middle.Feat.Array

open Middle.MachineFrag

/-! ## The LCNF builtin with the realizer's checks -/

/-- The LCNF builtin of a table function, with the checks of the realizer `gFO`: the arguments and
the result are first-order values of the signature `sig`. -/
def gFOVS (ns : NSig) (sig : Sig) (f : List FV → Option FV) (ws : List Val) : Option Val :=
  match decFVVs ns ws with
  | some xs =>
    if FV.oks sig xs then
      match f xs with
      | some r => if r.ok sig then FV.toV ns r else none
      | none => none
    else none
  | none => none

/-- **The LCNF bodies of the operations of the realiser table**, with the realizer's checks. -/
def lcnfPrimsAIS (ns : NSig) (sig : Sig) (n : Name) : Option (Nat × (List Val → Option Val)) :=
  (aiOps.find? fun e => e.1 == n).map fun e => (e.2.1, gFOVS ns sig e.2.2)

/-- The named signature agrees with the constructors of the program: each name is a constructor
of `Γ.C` (not `Nat.zero`, `Nat.succ`) whose `ctorTab` entry has the inductive and index of the
signature and as many parameters and fields as its number of arguments. -/
def NsAgree (Γ : Ctx) (ns : NSig) : Prop :=
  ∀ e ∈ ns, e.1 ≠ ``Nat.zero ∧ e.1 ≠ ``Nat.succ ∧ Γ.C e.1 ∧
    ∃ np nf, ctorTab Γ.F e.1 = some (e.2.1, e.2.2.1, np, nf) ∧ np + nf = e.2.2.2

section
variable {Γ : Ctx} {Xc : Name → Prop} {ns : NSig} {sig : Sig}

theorem natTerm_toLB {n : Nat} (h : n ≤ AsmNat.smallMax) : natTerm n = (FV.nat n).toLB := by
  simp [FV.toLB, AsmNat.enc, h, natTerm, AsmNat.primN]

theorem smallMax_lt_natBound {n : Nat} (h : n ≤ AsmNat.smallMax) : n < natBound := by
  rw [AsmNat.smallMax_eq] at h
  simp only [natBound]
  omega

mutual
/-- **The λ□ term of a decoded value is its encoding.** -/
theorem toLB_of_V (hA : NsAgree Γ ns) :
    ∀ (x : FV) {v : Val} {t : LBTerm}, VX Γ Xc v t → decFVV ns v = some x → x.ok sig = true →
      t = x.toLB
  | .nat n, v, t, hV, hd, hok => by
    cases v with
    | nat m =>
      simp only [decFVV, Option.some.injEq, FV.nat.injEq] at hd
      subst hd
      obtain ⟨rfl, -⟩ := hV.nat_inv
      simp only [FV.ok, decide_eq_true_eq] at hok
      exact natTerm_toLB hok
    | ctor nm args =>
      simp only [decFVV] at hd
      split at hd <;> simp at hd
    | _ => simp [decFVV] at hd
  | .box, v, t, hV, hd, _ => by
    cases v with
    | erased => exact hV.erased_inv
    | ctor nm args =>
      simp only [decFVV] at hd
      split at hd <;> simp at hd
    | _ => simp [decFVV] at hd
  | .ctor i c xs, v, t, hV, hd, hok => by
    cases v with
    | ctor nm args =>
      simp only [decFVV] at hd
      split at hd
      · rename_i i' c' xs' hc hxs
        simp only [Option.some.injEq, FV.ctor.injEq] at hd
        obtain ⟨rfl, rfl, rfl⟩ := hd
        obtain ⟨ind, cidx, np, nf, ts', -, -, htab, -, -, hvl, rfl⟩ := hV.ctor_inv
        unfold nsCtor at hc
        obtain ⟨e, he, he2⟩ := Option.map_eq_some_iff.mp hc
        have hem := List.mem_of_find?_eq_some he
        have hp := List.find?_some he
        simp only [Bool.and_eq_true, beq_iff_eq] at hp
        simp only [Prod.mk.injEq] at he2
        obtain ⟨-, -, -, np', nf', htab', -⟩ := hA e hem
        rw [hp.1, htab, he2.1, he2.2] at htab'
        simp only [Option.some.injEq, Prod.mk.injEq] at htab'
        obtain ⟨rfl, rfl, -, -⟩ := htab'
        simp only [FV.ok, Bool.and_eq_true] at hok
        rw [toLBs_of_VL hA _ hvl hxs hok.2]
        simp [FV.toLB, FV.toLBs_eq]
      · cases hd
    | _ => simp [decFVV] at hd

theorem toLBs_of_VL (hA : NsAgree Γ ns) :
    ∀ (xs : List FV) {vs : List Val} {ts : List LBTerm}, VLX Γ Xc vs ts → decFVVs ns vs = some xs →
      FV.oks sig xs = true → ts = xs.map FV.toLB
  | List.nil, vs, ts, hV, hd, _ => by
    cases hV with
    | nil => rfl
    | cons _ _ =>
      simp only [decFVVs] at hd
      split at hd <;> simp at hd
  | x :: xs, vs, ts, hV, hd, hok => by
    cases hV with
    | nil => simp [decFVVs] at hd
    | cons hv hl =>
      simp only [decFVVs] at hd
      split at hd
      · rename_i x' xs' hx hxs
        simp only [Option.some.injEq, List.cons.injEq] at hd
        obtain ⟨rfl, rfl⟩ := hd
        simp only [FV.oks, Bool.and_eq_true] at hok
        rw [toLB_of_V hA _ hv hx hok.1, toLBs_of_VL hA _ hl hxs hok.2]
        rfl
      · cases hd
end

mutual
/-- **The LCNF value of a first-order value is related to its encoding.** -/
theorem V_toV (hA : NsAgree Γ ns) :
    ∀ (x : FV) {v : Val}, FV.toV ns x = some v → x.ok sig = true → VX Γ Xc v x.toLB
  | .nat n, v, h, hok => by
    simp only [FV.toV, Option.some.injEq] at h
    subst h
    simp only [FV.ok, decide_eq_true_eq] at hok
    rw [← natTerm_toLB hok]
    exact .nat (smallMax_lt_natBound hok)
  | .box, v, h, _ => by
    simp only [FV.toV, Option.some.injEq] at h
    subst h
    exact .erased
  | .ctor i c xs, v, h, hok => by
    simp only [FV.toV] at h
    split at h
    · rename_i nm vs hnm hvs
      simp only [Option.some.injEq] at h
      subst h
      unfold nsName at hnm
      obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp hnm
      have hem := List.mem_of_find?_eq_some he
      have hp := List.find?_some he
      simp only [Bool.and_eq_true, beq_iff_eq] at hp
      obtain ⟨⟨hi, hc⟩, hn⟩ := hp
      have hi := indEq_eq hi
      obtain ⟨hz, hs, hC, np, nf, htab, hnf⟩ := hA e hem
      simp only [FV.ok, Bool.and_eq_true] at hok
      have hvl := VL_toVs hA xs hvs hok.2
      rw [hi, hc] at htab
      simp only [FV.toLB, FV.toLBs_eq]
      exact .ctor hz hs htab hC (by rw [toVs_length hvs, ← hn, hnf]) hvl
    · cases h

theorem VL_toVs (hA : NsAgree Γ ns) :
    ∀ (xs : List FV) {vs : List Val}, FV.toVs ns xs = some vs → FV.oks sig xs = true →
      VLX Γ Xc vs (xs.map FV.toLB)
  | List.nil, vs, h, _ => by
    simp only [FV.toVs, Option.some.injEq] at h
    subst h
    exact .nil
  | x :: xs, vs, h, hok => by
    simp only [FV.toVs] at h
    split at h
    · rename_i v vs' hv hvs
      simp only [Option.some.injEq] at h
      subst h
      simp only [FV.oks, Bool.and_eq_true] at hok
      exact .cons (V_toV hA x hv hok.1) (VL_toVs hA xs hvs hok.2)
    · cases h
end

/-- **The realizer on related arguments**: if the LCNF builtin of a table function returns `r`
on values related to `ts`, the realizer's function returns a term related to `r`. -/
theorem prim_V (hA : NsAgree Γ ns) {f : List FV → Option FV} {ws : List Val} {ts : List LBTerm}
    {r : Val} (hvl : VLX Γ Xc ws ts) (hf : gFOVS ns sig f ws = some r) :
    ∃ t, gFO sig f ts = some t ∧ VX Γ Xc r t := by
  unfold gFOVS at hf
  split at hf
  · rename_i xs hxs
    split at hf
    · rename_i hoks
      split at hf
      · rename_i r' hr'
        split at hf
        · rename_i hrok
          have hts := toLBs_of_VL hA xs hvl hxs hoks
          subst hts
          exact ⟨r'.toLB, gFO_toLB ((FV.oks_iff sig xs).mp hoks) hr' hrok, V_toV hA r' hf hrok⟩
        · cases hf
      · cases hf
    · cases hf
  · cases hf

end

/-! ## The program with the `Array` builtins -/

/-- Every operation of the table has a positive arity. -/
theorem aiOps_ar_pos : ∀ e ∈ aiOps, 0 < e.2.1 := by
  intro e he
  simp only [aiOps, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl <;> decide

/-- Every operation of the table is the entry that the realizer finds by its kernel name. -/
theorem aiOps_table : ∀ e ∈ aiOps, aiTable (toKername e.1) = some e.2 := by
  intro e he
  simp only [aiOps, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl <;> rfl

/-- No `Nat` builtin of the LCNF front is an operation of the table, by Lean or kernel name. -/
theorem builtin_not_ai : ∀ c ∈ builtinNames,
    aiOps.find? (fun e => e.1 == c) = none ∧ aiTable (toKername c) = none := by
  intro c hc
  simp only [builtinNames, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩

/-- The builtins of a program with operations of the table: their LCNF bodies (`lcnfPrimsAIS`),
else the `Nat` builtins `natPrims63`. -/
def primsA (ns : NSig) (sig : Sig) (c : Name) : Option (Nat × (List Val → Option Val)) :=
  match lcnfPrimsAIS ns sig c with
  | some r => some r
  | none => natPrims63 c

/-- `progOfComps` with the builtins `primsA`. -/
def progA (ns : NSig) (sig : Sig) (find? : Name → Option ConstantInfo) (comps : List Component) :
    Prog :=
  { progOfComps find? comps with prim? := primsA ns sig }

/-- The realizer of a program with operations of the table: `RAI`'s functions (`RFO sig aiTable`),
else `natRealizer`. -/
def RA (sig : Sig) (F : Name → Option ConstantInfo) : Realizer :=
  Middle.LBoxNat.orR (RFO sig aiTable) (natRealizer F)

/-- **The facts about the translated environment for a program with operations of the table**:
`GlobalsEnv`, with the heads of the table's operations as axioms too, and the named signature in
agreement with the program's constructors. -/
structure GlobalsEnvA (Γ : Ctx) (ns : NSig) (sig : Sig) (comps : List Component)
    (lenv : GlobalDeclarations) : Prop where
  decl : ∀ c, Γ.D c = (progA ns sig Γ.F comps).decl? c
  arity : ∀ c, Γ.Ar c = (primsA ns sig c).map (·.1)
  code : ∀ c h d body, Γ.H c h → Γ.D c = some d → d.value = .code body →
    DeclHead Γ lenv (declParams d) body h
  prim : ∀ c h, Γ.H c h → Γ.D c = none → (∀ ci, Γ.F c = some (.ctorInfo ci) → False) →
    c ≠ ``Nat.succ →
    (c ∈ builtinNames ∨ (aiOps.find? fun e => e.1 == c).isSome) ∧ h = .const (toKername c) ∧
      lookupConst lenv (toKername c) = some ⟨none⟩
  decidable : ∃ ind cidx, ctorTab Γ.F ``Decidable.intro = some (ind, cidx, 1, 2)
  resC : ∀ c h, Γ.H c h → Γ.D c = none → c ∈ boolBuiltins →
    Γ.C ``Bool.false ∧ Γ.C ``Bool.true ∧ (c ∈ decBuiltins → Γ.C ``Decidable.intro)
  agree : NsAgree Γ ns

theorem GlobalsEnvA.globalsOk {Γ : Ctx} {ns : NSig} {sig : Sig} {comps : List Component}
    {lenv : GlobalDeclarations} (henv : EnvOk Γ lenv) (hg : GlobalsEnvA Γ ns sig comps lenv) :
    GlobalsOk Γ (progA ns sig Γ.F comps) (RA sig Γ.F) lenv where
  decl := hg.decl
  arity := hg.arity
  code := hg.code
  prim := by
    intro c h hh hd hnc hns
    obtain ⟨hmem, rfl, hax⟩ := hg.prim c h hh hd hnc hns
    cases hf : aiOps.find? (fun e => e.1 == c) with
    | some e =>
      have hem := List.mem_of_find?_eq_some hf
      have hec : e.1 = c := by simpa using List.find?_some hf
      have hP : primsA ns sig c = some (e.2.1, gFOVS ns sig e.2.2) := by
        simp [primsA, lcnfPrimsAIS, hf]
      have hR : RA sig Γ.F (toKername c) = some (e.2.1, gFO sig e.2.2) := by
        have := aiOps_table e hem
        rw [hec] at this
        simp [RA, Middle.LBoxNat.orR, RFO, this]
      refine ⟨e.2.1, gFOVS ns sig e.2.2, toKername c, gFO sig e.2.2, hP, aiOps_ar_pos e hem, rfl,
        hax, hR, ?_⟩
      intro vs ts r hvl _ hfr
      exact prim_V hg.agree hvl hfr
    | none =>
      have hb : c ∈ builtinNames := by
        rcases hmem with h | h
        · exact h
        · rw [hf] at h
          cases h
      obtain ⟨⟨ar, f0⟩, hf0⟩ := Option.isSome_iff_exists.1 ((natPrims_isSome_iff c).2 hb)
      obtain ⟨har, hshape⟩ := natPrims_shape hf0
      have hns' : (c == ``Nat.succ) = false := beq_false_of_ne hns
      let f : List Val → Option Val := fun vs =>
        (f0 vs).bind fun v => if resultBounded v then some v else none
      refine ⟨ar, f, toKername c, fun ts => do
          let vs ← ts.mapM decodeArg
          let v ← f vs
          pure (readback Γ.F v), ?_, har, rfl, hax, ?_, ?_⟩
      · show primsA ns sig c = some (ar, f)
        simp only [primsA, lcnfPrimsAIS, hf, Option.map_none, natPrims63, hns', hf0,
          Bool.false_eq_true, ite_false, Option.map_some]
        rfl
      · have hnt := (builtin_not_ai c hb).2
        simp only [RA, Middle.LBoxNat.orR, RFO, hnt, Option.map_none, natRealizer,
          builtin_find c hb, natPrims63, hns', hf0]
        rfl
      · intro vs ts r hvl _ hfr
        simp only [f, Option.bind_eq_some_iff] at hfr
        obtain ⟨r0, hr0, hb'⟩ := hfr
        split at hb'
        · rename_i hbd
          cases hb'
          obtain ⟨hnats, hres⟩ := hshape vs _ hr0
          refine ⟨readback Γ.F r, ?_,
            V_readback_res henv hg.decidable (hg.resC c _ hh hd) hres hbd⟩
          simp [f, decode_nats hvl hnats, hr0, hbd]
        · cases hb'

/-! ## Witness: the hypotheses of `GlobalsEnvA` are satisfiable -/

/-- An inductive with one universe-free block, for the witness. -/
def wInd (n : Name) (ctors : List Name) (np : Nat) : ConstantInfo :=
  .inductInfo (InductiveVal.mk (ConstantVal.mk n List.nil (.sort 1)) np 0 (n :: List.nil) ctors 0
    false false false)

/-- A constructor, for the witness. -/
def wCtor (n ind : Name) (cidx np nf : Nat) : ConstantInfo :=
  .ctorInfo (ConstructorVal.mk (ConstantVal.mk n List.nil (.sort 1)) ind cidx np nf false)

/-- The constants of the witness: `List`, `Array` and `Decidable` with their constructors, with
the numbers of parameters and fields of Lean's declarations. -/
def wF (n : Name) : Option ConstantInfo :=
  if n == ``List then some (wInd ``List (``List.nil :: ``List.cons :: List.nil) 1)
  else if n == ``List.nil then some (wCtor ``List.nil ``List 0 1 0)
  else if n == ``List.cons then some (wCtor ``List.cons ``List 1 1 2)
  else if n == ``Array then some (wInd ``Array (``Array.mk :: List.nil) 1)
  else if n == ``Array.mk then some (wCtor ``Array.mk ``Array 0 1 1)
  else if n == ``Decidable then some (wInd ``Decidable (``Decidable.intro :: List.nil) 1)
  else if n == ``Decidable.intro then some (wCtor ``Decidable.intro ``Decidable 0 1 2)
  else none

/-- The named signature of the witness: the constructors of `List` and `Array`. -/
def wNS : NSig :=
  (``List.nil, listInd, 0, 1) :: (``List.cons, listInd, 1, 3) :: (``Array.mk, arrInd, 0, 2) ::
    List.nil

/-- The context of the witness: no global name has a head (a program of constructors only). -/
def wCtx (sig : Sig) : Ctx where
  F := wF
  H := fun _ _ => False
  boolInd := AsmNat.boolInd
  D := (progA wNS sig wF List.nil).decl?
  Ar := fun c => (primsA wNS sig c).map (·.1)
  C := fun _ => True

/-- **`GlobalsEnvA` is satisfiable**, with the named signature of `List` and `Array` in agreement
with constants that have Lean's numbers of parameters and fields. -/
theorem witness_globalsEnvA (sig : Sig) (lenv : GlobalDeclarations) :
    GlobalsEnvA (wCtx sig) wNS sig List.nil lenv where
  decl _ := rfl
  arity _ := rfl
  code _ _ _ _ hh := hh.elim
  prim _ _ hh := hh.elim
  decidable := ⟨_, _, rfl⟩
  resC _ _ hh := hh.elim
  agree := by
    intro e he
    simp only [wNS, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · exact ⟨by decide, by decide, trivial, 1, 0, rfl, rfl⟩
    · exact ⟨by decide, by decide, trivial, 1, 2, rfl, rfl⟩
    · exact ⟨by decide, by decide, trivial, 1, 1, rfl, rfl⟩

end Middle.Feat.Array
