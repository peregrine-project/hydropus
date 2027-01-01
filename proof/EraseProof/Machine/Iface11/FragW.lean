import EraseProof.Machine.Iface11.MutualV
import EraseProof.Machine.Iface10.FragR
import EraseProof.Machine.Iface10.CasesCex
import EraseProof.Machine.Iface11.RecT

/-!
# The fragment `QW` of source terms

`fragQWB` is a Boolean test on source terms, with one arm per constructor of `Lean.Expr`; `QW` is the
set of terms that pass it. The test admits:

* the constants that pass `constQWB`: those of the closure other than quotient constants and
  `Int.casesOn`; among the recursors only those that pass `recSimpleB`, `Nat.rec` when it passes
  `natRecOKB`, and, if the parameter `RecFlag` is set, those that pass `recSimpleT1B`;
* a `Nat.casesOn` spine whose successor alternative is a λ or a free variable (a constant
  alternative is excluded; `Iface3/T9Cex.lean` has a counterexample);
* a `Nat.rec` spine whose motive passes `motRecB`: `Iface14.motFragB`, or, if the parameter is set, any λ
  over a Π-type. No argument of an application may be λs
  over the bare constant `Nat.rec` (`natRecTailB`).

The file proves the conditions on the fragment that the steps of the traversal ask: closure under
subterms and under instantiation of a binder by a free variable (`hQm_QW`, `hQl_QW`, `hQv_QW`,
`hQb_QW`, `hQp_QW`, `hQapp_QW`), closure of the arguments under application to a variable
(`hQfvapp_QW`), and the conditions on `casesOn`, `Nat.succ`, recursor and constant heads
(`fragCasesNV_QW`, `hsuccQ_QW`, `recHead_QW`, `hTypRN_QW`, `hhead_QW`). The oracle premise
`CasesNatOracleMW` is not proved here.

Counterpart: the fragment test of the eraser (`Erasure.declExclusion`); none in CertiRocq or
MetaRocq.
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec EraseProof.MachineEnv Middle.FrontProg.Closed
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.Machine.Iface11

open EraseProof.Machine EraseProof.Machine.Trav EraseProof.Machine.Trav.M Steps TravFrame
  EraseProof.Machine.Iface4 EraseProof.Machine.Iface6 EraseProof.Machine.Iface9
  EraseProof.Machine.Iface10

/-- Whether a term is a `Nat.casesOn` spine with exactly three arguments. -/
def natCases3B : Lean.Expr → Bool
  | .app (.app (.app (.const c _) _) _) _ => c == ``Nat.casesOn
  | _ => false

/-- Whether a term is a λ or a free variable. -/
def succAltShapeB : Lean.Expr → Bool
  | .lam .. => true
  | .fvar _ => true
  | _ => false

/-- Whether a type is a Π-type into a sort. -/
def motTyB : Lean.Expr → Bool
  | .forallE _ _ (.sort _) _ => true
  | _ => false

/-- The check of `Iface14.NatRecMotiveTy`. -/
def natRecMotiveTyB (rv : RecursorVal) : Bool :=
  rv.numParams == 0 && match rv.type with
    | .forallE _ d _ _ => motTyB d
    | _ => false

/-- **The check on the recursor of `Nat`**: its block is `Nat` alone, its type starts
with the motive, and its induction hypotheses are about the last fields. -/
def natRecOKB (view : EnvView) (cfg : ErasureConfig) (decls : List ConstantInfo)
    (rv : RecursorVal) : Bool :=
  natRecMotiveTyB rv && decide (rv.all = [``Nat]) &&
    match (evalEnvOf view cfg decls).recBlock? rv with
    | some ([_], cvs) =>
      match recShape rv.numParams rv.numMotives rv.type (cvs.map (·.numFields)) with
      | some (_, minors) =>
        decide (∀ mi ∈ minors, mi.ihs.map (fun h => (h.field, h.binders)) =
          (List.range' (mi.fields.length - mi.ihs.length) mi.ihs.length).map fun f => (f, []))
      | none => false
    | _ => false

/-- Whether a term is the constant `Nat.rec`, a recursor of the closure. -/
def natRecConstB (decls : List ConstantInfo) : Lean.Expr → Bool
  | .const c _ => c == ``Nat.rec &&
      match findDecl decls ``Nat.rec with
      | some (.recInfo _) => true
      | _ => false
  | _ => false

/-- Whether a term is λs over the constant `Nat.rec`. -/
def natRecTailB (decls : List ConstantInfo) : Lean.Expr → Bool
  | .lam _ _ b _ => natRecTailB decls b
  | .const c us => natRecConstB decls (.const c us)
  | _ => false

-- `RecFlag` has a default instance and the lemmas are for every instance.
set_option linter.concreteInstances false

/-- **The parameter of the fragment test**. `anyOrder`: it admits the recursors in `RecSimpleT1`,
whose induction hypotheses are about any fields (a constructor with a recursive field before an ordinary
one). `anyPi`: it admits a motive of `Nat.rec` with any Π-type as its body (`Iface14.motForallB`), as
`fun x => (y : α) → h y < x → motive y` in `WellFounded.Nat.fix`. `typed`: of the recursors in
`RecSimpleT1` it admits only those that pass `route6SB`, which gives the typing of the arguments of their
spines (`Iface17/HookS.lean`). The defaults are `false`. -/
class RecFlag where
  anyOrder : Bool
  anyPi : Bool
  typed : Bool

/-- The default: recursors in the simple shape (`Iface10.RecSimple`) and motives that pass
`Iface14.motFragB` only. -/
instance (priority := low) recFlagSimple : RecFlag := ⟨false, false, false⟩

/-- Also the recursors in `RecSimpleT1`. -/
abbrev recFlagOrder : RecFlag := ⟨true, false, false⟩

/-- The wider test: also the recursors in `RecSimpleT1` and the motives over any Π-type. -/
abbrev recFlagAny : RecFlag := ⟨true, true, false⟩

/-- The test of the front: also the recursors in `RecSimpleT1` that pass `route6SB`, and the motives over
any Π-type. -/
abbrev recFlagTyped : RecFlag := ⟨true, true, true⟩

/-- The test on the motive of `Nat.rec`: `Iface14.motFragB`, or, under `RecFlag.anyPi`, a λ over a Π-type. -/
def motRecB [RecFlag] (decls : List ConstantInfo) (m : Lean.Expr) : Bool :=
  Iface14.motFragB decls m || (RecFlag.anyPi && Iface14.motForallB m)

theorem motRecB_instantiate1' [RecFlag] {decls : List ConstantInfo} (x : Lean.Expr) {m : Lean.Expr}
    (d : Nat) (h : motRecB decls m = true) : motRecB decls (m.instantiate1' x d) = true := by
  simp only [motRecB, Bool.or_eq_true, Bool.and_eq_true] at h ⊢
  exact h.imp (Iface14.motFragB_instantiate1' x d) (.imp_right (Iface14.motForallB_instantiate1' x d))

theorem motOKB_of_rec [RecFlag] {decls : List ConstantInfo} {m : Lean.Expr}
    (h : motRecB decls m = true) : Iface14.motOKB decls m = true := by
  simp only [motRecB, Bool.or_eq_true, Bool.and_eq_true] at h
  exact h.elim Iface14.motOKB_of_frag fun h => Iface14.motOKB_of_forall h.2

/-- The constants the fragment admits: those of the closure other than quotient constants and,
without `ErasureConfig.intCtors`, `Int.casesOn`, where a recursor has to pass `recSimpleB`, or be
`Nat.rec` and pass `natRecOKB`, or,
under `RecFlag.anyOrder`, pass `recSimpleT1B` and, under `RecFlag.typed`, also `route6SB`. -/
def constQWB [RecFlag] (view : EnvView) (cfg : ErasureConfig) (decls : List ConstantInfo) (c : Name) :
    Bool :=
  match findDecl decls c with
  | some (.recInfo rv) => recSimpleB view cfg decls c rv ||
      ((c == ``Nat.rec && natRecOKB view cfg decls rv) ||
        (RecFlag.anyOrder && recSimpleT1B view cfg decls c rv &&
          (!RecFlag.typed || route6SB view decls rv)))
  | some (.quotInfo _) => false
  | some _ => cfg.intCtors || decide (c ≠ ``Int.casesOn)
  | none => false

/-- **The fragment test**, one arm per constructor of `Lean.Expr`. A constant passes `constQWB`; at an
application of a `Nat.casesOn` spine with three arguments the argument, the successor alternative, is
a λ or a free variable; the first argument of `Nat.rec`, the motive, passes `motRecB`; and no
argument is λs over the bare constant `Nat.rec`. -/
def fragQWB [RecFlag] (view : EnvView) (cfg : ErasureConfig) (decls : List ConstantInfo) :
    Lean.Expr → Bool
  | .bvar _ => true
  | .fvar _ => true
  | .mvar _ => false
  | .sort _ => true
  | .const c _ => constQWB view cfg decls c
  | .app f a => fragQWB view cfg decls f && fragQWB view cfg decls a &&
      ((!natCases3B f || succAltShapeB a) &&
        ((!natRecConstB decls f || motRecB decls a) && !natRecTailB decls a))
  | .lam _ t b _ => fragQWB view cfg decls t && fragQWB view cfg decls b
  | .forallE _ t b _ => fragQWB view cfg decls t && fragQWB view cfg decls b
  | .letE _ t v b _ => fragQWB view cfg decls t && fragQWB view cfg decls v &&
      fragQWB view cfg decls b
  | .lit (.natVal k) => decide (k ≤ machineMaxLiteral)
  | .lit (.strVal _) => false
  | .mdata _ e => fragQWB view cfg decls e
  | .proj _ _ b => fragQWB view cfg decls b

/-- The fragment of the test. -/
def QW [RecFlag] (view : EnvView) (cfg : ErasureConfig) (decls : List ConstantInfo) (e : Lean.Expr) :
    Prop :=
  fragQWB view cfg decls e = true

section
variable {view : EnvView} {cfg : ErasureConfig} {decls : List ConstantInfo}

/-- `natCases3B` does not see the difference between a bound and a free variable. -/
theorem natCases3B_instantiate1' (y : FVarId) (f : Lean.Expr) (d : Nat) :
    natCases3B (f.instantiate1' (.fvar y) d) = natCases3B f := by
  match f with
  | .app (.app (.app (.const c us) m) n) z => rfl
  | .app (.app (.app (.bvar i) m) n) z =>
    simp only [Lean.Expr.instantiate1']
    split
    · rfl
    · split <;> rfl
  | .app (.app (.app (.fvar _) _) _) _ => rfl
  | .app (.app (.app (.mvar _) _) _) _ => rfl
  | .app (.app (.app (.sort _) _) _) _ => rfl
  | .app (.app (.app (.app _ _) _) _) _ => rfl
  | .app (.app (.app (.lam ..) _) _) _ => rfl
  | .app (.app (.app (.forallE ..) _) _) _ => rfl
  | .app (.app (.app (.letE ..) _) _) _ => rfl
  | .app (.app (.app (.lit _) _) _) _ => rfl
  | .app (.app (.app (.mdata ..) _) _) _ => rfl
  | .app (.app (.app (.proj ..) _) _) _ => rfl
  | .app (.app (.bvar i) _) _ =>
    simp only [Lean.Expr.instantiate1']
    split
    · rfl
    · split <;> rfl
  | .app (.app (.fvar _) _) _ => rfl
  | .app (.app (.mvar _) _) _ => rfl
  | .app (.app (.sort _) _) _ => rfl
  | .app (.app (.const ..) _) _ => rfl
  | .app (.app (.lam ..) _) _ => rfl
  | .app (.app (.forallE ..) _) _ => rfl
  | .app (.app (.letE ..) _) _ => rfl
  | .app (.app (.lit _) _) _ => rfl
  | .app (.app (.mdata ..) _) _ => rfl
  | .app (.app (.proj ..) _) _ => rfl
  | .app (.bvar i) _ =>
    simp only [Lean.Expr.instantiate1']
    split
    · rfl
    · split <;> rfl
  | .app (.fvar _) _ => rfl
  | .app (.mvar _) _ => rfl
  | .app (.sort _) _ => rfl
  | .app (.const ..) _ => rfl
  | .app (.lam ..) _ => rfl
  | .app (.forallE ..) _ => rfl
  | .app (.letE ..) _ => rfl
  | .app (.lit _) _ => rfl
  | .app (.mdata ..) _ => rfl
  | .app (.proj ..) _ => rfl
  | .bvar i =>
    simp only [Lean.Expr.instantiate1']
    split
    · rfl
    · split <;> rfl
  | .fvar _ => rfl
  | .mvar _ => rfl
  | .sort _ => rfl
  | .const .. => rfl
  | .lam .. => rfl
  | .forallE .. => rfl
  | .letE .. => rfl
  | .lit _ => rfl
  | .mdata .. => rfl
  | .proj .. => rfl

/-- A λ or a free variable stays one under the instantiation by a free variable. -/
theorem succAltShapeB_instantiate1' (y : FVarId) {a : Lean.Expr} (d : Nat)
    (h : succAltShapeB a = true) : succAltShapeB (a.instantiate1' (.fvar y) d) = true := by
  match a, h with
  | .lam .., _ => rfl
  | .fvar _, _ => rfl

/-- `natRecConstB` does not see the instantiation of a bound variable by a free one. -/
theorem natRecConstB_instantiate1' (y : FVarId) (f : Lean.Expr) (d : Nat) :
    natRecConstB decls (f.instantiate1' (.fvar y) d) = natRecConstB decls f := by
  cases f with
  | bvar i =>
    simp only [Lean.Expr.instantiate1']
    split
    · rfl
    · split <;> rfl
  | _ => rfl

/-- `natRecTailB` does not see the instantiation of a bound variable by a free one. -/
theorem natRecTailB_instantiate1' (y : FVarId) (f : Lean.Expr) : ∀ d : Nat,
    natRecTailB decls (f.instantiate1' (.fvar y) d) = natRecTailB decls f := by
  induction f with
  | lam _ t b _ _ ihb => intro d; exact ihb (d + 1)
  | bvar i =>
    intro d
    simp only [Lean.Expr.instantiate1']
    split
    · rfl
    · split <;> rfl
  | _ => intro d; rfl

/-- A term that is not λs over `Nat.rec` is not `Nat.rec`. -/
theorem natRecConstB_of_tail {f : Lean.Expr} (h : natRecTailB decls f = false) :
    natRecConstB decls f = false := by
  cases f <;> first | rfl | exact h

/-- The head of `Nat.rec` is `Nat.rec`. -/
theorem natRecConstB_of_head {f : Lean.Expr} {c : Name} {us : List Level}
    (hf : f.getAppFn = .const c us) (hc : c ≠ ``Nat.rec) : natRecConstB decls f = false := by
  cases f with
  | const c' us' =>
    simp only [Lean.Expr.getAppFn, Lean.Expr.const.injEq] at hf
    obtain ⟨rfl, rfl⟩ := hf
    simp [natRecConstB, hc]
  | _ => rfl

/-- A recursor in `RecSimpleT1` is named `T.rec` for some `T ≠ Nat`. -/
theorem recSimpleT1B_rec {c : Name} {rv : RecursorVal} (h : recSimpleT1B view cfg decls c rv = true) :
    ∃ T, c = .str T "rec" ∧ T ≠ ``Nat := by
  obtain ⟨T, -, -, -, -, -, hcT, hTN, -⟩ := recSimpleT1B_sound h
  exact ⟨T, hcT, hTN⟩

/-- The recursor of `Nat` does not pass `recSimpleT1B`. -/
theorem recSimpleT1B_natRec {rv : RecursorVal} :
    recSimpleT1B view cfg decls ``Nat.rec rv = false := by
  cases h : recSimpleT1B view cfg decls ``Nat.rec rv with
  | false => rfl
  | true =>
    obtain ⟨T, hT, hTN⟩ := recSimpleT1B_rec h
    exact absurd (Name.str.inj hT.symm).1 hTN

variable [RecFlag]

/-- **The test is kept by the instantiation by a free variable.** -/
theorem fragQWB_instantiate1' (y : FVarId) :
    ∀ (b : Lean.Expr) (d : Nat), fragQWB view cfg decls b = true →
      fragQWB view cfg decls (b.instantiate1' (.fvar y) d) = true := by
  intro b
  induction b with
  | bvar i =>
    intro d _
    simp only [Lean.Expr.instantiate1']
    split
    · rfl
    · split <;> rfl
  | fvar _ => intro d h; exact h
  | mvar _ => intro d h; exact h
  | sort _ => intro d h; exact h
  | const _ _ => intro d h; exact h
  | app f a ihf iha =>
    intro d h
    simp only [fragQWB, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨hf, ha⟩, hs, hm, ht⟩ := h
    simp only [Lean.Expr.instantiate1', fragQWB, Bool.and_eq_true, Bool.or_eq_true,
      Bool.not_eq_true', natCases3B_instantiate1', natRecConstB_instantiate1',
      natRecTailB_instantiate1']
    exact ⟨⟨ihf d hf, iha d ha⟩, hs.imp_right (succAltShapeB_instantiate1' y d),
      hm.imp_right (motRecB_instantiate1' _ d), ht⟩
  | lam _ t b _ iht ihb =>
    intro d h
    simp only [fragQWB, Bool.and_eq_true] at h
    simp only [Lean.Expr.instantiate1', fragQWB, Bool.and_eq_true]
    exact ⟨iht d h.1, ihb (d + 1) h.2⟩
  | forallE _ t b _ iht ihb =>
    intro d h
    simp only [fragQWB, Bool.and_eq_true] at h
    simp only [Lean.Expr.instantiate1', fragQWB, Bool.and_eq_true]
    exact ⟨iht d h.1, ihb (d + 1) h.2⟩
  | letE _ t v b _ iht ihv ihb =>
    intro d h
    simp only [fragQWB, Bool.and_eq_true] at h
    simp only [Lean.Expr.instantiate1', fragQWB, Bool.and_eq_true]
    exact ⟨⟨iht d h.1.1, ihv d h.1.2⟩, ihb (d + 1) h.2⟩
  | lit _ => intro d h; exact h
  | mdata _ e ih => intro d h; exact ih d h
  | proj _ _ e ih => intro d h; exact ih d h

/-- The head of a term of the fragment is admitted. -/
theorem constQWB_of_getAppFn {e : Lean.Expr} {c : Name} {us : List Level}
    (h : fragQWB view cfg decls e = true) (he : e.getAppFn = .const c us) :
    constQWB view cfg decls c = true := by
  induction e with
  | const c' us' =>
    simp only [Lean.Expr.getAppFn, Lean.Expr.const.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact h
  | app f a ihf _ =>
    simp only [fragQWB, Bool.and_eq_true] at h
    exact ihf h.1.1 (by simpa [Lean.Expr.getAppFn] using he)
  | _ => simp [Lean.Expr.getAppFn] at he

/-- `Int.casesOn` is not admitted without `intCtors`. -/
theorem constQWB_ne_int {c : Name} (hi : cfg.intCtors = false)
    (h : constQWB view cfg decls c = true) : c ≠ ``Int.casesOn := by
  unfold constQWB at h
  split at h
  · rcases Bool.or_eq_true_iff.1 h with h | h
    · obtain ⟨T, rfl, -⟩ := recSimpleB_rec h
      simp
    rcases Bool.or_eq_true_iff.1 h with h | h
    · rw [Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1]
      decide
    · obtain ⟨T, rfl, -⟩ := recSimpleT1B_rec
        (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 h).1).2
      simp
  · cases h
  · simpa [hi] using h
  · cases h

theorem hQm_QW : ∀ {d e}, QW view cfg decls (.mdata d e) → QW view cfg decls e := by
  intro d e h
  exact h

theorem hQl_QW : ∀ {x : Name} {A b : Lean.Expr} {bi : BinderInfo} {y : FVarId},
    QW view cfg decls (.lam x A b bi) → QW view cfg decls (b.instantiate1' (.fvar y)) := by
  intro x A b bi y h
  simp only [QW, fragQWB, Bool.and_eq_true] at h
  exact fragQWB_instantiate1' y b 0 h.2

theorem hQb_QW : ∀ {x : Name} {T v b : Lean.Expr} {nd : Bool} {y : FVarId},
    QW view cfg decls (.letE x T v b nd) → QW view cfg decls (b.instantiate1' (.fvar y)) := by
  intro x T v b nd y h
  simp only [QW, fragQWB, Bool.and_eq_true] at h
  exact fragQWB_instantiate1' y b 0 h.2

theorem hQp_QW : ∀ {s i b}, QW view cfg decls (.proj s i b) → QW view cfg decls b := by
  intro s i b h
  exact h

theorem hQfv_QW : ∀ x, QW view cfg decls (.fvar x) := by
  intro x
  rfl

theorem hQapp_QW : ∀ f a, QW view cfg decls (.app f a) → QW view cfg decls f ∧ QW view cfg decls a := by
  intro f a h
  simp only [QW, fragQWB, Bool.and_eq_true] at h
  exact h.1

/-- A term of the fragment other than the constant `Nat.rec`, applied to a variable, is in the
fragment. -/
theorem fvapp_QW {f : Lean.Expr} (x : FVarId) (h : QW view cfg decls f)
    (hn : natRecConstB decls f = false) : QW view cfg decls (.app f (.fvar x)) := by
  simp only [QW] at h
  simp [QW, fragQWB, succAltShapeB, natRecTailB, h, hn]

/-- **`FvCl` at `QW`**: the arguments of applications are the terms of the fragment
that are not λs over the bare `Nat.rec`. Counterpart: none. -/
theorem hQfvapp_QW : Iface14.FvCl (QW view cfg decls) := by
  refine ⟨fun f x c us hf hc h => fvapp_QW x h (natRecConstB_of_head hf hc),
    fun e => QW view cfg decls e ∧ natRecTailB decls e = false, fun _ h => h.1, ?_, ?_, ?_⟩
  · rintro z A b bi y ⟨h, ht⟩
    exact ⟨hQl_QW h, by rw [natRecTailB_instantiate1']; exact ht⟩
  · rintro f x ⟨h, ht⟩
    exact ⟨fvapp_QW x h (natRecConstB_of_tail ht), rfl⟩
  · intro f a h
    simp only [QW, fragQWB, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact ⟨h.1.2, h.2.2.2⟩

theorem hsplit_QW {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} :
    ∀ {lps : List Name} {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n}
      {Δ : MLCtx ζ lps.length n} {k : Nat} {t : Metalean.Expr ζ lps.length n},
      machineMaxLiteral < k → QW view cfg decls (.lit (.natVal k)) →
      TrM E B lps Γ Δ (.lit (.natVal k)) t → (∃ T, E[Γ] ⊢ t : T) →
        QW view cfg decls (natLimbSplit k) ∧ ∃ t', TrM E B lps Γ Δ (natLimbSplit k) t' ∧
          ∃ T, E[Γ] ⊢ t' : T := by
  intro lps n Γ Δ k t hk hq
  simp only [QW, fragQWB, decide_eq_true_eq] at hq
  omega

/-- **A term of the fragment does not mention `Int.casesOn`** without `intCtors`. -/
theorem machineFree_of_fragQWB : ∀ {e : Lean.Expr}, fragQWB view cfg decls e = true →
    FrameM.MachineFreeM cfg e
  | .bvar _, _ => trivial
  | .fvar _, _ => trivial
  | .mvar _, _ => trivial
  | .sort _, _ => trivial
  | .const _ _, h => fun _ hi => constQWB_ne_int hi h
  | .app f a, h => by
    simp only [fragQWB, Bool.and_eq_true] at h
    exact ⟨machineFree_of_fragQWB h.1.1, machineFree_of_fragQWB h.1.2⟩
  | .lam _ t b _, h => by
    simp only [fragQWB, Bool.and_eq_true] at h
    exact ⟨machineFree_of_fragQWB h.1, machineFree_of_fragQWB h.2⟩
  | .forallE _ t b _, h => by
    simp only [fragQWB, Bool.and_eq_true] at h
    exact ⟨machineFree_of_fragQWB h.1, machineFree_of_fragQWB h.2⟩
  | .letE _ t v b _, h => by
    simp only [fragQWB, Bool.and_eq_true] at h
    exact ⟨machineFree_of_fragQWB h.1.1, machineFree_of_fragQWB h.1.2, machineFree_of_fragQWB h.2⟩
  | .lit _, _ => trivial
  | .mdata _ e, h => machineFree_of_fragQWB (e := e) h
  | .proj _ _ b, h => machineFree_of_fragQWB (e := b) h

/-- **The value of a `let` of the fragment is in the fragment** and satisfies
`MachineFreeM`. Counterpart: the `tLetIn` case of MetaRocq's `erases_erase`
(`MR E/ErasureFunction.v:1228`). -/
theorem hQv_QW : ∀ {x : Name} {T v b : Lean.Expr} {nd : Bool},
    QW view cfg decls (.letE x T v b nd) → QW view cfg decls v ∧ FrameM.MachineFreeM cfg v := by
  intro x T v b nd h
  simp only [QW, fragQWB, Bool.and_eq_true] at h
  exact ⟨h.1.2, machineFree_of_fragQWB h.1.2⟩

/-- A prefix of a spine of the fragment is in the fragment. -/
theorem fragQWB_foldl_prefix : ∀ (ys : List Lean.Expr) {g : Lean.Expr},
    fragQWB view cfg decls (ys.foldl mkApp g) = true → fragQWB view cfg decls g = true
  | [], _, h => h
  | y :: ys, g, h => by
    have h' := fragQWB_foldl_prefix ys (g := mkApp g y) h
    simp only [fragQWB, Bool.and_eq_true] at h'
    exact h'.1.1

theorem fragLAM_QW : FragLAM (QW view cfg decls) := by
  exact ⟨hQl_QW, hQapp_QW⟩

/-- **`FragCasesNV` at `QW`**: the successor alternative of a `Nat.casesOn` spine of the
fragment is a λ or a free variable (the application arm of the test at the prefix with four
arguments). Counterpart: none. -/
theorem fragCasesNV_QW : FragCasesNV cfg (QW view cfg decls) := by
  refine ⟨fun hi c us xs0 h => ?_, fun us xs0 h s hs => ?_, fun us xs0 h s hs => ?_⟩
  · exact constQWB_ne_int hi (constQWB_of_getAppFn h (Pipeline.Spec.getAppFn_mkAppN_const' c us xs0))
  · obtain ⟨x0, x1, x2, rest, rfl⟩ : ∃ x0 x1 x2 rest, xs0 = x0 :: x1 :: x2 :: s :: rest := by
      match xs0, hs with
      | x0 :: x1 :: x2 :: s' :: rest, hs =>
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hs
        exact ⟨x0, x1, x2, rest, by rw [hs]⟩
    have h4 := fragQWB_foldl_prefix (view := view) (cfg := cfg) (decls := decls) rest
      (g := mkApp (mkApp (mkApp (mkApp (.const ``Nat.casesOn us) x0) x1) x2) s)
      (by simpa [QW, mkAppN, Array.foldl_toList] using h)
    simp only [fragQWB, natCases3B, beq_self_eq_true, Bool.not_true, Bool.false_or,
      Bool.and_eq_true] at h4
    match s, h4.2.1 with
    | .lam nm A b bi, _ => exact .inl ⟨nm, A, b, bi, rfl⟩
    | .fvar y, _ => exact .inr ⟨y, rfl⟩
  · obtain ⟨x0, x1, x2, rest, rfl⟩ : ∃ x0 x1 x2 rest, xs0 = x0 :: x1 :: x2 :: s :: rest := by
      match xs0, hs with
      | x0 :: x1 :: x2 :: s' :: rest, hs =>
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hs
        exact ⟨x0, x1, x2, rest, by rw [hs]⟩
    have h4 := fragQWB_foldl_prefix (view := view) (cfg := cfg) (decls := decls) rest
      (g := mkApp (mkApp (mkApp (mkApp (.const ``Nat.casesOn us) x0) x1) x2) s)
      (by simpa [QW, mkAppN, Array.foldl_toList] using h)
    simp only [mkApp, fragQWB, Bool.and_eq_true] at h4
    exact machineFree_of_fragQWB h4.1.2

/-- **The literal `1` is in the fragment** (with `hsuccV_of`, `HSuccV` at `QW`). -/
theorem hsuccQ_QW : ∀ e us, QW view cfg decls e → e.getAppFn = .const ``Nat.succ us →
    QW view cfg decls (.lit (.natVal 1)) := by
  intro e us _ _
  simp [QW, fragQWB, machineMaxLiteral]

/-- **The motive of a `Nat.rec` spine of the fragment passes `motRecB`**. Counterpart: none. -/
theorem motive_QW {e : Lean.Expr} {us : List Level} {rv : RecursorVal}
    (h : QW view cfg decls e) (he : e.getAppFn = .const ``Nat.rec us)
    (hrv : findDecl decls ``Nat.rec = some (.recInfo rv)) {m : Lean.Expr}
    (hm : (Steps.spineArgs e)[0]? = some m) : motRecB decls m = true := by
  obtain ⟨rest, hr⟩ : ∃ rest, Steps.spineArgs e = m :: rest := by
    match hs : Steps.spineArgs e, hm with
    | m' :: rest, hm => simp only [List.getElem?_cons_zero, Option.some.injEq] at hm; exact ⟨rest, by rw [hm]⟩
  have hsp : mkAppN (.const ``Nat.rec us) (Steps.spineArgs e).toArray = e := by
    rw [← he]; exact mkAppN_spine e
  rw [hr] at hsp
  have h1 := fragQWB_foldl_prefix (view := view) (cfg := cfg) (decls := decls) rest
    (g := mkApp (.const ``Nat.rec us) m) (by
      rw [← hsp] at h
      simpa [QW, mkAppN, Array.foldl_toList] using h)
  simp only [fragQWB, Bool.and_eq_true] at h1
  have h2 := h1.2.2.1
  simpa [natRecConstB, hrv] using h2

theorem natRecMotiveTyB_sound {rv : RecursorVal} (h : natRecMotiveTyB rv = true) :
    Iface14.NatRecMotiveTy rv := by
  simp only [natRecMotiveTyB, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨hp, h⟩ := h
  split at h
  · rename_i nm d b bi ht
    unfold motTyB at h
    split at h
    · exact ⟨hp, nm, _, b, bi, ht, _, _, _, _, rfl⟩
    · cases h
  · cases h

/-- `Nat.rec` is in the fragment only when it passes `natRecOKB`. -/
theorem natRecOKB_of {rv : RecursorVal} (hc : constQWB view cfg decls ``Nat.rec = true)
    (hrv : findDecl decls ``Nat.rec = some (.recInfo rv)) : natRecOKB view cfg decls rv = true := by
  simpa [constQWB, hrv, recSimpleB_natRec, recSimpleT1B_natRec] using hc

/-- **The recursor heads of `QW`**: a recursor head is `Nat.rec` with a motive that passes `motOKB`, or
in the simple shape, or, under `RecFlag.anyOrder`, in `RecSimpleT1`. Counterpart: none. -/
theorem recHead_QW {e : Lean.Expr} {c : Name} {us : List Level} {rv : RecursorVal}
    (h : QW view cfg decls e) (he : e.getAppFn = .const c us)
    (hrv : findDecl decls c = some (.recInfo rv)) :
    (c = ``Nat.rec ∧
      (∀ m, (Steps.spineArgs e)[rv.numParams]? = some m → Iface14.motOKB decls m = true) ∧
      ((Steps.spineArgs e).length ≤ rv.numParams → Iface14.NatRecMotiveTy rv)) ∨
    RecSimple view cfg decls c rv ∨
    (RecFlag.anyOrder = true ∧ RecSimpleT1 view cfg decls c rv) := by
  have hc' := constQWB_of_getAppFn h he
  simp only [constQWB, hrv] at hc'
  rcases Bool.or_eq_true_iff.1 hc' with hs | ho
  · exact .inr (.inl (recSimpleB_sound hs))
  rcases Bool.or_eq_true_iff.1 ho with hn | ht
  · clear ho hc'
    rw [Bool.and_eq_true, beq_iff_eq] at hn
    obtain ⟨rfl, hn⟩ := hn
    simp only [natRecOKB, Bool.and_eq_true] at hn
    have hty := natRecMotiveTyB_sound hn.1.1
    exact .inl ⟨rfl, fun m hm => motOKB_of_rec (motive_QW h he hrv (by rw [← hm, hty.1])),
      fun _ => hty⟩
  · rw [Bool.and_eq_true, Bool.and_eq_true] at ht
    exact .inr (.inr ⟨ht.1.1, recSimpleT1B_sound ht.1.2⟩)

/-- **The arguments of a typed `Nat.rec` spine of the fragment are translated and typed**
(`rec_args_typed_mutM`). Counterpart: none. -/
theorem hTypRN_QW {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
    (hG : CoreEnvM E B P decls view cfg) : HTypRN E B decls (QW view cfg decls) := by
  intro e us rv ls h he hrv _ lps n Γ Δ t hΓ hte ht
  have hn := natRecOKB_of (constQWB_of_getAppFn h he) hrv
  simp only [natRecOKB, Bool.and_eq_true, decide_eq_true_eq] at hn
  obtain ⟨⟨-, hall⟩, hn⟩ := hn
  split at hn
  · rename_i iv cvs hblk
    split at hn
    · rename_i motives minors hsh
      obtain ⟨U, hU⟩ := ht
      exact rec_args_typedM hG hrv hall rfl hblk hsh (of_decide_eq_true hn) hΓ he hte hU
    · cases hn
  · cases hn

/-- **The constant heads of the fragment**: a head on which the oracle answers `false`, and which is no
`casesOn`, constructor, recursor or quotient constant with an evaluation arity, is no theorem and is
a constant that the eraser emits. Counterpart: MetaRocq's `is_erasableb`
(`MR E/ErasureFunction.v:894`). -/
theorem hhead_QW {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
    (hG : CoreEnvM E B P decls view cfg) :
    ∀ e c us (ls : List Erasure.Local), QW view cfg decls e → e.getAppFn = .const c us →
      casesInfo? decls c = none → ctorArity? decls c = none →
      (∀ qv, findDecl decls c = some (.quotInfo qv) → quotEvalArity qv.kind = none) →
      (∀ rv, findDecl decls c ≠ some (.recInfo rv)) →
      Pure.isErasable ⟨decls⟩ oracleFuel ls e = .ok false →
      (∀ v, findDecl decls c ≠ some (.thmInfo v)) ∧
      ∃ ci, findDecl decls c = some ci ∧ EmitsConst ci = true := by
  intro e c us ls hq he hcs hca hqv hrv hf
  have hc := constQWB_of_getAppFn hq he
  obtain ⟨hnt, hni⟩ := EraseProof.Machine.Iface8.noHeads_of_false (pc := ⟨decls, view⟩) hG ⟨ls, hf⟩
  cases hci : findDecl decls c with
  | none => simp [constQWB, hci] at hc
  | some ci =>
    refine ⟨fun v hv => hnt c us v he (hci.trans hv), ci, rfl, ?_⟩
    cases ci with
    | defnInfo _ => rfl
    | opaqueInfo _ => rfl
    | axiomInfo _ => rfl
    | thmInfo v => exact absurd hci (hnt c us v he)
    | inductInfo iv => exact absurd hci (hni c us iv he)
    | ctorInfo cv =>
      simp only [ctorArity?, show findConst decls c = findDecl decls c from rfl, hci] at hca
      cases hca
    | recInfo rv => exact absurd hci (hrv rv)
    | quotInfo q => simp [constQWB, hci] at hc

/-! ## Non-vacuity and the constant alternative -/

/-- **A `Nat.casesOn` spine with a λ successor alternative is in the fragment**, with its prefix
of three arguments η-extended by a free variable (the shapes
`not_casesOn_of_fragCasesNM` excludes from every fragment under `FragCasesNM`), whenever the
constants and the other arguments are admitted. Counterpart: none. -/
theorem casesOn_QW {us : List Level} {m n z A b : Lean.Expr} {nm : Name} {bi : BinderInfo}
    (hc : constQWB view cfg decls ``Nat.casesOn = true) (hm : QW view cfg decls m)
    (hn : QW view cfg decls n) (hz : QW view cfg decls z)
    (hl : QW view cfg decls (.lam nm A b bi)) (y : FVarId)
    (tm : natRecTailB decls m = false := by rfl) (tn : natRecTailB decls n = false := by rfl)
    (tz : natRecTailB decls z = false := by rfl) (tb : natRecTailB decls b = false := by rfl) :
    QW view cfg decls (mkAppN (.const ``Nat.casesOn us) #[m, n, z, .lam nm A b bi]) ∧
      QW view cfg decls (mkAppN (.const ``Nat.casesOn us) #[m, n, z, .fvar y]) := by
  simp only [QW] at hm hn hz hl
  have hl' := hl
  simp only [fragQWB, Bool.and_eq_true] at hl'
  constructor <;>
    simp [QW, mkAppN, fragQWB, natCases3B, succAltShapeB, natRecConstB, natRecTailB, hc, hm, hn, hz,
      hl'.1, hl'.2, tm, tn, tz, tb]

/-- **An application of `Nat.succ` is in the fragment** whenever `Nat.succ` and the argument are
(`not_succ_of_hsucc` excludes it from every fragment under `hsucc`).
Counterpart: none. -/
theorem succ_QW {us : List Level} {a : Lean.Expr}
    (hc : constQWB view cfg decls ``Nat.succ = true) (ha : QW view cfg decls a)
    (ta : natRecTailB decls a = false) :
    QW view cfg decls (.app (.const ``Nat.succ us) a) := by
  simp only [QW] at ha
  simp [QW, fragQWB, natCases3B, natRecConstB, hc, ha, ta]

/-- **A `Nat.rec` spine is in the fragment** when `Nat.rec` passes `natRecOKB`, its motive passes
`motRecB` (with free variables or not) and its arguments are in the fragment. In the weaker form no
fragment under `hQapp` held one (`Iface11.not_natRec_of_hRecQR`, `Iface14.not_fragment_recS`).
Counterpart: none. -/
theorem natRec_QW {us : List Level} {rv : RecursorVal} {m z s n : Lean.Expr}
    (hrv : findDecl decls ``Nat.rec = some (.recInfo rv)) (hok : natRecOKB view cfg decls rv = true)
    (hmo : motRecB decls m = true)
    (hq : ∀ a ∈ ([m, z, s, n] : List Lean.Expr), QW view cfg decls a ∧ natRecTailB decls a = false) :
    QW view cfg decls (mkAppN (.const ``Nat.rec us) #[m, z, s, n]) := by
  have hc : constQWB view cfg decls ``Nat.rec = true := by simp [constQWB, hrv, hok]
  simp only [QW, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hq
  obtain ⟨⟨h1, t1⟩, ⟨h2, t2⟩, ⟨h3, t3⟩, h4, t4⟩ := hq
  simp [QW, mkAppN, fragQWB, natCases3B, natRecConstB, hc, hmo, h1, t1, h2, t2, h3, t3, h4, t4]

end

/-- **The recursor premise at `QW`** with the default test: a recursor head is in the simple shape, or it
is `Nat.rec` with a motive that passes `motFragB`. Counterpart: none. -/
theorem hRecQR_QW {view : EnvView} {cfg : ErasureConfig} {decls : List ConstantInfo} :
    HRecQR view cfg decls (QW view cfg decls) := by
  intro e c us rv ls h he hrv _
  rcases recHead_QW h he hrv with hn | hs | ⟨hf, -⟩
  · exact .inl hn
  · exact .inr hs
  · cases hf

/-- **The constant successor alternative stays excluded** (the shape of the counterexample
T9, `Iface3/T9Cex.lean`, at which the erasure statement fails): under `FragCasesNV` no spine of
the fragment has a constant as its successor alternative. Counterpart: none. -/
theorem not_const_alt_of_fragCasesNV {cfg : ErasureConfig} {Q : Lean.Expr → Prop}
    (hC : FragCasesNV cfg Q) (us : List Level) (m n z : Lean.Expr) (c : Name) (vs : List Level)
    (rest : List Lean.Expr) :
    ¬ Q (mkAppN (.const ``Nat.casesOn us) (([m, n, z, .const c vs] ++ rest).toArray)) := by
  intro h
  rcases hC.natLamV us _ h (.const c vs) rfl with ⟨_, _, _, _, h'⟩ | ⟨_, h'⟩ <;> cases h'

end EraseProof.Machine.Iface11
