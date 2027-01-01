import EraseProof.Machine.Iface7.DepClosedCex
import EraseProof.Machine.Iface7.DecOpCheck
import EraseProof.Machine.Iface6.Acyclic
import EraseProof.Machine.Iface6.Reach

/-!
# Computable checks of facts about a closure

Each check is a function to `Bool` on the list `decls` of declarations, with a proof that the value
`true` implies the fact.

* `constsIn_of_B`: the check `constsInB` gives `ConstsIn`;
* `valuesB`, `readExpr_cases`: the values that the traversal reads of a declaration, and the fact
  that an expression it reads is the type or one of these values;
* `dummyNoneB`, `hdum0_of_B`: no declaration is named `_inhabitedExprDummy`;
* `kdB`, `hkd_of_B`: no declaration other than `Nat.rec` has the kername of `Nat.rec`;
* `axBranchB`, `axBranch_of_B`: `visitMutual` takes the axiom branch at a given name (`AxBranch`).

Counterpart: none.
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec EraseProof.MachineEnv Middle.FrontProg.Closed

namespace EraseProof.Machine.Iface8

open EraseProof.Machine EraseProof.Machine.Iface7 EraseProof.Machine.Iface6 EraseProof.Machine.Trav

/-- **The check `constsInB` gives `ConstsIn`.** Counterpart: none. -/
theorem constsIn_of_B {p : Name → Bool} :
    ∀ {x : Lean.Expr}, constsInB p x = true → ConstsIn (fun c => p c = true) x
  | .const _ _, h => h
  | .app f a, h => by
    simp only [constsInB, Bool.and_eq_true] at h
    exact ⟨constsIn_of_B (x := f) h.1, constsIn_of_B (x := a) h.2⟩
  | .lam _ t b _, h => by
    simp only [constsInB, Bool.and_eq_true] at h
    exact ⟨constsIn_of_B (x := t) h.1, constsIn_of_B (x := b) h.2⟩
  | .forallE _ t b _, h => by
    simp only [constsInB, Bool.and_eq_true] at h
    exact ⟨constsIn_of_B (x := t) h.1, constsIn_of_B (x := b) h.2⟩
  | .letE _ t v b _, h => by
    simp only [constsInB, Bool.and_eq_true] at h
    exact ⟨constsIn_of_B (x := t) h.1.1, constsIn_of_B (x := v) h.1.2, constsIn_of_B (x := b) h.2⟩
  | .mdata _ e, h => constsIn_of_B (x := e) h
  | .proj _ _ e, h => by
    simp only [constsInB, Bool.and_eq_true] at h
    exact ⟨h.1, constsIn_of_B (x := e) h.2⟩
  | .bvar _, _ => trivial
  | .fvar _, _ => trivial
  | .mvar _, _ => trivial
  | .sort _, _ => trivial
  | .lit _, _ => trivial

/-- Whether a name is `T.casesOn`. -/
def isCasesOnNameB : Name → Bool
  | .str _ "casesOn" => true
  | _ => false

theorem isCasesOnNameB_of {n : Name} (h : ∃ T, n = .str T "casesOn") : isCasesOnNameB n = true := by
  obtain ⟨T, rfl⟩ := h
  rfl

/-- The values the traversal reads of a declaration (`ReadExpr` without the type). -/
def valuesB (decls : List ConstantInfo) (ci : ConstantInfo) : List Lean.Expr :=
  match ci with
  | .defnInfo d =>
    if (EvalEnv.casesOn? ⟨decls, fun _ => false, fun _ => none⟩ d.name).isNone then [d.value]
    else []
  | .opaqueInfo o => [o.value]
  | _ => []

theorem readExpr_cases {decls : List ConstantInfo} {ci : ConstantInfo} {x : Lean.Expr}
    (h : ReadExpr decls ci x) : x = ci.type ∨ x ∈ valuesB decls ci := by
  rcases h with h | ⟨d, rfl, rfl, hc⟩ | ⟨o, rfl, rfl⟩
  · exact .inl h
  · right
    simp only [valuesB, hc, ↓reduceIte, List.mem_singleton]
  · right
    simp [valuesB]

/-- The values that the eraser reads of a declaration that it does not axiomatize: none if the declaration has a compiled body, which is erased
in place of the value. -/
def valuesReadB (view : EnvView) (cfg : ErasureConfig) (decls : List ConstantInfo) (ci : ConstantInfo) : List Lean.Expr :=
  if (preDef? view cfg ci).isSome then [] else valuesB decls ci

theorem readExpr_casesP {view : EnvView} {cfg : ErasureConfig} {decls : List ConstantInfo} {ci : ConstantInfo} {x : Lean.Expr}
    (h : ReadExpr decls ci x) (hp : preDef? view cfg ci = none ∨ x = ci.type) : x = ci.type ∨ x ∈ valuesReadB view cfg decls ci := by
  rcases hp with hp | hp
  · exact (readExpr_cases h).imp_right fun hm => by simpa [valuesReadB, hp] using hm
  · exact .inl hp

/-- The structural part of `DepClosed` at one declaration: block members, constructors, the
inductive of a constructor, a recursor's block. -/
def structB (p : Name → Bool) (ci : ConstantInfo) : Bool :=
  ci.all.all p && match ci with
    | .inductInfo iv => iv.ctors.all p
    | .ctorInfo cv => p cv.induct
    | .recInfo r => r.all.all p
    | _ => true

/-- **The check of `DepClosedA`**: the types of the declarations, the values of those that `ax`
does not axiomatize or that are named `T.casesOn`, and the structural conjuncts. Counterpart:
none. -/
def depClosedAB (D : List ConstantInfo) (ax : ConstantInfo → Bool) : Bool :=
  D.all fun ci =>
    constsInB (fun c => (findDecl D c).isSome) ci.type &&
    (valuesB D ci).all (fun x => !(ax ci == false || isCasesOnNameB ci.name) ||
      constsInB (fun c => (findDecl D c).isSome) x) &&
    structB (fun c => (findDecl D c).isSome) ci

/-- **Soundness of the check `depClosedAB`.** Counterpart: none. -/
theorem depClosedA_of_B {D : List ConstantInfo} {ax : ConstantInfo → Bool}
    (h : depClosedAB D ax = true) : DepClosedA D ax := by
  intro ci hci
  simp only [depClosedAB, List.all_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨hty, hval⟩, hst⟩ := h ci hci
  simp only [structB, Bool.and_eq_true, List.all_eq_true] at hst
  obtain ⟨hall, hrest⟩ := hst
  refine ⟨fun x hx hg => ?_, hall, fun iv hiv n hn => ?_, fun cv hcv => ?_, fun r hr n hn => ?_⟩
  · rcases readExpr_cases hx with rfl | hx'
    · exact constsIn_of_B hty
    · rcases hg with hg | rfl | hg
      · have := hval x hx'
        simp only [hg, beq_self_eq_true, Bool.true_or, Bool.not_true, Bool.false_or] at this
        exact constsIn_of_B this
      · exact constsIn_of_B hty
      · have := hval x hx'
        simp only [isCasesOnNameB_of hg, Bool.or_true, Bool.not_true, Bool.false_or] at this
        exact constsIn_of_B this
  · subst hiv
    simp only [List.all_eq_true] at hrest
    exact hrest n hn
  · subst hcv
    exact hrest
  · subst hr
    simp only [List.all_eq_true] at hrest
    exact hrest n hn

/-- The check that no declaration is named `_inhabitedExprDummy`. -/
def dummyNoneB (decls : List ConstantInfo) : Bool :=
  (findConst decls `_inhabitedExprDummy).isNone

theorem hdum0_of_B {decls : List ConstantInfo} (h : dummyNoneB decls = true) :
    findConst decls `_inhabitedExprDummy = none := by
  simpa [dummyNoneB] using h

/-- The check that no declaration other than `Nat.rec` has `Nat.rec`'s
kername. -/
def kdB (decls : List ConstantInfo) : Bool :=
  decls.all fun ci => ci.name == ``Nat.rec || toKername ci.name != toKername ``Nat.rec

theorem hkd_of_B {decls : List ConstantInfo} (h : kdB decls = true) :
    ∀ c ci, findDecl decls c = some ci → c ≠ ``Nat.rec → toKername c ≠ toKername ``Nat.rec := by
  intro c ci hc hne heq
  obtain ⟨hmem, hn⟩ := findDecl_eq_some hc
  simp only [kdB, List.all_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
  rcases h ci hmem with h1 | h1
  · exact hne (hn ▸ h1)
  · exact h1 (hn ▸ heq)

/-- The check of `AxBranch` (the axiom branch of `visitMutual` at `n`): the declaration that
`declInfo?` returns for `n`, if any, is a single declaration without value, or `@[extern]` under
`.preferAxiom`. -/
def axBranchB (decls : List ConstantInfo) (view : EnvView) (cfg : ErasureConfig) (n : Name) : Bool :=
  match (findConst decls n).map (declInfoOf view cfg) with
  | none => true
  | some ci => ci.all.length == 1 && ((ci.value? (allowOpaque := true)).isNone ||
      (view.isExtern n && match cfg.extern with
        | .preferAxiom => true
        | _ => false))

/-- **Soundness of `axBranchB`.** Counterpart: none. -/
theorem axBranch_of_B {decls : List ConstantInfo} {view : EnvView} {cfg : ErasureConfig} {n : Name}
    (h : axBranchB decls view cfg n = true) : AxBranch ⟨decls, view⟩ cfg n := by
  intro ci ps ps' hr
  rw [declInfo?_run] at hr
  have h' : (findConst decls n).map (declInfoOf view cfg) = some ci := by
    injection hr with hr
    injection hr with hr
  simp only [axBranchB, h', Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true,
    Option.isNone_iff_eq_none] at h
  refine ⟨h.1, ?_⟩
  rcases h.2 with h2 | ⟨h2, h3⟩
  · exact .inl h2
  · refine .inr ⟨h2, ?_⟩
    revert h3
    cases cfg.extern <;> simp

/-- **The checks on the closure of a front source**: the run of `collectDepsMachine` succeeds and its closure satisfies `DepClosedA` at
`valueUnread`, fails the check of `DepClosed`'s first conjunct, and passes
the checks of `hdum0`, `hkd` and `DecOpIn`'s negation. Counterpart: none. -/
def frontRunB (s : FrontSrc) : Bool :=
  match collectDepsMachine s.view s.cfg s.e with
  | .ok D => depClosedAB D (valueUnread s.view s.cfg) && !depReadB D && dummyNoneB D && kdB D &&
      !decOpsB D && s.cfg.intCtors
  | .error _ => false

/-- What `frontRunB` gives at every closure of the run. -/
theorem frontRun_of_B {s : FrontSrc} (h : frontRunB s = true) {D : List ConstantInfo}
    (hD : collectDepsMachine s.view s.cfg s.e = .ok D) :
    DepClosedA D (valueUnread s.view s.cfg) ∧ ¬ DepClosed D ∧
      findConst D `_inhabitedExprDummy = none ∧
      (∀ c ci, findDecl D c = some ci → c ≠ ``Nat.rec → toKername c ≠ toKername ``Nat.rec) ∧
      ¬ DecOpIn D ∧ s.cfg.intCtors = true := by
  simp only [frontRunB, hD, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  refine ⟨depClosedA_of_B h1, fun hd => ?_, hdum0_of_B h3, hkd_of_B h4, not_decOpIn_of_B h5, h6⟩
  rw [depReadB_of hd] at h2
  cases h2

set_option maxHeartbeats 0 in
/-- **The checks at the front source of `Nat.ble 1 2`** (kernel evaluation). Counterpart:
none. -/
theorem frontRun_ble : frontRunB bleS = true := by decide +kernel

set_option maxHeartbeats 0 in
/-- **The checks at the front source of `k1ops 2`** (kernel evaluation). Counterpart: none. -/
theorem frontRun_ops : frontRunB opsS = true := by decide +kernel

/-- **`DepClosedA`, not `DepClosed`, at the program of `Nat.ble 1 2`**: a front program with
`FrontHyp` and `MachineSrc` whose every closure satisfies the corrected premise of `CoreEnvM` and
not the old one, with the bundle fields `hdum0`, `hkd`, `hdd` and `hint`. Counterpart:
none. -/
theorem depClosedA_ble :
    ∃ p : Pipeline.FrontProg, Pipeline.FrontHyp p ∧ MachineSrc p.E p.B p.lps p.σ ∧
      p.cfg.nat = .machine ∧ p.cfg.extern = .preferAxiom ∧
      ∀ D, collectDepsMachine p.view p.cfg p.e = .ok D →
        DepClosedA D (valueUnread p.view p.cfg) ∧ ¬ DepClosed D ∧
        findConst D `_inhabitedExprDummy = none ∧
        (∀ c ci, findDecl D c = some ci → c ≠ ``Nat.rec → toKername c ≠ toKername ``Nat.rec) ∧
        (DecOpIn D → DecDeclM (evalEnvOf p.view p.cfg D)) ∧ p.cfg.intCtors = true := by
  obtain ⟨p, -, hv, hc, -, he, hF, hM⟩ := bleMachineSrc
  refine ⟨p, hF, hM, by rw [hc]; rfl, by rw [hc]; rfl, fun D hD => ?_⟩
  rw [hv, hc, he] at hD
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := frontRun_of_B frontRun_ble hD
  rw [← hv, ← hc] at h1
  rw [← hc] at h6
  exact ⟨h1, h2, h3, h4, fun h => absurd h h5, h6⟩

/-- **`DepClosedA`, not `DepClosed`, at the program of `k1ops 2`**: a front program with
`FrontHyp` and `MachineSrc` whose every closure satisfies the corrected premise of `CoreEnvM` and
not the old one, with the bundle fields `hdum0`, `hkd`, `hdd` and `hint`. Counterpart:
none. -/
theorem depClosedA_ops :
    ∃ p : Pipeline.FrontProg, Pipeline.FrontHyp p ∧ MachineSrc p.E p.B p.lps p.σ ∧
      p.cfg.nat = .machine ∧ p.cfg.extern = .preferAxiom ∧
      ∀ D, collectDepsMachine p.view p.cfg p.e = .ok D →
        DepClosedA D (valueUnread p.view p.cfg) ∧ ¬ DepClosed D ∧
        findConst D `_inhabitedExprDummy = none ∧
        (∀ c ci, findDecl D c = some ci → c ≠ ``Nat.rec → toKername c ≠ toKername ``Nat.rec) ∧
        (DecOpIn D → DecDeclM (evalEnvOf p.view p.cfg D)) ∧ p.cfg.intCtors = true := by
  obtain ⟨p, -, hv, hc, -, he, hF, hM⟩ := opsMachineSrc
  refine ⟨p, hF, hM, by rw [hc]; rfl, by rw [hc]; rfl, fun D hD => ?_⟩
  rw [hv, hc, he] at hD
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := frontRun_of_B frontRun_ops hD
  rw [← hv, ← hc] at h1
  rw [← hc] at h6
  exact ⟨h1, h2, h3, h4, fun h => absurd h h5, h6⟩

end EraseProof.Machine.Iface8
