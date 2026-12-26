import Middle.Feat.Int.NatRunB
import Middle.MachineFrag.Ops

/-!
# The table of unary builtins at `structural := .unsafeRec`, decided

`natTabU LP LM` reads the table of unary builtins (`ImplTab`) off a unary environment at the
configuration of the extended kernel front: for `Nat.add`, `Nat.sub` and `Nat.mul`, a body that is
a fixpoint of one definition with principal argument `0` gives the entry `(x, y, b)`, `b` the
unfolded body under the two binders (`NatRun.recBody`). `runOK` decides the shape of the body: for
`Nat.add` and `Nat.sub` the form `recFix k G` of `NatRun` with the matcher `k` declared as `matchB`,
and `G` the successor (`Nat.add`) or a constant declared as `predB` whose first alternative
evaluates to `0` (`Nat.sub`; decided by the λ□ fuel evaluator); for `Nat.mul` the form `stepM2` of
`NatRunM` with a closed first alternative of value `0` (by the same evaluator) and the step `Nat.add`,
itself declared as `NatRun`'s fixpoint (`addOK`); for `Nat.pow` the form `stepM3` with the step
`Nat.mul` (`powOK`). `Nat.decEq` (a `Decidable` result) is an abstraction
`λ n m. Decidable.intro □ (Nat.beq n m) □` (`decEqOK`, with the unary `Nat.beq` checked by
`beqOK`). An entry is taken only for a builtin that the binary environment `LM` declares as an
axiom (`EnvRB.implAx`). `envRBU` is `envRBN` with this table;
`envRBU_sound` gives `EnvRB (natTabU LP LM) LP LM`, whose field `implR` comes from `NatRun.add_runU`,
`NatRun.sub_runU`, `NatRunM.mul_runU`, `NatRunM.pow_runU` and `NatRunB.decEq_runU`.

The other realised operations of `natOps` keep the condition of the constructor `const` of `NRB`: a body that holds one of
them is refused by `bodyOkBB` (no entry).
-/

open Lean EraseProof EraseProof.TargetSubst EraseProof.TargetLift AsmNat LcnfProof.PassB.N
open Middle.FrontProg Middle.FrontProg.Closed Middle.Feat.Int.NatRun Middle.Feat.Int.NatRunM
open Middle.Feat.Int.NatRunB
open Middle.MachineFrag (ctorIs ctorIs_sound ctorSpine_self)
open NaturalModel.Struct3.EmitTLP (lbEqB lbEqB_sound)
open NaturalModel.Struct3.ParBox (kername_eq_of_beq)

namespace Middle.Feat.Int.NatTab

/-! ## The table -/

/-- The builtin `Nat.mul`. -/
abbrev mulK : Kername := kNat ``Nat.mul

theorem rnatS_mul : RNatS mulK = some (2, gS opMul) := rfl

/-- The builtin `Nat.pow`. -/
abbrev powK : Kername := kNat ``Nat.pow

theorem rnatS_pow : RNatS powK = some (2, gS opPow) := rfl

/-- The builtin `Nat.decEq` (a `Decidable` result). -/
abbrev decEqK : Kername := kNat ``Nat.decEq

theorem rnatS_decEq : RNatS decEqK = some (2, gS opDecEq) := rfl

/-- The abstraction form of a unary body (`UVal`'s first case). -/
def lamEntry? : LBTerm → Option (BinderName × BinderName × LBTerm)
  | .lambda na (.lambda nb b) => some (na, nb, b)
  | _ => none

/-- The fixpoint form of a unary body (`NatRun.recFix`). -/
def recEntry? : LBTerm → Option (BinderName × BinderName × BinderName × LBTerm)
  | .fix (List.cons ⟨nf, .lambda na (.lambda nb M), 0⟩ List.nil) 0 => some (nf, na, nb, M)
  | _ => none

theorem recEntry?_some {t : LBTerm} {nf na nb : BinderName} {M : LBTerm}
    (h : recEntry? t = some (nf, na, nb, M)) : t = recFix nf na nb M := by
  unfold recEntry? at h
  split at h
  · cases h; rfl
  · cases h

/-- **The table of unary builtins at `.unsafeRec`**: `Nat.add`, `Nat.sub`, `Nat.mul` and `Nat.pow`,
when the binary environment `LM` declares them as axioms and the unary environment `LP` as
fixpoints, and `Nat.decEq`, when `LM` declares it as an axiom and `LP` as an abstraction. -/
def natTabU (LP LM : GlobalDeclarations) : ImplTab := fun c =>
  if c == decEqK && axDeclB LM c then
    match lookupConst LP c with
    | some ⟨some t⟩ => lamEntry? t
    | _ => none
  else if (c == addK || c == subK || c == mulK || c == powK) && axDeclB LM c then
    match lookupConst LP c with
    | some ⟨some t⟩ => match recEntry? t with
      | some (nf, na, nb, M) => some (na, nb, recBody nf na nb M)
      | none => none
    | _ => none
  else none

theorem natTabU_some {LP LM : GlobalDeclarations} {c : Kername} {na nb : BinderName} {b : LBTerm}
    (h : natTabU LP LM c = some (na, nb, b)) :
    (c = decEqK ∧ lookupConst LP c = some ⟨some (.lambda na (.lambda nb b))⟩) ∨
    ((c = addK ∨ c = subK ∨ c = mulK ∨ c = powK) ∧ ∃ nf M, lookupConst LP c = some ⟨some (recFix nf na nb M)⟩ ∧
      b = recBody nf na nb M) := by
  unfold natTabU at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true] at hc
    refine .inl ⟨kername_eq_of_beq _ _ hc.1, ?_⟩
    split at h
    · rename_i t hl
      unfold lamEntry? at h
      split at h
      · cases h; exact hl
      · cases h
    · cases h
  refine .inr ?_
  split at h
  · rename_i _ hc
    refine ⟨?_, ?_⟩
    · simp only [Bool.and_eq_true, Bool.or_eq_true] at hc
      rcases hc with ⟨((hc | hc) | hc) | hc, -⟩
      · exact .inl (kername_eq_of_beq _ _ hc)
      · exact .inr (.inl (kername_eq_of_beq _ _ hc))
      · exact .inr (.inr (.inl (kername_eq_of_beq _ _ hc)))
      · exact .inr (.inr (.inr (kername_eq_of_beq _ _ hc)))
    · split at h
      · rename_i t hl
        split at h
        · rename_i nf na' nb' M he
          cases h
          exact ⟨nf, M, by rw [hl, recEntry?_some he], rfl⟩
        · cases h
      · cases h
  · cases h

/-! ## The shape checks -/

/-- The parts of a `NatRun.stepM` body. -/
def stepOf? : LBTerm → Option (Kername × BinderName × BinderName × BinderName × LBTerm)
  | .app (.app (.app (.app (.app (.const k) _) _) _) (.lambda na _)) (.lambda na' (.lambda nb (.app G _))) =>
    some (k, na, na', nb, G)
  | _ => none

/-- `M` is `stepM k na na' nb G` with `P k G`. -/
def stepOK (M : LBTerm) (P : Kername → LBTerm → Bool) : Bool :=
  match stepOf? M with
  | some (k, na, na', nb, G) => lbEqB M (stepM k na na' nb G) && P k G
  | none => false

theorem stepOK_sound {M : LBTerm} {P : Kername → LBTerm → Bool} (h : stepOK M P = true) :
    ∃ k na na' nb G, M = stepM k na na' nb G ∧ P k G = true := by
  unfold stepOK at h
  split at h
  · rename_i k na na' nb G _
    simp only [Bool.and_eq_true] at h
    exact ⟨k, na, na', nb, G, lbEqB_sound h.1, h.2⟩
  · cases h

/-- `L` declares `k` as the matcher `NatRun.matchB`. -/
def matchOK (L : GlobalDeclarations) (k : Kername) : Bool :=
  match lookupConst L k with
  | some ⟨some t⟩ => match t with
    | .lambda nm (.lambda na (.lambda nb (.lambda h1 (.lambda h2
        (.case _ _ (List.cons _ (List.cons (List.cons nn List.nil, _) List.nil))))))) =>
      lbEqB t (matchB nm na nb h1 h2 nn)
    | _ => false
  | _ => false

theorem matchOK_sound {L : GlobalDeclarations} {k : Kername} (h : matchOK L k = true) :
    ∃ nm na nb h1 h2 nn, lookupConst L k = some ⟨some (matchB nm na nb h1 h2 nn)⟩ := by
  unfold matchOK at h
  split at h
  · rename_i t hl
    split at h
    · exact ⟨_, _, _, _, _, _, by rw [hl, lbEqB_sound h]⟩
    · cases h
  · cases h

/-- The value of the first alternative of `Nat.pred`'s body at `Unit.unit`, by the λ□ fuel evaluator. -/
def zeroOK (fuel : Nat) (L : GlobalDeclarations) (nu : BinderName) (z : LBTerm) (unit : Kername) : Bool :=
  match NaturalModel.LBEvalFuel.lbEvalFuel fuel L (.app (.lambda nu z) (.const unit)) with
  | some v => lbEqB v (numP 0)
  | none => false

theorem zeroOK_sound {fuel : Nat} {L : GlobalDeclarations} {nu : BinderName} {z : LBTerm}
    {unit : Kername} (h : zeroOK fuel L nu z unit = true) :
    LBEval defaultFlags L (.app (.lambda nu z) (.const unit)) (numP 0) := by
  unfold zeroOK at h
  split at h
  · rename_i v hv
    rw [← lbEqB_sound h]
    exact NaturalModel.LBEvalFuel.lbEvalFuel_sound hv
  · cases h

/-- `L` declares `pm` as the matcher `NatRun.match1B`, at whose unit the term `λ nu. z` evaluates
to `0`. -/
def match1OK (fuel : Nat) (L : GlobalDeclarations) (pm : Kername) (nu : BinderName) (z : LBTerm) : Bool :=
  match lookupConst L pm with
  | some ⟨some t⟩ => match t with
    | .lambda nm (.lambda na (.lambda h1 (.lambda h2 (.case _ _ (List.cons (_, .app _ (.const unit))
        (List.cons (List.cons nn List.nil, _) List.nil)))))) =>
      lbEqB t (match1B nm na h1 h2 nn unit) && zeroOK fuel L nu z unit
    | _ => false
  | _ => false

theorem match1OK_sound {fuel : Nat} {L : GlobalDeclarations} {pm : Kername} {nu : BinderName}
    {z : LBTerm} (h : match1OK fuel L pm nu z = true) :
    ∃ nm na h1 h2 nn unit, lookupConst L pm = some ⟨some (match1B nm na h1 h2 nn unit)⟩ ∧
      LBEval defaultFlags L (.app (.lambda nu z) (.const unit)) (numP 0) := by
  unfold match1OK at h
  split at h
  · rename_i t hl
    split at h
    · simp only [Bool.and_eq_true] at h
      exact ⟨_, _, _, _, _, _, by rw [hl, lbEqB_sound h.1], zeroOK_sound h.2⟩
    · cases h
  · cases h

/-- `L` declares `pk` as `NatRun.predB` with its matcher. -/
def predOK (fuel : Nat) (L : GlobalDeclarations) (pk : Kername) : Bool :=
  match lookupConst L pk with
  | some ⟨some t⟩ => match t with
    | .lambda nx (.app (.app (.app (.app (.const pm) _) _) (.lambda nu z)) (.lambda na _)) =>
      lbEqB t (predB nx nu na pm z) && closedn 0 z && match1OK fuel L pm nu z
    | _ => false
  | _ => false

theorem predOK_sound {fuel : Nat} {L : GlobalDeclarations} {pk : Kername} (h : predOK fuel L pk = true) :
    ∃ nx nu na pm z, lookupConst L pk = some ⟨some (predB nx nu na pm z)⟩ ∧ closedn 0 z = true ∧
      match1OK fuel L pm nu z = true := by
  unfold predOK at h
  split at h
  · rename_i t hl
    split at h
    · simp only [Bool.and_eq_true] at h
      exact ⟨_, _, _, _, _, by rw [hl, lbEqB_sound h.1.1], h.1.2, h.2⟩
    · cases h
  · cases h

/-- The step of the builtin `c`: the successor for `Nat.add`, `Nat.pred` for `Nat.sub`. -/
def stepGOK (fuel : Nat) (L : GlobalDeclarations) (c : Kername) (G : LBTerm) : Bool :=
  (c == addK && lbEqB G succC) ||
    (c == subK && match G with
      | .const pk => predOK fuel L pk
      | _ => false)

/-- `L` declares `ak` as the unary `Nat.add` (`NatRun`'s fixpoint with the successor as step). -/
def addOK (L : GlobalDeclarations) (ak : Kername) : Bool :=
  match lookupConst L ak with
  | some ⟨some t⟩ => match recEntry? t with
    | some (_, _, _, M) => stepOK M fun k G => matchOK L k && lbEqB G succC
    | none => false
  | _ => false

theorem addOK_sound {L : GlobalDeclarations} {ak : Kername} (h : addOK L ak = true) :
    ∃ nf nx ny k na na' nb, lookupConst L ak = some ⟨some (recFix nf nx ny (stepM k na na' nb succC))⟩ ∧
      matchOK L k = true := by
  unfold addOK at h
  split at h
  · rename_i t hl
    split at h
    · rename_i nf nx ny M he
      obtain ⟨k, na, na', nb, G, rfl, hP⟩ := stepOK_sound h
      simp only [Bool.and_eq_true] at hP
      rw [lbEqB_sound hP.2] at he
      exact ⟨nf, nx, ny, k, na, na', nb, by rw [hl, recEntry?_some he], hP.1⟩
    · cases h
  · cases h

/-- The parts of a `NatRunM.stepM2` body. -/
def stepOf2? : LBTerm → Option (Kername × BinderName × LBTerm × BinderName × BinderName × LBTerm)
  | .app (.app (.app (.app (.app (.const k) _) _) _) (.lambda na Z))
      (.lambda na' (.lambda nb (.app (.app G _) _))) => some (k, na, Z, na', nb, G)
  | _ => none

/-- The value `z` of a closed term, by the λ□ fuel evaluator. -/
def valOK (fuel : Nat) (L : GlobalDeclarations) (Z : LBTerm) (z : Nat) : Bool :=
  match NaturalModel.LBEvalFuel.lbEvalFuel fuel L Z with
  | some v => lbEqB v (numP z)
  | none => false

theorem valOK_sound {fuel : Nat} {L : GlobalDeclarations} {Z : LBTerm} {z : Nat}
    (h : valOK fuel L Z z = true) : LBEval defaultFlags L Z (numP z) := by
  unfold valOK at h
  split at h
  · rename_i v hv
    rw [← lbEqB_sound h]
    exact NaturalModel.LBEvalFuel.lbEvalFuel_sound hv
  · cases h

/-- The step check of `Nat.mul`: `M` is `stepM2 k na Z na' nb (Nat.add)` with the matcher `k`,
`Z` closed with value `0`, and `Nat.add` declared as `NatRun`'s fixpoint. -/
def mulOK (fuel : Nat) (L : GlobalDeclarations) (M : LBTerm) : Bool :=
  match stepOf2? M with
  | some (k, na, Z, na', nb, G) =>
    lbEqB M (stepM2 k na Z na' nb G) && matchOK L k && closedn 0 Z && valOK fuel L Z 0 &&
      (match G with
        | .const ak => ak == addK && addOK L ak
        | _ => false)
  | none => false

theorem mulOK_sound {fuel : Nat} {L : GlobalDeclarations} {M : LBTerm} (h : mulOK fuel L M = true) :
    ∃ k na Z na' nb, M = stepM2 k na Z na' nb (.const addK) ∧ matchOK L k = true ∧
      closedn 0 Z = true ∧ LBEval defaultFlags L Z (numP 0) ∧ addOK L addK = true := by
  unfold mulOK at h
  split at h
  · rename_i k na Z na' nb G _
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨he, hm⟩, hz⟩, hv⟩, hg⟩ := h
    split at hg
    · rename_i ak
      simp only [Bool.and_eq_true] at hg
      have := kername_eq_of_beq _ _ hg.1
      subst this
      exact ⟨k, na, Z, na', nb, lbEqB_sound he, hm, hz, valOK_sound hv, hg.2⟩
    · cases hg
  · cases h

/-- `L` declares `mk` as the unary `Nat.mul` (the fixpoint of `stepM2` that `mulOK` accepts). -/
def mulDeclOK (fuel : Nat) (L : GlobalDeclarations) (mk : Kername) : Bool :=
  match lookupConst L mk with
  | some ⟨some t⟩ => match recEntry? t with
    | some (_, _, _, M) => mulOK fuel L M
    | none => false
  | _ => false

theorem mulDeclOK_sound {fuel : Nat} {L : GlobalDeclarations} {mk : Kername}
    (h : mulDeclOK fuel L mk = true) :
    ∃ nf nx ny k na Z na' nb, lookupConst L mk = some ⟨some (recFix nf nx ny (stepM2 k na Z na' nb (.const addK)))⟩ ∧
      matchOK L k = true ∧ closedn 0 Z = true ∧ LBEval defaultFlags L Z (numP 0) ∧
      addOK L addK = true := by
  unfold mulDeclOK at h
  split at h
  · rename_i t hl
    split at h
    · rename_i nf nx ny M he
      obtain ⟨k, na, Z, na', nb, rfl, hm, hz, hz0, ha⟩ := mulOK_sound h
      exact ⟨nf, nx, ny, k, na, Z, na', nb, by rw [hl, recEntry?_some he], hm, hz, hz0, ha⟩
    · cases h
  · cases h

/-- `L` declares `pm` as the matcher `NatRun.match1B`, at whose unit the term `λ nu. Z` evaluates
to `z`. -/
def match1V (fuel : Nat) (L : GlobalDeclarations) (pm : Kername) (nu : BinderName) (Z : LBTerm)
    (z : Nat) : Bool :=
  match lookupConst L pm with
  | some ⟨some t⟩ => match t with
    | .lambda nm (.lambda na (.lambda h1 (.lambda h2 (.case _ _ (List.cons (_, .app _ (.const unit))
        (List.cons (List.cons nn List.nil, _) List.nil)))))) =>
      lbEqB t (match1B nm na h1 h2 nn unit) && valOK fuel L (.app (.lambda nu Z) (.const unit)) z
    | _ => false
  | _ => false

theorem match1V_sound {fuel : Nat} {L : GlobalDeclarations} {pm : Kername} {nu : BinderName}
    {Z : LBTerm} {z : Nat} (h : match1V fuel L pm nu Z z = true) :
    ∃ nm na h1 h2 nn unit, lookupConst L pm = some ⟨some (match1B nm na h1 h2 nn unit)⟩ ∧
      LBEval defaultFlags L (.app (.lambda nu Z) (.const unit)) (numP z) := by
  unfold match1V at h
  split at h
  · rename_i t hl
    split at h
    · simp only [Bool.and_eq_true] at h
      exact ⟨_, _, _, _, _, _, by rw [hl, lbEqB_sound h.1], valOK_sound h.2⟩
    · cases h
  · cases h

/-- The parts of a `NatRunM.stepM3` body. -/
def stepOf3? : LBTerm → Option (Kername × BinderName × LBTerm × BinderName × LBTerm)
  | .app (.app (.app (.app (.const k) _) _) (.lambda nu Z)) (.lambda nn (.app (.app G _) _)) =>
    some (k, nu, Z, nn, G)
  | _ => none

/-- The step check of `Nat.pow`: `M` is `stepM3 k nu Z nn (Nat.mul)` with the matcher `k` on one
number, `λ nu. Z` of value `1` at its unit, and `Nat.mul` accepted by `mulDeclOK`. -/
def powOK (fuel : Nat) (L : GlobalDeclarations) (M : LBTerm) : Bool :=
  match stepOf3? M with
  | some (k, nu, Z, nn, G) =>
    lbEqB M (stepM3 k nu Z nn G) && closedn 0 Z && match1V fuel L k nu Z 1 &&
      (match G with
        | .const mk => mk == mulK && mulDeclOK fuel L mk
        | _ => false)
  | none => false

theorem powOK_sound {fuel : Nat} {L : GlobalDeclarations} {M : LBTerm} (h : powOK fuel L M = true) :
    ∃ k nu Z nn, M = stepM3 k nu Z nn (.const mulK) ∧ closedn 0 Z = true ∧
      match1V fuel L k nu Z 1 = true ∧ mulDeclOK fuel L mulK = true := by
  unfold powOK at h
  split at h
  · rename_i k nu Z nn G _
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨he, hz⟩, hv⟩, hg⟩ := h
    split at hg
    · rename_i mk
      simp only [Bool.and_eq_true] at hg
      have := kername_eq_of_beq _ _ hg.1
      subst this
      exact ⟨k, nu, Z, nn, lbEqB_sound he, hz, hv, hg.2⟩
    · cases hg
  · cases h

/-- **The run check of a builtin of the table.** -/
def runOK (fuel : Nat) (LP : GlobalDeclarations) (c : Kername) : Bool :=
  match lookupConst LP c with
  | some ⟨some t⟩ => match recEntry? t with
    | some (_, _, _, M) =>
      if c == mulK then mulOK fuel LP M
      else if c == powK then powOK fuel LP M
      else stepOK M fun k G => matchOK LP k && closedn 0 G && stepGOK fuel LP c G
    | none => false
  | _ => false

/-! ## `Nat.beq` and `Nat.decEq` -/

/-- The value `v` of a closed term, by the λ□ fuel evaluator. -/
def valOKT (fuel : Nat) (L : GlobalDeclarations) (t v : LBTerm) : Bool :=
  match NaturalModel.LBEvalFuel.lbEvalFuel fuel L t with
  | some w => lbEqB w v
  | none => false

theorem valOKT_sound {fuel : Nat} {L : GlobalDeclarations} {t v : LBTerm}
    (h : valOKT fuel L t v = true) : LBEval defaultFlags L t v := by
  unfold valOKT at h
  split at h
  · rename_i w hw
    rw [← lbEqB_sound h]
    exact NaturalModel.LBEvalFuel.lbEvalFuel_sound hw
  · cases h

/-- `L` declares `k` as the matcher `NatRunB.match4B`, at whose unit the term `λ nu. A` evaluates
to `true`. -/
def match4V (fuel : Nat) (L : GlobalDeclarations) (k : Kername) (nu : BinderName) (A : LBTerm) : Bool :=
  match lookupConst L k with
  | some ⟨some t⟩ => match t with
    | .lambda nm (.lambda nx (.lambda ny (.lambda h1 (.lambda h2 (.lambda h3 (.lambda h4
        (.case _ _ (List.cons (_, .case _ _ (List.cons (_, .app _ (.const unit))
          (List.cons (List.cons n1 List.nil, _) List.nil)))
          (List.cons (List.cons n2 List.nil, .case _ _ (List.cons _
            (List.cons (List.cons n3 List.nil, _) List.nil))) List.nil))))))))) =>
      lbEqB t (match4B nm nx ny h1 h2 h3 h4 n1 n2 n3 unit) &&
        valOKT fuel L (.app (.lambda nu A) (.const unit)) (boolT true)
    | _ => false
  | _ => false

theorem match4V_sound {fuel : Nat} {L : GlobalDeclarations} {k : Kername} {nu : BinderName}
    {A : LBTerm} (h : match4V fuel L k nu A = true) :
    ∃ nm nx ny h1 h2 h3 h4 n1 n2 n3 unit,
      lookupConst L k = some ⟨some (match4B nm nx ny h1 h2 h3 h4 n1 n2 n3 unit)⟩ ∧
      LBEval defaultFlags L (.app (.lambda nu A) (.const unit)) (boolT true) := by
  unfold match4V at h
  split at h
  · rename_i t hl
    split at h
    · simp only [Bool.and_eq_true] at h
      exact ⟨_, _, _, _, _, _, _, _, _, _, _, by rw [hl, lbEqB_sound h.1], valOKT_sound h.2⟩
    · cases h
  · cases h

/-- The parts of a `NatRunB.stepB` body. -/
def stepOfB? : LBTerm →
    Option (Kername × BinderName × LBTerm × BinderName × BinderName × BinderName × BinderName)
  | .app (.app (.app (.app (.app (.app (.app (.const k) _) _) _) (.lambda nu A)) (.lambda n1 _))
      (.lambda n2 _)) (.lambda nn (.lambda nm _)) => some (k, nu, A, n1, n2, nn, nm)
  | _ => none

/-- `L` declares `Nat.beq` as the fixpoint of `NatRunB.stepB` with the alternatives `true`, `false`,
`false`, decided. -/
def beqOK (fuel : Nat) (L : GlobalDeclarations) : Bool :=
  match lookupConst L beqK with
  | some ⟨some t⟩ => match recEntry? t with
    | some (_, _, _, M) => match stepOfB? M with
      | some (k, nu, A, n1, n2, nn, nm) =>
        lbEqB M (stepB k nu A n1 (boolT false) n2 (boolT false) nn nm) && closedn 0 A &&
          match4V fuel L k nu A
      | none => false
    | none => false
  | _ => false

theorem beqOK_sound {fuel : Nat} {L : GlobalDeclarations} (h : beqOK fuel L = true) :
    ∃ nf nx ny k nu A n1 n2 nn nm, lookupConst L beqK =
      some ⟨some (recFix nf nx ny (stepB k nu A n1 (boolT false) n2 (boolT false) nn nm))⟩ ∧
      closedn 0 A = true ∧ match4V fuel L k nu A = true := by
  unfold beqOK at h
  split at h
  · rename_i t hl
    split at h
    · rename_i nf nx ny M he
      split at h
      · rename_i k nu A n1 n2 nn nm _
        simp only [Bool.and_eq_true] at h
        obtain ⟨⟨hM, hA⟩, hm⟩ := h
        rw [lbEqB_sound hM] at he
        exact ⟨nf, nx, ny, k, nu, A, n1, n2, nn, nm, by rw [hl, recEntry?_some he], hA, hm⟩
      · cases h
    · cases h
  · cases h

/-- **The check of the builtin `Nat.decEq`**: the unary body `λ n m. Decidable.intro □ (Nat.beq n m) □`
with `beqOK`, and the constructors of `Bool` and `Decidable` (one parameter, two fields) in both
environments. -/
def decEqOK (fuel : Nat) (LP LM : GlobalDeclarations) : Bool :=
  match lookupConst LP decEqK with
  | some ⟨some (.lambda _ (.lambda _ b))⟩ =>
    lbEqB b (decEqB beqK) && beqOK fuel LP && ctorIs LP boolInd 0 0 0 && ctorIs LP decInd 0 1 2 &&
      ctorIs LM boolInd 0 0 0 && ctorIs LM boolInd 1 0 0 && ctorIs LM decInd 0 1 2
  | _ => false

theorem boolT_selfM {L : GlobalDeclarations} (h0 : ctorIs L boolInd 0 0 0 = true)
    (h1 : ctorIs L boolInd 1 0 0 = true) (b : Bool) :
    LBEvalS RNatS defaultFlags L (boolT b) (boolT b) := by
  cases b
  · obtain ⟨m0, o0, c0', hl0, -, -, -⟩ := ctorIs_sound h0
    exact ctorSpine_self hl0 List.nil (by simp) (fun z hz => by simp at hz)
  · obtain ⟨m1, o1, c1', hl1, -, -, -⟩ := ctorIs_sound h1
    exact ctorSpine_self hl1 List.nil (by simp) (fun z hz => by simp at hz)

theorem decT_selfM {L : GlobalDeclarations} (h0 : ctorIs L boolInd 0 0 0 = true)
    (h1 : ctorIs L boolInd 1 0 0 = true) (hd : ctorIs L decInd 0 1 2 = true) (b : Bool) :
    LBEvalS RNatS defaultFlags L (decT b) (decT b) := by
  obtain ⟨md, od, cdd, hld, -, hpd, hnd⟩ := ctorIs_sound hd
  exact ctorSpine_self hld (.box :: boolT b :: .box :: List.nil) (by simp; omega) (fun y hy => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl
    · exact .atom rfl
    · exact boolT_selfM h0 h1 b
    · exact .atom rfl)

theorem decEqOK_sound {fuel : Nat} {LP LM : GlobalDeclarations} (H : NatCtors LP)
    (h : decEqOK fuel LP LM = true) :
    ∃ na nb, lookupConst LP decEqK = some ⟨some (.lambda na (.lambda nb (decEqB beqK)))⟩ ∧
      (∀ x y, LBEval defaultFlags LP (csubst (numP y) 0 (csubst (numP x) 1 (decEqB beqK)))
        (decT (x == y))) ∧
      ∀ b, LBEvalS RNatS defaultFlags LM (decT b) (decT b) := by
  unfold decEqOK at h
  split at h
  · rename_i na nb b hl
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨hb, hbeq⟩, hp0⟩, hpd⟩, hm0⟩, hm1⟩, hmd⟩ := h
    rw [lbEqB_sound hb] at hl
    refine ⟨na, nb, hl, fun x y => ?_, decT_selfM hm0 hm1 hmd⟩
    obtain ⟨nf, nx, ny, k, nu, A, n1, n2, nn, nm, hbl, hA, hm4⟩ := beqOK_sound hbeq
    obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, unit, hk, hA1⟩ := match4V_sound hm4
    obtain ⟨m0, o0, c0, hl0, -, -, -⟩ := ctorIs_sound hp0
    obtain ⟨md, od, cd, hld, -, hpd', hnd⟩ := ctorIs_sound hpd
    exact decEq_runU H hk hbl hA hA1 (.atom (by simp [boolT, lbAtom, defaultFlags, hl0])) hld
      (by omega) x y
  · cases h

theorem runOK_lam {fuel : Nat} {LP : GlobalDeclarations} {c : Kername} {na nb : BinderName}
    {b : LBTerm} (h : lookupConst LP c = some ⟨some (.lambda na (.lambda nb b))⟩) :
    runOK fuel LP c = false := by
  simp [runOK, h, recEntry?]

/-- **The field `implR` of `EnvRB` for one builtin**, from `runOK`. -/
theorem implR_of_runOK {fuel : Nat} {LP : GlobalDeclarations} {c : Kername} (H : NatCtors LP)
    (h : runOK fuel LP c = true) {nf na nb : BinderName} {M : LBTerm}
    (hl : lookupConst LP c = some ⟨some (recFix nf na nb M)⟩) :
    ∃ op : NatOp, op.ar = 2 ∧ RNatS c = some (2, gS op) ∧
      ∀ x y, ∃ n, op.f (List.cons x (List.cons y List.nil)) = .nat n ∧
        LBEval defaultFlags LP (csubst (numP y) 0 (csubst (numP x) 1 (recBody nf na nb M))) (numP n) := by
  unfold runOK at h
  rw [hl] at h
  simp only [recEntry?, recFix] at h
  split at h
  · rename_i hc
    have := kername_eq_of_beq _ _ hc
    subst this
    obtain ⟨k, ma, Z, ma', mb, rfl, hm, hz, hz0, hadd⟩ := mulOK_sound h
    obtain ⟨nm, xa, xb, h1, h2, nn, hmk⟩ := matchOK_sound hm
    obtain ⟨af, ax, ay, k', aa, aa', ab, hal, hm'⟩ := addOK_sound hadd
    obtain ⟨qm, qa, qb, q1, q2, qn, hmk'⟩ := matchOK_sound hm'
    exact ⟨opMul, rfl, rnatS_mul, fun x y => ⟨x * y, rfl, mul_runU H hmk hmk' hal hz hz0 x y⟩⟩
  split at h
  · rename_i hc
    have := kername_eq_of_beq _ _ hc
    subst this
    obtain ⟨k, nu, Z1, nn1, rfl, hz1, hv1, hmd⟩ := powOK_sound h
    obtain ⟨pm, pa, p1, p2, pn, unit, hk, hz10⟩ := match1V_sound hv1
    obtain ⟨mf, mx, my, km, na, Z, na', nb, hmul, hm, hz, hz0, hadd⟩ := mulDeclOK_sound hmd
    obtain ⟨nm, xa, xb, h1, h2, nn, hmk⟩ := matchOK_sound hm
    obtain ⟨af, ax, ay, k', aa, aa', ab, hal, hm'⟩ := addOK_sound hadd
    obtain ⟨qm, qa, qb, q1, q2, qn, hmk'⟩ := matchOK_sound hm'
    exact ⟨opPow, rfl, rnatS_pow, fun x y =>
      ⟨x ^ y, rfl, pow_runU H hk hmk hmk' hal hz hz0 hmul hz1 hz10 x y⟩⟩
  obtain ⟨k, ma, ma', mb, G, rfl, hP⟩ := stepOK_sound h
  simp only [Bool.and_eq_true] at hP
  obtain ⟨⟨hm, -⟩, hG⟩ := hP
  obtain ⟨nm, xa, xb, h1, h2, nn, hmk⟩ := matchOK_sound hm
  unfold stepGOK at hG
  simp only [Bool.or_eq_true, Bool.and_eq_true] at hG
  rcases hG with ⟨hc, hg⟩ | ⟨hc, hg⟩
  · have := kername_eq_of_beq _ _ hc
    subst this
    rw [lbEqB_sound hg]
    exact ⟨opAdd, rfl, rnatS_add, fun x y => ⟨x + y, rfl, add_runU H hmk x y⟩⟩
  · have := kername_eq_of_beq _ _ hc
    subst this
    split at hg
    · rename_i pk
      obtain ⟨px, pu, pa, pm, z, hp, hz, h1m⟩ := predOK_sound hg
      obtain ⟨qm, qa, q1, q2, qn, unit, hpm, hz0⟩ := match1OK_sound h1m
      exact ⟨opSub, rfl, rnatS_sub, fun x y => ⟨x - y, rfl, sub_runU H hmk hp hpm hz hz0 x y⟩⟩
    · cases hg

/-! ## The environment check -/

/-- A builtin of the table: an axiom of `LM` whose unary body passes `runOK`. -/
def implU (fuel : Nat) (LP LM : GlobalDeclarations) (c : Kername) : Bool :=
  match natTabU LP LM c with
  | none => true
  | some _ => axDeclB LM c && runOK fuel LP c

/-- The builtin `Nat.decEq`: an axiom of `LM` whose unary body passes `decEqOK`. -/
def implD (fuel : Nat) (LP LM : GlobalDeclarations) : Bool :=
  match natTabU LP LM decEqK with
  | none => true
  | some _ => axDeclB LM decEqK && decEqOK fuel LP LM

/-- The parts of the check of `EnvRB (natTabU LP LM) LP LM` other than the bodies. -/
def envRBUr (fuel : Nat) (LP LM : GlobalDeclarations) : Bool :=
  LM.all (fun e => e.1 == natK || decide (indView LP e.1 = indView LM e.1)) &&
    natCtorsB LP && axB LM addK && axB LM subK && axB LM beqK &&
    NaturalModel.LBEvalFuel.bodiesClosedB LP && NaturalModel.LBEvalFuel.bodiesClosedB LM &&
    implU fuel LP LM addK && implU fuel LP LM subK && implU fuel LP LM mulK &&
    implU fuel LP LM powK && implD fuel LP LM && recUB LP

/-- **The check of `EnvRB (natTabU LP LM) LP LM`.** -/
def envRBU (fuel k : Nat) (LP LM : GlobalDeclarations) : Bool :=
  LM.all (bodyOkBB (natTabU LP LM) k LP) && envRBUr fuel LP LM

/-- The conditions of `EnvRB` on an entry of a table outside `natTabU`: the builtin is an axiom of
`LM`, realised at arity two by an operation that the entry's body computes, and the entry is a
unary value of the unary body. -/
def EntryOK (T : ImplTab) (LP LM : GlobalDeclarations) (c : Kername) : Prop :=
  lookupConst LM c = some ⟨none⟩ ∧
    (∃ op, op.ar = 2 ∧ RNatS c = some (2, gS op) ∧
      ∀ na nb b x y, T c = some (na, nb, b) →
        LBEval defaultFlags LP (csubst (numP y) 0 (csubst (numP x) 1 b))
            (resU (op.f (List.cons x (List.cons y List.nil)))) ∧
          LBEvalS RNatS defaultFlags LM (op.f (List.cons x (List.cons y List.nil))).toLB
            (op.f (List.cons x (List.cons y List.nil))).toLB) ∧
    ∀ na nb b, T c = some (na, nb, b) → ∃ u, lookupConst LP c = some ⟨some u⟩ ∧ UVal u na nb b

theorem natTabU_dom {LP LM : GlobalDeclarations} {c : Kername} (h : (natTabU LP LM c).isSome = true) :
    c = decEqK ∨ c = addK ∨ c = subK ∨ c = mulK ∨ c = powK := by
  obtain ⟨⟨na, nb, b⟩, e⟩ := Option.isSome_iff_exists.mp h
  rcases natTabU_some e with ⟨h, -⟩ | ⟨h, -⟩
  · exact .inl h
  · exact .inr h

/-- **Soundness of the environment check, for a table that extends `natTabU`**: the bodies of `LM`
are checked against `T`, and every entry of `T` is that of `natTabU` or satisfies `EntryOK`. -/
theorem envRB_ext {fuel k : Nat} {LP LM : GlobalDeclarations} {T : ImplTab}
    (hb : LM.all (bodyOkBB T k LP) = true) (h : envRBUr fuel LP LM = true)
    (hT : ∀ c, T c = natTabU LP LM c ∨ ((T c).isSome = true → EntryOK T LP LM c)) :
    EnvRB T LP LM := by
  simp only [List.all_eq_true] at hb
  simp only [envRBUr, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hi, hn⟩, ha⟩, hs⟩, hq⟩, hcp⟩, hcm⟩, hia⟩, his⟩, him⟩, hip⟩, hid⟩, hru⟩ := h
  have hzero : ∃ mb ob cb, lookupCtor LP natIndP 0 = some (mb, ob, cb) ∧ mb.npars = 0 ∧
      ob.propositional = false ∧ cb.nargs = 0 := by
    unfold natCtorsB at hn
    split at hn
    · rename_i mb ob cb mb' ob' cb' h0 h1
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hn
      exact ⟨mb, ob, cb, h0, hn.1.1.1.1.1, hn.1.1.1.1.2, hn.1.1.1.2⟩
    · cases hn
  have hsucc : ∃ mb ob cb, lookupCtor LP natIndP 1 = some (mb, ob, cb) ∧ mb.npars = 0 ∧
      ob.propositional = false ∧ cb.nargs = 1 := by
    unfold natCtorsB at hn
    split at hn
    · rename_i mb ob cb mb' ob' cb' h0 h1
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hn
      exact ⟨mb', ob', cb', h1, hn.1.1.2, hn.1.2, hn.2⟩
    · cases hn
  have H : NatCtors LP := ⟨hzero, hsucc⟩
  have himpl : ∀ c, (natTabU LP LM c).isSome = true →
      lookupConst LM c = some ⟨none⟩ ∧
        ((c = decEqK ∧ decEqOK fuel LP LM = true) ∨ runOK fuel LP c = true) := by
    intro c hc
    obtain ⟨⟨na, nb, b⟩, e⟩ := Option.isSome_iff_exists.mp hc
    rcases natTabU_dom hc with rfl | hk
    · unfold implD at hid
      rw [e] at hid
      simp only [Bool.and_eq_true] at hid
      exact ⟨axDecl_of_B hid.1, .inl ⟨rfl, hid.2⟩⟩
    have hi' : implU fuel LP LM c = true := by
      rcases hk with rfl | rfl | rfl | rfl
      · exact hia
      · exact his
      · exact him
      · exact hip
    unfold implU at hi'
    rw [e] at hi'
    simp only [Bool.and_eq_true] at hi'
    exact ⟨axDecl_of_B hi'.1, .inr hi'.2⟩
  have hR : ∀ c, (natTabU LP LM c).isSome = true → ∃ op, op.ar = 2 ∧ RNatS c = some (2, gS op) ∧
      ∀ na nb b x y, natTabU LP LM c = some (na, nb, b) →
        LBEval defaultFlags LP (csubst (numP y) 0 (csubst (numP x) 1 b))
            (resU (op.f (List.cons x (List.cons y List.nil)))) ∧
          LBEvalS RNatS defaultFlags LM (op.f (List.cons x (List.cons y List.nil))).toLB
            (op.f (List.cons x (List.cons y List.nil))).toLB := by
    intro c hc
    obtain ⟨⟨na, nb, b⟩, e⟩ := Option.isSome_iff_exists.mp hc
    rcases natTabU_some e with ⟨rfl, hl⟩ | ⟨-, nf, M, hl, rfl⟩
    · rcases (himpl _ hc).2 with ⟨-, hok⟩ | hrun
      · obtain ⟨na0, nb0, hl0, hrun, hself⟩ := decEqOK_sound H hok
        rw [hl0] at hl
        simp only [Option.some.injEq, ConstantBody.mk.injEq, LBTerm.lambda.injEq] at hl
        obtain ⟨-, -, rfl⟩ := hl
        refine ⟨opDecEq, rfl, rnatS_decEq, fun na' nb' b' x y e' => ?_⟩
        rw [e] at e'
        cases e'
        exact ⟨hrun x y, hself _⟩
      · rw [runOK_lam hl] at hrun
        cases hrun
    · rcases (himpl c hc).2 with ⟨rfl, hok⟩ | hrun
      · obtain ⟨na0, nb0, hl0, -⟩ := decEqOK_sound H hok
        rw [hl0] at hl
        simp [recFix] at hl
      obtain ⟨op, hop, hR, hrun⟩ := implR_of_runOK H hrun hl
      refine ⟨op, hop, hR, fun na' nb' b' x y e' => ?_⟩
      rw [e] at e'
      cases e'
      obtain ⟨n, hn, hr⟩ := hrun x y
      rw [hn]
      exact ⟨hr, evS_enc_self n⟩
  have hB : ∀ c na nb b, natTabU LP LM c = some (na, nb, b) →
      ∃ u, lookupConst LP c = some ⟨some u⟩ ∧ UVal u na nb b := by
    intro c na nb b e
    have hc : (natTabU LP LM c).isSome = true := by rw [e]; rfl
    rcases natTabU_some e with ⟨-, hl⟩ | ⟨-, nf, M, hl, rfl⟩
    · exact ⟨_, hl, .inl rfl⟩
    have hrun : runOK fuel LP c = true := by
      rcases (himpl c hc).2 with ⟨rfl, hok⟩ | hrun
      · obtain ⟨na0, nb0, hl0, -⟩ := decEqOK_sound H hok
        rw [hl0] at hl
        simp [recFix] at hl
      · exact hrun
    unfold runOK at hrun
    rw [hl] at hrun
    simp only [recEntry?, recFix] at hrun
    split at hrun
    · obtain ⟨k, ma, Z, ma', mb, rfl, -, hz, -, -⟩ := mulOK_sound hrun
      exact ⟨_, hl, uval_recFix2 hz rfl⟩
    split at hrun
    · obtain ⟨k, nu, Z, nn, rfl, hz, -, -⟩ := powOK_sound hrun
      exact ⟨_, hl, uval_recFix3 hz rfl⟩
    obtain ⟨k, ma, ma', mb, G, rfl, hP⟩ := stepOK_sound hrun
    have hG : closedn 0 G = true := by
      simp only [Bool.and_eq_true] at hP
      exact hP.1.2
    exact ⟨_, hl, uval_recFix hG⟩
  refine ⟨?_, ?_, hzero, hsucc, axB_spec ha, axB_spec hs, axB_spec hq,
    fun kn cb b h1 h2 => NaturalModel.LBEvalFuel.bodiesClosed_of_B hcp kn cb b h1 h2,
    fun kn cb b h1 h2 => NaturalModel.LBEvalFuel.bodiesClosed_of_B hcm kn cb b h1 h2,
    fun c hc => ?_, fun c hc => ?_, fun c na nb b e => ?_, recU_of_B hru⟩
  · intro c d b hl hbd
    unfold lookupConst at hl
    split at hl
    · rename_i kn cb hf
      cases hl
      obtain ⟨hmem, hkn⟩ := find?_mem hf
      have := hb _ hmem
      simp only at hkn
      subst hkn
      obtain ⟨b0⟩ := d
      simp only at hbd
      subst hbd
      simp only [bodyOkBB] at this
      cases hl' : lookupConst LP kn with
      | none => simp [hl'] at this
      | some d' =>
        obtain ⟨ob⟩ := d'
        cases ob with
        | none => simp [hl'] at this
        | some b' =>
          simp only [hl'] at this
          exact ⟨_, b', rfl, rfl, nrbB_sound this⟩
    · cases hl
  · intro i x hni hx
    rw [lookupInd_eq] at hx ⊢
    have hm : ∃ e ∈ LM, e.1 = i.mutualBlockName := by
      by_contra hc
      push_neg at hc
      rw [indView_none hc] at hx
      cases hx
    obtain ⟨e, he, hk⟩ := hm
    have := hi e he
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at this
    rcases this with h | h
    · exact absurd (hk ▸ h) hni
    · rw [← hk, h, hk]
      exact hx
  · rcases hT c with e | hx
    · rw [e] at hc
      exact (himpl c hc).1
    · exact (hx hc).1
  · rcases hT c with e | hx
    · rw [e] at hc ⊢
      exact hR c hc
    · exact (hx hc).2.1
  · rcases hT c with e' | hx
    · rw [e'] at e
      exact hB c na nb b e
    · exact (hx (by rw [e]; rfl)).2.2 na nb b e

/-- **Soundness of the environment check.** -/
theorem envRBU_sound {fuel k : Nat} {LP LM : GlobalDeclarations} (h : envRBU fuel k LP LM = true) :
    EnvRB (natTabU LP LM) LP LM := by
  simp only [envRBU, Bool.and_eq_true] at h
  exact envRB_ext h.1 h.2 fun c => .inl rfl

end Middle.Feat.Int.NatTab
