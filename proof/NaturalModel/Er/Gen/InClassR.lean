import NaturalModel.Er.Gen.ValueV
import NaturalModel.Er.Gen.AccSim
import NaturalModel.Er.Gen.AccCore

/-!
# The class with a condition on recursive definitions, and the value theorem for both settings

`inClassR` adds to the class `inClassV` that the source is typed, and a condition on each recursive definition that the eraser reads
through its compiled pre-definition (`recOK`): each recursive call is at a structurally smaller argument, and the pre-definition is an
erasure of the right side of `f.eq_def`. The condition is computed on the source, with the body of the model.

**`value_of_erase_rec`**: if a program of the class has a successful run, then the emitted program has exactly one value, the
numeral of the main term. For the main term and for each definition without a pre-definition the check of the emitted term is
*proved* from the constructs (`visit_ok`), and it is not computed. Only the bodies of recursive definitions are checked. For a
program with quotients the class computes this check on the source and the model of the eraser (`quotOK`), since the model has `Quot`
at another level than Lean.

Why `recOK` is a computation and not a list of constructs. The pre-definition (`f._unsafe_rec`) and the theorem `f.eq_def` are
two data of the view, and no rule of the kernel relates them, so a comparison of the two terms is needed in any case. The calls
stand in the alternatives of a matcher (`f.match_1`), and only the body of the matcher says which variables of an alternative are
smaller. So the check puts the alternatives into this body, and asks the oracle for the levels of the types in the new terms. The
oracle is a computation with a fuel, and its answers are not stable under substitution for a reason that can be proved without
the metatheory of the type theory.
-/

set_option autoImplicit false

namespace NaturalModel.E4.Gen

open Lean Erasure EraseProof
open Metalean (EnvWF Env Sigs Head Defeq)
open EraseProof.Test.NVL (nSig nBlock mN)
open EraseProof.StateLemmas (kername_eq_of_beq)
open NaturalModel.Struct3 NaturalModel.Struct3.Anon NaturalModel.Struct3.EmitDefK

universe u

/-! ## The class -/

/-- The declaration is the same in the model up to its block (`modelDecl`): it is no quotient constant, and no definition by `Quot` at
another level. -/
def noQuot : ConstantInfo → Bool
  | .quotInfo _ => false
  | .axiomInfo a => a.name != ``Quot.sound
  | .defnInfo d => (quotTy? d.type d.value).isNone
  | _ => true

theorem modelDecl_defn {d : DefinitionVal} (h : noQuot (.defnInfo d) = true) :
    modelDecl (.defnInfo d) = .defnInfo { d with all := d.name :: .nil } := by
  have h : quotTy? d.type d.value = none := by simpa [noQuot] using h
  unfold modelDecl
  rw [h]
  rfl

/-- **The condition on quotients.** The model has `Quot` in `Sort (max 1 u)` and Lean in `Sort u`, so the oracle may have another answer
over the declarations of the model (`pSort0` in `QuotEnvProgs.lean`: the walk accepts the program over those of the run, and refuses
it over those of the model). So a program with quotients is checked over the declarations of the model, on the terms of the source and
of the model of the eraser: the main term, and each kept constant without a pre-definition. A program without quotients needs no
such check. -/
def quotOK (P : List ConstantInfo) (view : EnvView) (cfg : ErasureConfig) (decls : List ConstantInfo) (S₀ : List At) (e : Expr) : Bool :=
  decls.all noQuot ||
  let ds := declsIn P decls
  let M := srcProg view cfg decls S₀
  let S := keptS decls S₀
  (natId? ds M).isSome && walk ⟨ds, M, S, .nil, .nil, none⟩ travFuel .nil .nil 0 e (srcMain decls e) &&
    S.all fun a => match findConst decls a.1 with
      | some (.defnInfo d) => (preDef? view cfg (.defnInfo d)).isSome || checkValAt ds M S a
      | _ => false

/-- What the check of the recursive definitions reads: the declarations of `P` with the unfolding equations, the program of the
model, and the proposals for the arguments on which the definitions recurse. -/
def recData? (P : List ConstantInfo) (view : EnvView) (cfg : ErasureConfig) (decls : List ConstantInfo) (S₀ : List At) :
    List ConstantInfo × GlobalDeclarations × List SelfW :=
  let M := srcProg view cfg decls S₀
  (declsIn P (decls ++ (eqnsOf view cfg decls M).1), M, (eqnsOf view cfg decls M).2)

/-- **The condition on a kept constant**: if the eraser reads it through a compiled pre-definition, then the check of recursive
definitions accepts the fixpoint of the model for its block. -/
def recOK (view : EnvView) (cfg : ErasureConfig) (decls : List ConstantInfo) (S : List At)
    (D : List ConstantInfo × GlobalDeclarations × List SelfW) (a : At) : Bool :=
  match findConst decls a.1 with
  | some (.defnInfo d) => (preDef? view cfg (.defnInfo d)).isNone || D.2.2.any fun sw => checkRecAt D.1 D.2.1 S sw a
  | _ => false

/-- The class without the types of the source: `inClassV`, and the condition on each kept constant. -/
def inClassRec (P : List ConstantInfo) (view : EnvView) (cfg : ErasureConfig) (e : Expr) : Except String Unit := do
  inClassV view cfg e
  match collectDeps view cfg e with
  | .error err => .error s!"fragment: {err.describe}"
  | .ok decls => do
    let S₀ ← srcSV view cfg decls e
    Src.need (decls.all fun ci => (findDecl P ci.name).isSome) "a declaration that P does not have"
    Src.need (quotOK P view cfg decls S₀ e) "quotient: refused over the declarations of the model"
    match (keptS decls S₀).find? fun a => !recOK view cfg decls (keptS decls S₀) (recData? P view cfg decls S₀) a with
    | some a => .error s!"recursive definition ({a.1})"
    | none => .ok ()

/-- **The class of source programs with a condition on recursive definitions**, for both settings of `structural`. `k`: the fuel of
the type checker for the source. -/
def inClassR (k : Nat) (P : List ConstantInfo) (view : EnvView) (cfg : ErasureConfig) (e : Expr) : Except String Unit := do
  inClassRec P view cfg e
  Src.need (srcTyped k P e) "the source is not typed"

/-- The program `e` is in the class. -/
def InClassR (k : Nat) (P : List ConstantInfo) (view : EnvView) (cfg : ErasureConfig) (e : Expr) : Prop :=
  inClassR k P view cfg e = .ok ()

/-! ## The declarations of the run and those of `P` -/

theorem findConst_map_model (decls : List ConstantInfo) (c : Name) :
    findConst (decls.map modelDecl) c = (findConst decls c).map modelDecl := by
  unfold findConst
  rw [List.find?_map]
  congr 2
  funext ci
  simp only [Function.comp, modelDecl_name]

/-- The model has the declarations of the run without their blocks. -/
theorem sameLk_model {decls : List ConstantInfo} (h : ∀ ci ∈ decls, noQuot ci = true) : SameLk decls (decls.map modelDecl) := by
  intro c
  rw [findConst_map_model]
  cases hc : findConst decls c with
  | none => exact .refl _
  | some ci =>
    have hq := h ci (findDecl_eq_some hc).1
    cases ci with
    | defnInfo d => rw [Option.map_some, modelDecl_defn hq]; exact .defn d _
    | thmInfo d => exact .thm d _
    | opaqueInfo d => exact .opq d _
    | quotInfo q => cases hq
    | axiomInfo a =>
      have : ¬ (a.name == ``Quot.sound) = true := by simpa [noQuot] using hq
      rw [Option.map_some, show modelDecl (.axiomInfo a) = .axiomInfo a from ite_eq_right this]
      exact .refl _
    | inductInfo => exact .refl _
    | ctorInfo => exact .refl _
    | recInfo => exact .refl _

theorem declsIn_model {view : EnvView} {cfg : ErasureConfig} {P decls : List ConstantInfo} {e : Expr} (hP : FromView view P)
    (hd : collectDeps view cfg e = .ok decls) (hin : ∀ ci ∈ decls, (findDecl P ci.name).isSome = true) :
    declsIn P decls = decls.map modelDecl := by
  have key : ∀ ci ∈ decls, findDecl P ci.name = some (modelDecl ci) := by
    intro ci hci
    obtain ⟨ci', h1⟩ := Option.isSome_iff_exists.1 (hin ci hci)
    obtain ⟨h2, h3⟩ := findDecl_eq_some h1
    obtain ⟨ci₀, h4, h5⟩ := hP ci' h2
    rw [h3, collectDeps_view hd ci hci] at h4
    cases h4
    rw [h1, h5]
  unfold declsIn
  clear hd hin
  induction decls with
  | nil => rfl
  | cons ci l ih =>
    rw [List.filterMap_cons, key ci List.mem_cons_self, List.map_cons, ← ih fun x hx => key x (List.mem_cons_of_mem _ hx)]

/-! ## The program of the model in the emitted program -/

/-- The emitted declarations have those of the model, up to names. -/
theorem lsim_of {M L : GlobalDeclarations} (h : EnvSim M (mapLenvA L)) : LSim M L where
  ctor i c b np cd hc := by
    obtain ⟨cd', h1, h2⟩ := h.isProp hc
    rw [ctorIsPropParsDecl_mapA] at h1
    exact ⟨cd', h1, h2⟩
  body kn b hb := by
    have h1 : lookupConst M kn = some ⟨some b⟩ := by
      unfold bodyOf? at hb
      unfold lookupConst
      split at hb
      · rename_i cb hf
        obtain ⟨o⟩ := cb
        cases hb
        rw [hf]
      · cases hb
    have h2 := h.cst _ _ h1
    rw [lookupConst_mapA] at h2
    obtain ⟨cb, h3, h4⟩ := Option.map_eq_some_iff.1 h2
    obtain ⟨o⟩ := cb
    cases o with
    | none => cases h4
    | some b' =>
      obtain rfl : an b' = b := by simpa using h4
      refine ⟨b', ?_, (an_an b').symm⟩
      unfold lookupConst at h3
      unfold bodyOf?
      split at h3
      · rename_i cb hf; rw [hf]; cases h3; rfl
      · cases h3

/-- `Nat` is declared in the larger declarations too. -/
theorem natId_sim {M L : GlobalDeclarations} (H : LSim M L) {ds : List ConstantInfo} {i : InductiveId} (h : natId? ds M = some i) :
    natId? ds L = some i := by
  unfold natId? at h ⊢
  split at h
  case h_2 => cases h
  rename_i iv hiv
  split at h
  case isFalse => cases h
  rename_i hd
  rw [ite_eq_left (declB_sim H hd)]
  exact h

theorem checkValAt_sim {M L : GlobalDeclarations} (H : LSim M L) {ds : List ConstantInfo} {S : List At} {a : At}
    (h : checkValAt ds M S a = true) : checkValAt ds L S a = true := by
  unfold checkValAt at h ⊢
  split at h
  case h_2 => cases h
  rename_i d b hd hb
  obtain ⟨b', hb', h1⟩ := H.body _ _ hb
  rw [hd, hb']
  dsimp only
  rw [Bool.and_eq_true] at h ⊢
  exact ⟨h.1, walk_sim H _ _ _ _ _ _ _ h1 h.2⟩

/-! ## The value theorem -/

/-- The bodies at the end of a run are closed. -/
theorem RunOK.lenvClosed {decls : List ConstantInfo} {view : EnvView} {cfg : ErasureConfig} {e : Expr} {S₀ : List At}
    {st : ErasureState} {tb : LBTerm} (R : RunOK decls view cfg e S₀ st tb) : lenvClosedB (mapLenvA st.gdecls) = true := by
  unfold lenvClosedB mapLenvA
  rw [List.all_eq_true]
  intro x hx
  obtain ⟨⟨kn, d⟩, hx', rfl⟩ := List.mem_map.1 hx
  cases d with
  | inductiveDecl m => rfl
  | constantDecl cb =>
    obtain ⟨o⟩ := cb
    cases o with
    | none => rfl
    | some b =>
      obtain ⟨h5, h6⟩ := R.inv.bodies kn b hx'
      show (closedn 0 (an b) && noFV (an b)) = true
      rw [closedn_an, h5, noFV_an_of b h6]; rfl

/-- **The value theorem from the recursive definitions**: for a program of the class `inClassV`, all that is left is that the emitted
fixpoint of each recursive definition is tied to the kernel value (`hrec`). `value_of_erase_env` gets this from a check inside the
program, and `value_of_erase_cert` (`RecCert.lean`) from a table of definitions that were checked before. -/
theorem value_of_ties {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)
    {P : List ConstantInfo} {ζ : Sigs} {E : Env ζ} {B : Binds ζ} (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hQ : EqOK E B)
    (pre : Metalean.ClassicalEnv.E.as ⟶ E.as) (hax : pre.Forall fun entry => ¬ Metalean.StructSemantics.IsAxiom entry)
    {ηN : Head ζ (.inductive nSig)} (hNat : B ``Nat = some (.ind ηN 0)) (hn : (E.get ηN).block = nBlock)
    {view : EnvView} {cfg : ErasureConfig} {e : Expr} {t : Metalean.Expr ζ 0 0}
    (he : TrM E B .nil .nil .nil e t) (ht : E[.nil] ⊢ t : mN ηN) {decls : List ConstantInfo}
    {lenv : GlobalDeclarations} {tb : LBTerm} {inl : List Kername} (hP : FromView view P) (hcl : InClassV view cfg e)
    (hd : collectDeps view cfg e = .ok decls) {S₀ : List At} (hS₀ : srcSV view cfg decls e = .ok S₀)
    (hq : quotOK P view cfg decls S₀ e = true) (hin : ∀ ci ∈ decls, (findDecl P ci.name).isSome = true)
    (hr : erasePure view cfg decls e = .ok (.untyped lenv (some tb), inl))
    (hrec : ∀ {N : Names ζ}, NamesOfG P B N → lenvClosedB (mapLenvA lenv) = true →
      (∀ a ∈ keptS decls S₀, ∃ d b, findConst decls a.1 = some (.defnInfo d) ∧
        lookupConst lenv (toKername a.1) = some ⟨some b⟩ ∧ an b = srcBody view cfg decls d) →
      (∀ a ∈ S₀, ∀ iv, findConst decls a.1 = some (.inductInfo iv) → HasBlock decls lenv iv) →
      ∀ a ∈ keptS decls S₀, ∀ d, findConst decls a.1 = some (.defnInfo d) → (preDef? view cfg (.defnInfo d)).isNone = false →
        BodyTied E B N lenv (keptS decls S₀) a) :
    ∃ (i : InductiveId) (n : ℕ), (∀ v, LBEval defaultFlags lenv tb v ↔ v = numLB i n) ∧
      (∀ j : ℕ, E[.nil] ⊢ t ≡ natLitM ηN j : mN ηN → j = n) ∧ ∀ j : ℕ, ProvEq E ηN t j → j = n := by
  -- the run
  obtain ⟨S₁, hS₁, -, m2, m3⟩ := model_of_erase hcl hd hr
  rw [hS₀] at hS₁; cases hS₁
  obtain ⟨S₁, st, iv, hS₁, hSet, rfl, R, -, -, hnat⟩ := runV_ok hcl hd hr
  rw [hS₀] at hS₁; cases hS₁
  have hclosed := R.lenvClosed
  -- the checks over the declarations of the model
  obtain ⟨i, hnat', hmain, hvals⟩ : ∃ i, natId? (declsIn P decls) st.gdecls = some i ∧
      walk ⟨declsIn P decls, st.gdecls, keptS decls S₀, .nil, .nil, none⟩ travFuel .nil .nil 0 e tb = true ∧
      ∀ a ∈ keptS decls S₀, ∀ d, findConst decls a.1 = some (.defnInfo d) → preDef? view cfg (.defnInfo d) = none →
        checkValAt (declsIn P decls) st.gdecls (keptS decls S₀) a = true := by
    unfold quotOK at hq
    rcases Bool.or_eq_true_iff.1 hq with hq | hq
    · -- without quotients: the declarations are the same up to their blocks
      have hlk : SameLk decls (declsIn P decls) := by rw [declsIn_model hP hd hin]; exact sameLk_model (List.all_eq_true.1 hq)
      refine ⟨_, by rw [← natId_lk hlk]; exact hnat, by rw [← walk_lk hlk]; exact R.acc _ (.refl _), fun a ha d hd' hpre => ?_⟩
      obtain ⟨d₁, b, hd₁, hb, -, hp⟩ := R.body ha
      rw [hd'] at hd₁; cases hd₁
      have hw := hp a.2 ha hpre _ (.refl _)
      rw [walk_lk hlk] at hw
      obtain ⟨d', as, h5, h6, -⟩ := hSet.src a.1 a.2 ha
      rw [hd'] at h5; cases h5
      have hbo : bodyOf? st.gdecls (toKername a.1) = some b := by unfold bodyOf?; rw [hb]
      have hf : findConst (declsIn P decls) a.1 = some (.defnInfo { d with all := d.name :: .nil }) := by
        rw [declsIn_model hP hd hin, findConst_map_model, hd', Option.map_some,
          modelDecl_defn (List.all_eq_true.1 hq _ (findDecl_eq_some hd').1)]
      unfold checkValAt
      rw [hf, hbo]
      dsimp only
      rw [h6, beq_self_eq_true, Bool.true_and]
      exact hw
    · -- with quotients: the class has the check for the program of the model
      dsimp only at hq
      rw [Bool.and_eq_true, Bool.and_eq_true] at hq
      obtain ⟨⟨h1, h2⟩, h3⟩ := hq
      have H : LSim (srcProg view cfg decls S₀) st.gdecls := lsim_of (envSim_of m2 m3)
      obtain ⟨i, hi'⟩ := Option.isSome_iff_exists.1 h1
      have hAn : AnEq (srcMain decls e) tb := by
        unfold AnEq srcMain
        rw [← R.mod, an_an]
      refine ⟨i, natId_sim H hi', walk_sim H _ _ _ _ _ _ _ hAn h2, fun a ha d hd' hpre => ?_⟩
      have h := List.all_eq_true.1 h3 a ha
      rw [hd'] at h
      dsimp only at h
      rw [hpre] at h
      exact checkValAt_sim H h
  suffices htied : ∀ {N : Names ζ}, NamesOfG P B N → ∀ a ∈ keptS decls S₀, BodyTied E B N st.gdecls (keptS decls S₀) a from
    ⟨i, program_value_tied hm hi henv hE hQ pre hax hNat hn (declsIn_sub P decls) he ht hclosed htied hnat' hmain⟩
  -- the kept constants
  intro N hN a ha
  obtain ⟨d, -, hd', -⟩ := R.body ha
  cases hpre : preDef? view cfg (.defnInfo d) with
  | none => exact tied_of_val henv hE hQ hN (declsIn_sub P decls) hclosed (hvals a ha d hd' hpre)
  | some p => exact hrec hN hclosed m2 m3 a ha d hd' (by rw [hpre]; rfl)

/-- **The value of an erased program, over an environment of its source.** Here the environment `E` of the program is given, and
that the main term has the type `Nat` in it. So it speaks also of programs whose environment `buildEnvQ` cannot build. The class is
computed on the source (`hc`). -/
theorem value_of_erase_env {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)
    {P : List ConstantInfo} {ζ : Sigs} {E : Env ζ} {B : Binds ζ} (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hQ : EqOK E B)
    (pre : Metalean.ClassicalEnv.E.as ⟶ E.as) (hax : pre.Forall fun entry => ¬ Metalean.StructSemantics.IsAxiom entry)
    {ηN : Head ζ (.inductive nSig)} (hNat : B ``Nat = some (.ind ηN 0)) (hn : (E.get ηN).block = nBlock)
    {view : EnvView} {cfg : ErasureConfig} {e : Expr} {t : Metalean.Expr ζ 0 0}
    (he : TrM E B .nil .nil .nil e t) (ht : E[.nil] ⊢ t : mN ηN) {decls : List ConstantInfo}
    {lenv : GlobalDeclarations} {tb : LBTerm} {inl : List Kername} (hP : FromView view P) (hc : inClassRec P view cfg e = .ok ())
    (hd : collectDeps view cfg e = .ok decls) (hr : erasePure view cfg decls e = .ok (.untyped lenv (some tb), inl)) :
    ∃ (i : InductiveId) (n : ℕ), (∀ v, LBEval defaultFlags lenv tb v ↔ v = numLB i n) ∧
      (∀ j : ℕ, E[.nil] ⊢ t ≡ natLitM ηN j : mN ηN → j = n) ∧ ∀ j : ℕ, ProvEq E ηN t j → j = n := by
  -- the class
  unfold inClassRec at hc
  obtain ⟨_, hcl, hc⟩ := bind_ok hc
  rw [hd] at hc
  dsimp only at hc
  obtain ⟨S₀, hS₀, hc⟩ := bind_ok hc
  obtain ⟨_, hin, hc⟩ := bind_ok hc
  obtain ⟨_, hq, hc⟩ := bind_ok hc
  have hq := need_ok hq
  have hin := List.all_eq_true.1 (need_ok hin)
  split at hc
  · cases hc
  rename_i hrec
  have hrec : ∀ a ∈ keptS decls S₀, recOK view cfg decls (keptS decls S₀) (recData? P view cfg decls S₀) a = true :=
    fun a ha => by simpa using List.find?_eq_none.1 hrec a ha
  refine value_of_ties hm hi henv hE hQ pre hax hNat hn he ht hP hcl hd hS₀ hq hin hr fun hN hclosed m2 m3 a ha d hd' hpre => ?_
  have h := hrec a ha
  unfold recOK at h
  rw [hd'] at h
  dsimp only at h
  rw [hpre, Bool.false_or] at h
  obtain ⟨sw, -, h⟩ := List.any_eq_true.1 h
  exact tied_of_rec henv hE hQ hN (declsIn_sub P _) hclosed (checkRecAt_sim (lsim_of (envSim_of m2 m3)) h)

/-- **The value theorem for the eraser itself, for both settings of `structural`.** If the program `e` is in the class
(`InClassR`, a computation on the source), and the shipped eraser gives an answer `(lenv, tb)`, then the emitted program has
exactly one value, a numeral `n`, and `n` is the numeral that is equal to the main term in the environment of the program, by
computation or by a proof, if there is one. `P` is taken from the view (`hP`, true by construction: `fromView_names`). The only
premise that is no computation is the tower of inaccessible cardinals. -/
theorem value_of_erase_rec {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)
    {k : Nat} {P : List ConstantInfo} {view : EnvView} {cfg : ErasureConfig} {e : Expr} {decls : List ConstantInfo}
    {lenv : GlobalDeclarations} {tb : LBTerm} {inl : List Kername} (hP : FromView view P) (hc : InClassR k P view cfg e)
    (hd : collectDeps view cfg e = .ok decls) (hr : erasePure view cfg decls e = .ok (.untyped lenv (some tb), inl)) :
    ∃ (i : InductiveId) (ζ : Sigs) (E : Env ζ) (B : Binds ζ) (ηN : Head ζ (.inductive nSig)) (t : Metalean.Expr ζ 0 0),
      ProgEnv P ζ E B ∧ EnvWF E ∧ B ``Nat = some (.ind ηN 0) ∧ TrM E B .nil .nil .nil e t ∧ E[.nil] ⊢ t : mN ηN ∧
      ∃ n : ℕ, (∀ v, LBEval defaultFlags lenv tb v ↔ v = numLB i n) ∧
        (∀ j : ℕ, E[.nil] ⊢ t ≡ natLitM ηN j : mN ηN → j = n) ∧ ∀ j : ℕ, ProvEq E ηN t j → j = n := by
  unfold InClassR inClassR at hc
  obtain ⟨_, hcl, hty⟩ := bind_ok hc
  have hty := need_ok hty
  unfold srcTyped at hty
  split at hty
  · cases hty
  rename_i g _
  rw [Bool.and_eq_true, Bool.and_eq_true] at hty
  obtain ⟨⟨h6, h7⟩, h8⟩ := hty
  obtain ⟨p, -⟩ := Option.isSome_iff_exists.1 h6
  obtain ⟨q, -⟩ := Option.isSome_iff_exists.1 h8
  obtain ⟨i, h⟩ := value_of_erase_env hm hi g.henv g.hwf (eqOK_of_B h7) p.1 p.2 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 hP hcl hd hr
  exact ⟨i, g.ζ, g.E, g.B, q.1.1, q.1.2, g.henv, g.hwf, q.2.1, q.2.2.2.1, q.2.2.2.2, h⟩

end NaturalModel.E4.Gen
