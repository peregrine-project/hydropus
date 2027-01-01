import NaturalModel.Er.Gen.InClassV

/-!
# The value of an erased program, for both settings of `structural`

`srcProg` is the program of the model: it is computed from the source, and it has the declarations of the entries of the class.
`srcAccept` runs the whole check (`acceptNat`) on it, once for the source. By `model_of_erase` a successful run of the shipped
eraser emits this program, up to names and up to declarations that it adds, so each evaluation of the program of the model is one
of the emitted program (`EnvSim.eval`).

**`value_of_run`**: if `srcAccept` accepts the source, then every successful run gives a program with exactly one value, the
numeral of the main term. No premise reads the output of the eraser.
-/

set_option autoImplicit false

namespace NaturalModel.E4.Gen

open Lean Erasure EraseProof
open Metalean (EnvWF Env Sigs Head Defeq)
open EraseProof.Test.NVL (nSig mN)
open EraseProof.StateLemmas (kername_eq_of_beq)
open NaturalModel.Struct3 NaturalModel.Struct3.Anon NaturalModel.Struct3.EmitDefK

universe u

/-! ## Evaluation in larger declarations -/

/-- `L` declares what `M` declares, with the data that an evaluation reads. -/
structure EnvSim (M L : GlobalDeclarations) : Prop where
  cst : ∀ c b, lookupConst M c = some b → lookupConst L c = some b
  ind : ∀ i m o, lookupInd M i = some (m, o) → ∃ m' o', lookupInd L i = some (m', o') ∧ m'.npars = m.npars ∧
    o'.propositional = o.propositional ∧ ∀ (c : Nat) cb, o.ctors[c]? = some cb → ∃ cb', o'.ctors[c]? = some cb' ∧ cb'.nargs = cb.nargs

namespace EnvSim

variable {M L : GlobalDeclarations} (h : EnvSim M L)
include h

theorem ctor {i : InductiveId} {c : Nat} {m : MutualInductiveBody} {o : OneInductiveBody} {cb : ConstructorBody}
    (hc : lookupCtor M i c = some (m, o, cb)) : ∃ m' o' cb', lookupCtor L i c = some (m', o', cb') ∧ m'.npars = m.npars ∧
      o'.propositional = o.propositional ∧ cb'.nargs = cb.nargs := by
  unfold lookupCtor at hc ⊢
  obtain ⟨⟨m₁, o₁⟩, h1, h2⟩ := Option.bind_eq_some_iff.1 hc
  obtain ⟨cb₁, h3, h4⟩ := Option.bind_eq_some_iff.1 h2
  cases h4
  obtain ⟨m', o', k1, k2, k3, k4⟩ := h.ind i _ _ h1
  obtain ⟨cb', k5, k6⟩ := k4 c _ h3
  exact ⟨m', o', cb', by rw [k1]; simp [k5], k2, k3, k6⟩

theorem isProp {i : InductiveId} {c pars : Nat} {cb : ConstructorBody} {b : Bool}
    (hc : ctorIsPropParsDecl M i c = some (b, pars, cb)) :
    ∃ cb', ctorIsPropParsDecl L i c = some (b, pars, cb') ∧ cb'.nargs = cb.nargs := by
  unfold ctorIsPropParsDecl at hc ⊢
  obtain ⟨⟨m, o, cb₁⟩, h1, h2⟩ := Option.map_eq_some_iff.1 hc
  cases h2
  obtain ⟨m', o', cb', k1, k2, k3, k4⟩ := h.ctor h1
  exact ⟨cb', by rw [k1]; simp [k2, k3], k4⟩

/-- **An evaluation stays one in larger declarations.** -/
theorem eval {fl : WcbvFlags} {t v : LBTerm} (hev : LBEval fl M t v) : LBEval fl L t v := by
  refine LBEval.ind (motive := fun t v _ => LBEval fl L t v) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hev
  · exact fun _ _ a b => .box a b
  · exact fun _ _ _ a b c => .beta a b c
  · exact fun _ _ a b => .zeta a b
  · intro _ _ _ _ _ _ _ _ _ h₁ _ h₃ h₄ h₅ h₆ _ a b
    obtain ⟨cb', k1, k2⟩ := h.isProp h₃
    exact .iota h₁ a k1 h₄ (by rw [k2]; exact h₅) h₆ b
  · intro _ _ _ _ _ _ _ _ _ h₁ _ h₃ h₄ h₅ h₆ _ a b
    obtain ⟨cb', k1, k2⟩ := h.isProp h₃
    exact .iotaBlock h₁ a k1 h₄ (by rw [k2]; exact h₅) h₆ b
  · intro _ i _ _ _ _ _ h₁ _ h₃ h₄ _ a b
    refine .iotaSing h₁ a ?_ h₄ b
    unfold indIsPropAndPars at h₃ ⊢
    obtain ⟨⟨m, o⟩, h1, h2⟩ := Option.map_eq_some_iff.1 h₃
    obtain ⟨m', o', k1, k2, k3, -⟩ := h.ind _ _ _ h1
    rw [k1]
    simp only [Option.map_some, k2, k3]
    exact congrArg some h2
  · exact fun h₁ _ _ h₄ _ a b c => .fix h₁ a b h₄ c
  · exact fun h₁ _ _ h₄ h₅ a b => .fixValue h₁ a b h₄ h₅
  · exact fun h₁ _ h₃ _ _ a b c => .fix' h₁ a h₃ b c
  · exact fun h₁ h₂ _ a => .delta (h.cst _ _ h₁) h₂ a
  · intro _ _ _ _ _ _ h₁ _ h₃ h₄ h₅ _ a b
    obtain ⟨cb', k1, k2⟩ := h.isProp h₃
    exact .proj h₁ a k1 (by rw [k2]; exact h₄) h₅ b
  · intro _ _ _ _ _ _ h₁ _ h₃ h₄ h₅ _ a b
    obtain ⟨cb', k1, k2⟩ := h.isProp h₃
    exact .projBlock h₁ a k1 (by rw [k2]; exact h₄) h₅ b
  · intro _ p h₁ _ h₃ a
    refine .projProp h₁ a ?_
    unfold indIsPropAndPars at h₃ ⊢
    obtain ⟨⟨m, o⟩, h1, h2⟩ := Option.map_eq_some_iff.1 h₃
    obtain ⟨m', o', k1, k2, k3, -⟩ := h.ind _ _ _ h1
    rw [k1]
    simp only [Option.map_some, k2, k3]
    exact congrArg some h2
  · intro _ _ _ _ _ _ _ _ _ h₁ h₂ _ h₄ _ a b
    obtain ⟨m', o', cb', k1, k2, -, k4⟩ := h.ctor h₂
    exact .construct h₁ k1 a (by rw [k2, k4]; exact h₄) b
  · intro _ _ _ _ _ _ _ h₁ h₂ h₃ _ a
    obtain ⟨m', o', cb', k1, k2, -, k4⟩ := h.ctor h₂
    exact .constructBlock h₁ k1 (by rw [k2, k4]; exact h₃) (a.imp fun _ _ h => h.2)
  · exact fun _ h₂ _ a b => .appCong a h₂ b
  · exact .prim
  · intro t ht
    refine .atom ?_
    unfold lbAtom at ht ⊢
    split at ht <;> try first | rfl | cases ht
    rw [Bool.and_eq_true] at ht ⊢
    refine ⟨ht.1, ?_⟩
    obtain ⟨⟨m, o, cb⟩, h1⟩ := Option.isSome_iff_exists.1 ht.2
    obtain ⟨m', o', cb', k1, -⟩ := h.ctor h1
    rw [k1]; rfl

end EnvSim

/-! ## The program of the model -/

section model

variable (view : EnvView) (cfg : ErasureConfig) (decls : List ConstantInfo)

/-- The declared body of an inductive type, without names. -/
def srcOne (T : Name) : OneInductiveBody := match findConst decls T with
  | some (.inductInfo iv) =>
    { name := "", propositional := (match Pure.isPropFormerType ⟨decls⟩ oracleFuel .nil iv.type with | .ok b => b | .error _ => false),
      ctors := iv.ctors.map fun c => { name := "", nargs := Src.ctorN decls c }, projs := .nil }
  | _ => { name := "", propositional := false, ctors := .nil, projs := .nil }

/-- **The program of the model**: a declaration for each entry of the class. -/
def srcProg (S₀ : List At) : GlobalDeclarations := S₀.filterMap fun a => match findConst decls a.1 with
  | some (.inductInfo iv) =>
    some (mutualBlockKername iv.all, .inductiveDecl { npars := iv.numParams, bodies := iv.all.map (srcOne decls) })
  | some (.defnInfo d) => some (toKername a.1, .constantDecl ⟨some (srcBody view cfg decls d)⟩)
  | _ => none

/-- The main term of the model. -/
def srcMain (e : Expr) : LBTerm := srcM decls .nil travFuel true .nil .nil 0 e

end model

variable {view : EnvView} {cfg : ErasureConfig} {decls : List ConstantInfo} {e : Expr}

/-- The emitted declarations have those of the model. -/
theorem envSim_of {S₀ : List At} {lenv : GlobalDeclarations}
    (h1 : ∀ a ∈ keptS decls S₀, ∃ d b, findConst decls a.1 = some (.defnInfo d) ∧
      lookupConst lenv (toKername a.1) = some ⟨some b⟩ ∧ an b = srcBody view cfg decls d)
    (h2 : ∀ a ∈ S₀, ∀ iv, findConst decls a.1 = some (.inductInfo iv) → HasBlock decls lenv iv) :
    EnvSim (srcProg view cfg decls S₀) (mapLenvA lenv) := by
  refine ⟨fun c b hb => ?_, fun i m o ho => ?_⟩
  · unfold lookupConst at hb
    split at hb
    case h_2 => cases hb
    rename_i kn cb hf
    cases hb
    obtain rfl : kn = c := kername_eq_of_beq (List.find?_some (p := fun x : Kername × GlobalDecl => x.1 == c) hf)
    obtain ⟨a, ha, hab⟩ := List.mem_filterMap.1 (List.mem_of_find?_eq_some hf)
    split at hab
    · cases hab
    · rename_i d hd
      cases hab
      have hni : isInd decls a.1 = false := by unfold isInd; rw [hd]
      obtain ⟨d', b, k1, k2, k3⟩ := h1 a (mem_keptS.2 ⟨ha, hni⟩)
      rw [hd] at k1; cases k1
      rw [lookupConst_mapA, k2, ← k3]; rfl
    · cases hab
  · rw [lookupInd_mapA]
    unfold lookupInd at ho ⊢
    split at ho
    case h_2 => cases ho
    rename_i kn mib hf
    obtain ⟨o₁, ho₁, e₁⟩ := Option.map_eq_some_iff.1 ho
    cases e₁
    have hk := kername_eq_of_beq (List.find?_some (p := fun x : Kername × GlobalDecl => x.1 == i.mutualBlockName) hf)
    obtain ⟨a, ha, hab⟩ := List.mem_filterMap.1 (List.mem_of_find?_eq_some hf)
    split at hab
    · rename_i iv hiv
      cases hab
      dsimp only at hk ho₁
      obtain ⟨bodies, k1, k2⟩ := h2 a ha iv hiv
      rw [List.getElem?_map] at ho₁
      obtain ⟨T, hT, e₂⟩ := Option.map_eq_some_iff.1 ho₁
      subst e₂
      obtain ⟨ob, hob, ivn, g1, g2, g3, g4⟩ := RegisterInd.forall₂_get k2 (k := i.idx) (a := (T, i.idx)) (by
        rw [List.getElem?_zipIdx, hT]; simp)
      have g1 : findConst decls T = some (.inductInfo ivn) := g1
      have g4 : Pure.isPropFormerType ⟨decls⟩ oracleFuel .nil ivn.type = .ok ob.propositional := g4
      rw [← hk, k1]
      refine ⟨{ npars := iv.numParams, bodies }, ob, by dsimp only; rw [hob]; rfl, rfl, ?_, fun c cb hcb => ?_⟩
      · unfold srcOne; rw [g1]; dsimp only; rw [g4]
      · unfold srcOne at hcb
        rw [g1] at hcb
        dsimp only at hcb
        rw [List.getElem?_map] at hcb
        obtain ⟨cn, hcn, e₃⟩ := Option.map_eq_some_iff.1 hcb
        subst e₃
        obtain ⟨cv, cb', q1, q2, q3⟩ := g3 c cn hcn
        refine ⟨cb', q2, ?_⟩
        unfold Src.ctorN
        rw [show findConst decls cn = some (.ctorInfo cv) from q1]
        exact q3
    · cases hab
    · cases hab

/-! ## The value theorem -/

/-- **The whole check on the source**: the program is in the class, its environment and its main term are typed in the kernel's
type theory, and the check of an erased program accepts the program of the model. It does not run the eraser. The result is
the type `Nat` of the model; the error is the first check that refuses. `k`: the fuel of the type checker. -/
def srcAccept (k : Nat) (P : List ConstantInfo) (view : EnvView) (cfg : ErasureConfig) (e : Expr) : Except String InductiveId :=
  match inClassV view cfg e with
  | .error m => .error m
  | .ok _ => match collectDeps view cfg e with
    | .error _ => .error "fragment"
    | .ok decls => match srcSV view cfg decls e with
      | .error m => .error m
      | .ok S₀ => match buildEnvQ k P.length P with
        | .error m => .error s!"environment: {m}"
        | .ok g => match pre? g.E, natTermAt g k k e with
          | none, _ => .error "axioms"
          | _, none => .error "main term"
          | some _, some _ => if eqB g.E g.B then
              let M := srcProg view cfg decls S₀
              let tb := srcMain decls e
              let (eqs, sws) := eqnsOf view cfg decls M
              let ds := declsIn P (decls ++ eqs)
              match natId? decls M with
              | none => .error "no Nat"
              | some i => if acceptNat ds M (keptS decls S₀) sws e tb i || acceptNat ds M (findS ds M sws e tb) sws e tb i then .ok i
                else .error "erased program"
            else .error "Eq"

/-- **The value theorem for every successful run of the shipped eraser**, for both settings of `structural`. If the source passes
`srcAccept`, a computation that does not run the eraser, and `erasePure` gives the answer `(lenv, tb)`, then the emitted program
has exactly one value, a numeral `n`, and `n` is the numeral that is equal to the main term in the environment `E` of the
program, by computation or by a proof of the equation (`ProvEq`), if there is one. The only premise that is no computation is
the tower of inaccessible cardinals. -/
theorem value_of_run {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible)
    {k : Nat} {P : List ConstantInfo} {i : InductiveId} (hc : srcAccept k P view cfg e = .ok i)
    (hd : collectDeps view cfg e = .ok decls) {lenv : GlobalDeclarations} {tb : LBTerm} {inl : List Kername}
    (hr : erasePure view cfg decls e = .ok (.untyped lenv (some tb), inl)) :
    ∃ (ζ : Sigs) (E : Env ζ) (B : Binds ζ) (ηN : Head ζ (.inductive nSig)) (t : Metalean.Expr ζ 0 0),
      ProgEnv P ζ E B ∧ EnvWF E ∧ B ``Nat = some (.ind ηN 0) ∧ TrM E B .nil .nil .nil e t ∧ E[.nil] ⊢ t : mN ηN ∧
      ∃ n : ℕ, (∀ v, LBEval defaultFlags lenv tb v ↔ v = numLB i n) ∧
        (∀ j : ℕ, E[.nil] ⊢ t ≡ natLitM ηN j : mN ηN → j = n) ∧ ∀ j : ℕ, ProvEq E ηN t j → j = n := by
  unfold srcAccept at hc
  split at hc
  · cases hc
  rename_i hcl
  rw [hd] at hc
  dsimp only at hc
  split at hc
  · cases hc
  rename_i S₀ hS₀
  split at hc
  · cases hc
  rename_i g _
  split at hc
  · cases hc
  · cases hc
  rename_i p q _ _
  split at hc
  case isFalse => cases hc
  rename_i hQ
  split at hc
  · cases hc
  rename_i i' _
  split at hc
  case isFalse => cases hc
  rename_i hck
  cases hc
  -- the value of the program of the model
  obtain ⟨S, hck⟩ : ∃ S, acceptNat _ (srcProg view cfg decls S₀) S _ e (srcMain decls e) i = true := by
    rcases Bool.or_eq_true_iff.1 hck with h | h <;> exact ⟨_, h⟩
  obtain ⟨n, h1, h2, h3⟩ := program_value_of hm hi g.henv g.hwf (eqOK_of_B hQ) p.1 p.2 q.2.1 q.2.2.1 (declsIn_sub P _)
    q.2.2.2.1 q.2.2.2.2 (fun hN hcl a ha => tied_of_check g.henv g.hwf (eqOK_of_B hQ) hN (declsIn_sub P _) hcl ha) hck
  refine ⟨g.ζ, g.E, g.B, q.1.1, q.1.2, g.henv, g.hwf, q.2.1, q.2.2.2.1, q.2.2.2.2, n, ?_, h2, h3⟩
  -- the emitted program is that of the model
  obtain ⟨S₁, hS₁, m1, m2, m3⟩ := model_of_erase hcl hd hr
  rw [hS₀] at hS₁; cases hS₁
  have hev := (envSim_of m2 m3).eval ((h1 _).2 rfl)
  rw [show srcMain decls e = an tb from m1.symm] at hev
  obtain ⟨w, hw, hwe⟩ := ev_of_anon rfl hev
  rw [an_numLB] at hwe
  obtain rfl := an_eq_numLB hwe
  exact fun v => ⟨fun hv => NaturalModel.SetModel.Real.Ev.det (ρ := runP lenv) hv hw, fun hv => hv ▸ hw⟩

end NaturalModel.E4.Gen
