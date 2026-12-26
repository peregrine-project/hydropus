import NaturalModel.EraseSim3.RecHeadEnc
import NaturalModel.EraseSim2.Env2

/-!
# A main term that is a recursor spine

`erase_sim_recTop`: the term lemma (`erases_orelD`) for the minors and the major premise
(each in `coreL`, `PBL`, with its constants `GoodK2`), combined with `orelD_recLetH`: the emitted
main term `recLets 0 (mins'.zip minors) (F (maj'↑N))` is `CR`-related at every index to `erG` of
every translation of the spine under `recHeadEnc`, given the typed condition `P` on the values of
the closed erased major.
-/

namespace NaturalModel.EraseSim3

open Lean EraseProof NaturalModel.EraseSim NaturalModel.EraseSim2 NaturalModel.SetModel.Real
  NaturalModel.Asm

variable {ζ : Metalean.Sigs} {fl : WcbvFlags} {lenv : GlobalDeclarations}
  {E : Metalean.Env ζ} {B : Binds ζ} {lps : List Name} {P : List ConstantInfo} {σ : EvalEnv}

/-- **The main term is a recursor spine** (one sort, no indices, no extra arguments, identity
field orders) over core minors and major. -/
theorem erase_sim_recTop (hcl : LenvClosed lenv) (hfl : fl.with_constructor_as_block = false)
    {Ep₀ : ErParams ζ} (hc₀ : Ep₀.Closed)
    {Fr : ∀ {ι : Metalean.IndSig}, Metalean.Head ζ (.inductive ι) → Nat → LBTerm}
    (hE : EpLift (recHeadEnc Ep₀ Fr)) (henv : ProgEnv P ζ E B) (hsub : SubEnv σ.decls P)
    (hinjB : ∀ c₁ c₂, B c₁ ≠ none → B c₂ ≠ none → toKername c₁ = toKername c₂ → c₁ = c₂)
    (hdefs : ∀ c ci, findDecl σ.decls c = some ci → (lookupConst lenv (toKername c)).isSome = true →
      ∃ v, ci = .defnInfo v)
    (O : ErasesSim2Open E B lps σ lenv (recHeadEnc Ep₀ Fr) fl)
    (hcst : ∀ {kind : Metalean.ConstKind} {nl : Nat} (η : Metalean.Head ζ (.const kind nl)),
      ∃ w, LBEval fl lenv ((recHeadEnc Ep₀ Fr).cst η) w)
    {c : Name} {us : List Level} {ps ms mins : List Expr} {maj : Expr}
    {mins' : List LBTerm} {maj' F : LBTerm} {minors : List Erasure.RecMinor} {Q : LBTerm → Prop}
    {ι : Metalean.IndSig} {η : Metalean.Head ζ (.inductive ι)} {s : Fin ι.nsorts}
    {orders : List (List (List Nat))} (hB : B c = some (.recr η s orders))
    (hord : ∀ (t : Fin ι.nsorts) (c' : Fin (ι.nctors t)) (o : List Nat),
      (orders[t.val]?.bind (·[c'.val]?)) = some o →
      Metalean.Frontend.isIdentityOrder o ((ι.ctors t c').nfields + (ι.ctors t c').nrecFields) = true)
    (hns : ι.nsorts = 1) (hni : ι.nindices s = 0)
    (hps : ps.length = ι.nparams) (hms : ms.length = 1) (hmins : mins.length = Fin.sum ι.nctors)
    (hlen' : mins.length = mins'.length) (hlenm : minors.length = mins'.length)
    (hmE : ∀ (i : Nat) a a', mins[i]? = some a → mins'[i]? = some a' →
      Erases E B lps σ .nil List.nil a a' ∧ (∀ k, HasConst k a' → GoodK2 fl B lenv (recHeadEnc Ep₀ Fr) k) ∧
        ErasesDeps E B σ lenv a' ∧ PBL lenv false a' ∧ coreL a' = true)
    (hME : Erases E B lps σ .nil List.nil maj maj' ∧
      (∀ k, HasConst k maj' → GoodK2 fl B lenv (recHeadEnc Ep₀ Fr) k) ∧
        ErasesDeps E B σ lenv maj' ∧ PBL lenv false maj' ∧ coreL maj' = true)
    (hQ : ∀ v, LBEval fl lenv maj' v → Q v)
    (hFr : Fr η s.val = F) (hF : closedn mins'.length F = true)
    (hfix : FixRel fl lenv mins'.length Q F F) {defs : List (@FixDef LBTerm)} {idx : Nat}
    (hFfix : F = .fix defs idx) {t : Metalean.Expr ζ lps.length 0}
    (ht : TrM E B lps .nil List.nil
      (mkAppN (.const c us) (ps ++ ms ++ mins ++ List.nil ++ [maj] ++ List.nil).toArray) t) :
    ∀ k, CR fl lenv k (recLets 0 (mins'.zip minors) (.app F (lbLift mins'.length 0 maj')))
      (erG (recHeadEnc Ep₀ Fr) t) := by
  have hc := recHeadEnc_closed hc₀ Fr
  have term : ∀ {a : Expr} {a' : LBTerm}, Erases E B lps σ .nil List.nil a a' →
      (∀ k, HasConst k a' → GoodK2 fl B lenv (recHeadEnc Ep₀ Fr) k) → ErasesDeps E B σ lenv a' →
      PBL lenv false a' → coreL a' = true →
      ∀ Γ'' ta, TrM E B lps Γ'' List.nil a ta → ORelD fl lenv (recHeadEnc Ep₀ Fr) List.nil a' ta :=
    fun hEr hG hd hp hco Γ'' ta hta =>
      (erases_orelD hcl hfl hc hE henv hsub hinjB hdefs O false (fun h => by cases h) hcst hEr hG hd
        hp hco List.nil (fun _ h => by cases h) rfl Γ'' ta hta (fun h => by cases h)).toD
  have h := orelD_recLetH (Ep₀ := Ep₀) (Fr := Fr) (P := Q) hcl hfl hc₀ hB hord hns hni hps hms hmins
    hlen' hlenm
    (fun i a a' ha ha' Γ'' ta hta => by
      obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hmE i a a' ha ha'
      exact term h₁ h₂ h₃ h₄ h₅ Γ'' ta hta)
    (fun Γ'' ta hta => term hME.1 hME.2.1 hME.2.2.1 hME.2.2.2.1 hME.2.2.2.2 Γ'' ta hta)
    (by
      rintro k σl σr ⟨hl, -⟩ v hv
      have : σl = List.nil := List.eq_nil_of_length_eq_zero hl
      subst this
      exact hQ v (by simpa [substl] using hv))
    hFr hF hfix hFfix ht
  intro k
  have := h.2 k List.nil List.nil (sd_nil k)
  simpa [substl, mkApps] using this

end NaturalModel.EraseSim3

namespace NaturalModel.EraseSim3

open EraseProof NaturalModel.EraseSim2

variable {fl : WcbvFlags} {lenv : GlobalDeclarations}

/-- From `CR` at every index: every right value has a left value related to it at index `0`; at a
first-order right value the two are `ErRelP`-related (`vrel_errel`). -/
theorem cr_sim (hfl : fl.with_constructor_as_block = false) {a b w : LBTerm}
    (h : ∀ k, CR fl lenv k a b) (hev : LBEval fl lenv b w) :
    ∃ v, LBEval fl lenv a v ∧ VRel fl lenv 0 v w ∧ (noLam w = true → ErRelP lenv v w) := by
  obtain ⟨i, hi⟩ := lbevalN_of_lbeval hfl hev
  obtain ⟨v, hv, hr⟩ := h i i (Nat.le_refl _) w hi
  rw [Nat.sub_self] at hr
  exact ⟨v, hv, hr, fun hw => vrel_errel hr hw⟩

end NaturalModel.EraseSim3
