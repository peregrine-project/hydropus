import CLAccept.G3.Thm
import CLAccept.Ind.LeanInd
import CLAccept.Carve.G3.ThmLean

/-!
# Theorems in the chain (the Lean side)

The bindings' agreement (`BindsCorr`, `BindsCorrI`) and the name correspondence (`NameCorr`)
along a constant of any kind (`extendBindsK`; group 1's and the lemmas are stated for
definitions, `extendBinds`), and the con-leche reading of a Lean theorem (`convThm`).
-/

namespace CLAccept

open Metalean (Sigs Env Ctx Head ConstKind Expr Defeq IsType)
open CategoryTheory

variable {ζ : Sigs}

/-- The con-leche constant of a Lean theorem. -/
def cvOfT (v : Lean.TheoremVal) : ConLeche.ConstantVal :=
  ⟨ConLeche.Name.ofLeanName v.name, v.levelParams.map ConLeche.Name.ofLeanName, CLB.conv v.type⟩

/-- con-leche's reading of a Lean theorem. -/
def convThm (v : Lean.TheoremVal) : ConLeche.Declaration :=
  .thmDecl (cvOfT v) (CLB.conv v.value)

theorem bindsCorr_K {B : EraseProof.Binds ζ} {B' : CBinds ζ}
    (hB : BindsCorr B B') (c : Lean.Name) (k : ConstKind) (nl : Nat) :
    BindsCorr (B.wk.set c (.const (.here : Head (ζ.snoc (.const k nl)) _)))
      (extendBindsK B' (ConLeche.Name.ofLeanName c) k nl) where
  const {c'} kind nl' η h := by
    simp only [EraseProof.Binds.set] at h
    by_cases hc : c' = c
    · subst hc
      simp only [ite_true, Option.some.injEq] at h
      cases h
      simp only [extendBindsK, ite_true]; rfl
    · rw [ite_eq_right hc] at h
      simp only [EraseProof.Binds.wk, Option.map_eq_some_iff] at h
      obtain ⟨b, hb, hbw⟩ := h
      cases b with
      | const η₀ =>
        cases hbw
        have hne : ConLeche.Name.ofLeanName c' ≠ ConLeche.Name.ofLeanName c :=
          fun h => hc (ofLeanName_injective h)
        simp only [extendBindsK, hne, ite_false, CBinds.map, hB.const hb, Option.map_some]
        rfl
      | _ => cases hbw
  lit {ηNat o₀ o₁} n hN hz hs := by
    have hof : ∀ {m : Lean.Name} {b : EraseProof.MBinding (ζ.snoc (.const k nl))},
        (B.wk.set c (.const (.here : Head (ζ.snoc (.const k nl)) _))) m = some b → m ≠ c →
        (B m).map EraseProof.MBinding.wk = some b := by
      intro m b h hm
      simp only [EraseProof.Binds.set, ite_eq_right hm] at h
      exact h
    by_cases hcN : ``Nat = c
    · subst hcN; simp [EraseProof.Binds.set] at hN
    by_cases hcz : ``Nat.zero = c
    · subst hcz; simp [EraseProof.Binds.set] at hz
    by_cases hcs : ``Nat.succ = c
    · subst hcs; simp [EraseProof.Binds.set] at hs
    have hN' := hof hN hcN
    have hz' := hof hz hcz
    have hs' := hof hs hcs
    simp only [Option.map_eq_some_iff] at hN' hz' hs'
    obtain ⟨bN, hbN, hwN⟩ := hN'
    obtain ⟨bz, hbz, hwz⟩ := hz'
    obtain ⟨bs, hbs, hws⟩ := hs'
    cases bN with
    | ind η₀ s₀ =>
      cases hwN
      cases bz with
      | ctor η₁ s₁ c₁ o =>
        cases hwz
        cases bs with
        | ctor η₂ s₂ c₂ o' =>
          cases hws
          simp only [extendBindsK, CBinds.map, hB.lit n hbN hbz hbs, Option.map_some,
            Option.some.injEq]
          simp only [LitHead.map, natLitHead, natLitM_map]
          rfl
        | _ => cases hws
      | _ => cases hwz
    | _ => cases hwN
  ind0 {c'} ι η s h hp hi := by
    simp only [EraseProof.Binds.set] at h
    by_cases hc : c' = c
    · subst hc; simp at h
    · rw [ite_eq_right hc] at h
      simp only [EraseProof.Binds.wk, Option.map_eq_some_iff] at h
      obtain ⟨b, hb, hbw⟩ := h
      cases b with
      | ind η₀ s₀ =>
        cases hbw
        have hne : ConLeche.Name.ofLeanName c' ≠ ConLeche.Name.ofLeanName c :=
          fun h => hc (ofLeanName_injective h)
        simp only [extendBindsK, hne, ite_false, CBinds.map, hB.ind0 hb hp hi, Option.map_some,
          indHead0_map]
        rfl
      | _ => cases hbw

theorem bindsCorrI_K {E : Env ζ} {B : EraseProof.Binds ζ} {B' : CBinds ζ}
    (hB : BindsCorrI E B B') (c : Lean.Name) {k : ConstKind} {nl : Nat}
    (ent : Metalean.Entry ζ (.const k nl)) :
    BindsCorrI (E.snoc ent) (B.wk.set c (.const (.here : Head (ζ.snoc (.const k nl)) _)))
      (extendBindsK B' (ConLeche.Name.ofLeanName c) k nl) where
  toBindsCorr := bindsCorr_K hB.toBindsCorr c k nl
  ind {c'} ι η' s h := by
    by_cases hne : c' = c
    · subst hne; simp [EraseProof.Binds.set] at h
    · simp only [EraseProof.Binds.set, ite_eq_right hne, EraseProof.Binds.wk,
        Option.map_eq_some_iff] at h
      obtain ⟨b₀, hb₀, hw⟩ := h
      obtain ⟨η, rfl, rfl⟩ := mbinding_wk_ind hw
      obtain ⟨I, hI, hB'⟩ := hB.ind hb₀
      refine ⟨I.map (.step .refl), ?_, ?_⟩
      · rw [← hI]; exact EraseProof.get_there_block (E := E) (ent := ent) η
      · rw [extendBindsK_ne hne, hB']
        show some ((indHead I η s).map (.step .refl)) = _
        rw [indHead_map']; rfl
  ctor {c'} ι η' s k' o h := by
    by_cases hne : c' = c
    · subst hne; simp [EraseProof.Binds.set] at h
    · simp only [EraseProof.Binds.set, ite_eq_right hne, EraseProof.Binds.wk,
        Option.map_eq_some_iff] at h
      obtain ⟨b₀, hb₀, hw⟩ := h
      obtain ⟨η, rfl, rfl⟩ := mbinding_wk_ctor hw
      obtain ⟨I, t₀, hok, hI, hB'⟩ := hB.ctor hb₀
      refine ⟨I.map (.step .refl), t₀.map (.step .refl), ctorTerm_map_ok (.step .refl) hok, ?_, ?_⟩
      · rw [← hI]; exact EraseProof.get_there_block (E := E) (ent := ent) η
      · rw [extendBindsK_ne hne, hB']
        show some ((ctorHead I η s k' o hok).map (.step .refl)) = _
        rw [ctorHead_map]; rfl
  recr {c'} ι η' s orders h := by
    by_cases hne : c' = c
    · subst hne; simp [EraseProof.Binds.set] at h
    · simp only [EraseProof.Binds.set, ite_eq_right hne, EraseProof.Binds.wk,
        Option.map_eq_some_iff] at h
      obtain ⟨b₀, hb₀, hw⟩ := h
      obtain ⟨η, rfl, rfl⟩ := mbinding_wk_recr hw
      obtain ⟨I, mo, hI, hmo, hL, h0⟩ := hB.recr hb₀
      refine ⟨I.map (.step .refl), mo, ?_, hmo, fun hl => ?_, fun hl => ?_⟩
      · rw [← hI]; exact EraseProof.get_there_block (E := E) (ent := ent) η
      · obtain ⟨t₀, hok, hB'⟩ := hL ((EraseProof.leanLargeElim_map I _).mp hl)
        refine ⟨t₀.map (.step .refl), recrTermL_map_ok (.step .refl) hok, ?_⟩
        rw [extendBindsK_ne hne, hB']
        show some ((recrHeadL I η s mo hok).map (.step .refl)) = _
        rw [recrHeadL_map]; rfl
      · obtain ⟨t₀, hok, hB'⟩ := h0 (fun h' => hl ((EraseProof.leanLargeElim_map I _).mpr h'))
        refine ⟨t₀.map (.step .refl), recrTerm0_map_ok (.step .refl) hok, ?_⟩
        rw [extendBindsK_ne hne, hB']
        show some ((recrHead0 I η s mo hok).map (.step .refl)) = _
        rw [recrHead0_map]; rfl

theorem nameCorr_thm {P : List Lean.ConstantInfo} {env : ConLeche.Env} (h : NameCorr P env)
    (v : Lean.TheoremVal) :
    NameCorr (.thmInfo v :: P) ⟨.thmInfo (cvOfT v) :: env.consts, env.tables⟩ := by
  intro c ci hc
  rw [find?_cons]
  by_cases hn : v.name = c
  · subst hn; exact ⟨_, ite_eq_left rfl⟩
  · have hn' : ¬ (ConLeche.ConstantInfo.thmInfo (cvOfT v)).name =
        ConLeche.Name.ofLeanName c := fun h => hn (ofLeanName_injective h)
    rw [ite_eq_right hn']
    simp only [EraseProof.findDecl, List.find?_cons] at hc
    have hb : ((Lean.ConstantInfo.thmInfo v).name == c) = false := by
      have : (Lean.ConstantInfo.thmInfo v).name = v.name := rfl
      rw [this]; simpa using hn
    rw [hb] at hc
    exact h c ci hc

/-- The adequacy of a theorem's translations: the `TrM` translation of its type is definitionally
equal to the `TrX` translation of its conversion, and its value has a `TrX` translation. -/
def AdequateT {ζ : Sigs} (E : Env ζ) (B : EraseProof.Binds ζ) (B' : CBinds ζ)
    (v : Lean.TheoremVal) : Prop :=
  ∃ t t' e' : Expr ζ v.levelParams.length 0,
    EraseProof.TrM E B v.levelParams Ctx.nil List.nil v.type t ∧
    TrX B' (leanLv v.levelParams) 0 0 (CLB.conv v.type) t' ∧
    TrX B' (leanLv v.levelParams) 0 0 (CLB.conv v.value) e' ∧
    (∀ u, E[.nil] ⊢ t' : .sort u → E[.nil] ⊢ t ≡ t' : .sort u) ∧
    WPT E B' (leanLv v.levelParams) .nil (CLB.conv v.type) t' ∧
    WPT E B' (leanLv v.levelParams) .nil (CLB.conv v.value) e'

end CLAccept
