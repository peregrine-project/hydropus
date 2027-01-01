import LcnfProof.PassBN.EndToEnd
import NaturalModel.Er.Gen.MachSim
import NaturalModel.Er.Gen.MachWalk

/-!
# The decoded declarations satisfy what the simulation needs

`envUR_of_dec`: if `decEnv` decodes the declarations `L` to `LU`, and the results of the operations are declared in both
(`axResOKB`), then `EnvUR (NatTest L) (xpEnv LU) L`: the relation holds for `LU` with unary numerals.
-/

set_option autoImplicit false

namespace NaturalModel.E4.Gen.Mach

open Lean Erasure EraseProof AsmNat LcnfProof.PassB.N
open LcnfProof.LBEnv.G0.N (AxResOK)
open NaturalModel.LBEvalFuel (BodiesClosed)

/-- A declaration and its decoding. -/
inductive DR (T : Prop) : GlobalDecl → GlobalDecl → Prop
  | ax : DR T (.constantDecl ⟨none⟩) (.constantDecl ⟨none⟩)
  | body {b u : LBTerm} : UR T (xp u) b → closedn 0 u = true → DR T (.constantDecl ⟨some b⟩) (.constantDecl ⟨some u⟩)
  | ind (m : MutualInductiveBody) : DR T (.inductiveDecl m) (.inductiveDecl m)

variable {T : Prop} {ot : Option (PLift T)}

theorem find_cons (k kn : Kername) (d : GlobalDecl) (l : GlobalDeclarations) :
    List.find? (fun e => e.1 == kn) ((k, d) :: l) = if k == kn then some (k, d) else l.find? (fun e => e.1 == kn) := by
  rw [List.find?_cons]
  cases h : k == kn <;> simp [h]

theorem decEnv_find : ∀ {L LU : GlobalDeclarations}, decEnv ot L = some LU →
    (LU.find? (fun e => e.1 == natK) = some (natK, natDecl)) ∧
    ∀ kn, kn ≠ natK → (L.find? (fun e => e.1 == kn) = none ∧ LU.find? (fun e => e.1 == kn) = none) ∨
      ∃ k k' d d', L.find? (fun e => e.1 == kn) = some (k, d) ∧ LU.find? (fun e => e.1 == kn) = some (k', d') ∧ DR T d d'
  | .nil, LU, h => by
    simp only [decEnv, Option.some.injEq] at h
    subst h
    refine ⟨by rw [find_cons, if_pos (by simp)], fun kn hn => .inl ⟨rfl, ?_⟩⟩
    rw [find_cons, if_neg (by simpa using fun e => hn e.symm)]; rfl
  | (k, d) :: rest, LU, h => by
    simp only [decEnv] at h
    split at h
    · rename_i hk
      obtain ⟨h1, h2⟩ := decEnv_find h
      refine ⟨h1, fun kn hn => ?_⟩
      rw [find_cons, if_neg (by simp only [beq_iff_eq] at hk ⊢; subst hk; exact fun e => hn e.symm)]
      exact h2 kn hn
    · rename_i hk
      split at h
      · cases h
      · rename_i us hus
        obtain ⟨h1, h2⟩ := decEnv_find hus
        obtain ⟨d', rfl, hd⟩ : ∃ d', LU = (k, d') :: us ∧ DR T d d' := by
          split at h
          · obtain ⟨u, -, rfl⟩ := Option.map_eq_some_iff.mp h
            exact ⟨_, rfl, .body u.2.1 u.2.2⟩
          · cases h; exact ⟨_, rfl, .ax⟩
          · cases h; exact ⟨_, rfl, .ind _⟩
        refine ⟨by rw [find_cons, if_neg hk]; exact h1, fun kn hn => ?_⟩
        rw [find_cons, find_cons]
        by_cases e : (k == kn) = true
        · rw [if_pos e, if_pos e]; exact .inr ⟨_, _, _, _, rfl, rfl, hd⟩
        · rw [if_neg e, if_neg e]; exact h2 kn hn

theorem natK_no_op : ∀ c, (natOpOf c).isSome = true → c ≠ natK := by
  rintro c h rfl
  revert h
  decide

theorem axResOK_xp {L : GlobalDeclarations} (h : AxResOK L) : AxResOK (xpEnv L) := by
  intro c op hl hop xs hx
  rw [lookupConst_xp] at hl
  obtain ⟨⟨b₀⟩, h1, h2⟩ := Option.map_eq_some_iff.mp hl
  cases b₀ with
  | some b => simp at h2
  | none =>
    have := h c op h1 hop xs hx
    cases hr : op.f xs with
    | nat n => trivial
    | bool b => rw [hr] at this; simpa only [ResOK, lookupCtor_xp] using this
    | dec b => rw [hr] at this; simpa only [ResOK, lookupCtor_xp] using this

/-- **The decoded declarations**, from what `decEnv_find` gives. -/
theorem envUR_of_find {L LU : GlobalDeclarations} (hT : T → NatTest L) (hn : LU.find? (fun e => e.1 == natK) = some (natK, natDecl))
    (hf : ∀ kn, kn ≠ natK → (L.find? (fun e => e.1 == kn) = none ∧ LU.find? (fun e => e.1 == kn) = none) ∨
      ∃ k k' d d', L.find? (fun e => e.1 == kn) = some (k, d) ∧ LU.find? (fun e => e.1 == kn) = some (k', d') ∧ DR T d d')
    (h1 : axResOKB L = true) (h2 : axResOKB LU = true) : EnvUR T (xpEnv LU) L := by
  have hnat : ∀ i : InductiveId, i.mutualBlockName = natK →
      lookupInd (xpEnv LU) i = (((natBody :: .nil)[i.idx]? : Option OneInductiveBody)).map
        (({ npars := 0, bodies := natBody :: .nil } : MutualInductiveBody), ·) := by
    intro i hi
    rw [lookupInd_xp]
    unfold lookupInd
    rw [hi, hn]; rfl
  have hnat' : ∀ i : InductiveId, i.mutualBlockName = natK → ∀ mib oib, lookupInd (xpEnv LU) i = some (mib, oib) →
      i = natIndP ∧ mib = { npars := 0, bodies := natBody :: .nil } ∧ oib = natBody := by
    intro i hi mib oib hl
    rw [hnat i hi] at hl
    obtain ⟨b, i⟩ := i
    simp only at hi
    subst hi
    cases i with
    | zero => simp at hl; exact ⟨rfl, hl.1.symm, hl.2.symm⟩
    | succ i => simp at hl
  have hbody : ∀ c b, lookupConst (xpEnv LU) c = some ⟨some b⟩ → c ≠ natK ∧ ∃ b', lookupConst L c = some ⟨some b'⟩ ∧ UR T b b' ∧
      closedn 0 b = true := by
    intro c b h₀
    rw [lookupConst_xp] at h₀
    obtain ⟨⟨b₀⟩, hl, e₀⟩ := Option.map_eq_some_iff.mp h₀
    clear h₀
    simp only [ConstantBody.mk.injEq] at e₀
    obtain ⟨b, rfl, rfl⟩ := Option.map_eq_some_iff.mp e₀
    rw [closedn_xp]
    have hc : c ≠ natK := by
      rintro rfl
      simp [lookupConst, hn, natDecl] at hl
    refine ⟨hc, ?_⟩
    unfold lookupConst at hl ⊢
    rcases hf c hc with ⟨-, e⟩ | ⟨k, k', d, d', e1, e2, hd⟩
    · rw [e] at hl; cases hl
    · rw [e2] at hl
      rw [e1]
      cases hd with
      | ax => cases hl
      | body hu hcl => cases hl; exact ⟨_, rfl, hu, hcl⟩
      | ind m => cases hl
  refine {
    closed := ?_, res := axResOK_of_B h1, resU := axResOK_xp (axResOK_of_B h2), test := hT, nat := ?_, natP := ?_, nat0 := ?_, nat1 := ?_,
    ind := ?_, body := fun c b hl => ?_, ax := ?_ }
  · rintro kn ⟨b'⟩ b hl hb
    simp only at hb
    subst hb
    obtain ⟨-, _, -, -, hc⟩ := hbody kn b hl
    exact hc
  · intro i hi c mib oib cb hl
    unfold lookupCtor at hl
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hl
    obtain ⟨⟨m, o⟩, hl, c', hc, rfl, rfl, rfl⟩ := hl
    obtain ⟨rfl, rfl, rfl⟩ := hnat' i hi _ _ hl
    refine ⟨rfl, rfl, rfl, ?_⟩
    match c, hc with
    | 0, hc => cases hc; exact .inl ⟨rfl, rfl⟩
    | 1, hc => cases hc; exact .inr ⟨rfl, rfl⟩
    | c + 2, hc => simp [natBody] at hc
  · intro i hi mib oib hl
    obtain ⟨-, -, rfl⟩ := hnat' i hi _ _ hl
    rfl
  · refine ⟨{ npars := 0, bodies := natBody :: .nil }, natBody, ⟨"Nat.zero", 0⟩, ?_, rfl, rfl⟩
    unfold lookupCtor; rw [hnat natIndP rfl]; rfl
  · refine ⟨{ npars := 0, bodies := natBody :: .nil }, natBody, ⟨"Nat.succ", 1⟩, ?_, rfl, rfl⟩
    unfold lookupCtor; rw [hnat natIndP rfl]; rfl
  · intro i hi
    rw [lookupInd_xp]
    unfold lookupInd
    rcases hf _ hi with ⟨e1, e2⟩ | ⟨k, k', d, d', e1, e2, hd⟩
    · rw [e1, e2]
    · rw [e1, e2]
      cases hd <;> rfl
  · obtain ⟨-, b', h1, h2, -⟩ := hbody c b hl
    exact ⟨b', h1, h2⟩
  · intro c hc
    rw [lookupConst_xp]
    unfold lookupConst
    rcases hf c (natK_no_op c hc) with ⟨e1, e2⟩ | ⟨k, k', d, d', e1, e2, hd⟩
    · rw [e1, e2]; simp
    · rw [e1, e2]
      cases hd <;> simp

/-- **The decoded declarations.** -/
theorem envUR_of_dec {L LU : GlobalDeclarations} (hT : T → NatTest L) (h : decEnv ot L = some LU) (h1 : axResOKB L = true)
    (h2 : axResOKB LU = true) : EnvUR T (xpEnv LU) L :=
  envUR_of_find hT (decEnv_find h).1 (decEnv_find h).2 h1 h2

end NaturalModel.E4.Gen.Mach
