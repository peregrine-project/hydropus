import CLB.Rules.NatRec
import MetaleanExt.Compat.Syntax.Iota
import MetaleanExt.Compat.OldSet.SetSemantics.Consistency.Main

open Metalean.OldSet

/-!
# The Metalean halves of `NatHyp` and `NatRecHyp`, from Metalean's model

`NatRecHyp.of_model`: in a Metalean model `m` of a well-formed environment, the recursor of the
standard `Nat` block computes on numerals at typed arguments (`Inductive.SemRules.iota`, through
Metalean's `Env.Model.semDeclRules`). Only con-leche's half (`recc0`, `recc`) remains a hypothesis.
`NatHyp.of_model`: the block gives `hlev` and `hrecTy`, `Inductive.SemRules.ind` gives `hsortm`.
-/

open ConLeche ConLeche.SetTheory ConLeche.SetModel Metalean

namespace CLB

universe u v

attribute [local instance 2000] Classical.allZFSetDefinable

variable {V : Type (u + 1)} [ConLeche.SetTheory V] {ζ : Sigs}

theorem recAllowed_natBlockE {E : Env ζ} {ηN : Head ζ (.inductive EraseProof.natSig)}
    (hb : (E.get ηN).block = natBlockE) (ls : Fin 0 → Level 0) (l : Level 0) :
    (E.get ηN).block.RecAllowed l := by
  rw [hb]
  exact Or.inl (Or.inr fun ν => by simp [Level.one, natBlockE])

theorem largeElim_natBlockE {E : Env ζ} {ηN : Head ζ (.inductive EraseProof.natSig)}
    (hb : (E.get ηN).block = natBlockE) : (E.get ηN).block.LargeElim := by
  rw [hb]
  exact Or.inr fun ν => by simp [Level.one, natBlockE]

theorem iotaRhs_zero (ηN : Head ζ (.inductive EraseProof.natSig)) {n : Nat}
    (ls : Fin 0 → Level 0) (l : Level 0) (ps : Fin 0 → Expr ζ 0 n) (C : Expr ζ 0 n)
    (mins : (s : Fin EraseProof.natSig.nsorts) → Fin (EraseProof.natSig.nctors s) → Expr ζ 0 n)
    (fds recFds : Fin 0 → Expr ζ 0 n) :
    (natBlockE : Inductive ζ EraseProof.natSig).iotaRhs ηN ls l ps (fun _ => motC (natTyN ηN) C)
      mins 0 0 fds recFds = mins 0 0 := by
  simp [Inductive.iotaRhs, Expr.apps, Fin.foldl]

theorem iotaRhs_succ (ηN : Head ζ (.inductive EraseProof.natSig)) {n : Nat}
    (l : Level 0) (C : Expr ζ 0 n)
    (mins : (s : Fin EraseProof.natSig.nsorts) → Fin (EraseProof.natSig.nctors s) → Expr ζ 0 n)
    (a : Expr ζ 0 n) :
    (natBlockE : Inductive ζ EraseProof.natSig).iotaRhs ηN Fin.elim0 l Fin.elim0
      (fun _ => motC (natTyN ηN) C) mins 0 1 Fin.elim0 ![a] =
      .app (.app (mins 0 1) a)
        (.recr ηN 0 Fin.elim0 l Fin.elim0 (fun _ => motC (natTyN ηN) C) mins Fin.elim0 a) := by
  simp [Inductive.iotaRhs, Inductive.iotaIHs, Ctor.iotaIH, RecField.iotaIH, Expr.apps, Fin.foldl,
    RecField.instantiatedTelescope, Expr.wkN, Expr.applyBound, Ctx.lam]
  exact Subsingleton.elim _ _

variable (A : CAtoms V ζ) (D : DAtoms.{u} V ζ)

/-- `NatHyp.hlev` from the block. -/
theorem natBlock_hlev {E : Env ζ} {ηN : Head ζ (.inductive EraseProof.natSig)}
    (hb : (E.get ηN).block = natBlockE) (ls : Fin 0 → Level 0) :
    lev ((E.get ηN).block.level{ls}) = 1 := by
  rw [hb]; rfl

/-- `NatHyp.hrecTy` from the block. -/
theorem natBlock_hrecTy {E : Env ζ} {ηN : Head ζ (.inductive EraseProof.natSig)}
    (hb : (E.get ηN).block = natBlockE) {n : Nat} (ls : Fin 0 → Level 0)
    (ps : Fin 0 → Expr ζ 0 n) σ :
    ∃ ls' ps' is', (((E.get ηN).block.ctors 0 1).recursive 0).instantiatedType ηN ls ps σ =
      .ind ηN 0 ls' ps' is' := by
  rw [hb]
  exact ⟨_, _, _, rfl⟩

/-- `NatHyp.hsortm` from Metalean's model (`Inductive.SemRules.ind`). -/
theorem natBlock_hsortm {E : Env ζ} (m : Env.Model.{u} E) (hE : EnvWF E)
    {ηN : Head ζ (.inductive EraseProof.natSig)}
    (hb : (E.get ηN).block = natBlockE) (ls vps vis) :
    m.atoms (.ind ηN 0 ls vps vis) ∈ ZFSet.sort 1 := by
  have h := ((m.semDeclRules.inductiveRules hE ηN ls).ind (γ := ![]) (s := 0)
    (ps₁ := Fin.elim0) (ps₂ := Fin.elim0) (is₁ := Fin.elim0) (is₂ := Fin.elim0)
    (fun p => p.elim0) (fun i => by rw [hb] at *; exact i.elim0)).mem
  simp only [Expr.denote, hb] at h
  convert h using 3
  rfl
/-- **`NatHyp` from the block and Metalean's model**: of its fields only the relation (`hD`),
the two models' numeral structure (`hX`) and con-leche's universe membership (`hsortc`) remain. -/
theorem NatHyp.of_model {E : Env ζ} (m : Env.Model.{u} E) (hE : EnvWF E)
    {ηN : Head ζ (.inductive EraseProof.natSig)} (hb : (E.get ηN).block = natBlockE)
    (hD : ∀ lv ps is, D.ind ηN 0 lv ps is = natRel (zm m.atoms ηN) (zc A ηN))
    (hX : ∀ ls vps vis lv cps cis,
      NatModel (m.atoms (.ind ηN 0 ls vps vis)) (A.ind ηN 0 lv cps cis) (zm m.atoms ηN) (zc A ηN))
    (hsortc : ∀ lv cps cis, A.ind ηN 0 lv cps cis ∈ˢ (univ 1 : V)) :
    NatHyp m.atoms A D E ηN where
  hD := hD
  hX := hX
  hsortm := natBlock_hsortm m hE hb
  hsortc := hsortc
  hlev := natBlock_hlev hb
  hrecTy := natBlock_hrecTy hb


/-- **The Metalean half of `NatRecHyp` holds in Metalean's model.** -/
theorem NatRecHyp.of_model {E : Env ζ} (m : Env.Model.{u} E) (hE : EnvWF E)
    {ηN : Head ζ (.inductive EraseProof.natSig)} (hb : (E.get ηN).block = natBlockE)
    (hN : NatHyp m.atoms A D E ηN)
    (recc0 : ∀ {n : Nat} (δ : Fin n → Slot.{u} V) ls l ps C mins (is : Fin 0 → Expr ζ 0 n),
      NatRecTyped m.atoms A E ηN δ ls l ps C mins →
      A.recr ηN 0 (fun i => lev (ls i)) (lev l) (fun i => dcl A δ (ps i))
        (fun _ => dcl A δ (motC (natTyN ηN) C)) (fun s c => dcl A δ (mins s c))
        (fun i => dcl A δ (is i)) (zc A ηN 0) = dcl A δ (mins 0 0))
    (recc : ∀ {n : Nat} (δ : Fin n → Slot.{u} V) ls l ps C mins (is : Fin 0 → Expr ζ 0 n) k,
      NatRecTyped m.atoms A E ηN δ ls l ps C mins →
      A.recr ηN 0 (fun i => lev (ls i)) (lev l) (fun i => dcl A δ (ps i))
        (fun _ => dcl A δ (motC (natTyN ηN) C)) (fun s c => dcl A δ (mins s c))
        (fun i => dcl A δ (is i)) (zc A ηN (k + 1)) =
        SetTheory.app (SetTheory.app (dcl A δ (mins 0 1)) (zc A ηN k))
          (A.recr ηN 0 (fun i => lev (ls i)) (lev l) (fun i => dcl A δ (ps i))
            (fun _ => dcl A δ (motC (natTyN ηN) C)) (fun s c => dcl A δ (mins s c))
            (fun i => dcl A δ (is i)) (zc A ηN k))) :
    NatRecHyp m.atoms A E ηN where
  hb := hb
  recm0 := by
    intro n δ ls l ps C mins is ht
    obtain rfl : ls = Fin.elim0 := Subsingleton.elim _ _
    obtain rfl : ps = Fin.elim0 := Subsingleton.elim _ _
    have h := ((m.semDeclRules.inductiveRules hE ηN Fin.elim0).iota (γ := mlEnv δ) (l := l)
      (ps := Fin.elim0) (ms := fun _ => motC (natTyN ηN) C) (mins := mins) (s := 0) (c := 0)
      (fds := Fin.elim0) (recFds := Fin.elim0) (largeElim_natBlockE hb) (fun p => p.elim0)
      (fun s => by obtain rfl : s = 0 := Subsingleton.elim _ _; exact ⟨rfl, ht.2.1⟩)
      (fun s c => ⟨rfl, (ht.1 s c).1⟩) (fun f => f.elim0) (fun f => f.elim0)).eq
    rw [hb, iotaRhs_zero] at h
    rw [show zm m.atoms ηN 0 = Expr.denote m.atoms ν₀ (mlEnv δ) (.ctor ηN 0 0 Fin.elim0 Fin.elim0
      Fin.elim0 Fin.elim0) by
        simp only [zm, EraseProof.natLitM, Expr.denote]
        congr 1; congr 1 <;> exact Subsingleton.elim _ _]
    refine Eq.trans ?_ h
    show m.atoms _ = m.atoms _
    congr 1; congr 1; exact Subsingleton.elim _ _
  recm := by
    intro n δ ls l ps C mins is k ht
    obtain rfl : ls = Fin.elim0 := Subsingleton.elim _ _
    obtain rfl : ps = Fin.elim0 := Subsingleton.elim _ _
    have hX := hN.hX Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0
    have h := ((m.semDeclRules.inductiveRules hE ηN Fin.elim0).iota (γ := mlEnv δ) (l := l)
      (ps := Fin.elim0) (ms := fun _ => motC (natTyN ηN) C) (mins := mins) (s := 0) (c := 1)
      (fds := Fin.elim0) (recFds := ![EraseProof.natLitM ηN k]) (largeElim_natBlockE hb)
      (fun p => p.elim0)
      (fun s => by obtain rfl : s = 0 := Subsingleton.elim _ _; exact ⟨rfl, ht.2.1⟩)
      (fun s c => ⟨rfl, (ht.1 s c).1⟩) (fun f => f.elim0) (fun f => by
        refine ⟨rfl, ?_⟩
        obtain ⟨ls', ps', is', hty⟩ := hN.hrecTy Fin.elim0 Fin.elim0 (Fin.append Fin.elim0 Fin.elim0)
        fin_cases f
        unfold Ctor.recursiveFieldExpr
        rw [show ((((E.get ηN).block.ctors 0 1).recursive ⟨0, by decide⟩).instantiatedType ηN
          Fin.elim0 Fin.elim0 (Fin.append Fin.elim0 Fin.elim0) : Expr ζ 0 n) = _ from hty]
        show Expr.denote m.atoms ν₀ (mlEnv δ) (EraseProof.natLitM ηN k) ∈ m.atoms _
        rw [denote_natLitM]
        exact ((hN.hX _ _ _ Fin.elim0 Fin.elim0 Fin.elim0).memm _).mpr ⟨k, rfl⟩)).eq
    rw [hb, iotaRhs_succ] at h
    refine Eq.trans ?_ (h.trans ?_)
    · show m.atoms _ = m.atoms _
      congr 1; congr 1
      all_goals try exact Subsingleton.elim _ _
      show zm m.atoms ηN (k + 1) = m.atoms _
      simp only [zm, EraseProof.natLitM, Expr.denote]
      congr 1; congr 1
      all_goals try exact Subsingleton.elim _ _
      funext i; fin_cases i
      show Expr.denote m.atoms ν₀ ![] (EraseProof.natLitM ηN k) =
        Expr.denote m.atoms ν₀ (mlEnv δ) (EraseProof.natLitM ηN k)
      rw [denote_natLitM, denote_natLitM]
    · show ZFSet.Aczel.app (ZFSet.Aczel.app _ _) (m.atoms _) =
        ZFSet.Aczel.app (ZFSet.Aczel.app _ _) (m.atoms _)
      rw [show Expr.denote m.atoms ν₀ (mlEnv δ) (EraseProof.natLitM ηN k) = zm m.atoms ηN k from
        denote_natLitM _ _ _ _]
      congr 1
      show m.atoms _ = m.atoms _
      congr 1; congr 1; exact Subsingleton.elim _ _
  recc0 := recc0
  recc := recc

end CLB
