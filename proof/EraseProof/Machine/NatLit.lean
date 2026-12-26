import EraseProof.Machine.SubjRed

/-!
# K1 at `nat := .machine`: `Nat.zero` and `Nat.succ` on literals

`natLitSound_of`: the hypothesis `NatLitSound` of subject reduction (`subjRedM_of`) from the three
bindings that `TrM.lit` reads (`NatBinds`: `B` maps `Nat`, `Nat.zero`, `Nat.succ` to the
Metalean inductive of signature `natSig` and its two constructors). Metalean translates a literal
as its unary constructor chain (`natLitM`), and the translation of `Nat.zero`, or of `Nat.succ`
applied to a literal, is the same chain (`SatTr.ctorSat` with no parameter, no level and one
recursive field for `Nat.succ`), so the two translations are equal and definitional equality is
reflexivity.

Counterpart: the `Nat` literal extension of Lean's kernel (`Nat.zero ≡ 0`, `Nat.succ n ≡ n + 1`
on literals); MetaRocq's PCUIC has no `Nat` literals.
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec

namespace EraseProof.Machine

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {lps : List Name}

theorem fin0_eq {α : Type} (f g : Fin 0 → α) : f = g := funext fun x => x.elim0

/-- **`NatLitSound` from the bindings of `Nat`.** -/
theorem natLitSound_of (h : NatBinds B) : NatLitSound E B lps := by
  obtain ⟨ηNat, o₀, o₁, hN, h0, h1⟩ := h
  constructor
  · intro us t T he ht
    obtain ⟨bs', hlen', -, hsat⟩ :=
      TrM.special_inv (bs := List.nil) h0 rfl (show TrM E B lps .nil List.nil
        (mkAppN (.const ``Nat.zero us) (List.nil : List Lean.Expr).toArray) t from he)
    cases hsat with
    | ctorSat ps fs rest fds recFds _ hfs _ _ =>
      simp only [List.length_nil, List.length_append, List.length_ofFn] at hlen'
      have hr : rest = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hr
      refine ⟨natLitM ηNat 0, .lit hN h0 h1, ?_⟩
      have e : ∀ ls' ps' fds' rf', (Metalean.Expr.ctor ηNat 0 0 ls' ps' fds' rf' :
          Metalean.Expr ζ lps.length 0).appList [] = natLitM ηNat 0 := by
        intro ls' ps' fds' rf'
        simp only [natLitM, Metalean.Expr.appList, List.foldl_nil]
        congr 1 <;> exact fin0_eq _ _
      rw [e] at ht ⊢
      exact ht
    | ctorEta _ hlt _ => simp at hlt
  · intro us k t T he ht
    obtain ⟨bs', hlen', hargs, hsat⟩ :=
      TrM.special_inv (bs := [.lit (.natVal k)]) h1 rfl (show TrM E B lps .nil List.nil
        (mkAppN (.const ``Nat.succ us) ([.lit (.natVal k)] : List Lean.Expr).toArray) t from he)
    cases hsat with
    | ctorSat ps fs rest fds recFds _ hfs _ hperm =>
      simp only [List.length_singleton, List.length_append, List.length_ofFn] at hlen'
      have hfs1 : fs.length = 1 := by simpa using hfs
      have hr : rest = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hr
      obtain ⟨tk, rfl⟩ : ∃ tk, fs = [tk] := by
        match fs, hfs1 with
        | [tk], _ => exact ⟨tk, rfl⟩
      have htk : TrM E B lps .nil List.nil (.lit (.natVal k)) tk :=
        hargs 0 _ _ rfl (by simp)
      obtain ⟨η', hB', rfl⟩ := CasesWhred.trM_lit_inv htk
      rw [hN] at hB'
      cases hB'
      obtain ⟨j, a, -, hj, ha⟩ := hperm ⟨0, by decide⟩
      have hj0 : j = 0 := by
        have := (List.getElem?_eq_some_iff.mp hj).1; simp at this; omega
      subst hj0
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
      subst hj
      refine ⟨natLitM ηNat (k + 1), .lit hN h0 h1, ?_⟩
      have e : ∀ ls' ps', (Metalean.Expr.ctor ηNat 0 1 ls' ps' fds recFds :
          Metalean.Expr ζ lps.length 0).appList [] = natLitM ηNat (k + 1) := by
        intro ls' ps'
        simp only [natLitM, Metalean.Expr.appList, List.foldl_nil]
        congr 1
        · exact fin0_eq _ _
        · exact fin0_eq _ _
        · exact fin0_eq _ _
        · funext o
          have ho : o = 0 := Fin.ext (by have := o.2; simp at this; omega)
          subst ho
          rw [← ha]
          rfl
      rw [e] at ht ⊢
      exact ht
    | ctorEta _ hlt _ => rw [← hlen'] at hlt; simp at hlt

end EraseProof.Machine
