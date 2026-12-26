import CaseTrees.TeleSimp
import CaseTrees.Indexed.TestHead
/-!
# Tests of `tele_simp` on the case telescopes of `Nat`, `Fin`, `Vec` and `Eq`

`Nat` (`zero`, `succ`), `Fin` (`fzero`, `fsucc`), `Vec` (`nil`, `cons`) and `Eq` (`refl`), over
an arbitrary context length `n`, parameters `ps` and motives `ms`. Each block needs only its
type formers' fold lemmas (`natT_fold`, `finT_fold`, `vecT_fold`) and, for `Nat`, the lemmas of
`NatBlock` on `natT`.
-/

namespace CaseTrees.TeleSimpTestM2
open Metalean CaseTrees.Indexed.NatBlock CaseTrees.Indexed.EqBlock CaseTrees.Indexed.TestTyped CaseTrees.Indexed.TestHead

variable {ζ : Sigs} {ηN : Head ζ (.inductive natSig)} {ℓ n : Nat}

theorem natT_fold (ls : Fin 0 → Level ℓ) (ps : Fin 0 → Expr ζ ℓ n) (is : Fin 0 → Expr ζ ℓ n) :
    Expr.ind ηN 0 ls ps is = natT ηN := by
  unfold natT; congr 1 <;> funext i <;> exact Fin.elim0 i

theorem nat_succ_caseTele (ls : Fin 0 → Level ℓ) (ps : Fin 0 → Expr ζ ℓ n) (ms : Fin 1 → Expr ζ ℓ n) :
    (natBlock (ζ := ζ)).caseTele ηN ls ps ms 0 1 =
      (((Ctx.nil : Ctx ζ ℓ n n).snoc (natT ηN)).snoc (.app ((ms 0).wkN 1) (.var ⟨n, by omega⟩)) :
        Ctx ζ ℓ n (n + 0 + 1 + 1)) := by
  tele_simp [csig, natT_fold]

theorem nat_zero_caseTele (ls : Fin 0 → Level ℓ) (ps : Fin 0 → Expr ζ ℓ n) (ms : Fin 1 → Expr ζ ℓ n) :
    (natBlock (ζ := ζ)).caseTele ηN ls ps ms 0 0 = (Ctx.nil : Ctx ζ ℓ n (n + 0 + 0 + 0)) := by
  tele_simp [csig]

variable {ηF : Head ζ (.inductive finSig)}

theorem finT_fold (ls : Fin 0 → Level ℓ) (ps : Fin 0 → Expr ζ ℓ n) (is : Fin 1 → Expr ζ ℓ n) :
    Expr.ind ηF 0 ls ps is = finT ηF (is 0) := by
  unfold finT; congr 1 <;> funext i <;> first | exact Fin.elim0 i | (fin_cases i; rfl)

theorem fin_fsucc_caseTele (ls : Fin 0 → Level ℓ) (ps : Fin 0 → Expr ζ ℓ n)
    (ms : Fin 1 → Expr ζ ℓ n) :
    (finBlock ηN).caseTele ηF ls ps ms 0 1 =
      ((((Ctx.nil : Ctx ζ ℓ n n).snoc (natT ηN)).snoc (finT ηF (.var ⟨n, by omega⟩))).snoc
        (.app (.app ((ms 0).wkN 2) (.var ⟨n, by omega⟩)) (.var ⟨n + 1, by omega⟩)) :
        Ctx ζ ℓ n (n + 1 + 1 + 1)) := by
  tele_simp [csig, natT_fold, finT_fold, natT_instL, natT_wkN, natT_subst]

theorem fin_fzero_caseTele (ls : Fin 0 → Level ℓ) (ps : Fin 0 → Expr ζ ℓ n)
    (ms : Fin 1 → Expr ζ ℓ n) :
    (finBlock ηN).caseTele ηF ls ps ms 0 0 =
      ((Ctx.nil : Ctx ζ ℓ n n).snoc (natT ηN) : Ctx ζ ℓ n (n + 1 + 0 + 0)) := by
  tele_simp [csig, natT_fold, natT_instL, natT_subst]

variable {ηV : Head ζ (.inductive vecSig)}

theorem vecT_fold (ls : Fin 0 → Level ℓ) (ps : Fin 1 → Expr ζ ℓ n) (is : Fin 1 → Expr ζ ℓ n) :
    Expr.ind ηV 0 ls ps is = vecT ηV (ps 0) (is 0) := by
  unfold vecT; congr 1 <;> funext i <;> first | exact Fin.elim0 i | (fin_cases i; rfl)

theorem vec_cons_caseTele (ls : Fin 0 → Level ℓ) (ps : Fin 1 → Expr ζ ℓ n)
    (ms : Fin 1 → Expr ζ ℓ n) :
    (vecBlock ηN).caseTele ηV ls ps ms 0 1 =
      (((((Ctx.nil : Ctx ζ ℓ n n).snoc (natT ηN)).snoc ((ps 0).wkN 1)).snoc
        (vecT ηV ((ps 0).wkN 2) (.var ⟨n, by omega⟩))).snoc
        (.app (.app ((ms 0).wkN 3) (.var ⟨n, by omega⟩)) (.var ⟨n + 2, by omega⟩)) :
        Ctx ζ ℓ n (n + 2 + 1 + 1)) := by
  tele_simp [csig, natT_fold, vecT_fold, natT_instL, natT_wkN, natT_subst]

theorem vec_nil_caseTele (ls : Fin 0 → Level ℓ) (ps : Fin 1 → Expr ζ ℓ n)
    (ms : Fin 1 → Expr ζ ℓ n) :
    (vecBlock ηN).caseTele ηV ls ps ms 0 0 = (Ctx.nil : Ctx ζ ℓ n (n + 0 + 0 + 0)) := by
  tele_simp [csig]

variable {ηE : Head ζ (.inductive eqSig)}

theorem eq_refl_caseTele (ls : Fin 1 → Level ℓ) (ps : Fin 2 → Expr ζ ℓ n)
    (ms : Fin 1 → Expr ζ ℓ n) :
    (eqBlock (ζ := ζ)).caseTele ηE ls ps ms 0 0 = (Ctx.nil : Ctx ζ ℓ n (n + 0 + 0 + 0)) := by
  tele_simp []

end CaseTrees.TeleSimpTestM2
