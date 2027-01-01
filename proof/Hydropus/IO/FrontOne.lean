import Hydropus.IO.FrontOpt
import Middle.Shrink.One.Opt

/-!
# From Lean to λpure, for observations: the pass for types with one kept field

`optBox1_num` is `optBox_kp` at numbers, with this pass: an observation (`Obs`) applies the main term to numbers and to other observations, and its number stays the
same. The relation `OF` is a congruence for application (`OF.app`), so it holds of the observations (`of_box`), and at a number it is equality (`rarg_of_eq`).
-/

open Lean EraseProof AsmNat
open LcnfProof LcnfProof.PassB.N
open Middle.LBoxNat
open Middle.InstSpec (constsIn)
open Middle.One
open Middle.Red hiding oneStep oneStep_cases orSmaller
open Pipeline Pipeline.Spec

/-! Superseded by `Hydropus/IO/FrontOpt.lean`, to be deleted. -/

namespace Hydropus.IO.FrontOne

theorem of_box {T : Tab} {t t' : LBTerm} (h : OF T t t') : ∀ a : Obs, OF T (a.box t) (a.box t')
  | .main => h
  | .num n => enc_of n
  | .app f x => .app (of_box h f) (of_box h x)

theorem constsIn_box {L : GlobalDeclarations} {t : LBTerm} (h : constsIn L t = true) : ∀ a : Obs, constsIn L (a.box t) = true
  | .main => h
  | .num n => constsIn_enc n
  | .app f x => by simp only [Obs.box, constsIn, constsIn_box h f, constsIn_box h x, Bool.and_self]

theorem pruneC_num {p : LProg} {a : Obs} {n : Nat} (h : BoxNum p a n) : BoxNum (pruneC p) a n := by
  have := pruneC_eval (t := a.box p.2) (fun hc => constsIn_box hc a) h
  unfold BoxNum
  rw [pruneC_main]
  exact this

theorem ofProg_num {p : LProg} {a : Obs} {n : Nat} (h : BoxNum p a n) : BoxNum (ofProg natKeep p) a n := by
  rcases ofProg_spec natKeep p with e | ⟨T, h1, hE, hr⟩
  · rw [e]; exact h
  · have hc := inv0_spec h1
    simp only [Middle.shrinkCheck, Bool.and_eq_true] at hc
    have ha : closedn 0 (a.box p.2) = true := toD_box (fun _ => 0) p.2 a ▸ closed_box hc.1.1 a.toD
    obtain ⟨v', ev, sv⟩ := of_eval keepsRes_natKeep (inv0_bodiesClosed h1) hE h ha (of_box hr a)
    rw [rarg_of_eq (I := fun _ => false) (fun _ h => by cases h) (rarg_enc n) sv] at ev
    exact ev

theorem oneStep_num {k : Nat} {p q : LProg} {a : Obs} {n : Nat} (h : BoxNum q a n) : BoxNum (oneStep natKeep k p q) a n := by
  have e := (redRun_kp (z := True)).num (ofProg_num (pruneC_num h))
  rcases oneStep_cases natKeep k p q with e' | ⟨-, -, e' | ⟨hc, hq⟩⟩
  · rw [e']; exact h
  · rw [e']; exact e
  · exact (m4_kp0 (z := True) hc hq).num e

/-- **The optional λ□ passes with the pass for one field keep the numbers of observations** (`optBox1_eval` is the case `main`). -/
theorem optBox1_num {one : Bool} {o : BoxOpts} {k : Nat} {p : LProg} {a : Obs} {n : Nat} (h : BoxNum p a n) :
    BoxNum (optBox1 one o k p) a n := by
  have hi := ite_ind (fun q => BoxNum q a n) (c := o.inst) ((instStep_kp (k := k)).num h) h
  have h1 := ite_ind (fun q => BoxNum q a n) (c := one) (oneStep_num (k := k) (p := p) hi) hi
  exact ite_ind (fun q => BoxNum q a n) (c := o.fixConst) ((fcStep_kp (z := True) (p := p)).num h1) h1

end Hydropus.IO.FrontOne
