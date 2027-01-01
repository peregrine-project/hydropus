import NaturalModel.Er.Gen.Oracles
import NaturalModel.Er.Gen.Cert

/-!
# Recursive definitions

The eraser emits a recursive definition `f` as a fixpoint of its *compiled pre-definition*, the term with
the recursive calls that the user wrote; the kernel value of `f` is another term, by `brecOn` or
`WellFounded.fix`. The two are tied by the unfolding equation of `f` (Lean's theorem `f.eq_def`), which
is a definitional equality or has a kernel proof.

* `RecDef`: a block of mutually recursive definitions with their unfolding equations: the bodies `p i` in the
  scope "functions of the block, then arguments".
* `erG_rec`: **the theorem on recursion**. If the emitted bodies `tb i` are erasures of the `p i`, where each
  call goes to smaller arguments (the rule `recCall`), then the emitted fixpoint is an erasure of the
  *kernel value* of the definition. So `SrcTiedG` holds at a recursive definition, and it is no given constant.
* `eqn_of_proof`: the unfolding equation from a kernel proof of `∀ xs, f xs = p xs` at the variables.
-/

set_option autoImplicit false

namespace NaturalModel.E4.Gen

open Metalean Metalean.StructSemantics EraseProof
open NaturalModel.Struct3 NaturalModel.E4
open NaturalModel.Struct3.SK.GP (lams)

variable {ζ : Sigs} {E : Env ζ} {L : Type}

/-- The substitution of the scope of a body: the functions of the block, then the arguments. -/
def recSubst {Ns nl : Nat} (η : Fin Ns → Head ζ (.const .def nl)) (ls : Fin nl → Level 0) (k : Nat) :
    Subst ζ 0 (0 + Ns + k) (0 + k) :=
  Fin.append (Fin.append (fun v => (Subst.id v).wkN k) fun j => (Expr.const (η j) ls).wkN k)
    fun a => .var (Fin.natAdd 0 a)

/-- **A block of recursive definitions.** Member `i` is the constant `η i` at the levels `ls`, with the type
`Π Δ i, B i`; `p i` is the body of its pre-definition, in the scope of the functions and the arguments;
`eqn`: the unfolding equation at the variables `Δ i`. -/
structure RecDef (E : Env ζ) (Ns nl : Nat) where
  η : Fin Ns → Head ζ (.const .def nl)
  ls : Fin nl → Level 0
  k : Fin Ns → Nat
  Δ : (i : Fin Ns) → Ctx ζ 0 0 (0 + k i)
  B : (i : Fin Ns) → Expr ζ 0 (0 + k i)
  p : (i : Fin Ns) → Expr ζ 0 (0 + Ns + k i)
  type : ∀ i, E[.nil] ⊢ .const (η i) ls : (Δ i).pi (B i)
  eqn : ∀ i, CvG E ((Ctx.nil : Ctx ζ 0 0 0) ++ Δ i) List.nil ((Expr.const (η i) ls).applyBound (k i))
    ((p i).subst (recSubst η ls (k i)))

/-- The context of the body of member `i`. -/
def RecDef.cx {Ns nl : Nat} (D : RecDef E Ns nl) (lab : L) (i : Fin Ns) :
    Cx ζ L (0 + Ns + D.k i) (0 + D.k i) :=
  Cx.nil.fixBody lab List.nil (fun j => .const (D.η j) D.ls) D.k D.Δ i

/-- **The theorem on recursion.** The emitted fixpoint of a block of recursive definitions is an erasure of
the kernel value of each member. The kernel value may be any term, by structural or by well-founded
recursion: only the unfolding equation is used. -/
theorem erG_rec {X : Sys ζ L} (hE : EnvWF E)
    (hCv : ∀ {n : Nat} {Γ : Ctx ζ 0 0 n} {G : Guards ζ n} {a b : Expr ζ 0 n}, CvG E Γ G a b → X.Cv Γ G a b)
    {Ns nl : Nat} (D : RecDef E Ns nl) (i₀ : Fin Ns) (lab : L) (ra : Fin Ns → Nat)
    (hra : ∀ i, ra i < D.k i)
    (hpf : ∀ i, X.pf ((Ctx.nil : Ctx ζ 0 0 0) ++ D.Δ i) ((Expr.const (D.η i) D.ls).applyBound (D.k i)) = false)
    (tb : Fin Ns → LBTerm) (hb : ∀ i, ErG E X (D.cx lab i) (D.p i) (tb i)) :
    ErG E X Cx.nil ((E.get (D.η i₀)).defValue{D.ls})
      (.fix (List.ofFn fun i => ⟨.anon, lams (D.k i) (tb i), ra i⟩) i₀.val) := by
  refine .conv (e' := .const (D.η i₀) D.ls) (hCv ?_) ?_
  · obtain ⟨_, hT⟩ := EntryWF.constType (Γ := .nil) (hE.entryWF (D.η i₀)) D.ls
    have hd := Defeq.delta hT (EntryWF.defValue (hE.entryWF (D.η i₀)) D.ls)
    rw [show Cx.nil.s = Subst.id from rfl, Expr.subst_id]
    exact .symm (.defeq hd)
  · refine .fix i₀ (fun j => .const (D.η j) D.ls) D.k ra D.Δ D.B lab List.nil tb ?_ ?_
      (fun _ h => by cases h) hra ?_
    · exact D.type
    · exact hpf
    · intro i
      refine .conv (hCv ?_) (hb i)
      rw [fixBody_subst Cx.nil lab List.nil (fun j => .const (D.η j) D.ls) D.k D.Δ i]
      exact D.eqn i

universe u

/-- **The emitted fixpoint realises the value that the kernel gives the definition**, in every model with
laws for the kept heads. -/
theorem fix_realises {M : StructModel.{u}} {H : HeadSem ζ M} {ρ : NaturalModel.SetModel.Real.RParams}
    (S : AsmStruct M (kleene.{u} ρ)) {R : Measure M (Lab ζ)} {N : Names ζ} {A : AllowG ζ}
    (hE : EnvWF E) (HS : HeadSound E M H ν0) (hX : SysOK E H ρ R (genSys E ρ N A))
    (HL : HeadLaws E H S N A) {Ns nl : Nat} (D : RecDef E Ns nl) (i₀ : Fin Ns) (lab : Lab ζ)
    (ra : Fin Ns → Nat) (hra : ∀ i, ra i < D.k i)
    (hpf : ∀ i, pfL2 E ((Ctx.nil : Ctx ζ 0 0 0) ++ D.Δ i)
      ((Expr.const (D.η i) D.ls).applyBound (D.k i)) = false)
    (tb : Fin Ns → LBTerm) (hb : ∀ i, ErG E (genSys E ρ N A) (D.cx lab i) (D.p i) (tb i)) :
    Comp S (M.decode (den E M H ν0 .nil ((E.get (D.η i₀)).constType{D.ls}) Fin.elim0))
      (den E M H ν0 .nil (.const (D.η i₀) D.ls) Fin.elim0)
      (.fix (List.ofFn fun i => ⟨.anon, lams (D.k i) (tb i), ra i⟩) i₀.val) :=
  comp_def hE HS (erG_closed S hE HS hX HL
    (erG_rec (X := genSys E ρ N A) hE (fun h => h) D i₀ lab ra hra hpf tb hb)
    (((hE.entryWF (D.η i₀)).value).instLevel D.ls))

/-- The unfolding equation from a kernel proof `pr` of `a = b`, where `b` is definitionally equal to the body. -/
theorem eqn_of_proof {n : Nat} {Γ : Ctx ζ 0 0 n} {G : Guards ζ n} {pr α a b b' : Expr ζ 0 n} {l : Level 0}
    (ηeq : Head ζ (.inductive Eq.sig)) (he : (E.get ηeq).block = Eq.block)
    (hpr : E[Γ] ⊢ pr : Quot.eqApp ηeq l α a b) (hP : E[Γ] ⊢ Quot.eqApp ηeq l α a b : .sort .zero)
    (hα : E[Γ] ⊢ α : .sort l) (ha : E[Γ] ⊢ a : α) (hb : E[Γ] ⊢ b ≡ b' : α) : CvG E Γ G a b' :=
  .trans (.eqn ηeq he hpr (.defeq hP) hα ha hb.left) (.defeq hb)

end NaturalModel.E4.Gen
