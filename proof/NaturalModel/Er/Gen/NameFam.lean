import NaturalModel.Er.Gen.Emitted

/-!
# The certificate without a premise on the names

The model interprets a block by the names that a family `nf : NameFam` gives to it. For every choice of
names of the constructors of an environment there is such a family (`exists_nameFam`), so the names are no
premise. `declAllow` allows a constructor and a case split where the λ□ environment declares the
constructors; with it the declarations are no premise either. `certG_of_src`: what is left are the
given constants and `SrcTiedG`.
-/

set_option autoImplicit false

namespace NaturalModel.E4.Gen

open Metalean Metalean.StructSemantics EraseProof
open NaturalModel.SetModel.Real (RParams Ev)
open NaturalModel.Struct3 NaturalModel.E4
open NaturalModel.Struct3.BlockKB (MR SR)
open NaturalModel.Struct3.SK
open NaturalModel.Struct3.SK.GP (SKX)

universe u

variable {ζ : Sigs}

/-! ## A family for given names -/

/-- Two families that agree on the shorter environments give the same names. -/
theorem NameFam.at_congr {nf nf' : NameFam} : ∀ {ζ : Sigs} (E : Env ζ),
    (∀ {ζ' : Sigs} (E' : Env ζ') {ι : IndSig} (I : Inductive ζ' ι), nEntries ζ' < nEntries ζ →
      nf E' I = nf' E' I) →
    ∀ {ι : IndSig} (η : Head ζ (.inductive ι)), nf.at E η = nf'.at E η
  | _, .snoc E (.inductive I), h, _, .here => h E I (Nat.lt_succ_self _)
  | _, .snoc E (.inductive _), h, _, .there η
  | _, .snoc E (.«axiom» _), h, _, .there η
  | _, .snoc E (.«opaque» _), h, _, .there η
  | _, .snoc E (.def _ _), h, _, .there η
  | _, .snoc E (.quot _), h, _, .there η =>
    NameFam.at_congr E (fun E' _ I hl => h E' I (Nat.lt_succ_of_lt hl)) η

open Classical in
/-- **Every choice of names of the constructors comes from a family.** -/
theorem exists_nameFam : ∀ {ζ : Sigs} (E : Env ζ)
    (N : ∀ {ι : IndSig}, Head ζ (.inductive ι) → Nat → Nat → CtorName),
    ∃ nf : NameFam, ∀ {ι : IndSig} (η : Head ζ (.inductive ι)), N η = nf.at E η := by
  intro ζ E
  induction E with
  | nil => exact fun _ => ⟨fun _ _ _ _ _ => ⟨⟨default, 0⟩, 0, 0, List.nil⟩, fun η => nomatch η⟩
  | @snoc ζ sig E e ih =>
    intro N
    obtain ⟨nf, hnf⟩ := ih fun η => N η.there
    cases e with
    | @«inductive» ι I =>
      refine ⟨fun {ζ'} E' {ι'} I' =>
        if (⟨ζ', E', ι', I'⟩ : (ζ : Sigs) × (_ : Env ζ) × (ι : IndSig) × Inductive ζ ι) = ⟨ζ, E, ι, I⟩
        then N .here else nf E' I', ?_⟩
      intro ι' η
      cases η with
      | here =>
        show _ = ite _ _ _
        rw [ite_eq_left rfl]
      | there η =>
        refine (hnf η).trans (NameFam.at_congr E (fun {ζ'} E' _ I' hl => ?_) η)
        show _ = ite _ _ _
        rw [ite_eq_right]
        intro he
        have := congrArg Sigma.fst he
        dsimp only at this
        subst this
        exact lt_irrefl _ hl
    | _ => exact ⟨nf, fun η => by cases η with | there η => exact hnf η⟩

/-! ## The heads that the λ□ environment declares -/

/-- The λ□ environment declares all constructors of the block under the names `N`; `prop`: also as
an inductive that is a proposition. -/
def DeclaredBlock (lenv : GlobalDeclarations) (N : Names ζ) {ι : IndSig} (η : Head ζ (.inductive ι))
    (prop : Bool) : Prop :=
  ∀ (si : Fin ι.nsorts) (c : Fin (ι.nctors si)), ∃ b cd,
    ctorIsPropParsDecl lenv (N.ctor η si c).ind (N.ctor η si c).tag =
      some (b, (N.ctor η si c).npars, cd) ∧ cd.nargs = (N.ctor η si c).order.length ∧ (b = true → prop = true)

/-- **The heads that a program may keep**: the constants `K`, the declared blocks, and quotients. -/
def declAllow (lenv : GlobalDeclarations) (N : Names ζ)
    (K : ∀ {kind : ConstKind} {nl : Nat}, Head ζ (.const kind nl) → ZPat nl → Prop) : AllowG ζ where
  const := K
  ctor η _ := DeclaredBlock lenv N η true
  cas η _ := DeclaredBlock lenv N η false
  quot _ := True

theorem declOK_declAllow {ρ : RParams} (hfl : ρ.fl = defaultFlags) (N : Names ζ)
    (K : ∀ {kind : ConstKind} {nl : Nat}, Head ζ (.const kind nl) → ZPat nl → Prop) :
    DeclOK ρ N (declAllow ρ.lenv N K) := by
  refine ⟨hfl, fun η si c z h => ?_⟩
  rcases h with h | h
  · obtain ⟨b, cd, h1, h2, -⟩ := h si c
    refine ⟨b, cd, h1, h2, fun h' => ?_⟩
    obtain ⟨b', cd', h1', -, h3⟩ := h' si c
    rw [h1] at h1'
    cases h1'
    exact Bool.eq_false_iff.2 fun hb => Bool.false_ne_true (h3 hb)
  · obtain ⟨b, cd, h1, h2, h3⟩ := h si c
    exact ⟨b, cd, h1, h2, fun _ => Bool.eq_false_iff.2 fun hb => Bool.false_ne_true (h3 hb)⟩

/-! ## The certificate -/

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible) {ρ : RParams}

/-- **The certificate from `SrcTiedG`.** For every axiom-free extension of `ClassicalEnv.E`, every choice of
names and every set `K` of kept constants there is a model in which the certificate holds if the kept
constants are tied to their kernel values and the given ones are realised. -/
theorem certG_of_src {E : Env ζ} {N : Names ζ}
    {K : ∀ {kind : ConstKind} {nl : Nat}, Head ζ (.const kind nl) → ZPat nl → Prop} {G : GivenSet ζ}
    (hE : EnvWF E) (pre : ClassicalEnv.E.as ⟶ E.as) (hax : pre.Forall fun entry => ¬ IsAxiom entry)
    (hfl : ρ.fl = defaultFlags) (hsrc : SrcTiedG E ρ.lenv (genSys E ρ N (declAllow ρ.lenv N K)) G) :
    ∃ (nf : NameFam) (H : HeadSem ζ (MR hm hi ρ)), Models (Multi.QL hm hi ρ) (IndG hm hi nf) E H ∧
      (GivenRealG E H (SR hm hi ρ) N G →
        CertG E H (SR hm hi ρ) (genR E H) (genSys E ρ N (declAllow ρ.lenv N K)) G) := by
  obtain ⟨nf, hnf⟩ := exists_nameFam E N.ctor
  obtain ⟨H, hM⟩ := NaturalModel.Struct3.SK.asmKK_models_of_classical_extension hm hi
    (LBCount.lift_mk_LBTerm_lt (hi 0)) (kleene.{u} ρ) (WG hm hi nf) pre hax hE
  exact ⟨nf, H, hM, fun hG => certG_of_models hm hi hE hM (declOK_declAllow hfl N K) (fun η _ _ => hnf η) hG hsrc⟩

end NaturalModel.E4.Gen
