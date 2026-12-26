import Middle.ComposeK.EtaOps.Sat

/-!
# `EtaOKP` from `WfLBN` and the declaration of the realised operations

`EtaOKP p` (the condition of `etaOps_opsSat`) has two parts: `limbsOK` at every λ, which
`WfLBN.noLimbs` gives (no λ binds `limbs`), and every realised operation of the program an axiom of
its environment without body. The second part alone is `OpsDeclP`:

* `opsDecl`, `opsDeclEnv`, `OpsDeclP`: every constant `c` of the main term and of the
  stored bodies with `natOpOf c ≠ none` is an entry of the environment without body (decidable);
* `etaOK_of_opsDecl`, `etaOKEnv_of_opsDeclEnv`, `etaOKP_of_opsDecl`: `noLimbs` and `opsDecl` give
  `etaOK`; `WfLBN p` and `OpsDeclP p` give `EtaOKP p`;
* `etaOps_wfLB_decl`: `WfLBN p` and `OpsDeclP p` give `WfLB (etaOps p)`.

Counterpart: none (MetaRocq's `wellformed` asks every constant of a term to be declared,
`declared_constant`; `OpsDeclP` asks it of the realised operations, and without body).
-/

open Lean EraseProof Pipeline.Spec
open LcnfProof.PassB LcnfProof.PassB.N
open Middle.SatLBInst Middle.Feat.Clo

namespace Middle.EtaOps

mutual
/-- Every realised operation of the term is an axiom of `lenv` without body. -/
def opsDecl (lenv : GlobalDeclarations) : LBTerm → Bool
  | .box | .bvar _ | .fvar _ | .prim _ => true
  | .const c => (natOpOf c).isNone || (lookupConst lenv c).any (·.cst_body.isNone)
  | .lambda _ b => opsDecl lenv b
  | .letIn _ b b' => opsDecl lenv b && opsDecl lenv b'
  | .app f a => opsDecl lenv f && opsDecl lenv a
  | .construct _ _ args => opsDeclL lenv args
  | .case _ d brs => opsDecl lenv d && opsDeclB lenv brs
  | .proj _ d => opsDecl lenv d
  | .fix defs _ => opsDeclD lenv defs
/-- `opsDecl` on argument lists. -/
def opsDeclL (lenv : GlobalDeclarations) : List LBTerm → Bool
  | [] => true
  | t :: ts => opsDecl lenv t && opsDeclL lenv ts
/-- `opsDecl` on case branches. -/
def opsDeclB (lenv : GlobalDeclarations) : List (List BinderName × LBTerm) → Bool
  | [] => true
  | (_, b) :: bs => opsDecl lenv b && opsDeclB lenv bs
/-- `opsDecl` on fixpoint bodies. -/
def opsDeclD (lenv : GlobalDeclarations) : List (@FixDef LBTerm) → Bool
  | [] => true
  | d :: ds => opsDecl lenv d.body && opsDeclD lenv ds
end

/-- `opsDecl` of every stored body. -/
def opsDeclEnv (lenv : GlobalDeclarations) : Bool :=
  lenv.all fun e => match e.2 with
    | .constantDecl cb => match cb.cst_body with
      | some b => opsDecl lenv b
      | none => true
    | .inductiveDecl _ => true

/-- **The realised operations of a λ□ program are axioms of its environment without body** (main
term and stored bodies). Reference: none. -/
def OpsDeclP (p : LProg) : Prop := opsDeclEnv p.1 = true ∧ opsDecl p.1 p.2 = true

/-- The check of `OpsDeclP`. -/
def opsDeclPB (p : LProg) : Bool := opsDeclEnv p.1 && opsDecl p.1 p.2

theorem opsDeclP_of_B {p : LProg} (h : opsDeclPB p = true) : OpsDeclP p := by
  unfold opsDeclPB at h
  rw [Bool.and_eq_true] at h
  exact h

theorem limbsOK_of_noLimbs {na : BinderName} {b : LBTerm}
    (h : (!Middle.LBoxNat.isLimbs na) = true) : limbsOK na b = true := by
  cases na with
  | anon => rfl
  | named s =>
    simp only [Middle.LBoxNat.isLimbs, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq] at h
    simp [limbsOK, h]

variable {lenv : GlobalDeclarations}

mutual
theorem etaOK_of_opsDecl : ∀ t : LBTerm, Middle.LBoxNat.noLimbs t = true → opsDecl lenv t = true →
    etaOK lenv t = true
  | .box, _, _ | .bvar _, _, _ | .fvar _, _, _ | .prim _, _, _ => rfl
  | .const c, _, h => by simpa [opsDecl, etaOK] using h
  | .lambda na b, hn, h => by
    simp only [Middle.LBoxNat.noLimbs, Bool.and_eq_true] at hn
    simp only [opsDecl] at h
    simp only [etaOK, limbsOK_of_noLimbs hn.1, etaOK_of_opsDecl b hn.2 h, Bool.and_self]
  | .letIn _ b b', hn, h => by
    simp only [Middle.LBoxNat.noLimbs, Bool.and_eq_true] at hn
    simp only [opsDecl, Bool.and_eq_true] at h
    simp only [etaOK, etaOK_of_opsDecl b hn.1 h.1, etaOK_of_opsDecl b' hn.2 h.2, Bool.and_self]
  | .app f a, hn, h => by
    simp only [Middle.LBoxNat.noLimbs, Bool.and_eq_true] at hn
    simp only [opsDecl, Bool.and_eq_true] at h
    simp only [etaOK, etaOK_of_opsDecl f hn.1 h.1, etaOK_of_opsDecl a hn.2 h.2, Bool.and_self]
  | .construct _ _ args, hn, h => by
    simp only [Middle.LBoxNat.noLimbs] at hn
    simp only [opsDecl] at h
    simp only [etaOK, etaOKL_of_opsDeclL args hn h]
  | .case _ d brs, hn, h => by
    simp only [Middle.LBoxNat.noLimbs, Bool.and_eq_true] at hn
    simp only [opsDecl, Bool.and_eq_true] at h
    simp only [etaOK, etaOK_of_opsDecl d hn.1 h.1, etaOKB_of_opsDeclB brs hn.2 h.2, Bool.and_self]
  | .proj _ d, hn, h => by
    simp only [Middle.LBoxNat.noLimbs] at hn
    simp only [opsDecl] at h
    simp only [etaOK, etaOK_of_opsDecl d hn h]
  | .fix defs _, hn, h => by
    simp only [Middle.LBoxNat.noLimbs] at hn
    simp only [opsDecl] at h
    simp only [etaOK, etaOKD_of_opsDeclD defs hn h]
theorem etaOKL_of_opsDeclL : ∀ ts : List LBTerm, Middle.LBoxNat.noLimbsL ts = true →
    opsDeclL lenv ts = true → etaOKL lenv ts = true
  | [], _, _ => rfl
  | t :: ts, hn, h => by
    simp only [Middle.LBoxNat.noLimbsL, Bool.and_eq_true] at hn
    simp only [opsDeclL, Bool.and_eq_true] at h
    simp only [etaOKL, etaOK_of_opsDecl t hn.1 h.1, etaOKL_of_opsDeclL ts hn.2 h.2, Bool.and_self]
theorem etaOKB_of_opsDeclB : ∀ bs : List (List BinderName × LBTerm),
    Middle.LBoxNat.noLimbsB bs = true → opsDeclB lenv bs = true → etaOKB lenv bs = true
  | [], _, _ => rfl
  | (_, b) :: bs, hn, h => by
    simp only [Middle.LBoxNat.noLimbsB, Bool.and_eq_true] at hn
    simp only [opsDeclB, Bool.and_eq_true] at h
    simp only [etaOKB, etaOK_of_opsDecl b hn.1 h.1, etaOKB_of_opsDeclB bs hn.2 h.2, Bool.and_self]
theorem etaOKD_of_opsDeclD : ∀ ds : List (@FixDef LBTerm), Middle.LBoxNat.noLimbsD ds = true →
    opsDeclD lenv ds = true → etaOKD lenv ds = true
  | [], _, _ => rfl
  | ⟨nm, b, r⟩ :: ds, hn, h => by
    simp only [Middle.LBoxNat.noLimbsD, Bool.and_eq_true] at hn
    simp only [opsDeclD, Bool.and_eq_true] at h
    simp only [etaOKD, etaOK_of_opsDecl b hn.1 h.1, etaOKD_of_opsDeclD ds hn.2 h.2, Bool.and_self]
end

theorem etaOKEnv_of_opsDeclEnv {L : GlobalDeclarations} (hn : Middle.LBoxNat.envNoLimbsB L = true)
    (h : opsDeclEnv L = true) : etaOKEnv L = true := by
  unfold etaOKEnv
  unfold opsDeclEnv at h
  unfold Middle.LBoxNat.envNoLimbsB at hn
  apply List.all_eq_true.mpr
  intro e he
  have h1 := List.all_eq_true.mp h e he
  have h2 := List.all_eq_true.mp hn e he
  obtain ⟨kn, d⟩ := e
  cases d with
  | constantDecl cb =>
    obtain ⟨b⟩ := cb
    cases b with
    | none => rfl
    | some b => exact etaOK_of_opsDecl b h2 h1
  | inductiveDecl _ => rfl

/-- **`EtaOKP` from `WfLBN` and `OpsDeclP`**: the `limbsOK` part from `WfLBN.noLimbs`. -/
theorem etaOKP_of_opsDecl {p : LProg} (hw : WfLBN p) (h : OpsDeclP p) : EtaOKP p := by
  have hn := hw.noLimbs
  unfold Middle.LBoxNat.noLimbsProg at hn
  rw [Bool.and_eq_true] at hn
  exact ⟨etaOKEnv_of_opsDeclEnv hn.2 h.1, etaOK_of_opsDecl p.2 hn.1 h.2⟩

/-- **`etaOps` gives `WfLB`** from `WfLBN` and `OpsDeclP`. -/
theorem etaOps_wfLB_decl {p : LProg} (hw : WfLBN p) (h : OpsDeclP p) : WfLB (etaOps p) :=
  etaOps_wfLB hw (etaOKP_of_opsDecl hw h)

end Middle.EtaOps
