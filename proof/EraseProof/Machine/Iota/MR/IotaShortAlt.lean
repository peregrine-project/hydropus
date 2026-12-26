import EraseProof.Machine.CasesIotaFieldsA
import EraseProof.Machine.Iota.MotiveInd
import EraseProof.Machine.Iota.ShortAlt
import EraseProof.Machine.Iota.MR.Base
import EraseProof.Machine.Iota.MR.SpecRiskInv
import EraseProof.Machine.Iota.MR.SpecRiskCases
import EraseProof.Machine.Iota.MR.SpecRiskCasesNat
import EraseProof.Machine.Iota.MR.Hyp
import EraseProof.Machine.Iota.MR.Cases
import EraseProof.Machine.Iota.MR.CasesNat
import EraseProof.Machine.Iota.MR.Deps
import EraseProof.Machine.Iota.MR.Inst
import EraseProof.Machine.Iota.MR.DepsEval
import EraseProof.Machine.Iota.MR.Closed
import EraseProof.Machine.Iota.MR.Zeta
import EraseProof.Machine.Iota.MR.CasesSpine
import EraseProof.Machine.Iota.MR.CasesCtor
import EraseProof.Machine.Iota.MR.CasesQuot
import EraseProof.Machine.Iota.MR.CasesProj
import EraseProof.Machine.Iota.MR.CasesProjProp
import EraseProof.Machine.Iota.MR.CasesProof
import EraseProof.Machine.Iota.MR.App
import EraseProof.Machine.Iota.MR.Beta
import EraseProof.Machine.Iota.MR.AppCong
import EraseProof.Machine.Iota.MR.AppCongTable
import EraseProof.Machine.Iota.MR.CasesIota0
import EraseProof.Machine.Iota.MR.CasesSucc
import EraseProof.Machine.Iota.MR.Levels
import EraseProof.Machine.Iota.MR.Delta
import EraseProof.Machine.Iota.MR.FixSubstM
import EraseProof.Machine.Iota.MR.DeltaRec
import EraseProof.Machine.Iota.MR.EtaAlt
import EraseProof.Machine.Iota.MR.SimKernelOpApp
import EraseProof.Machine.Iota.MR.SimMACases
import EraseProof.Machine.Iota.MR.SimMACases2
import EraseProof.Machine.Iota.MR.SimMACases3
import EraseProof.Machine.Iota.MR.SimMACases4
import EraseProof.Machine.Iota.MR.SimMACases5
import EraseProof.Machine.Iota.MR.SimMACases6
import EraseProof.Machine.Iota.MR.SimMAEta
import EraseProof.Machine.Iota.MR.DriveMA
import EraseProof.Machine.Iota.MR.MotiveMA
import EraseProof.Machine.Iota.MR.MotiveKernelOpApp
import EraseProof.Machine.Iota.MR.MotiveAppCong
import EraseProof.Machine.Iota.MR.MotiveBeta
import EraseProof.Machine.Iota.MR.IotaMotiveInd

/-!
# `casesIota` reduced at erasure time at a special-spine alternative

A `casesOn` erased as its reduced form (`ErasesMR.casesReduced`) is the erasure `alt'` of the
alternative applied to one `□` per (erasable) field. At a special-spine alternative `c' bs`,
`shortDrive` consumes the fields: while the spine is short, its erasure is `□`, the erasure of its
η-expansion (a λ□ λ, whose body with `□` substituted erases the spine with one more argument:
`erasesM_eta_box_step`, through `ErasesMR.instS`), or for the recursor of `Nat` the λ□ application
(`ErasesMR.natRec_inv`); λ□ β-reduces at the head under the remaining boxes (`evalS_mkApps_beta`,
from `evalS_mkApps_head`, `DeltaRec.lean`: every rule of `LBEvalS` at an application reads the head
only through its evaluation). Once the spine is saturated, `erasesM_boxes_sat_or` (the full
extension, or `□` from the first erasable prefix on) or, at a constructor, ill-typedness
(`appList_head_pi`, `appList_ctor_not_pi`). An erasable prefix makes the whole application erasable
(`erasable_extend`), and λ□ evaluates `□ □ …` to `□` (`evalS_box_chain`). It needs `EtaTotal` (the
η-expansion of the short spine exists).

Counterpart: MetaRocq's η-expanded erasure (MetaRocq's `EEtaExpanded.v`) and MetaRocq's
`erases_correct`, case `eval_iota` (MetaRocq's `ErasureCorrectness.v`).
-/

open Lean Erasure EraseProof AsmNat
open LcnfProof.PassB.N
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF WHRedS)

namespace EraseProof.MachineMR
open EraseProof.Machine

variable {lenv : GlobalDeclarations}


variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
  {lps : List Name} {σ : EvalEnv}



/-- `erasesM_mkAppN_boxes_sat` without the premise on the prefixes: the erasure of the spine with
the erasable arguments, or `□` applied to boxes from the first erasable prefix on. -/
theorem erasesM_boxes_sat_or {c : Name} {us : List Level} {ar : Nat}
    (har : specialArity σ c = some ar) (hz : c ≠ ``Nat.zero) (hsu : c ≠ ``Nat.succ) :
    ∀ (fs bs : List Lean.Expr) {alt' : LBTerm}, ar ≤ bs.length →
      ErasesMR E B lps σ .nil List.nil (mkAppN (.const c us) bs.toArray) alt' →
      (∀ f ∈ fs, ErasableS E B lps .nil List.nil f) →
      ErasesMR E B lps σ .nil List.nil (mkAppN (mkAppN (.const c us) bs.toArray) fs.toArray)
        (mkApps alt' (List.replicate fs.length .box)) ∨
      ∃ k, ErasableS E B lps .nil List.nil (mkAppN (.const c us) (bs ++ fs.take k).toArray) ∧
        mkApps alt' (List.replicate fs.length .box) =
          mkApps .box (List.replicate (fs.length - k) .box)
  | [], _, _, _, h, _ => .inl h
  | f :: fs, bs, alt', hge, h, hfs => by
    rcases ErasesMR.app_extend har hge hz hsu h (.box (hfs f (List.mem_cons_self ..))) with
      ⟨rfl, hb⟩ | h'
    · exact .inr ⟨0, by simpa using hb, by simp⟩
    rw [← SrcDefeq.mkAppN_snoc] at h'
    rcases erasesM_boxes_sat_or har hz hsu fs (bs ++ [f]) (by simp; omega) h'
      (fun g hg => hfs g (List.mem_cons_of_mem _ hg)) with h'' | ⟨k, hk, heq⟩
    · left
      rw [SimIota.mkAppN_cons, List.length_cons, List.replicate_succ, ← SrcDefeq.mkAppN_snoc]
      exact h''
    · right
      refine ⟨k + 1, by simpa [List.append_assoc] using hk, ?_⟩
      rw [List.length_cons, List.replicate_succ, Nat.add_sub_add_right]
      exact heq




/-- **One η-step of a short special spine at an erasable argument**: the erasure of the
η-expansion of `c' bs` is `□` (then `c' bs` is erasable) or a λ□ λ whose body, with `□`
substituted, erases `c' (bs ++ [f])` (`ErasesMR.instS`, `SimIota.etaSpine?_snoc`; the step of
`simM_casesLitSucc_etaA` at an erasable argument in place of a literal). -/
theorem erasesM_eta_box_step (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P)
    (sr : SubjRedMA E B lps σ) {c' : Name} {us' : List Level} {bs : List Lean.Expr}
    {x : Name} {A b : Lean.Expr} {bi : BinderInfo} {s : LBTerm} {f : Lean.Expr}
    {alt₀ f₀ T : Metalean.Expr ζ lps.length 0}
    (heta : σ.etaSpine? c' us' bs = some (.lam x A b bi))
    (hse : ErasesMR E B lps σ .nil List.nil (.lam x A b bi) s)
    (halt₀ : TrM E B lps .nil List.nil (mkAppN (.const c' us') bs.toArray) alt₀)
    (hf₀ : TrM E B lps .nil List.nil f f₀) (happ : E[.nil] ⊢ .app alt₀ f₀ : T)
    (hfE : ErasableS E B lps .nil List.nil f) (hval : SpecialSpine σ f → ShapeM σ f) :
    (s = .box ∧ ErasableS E B lps .nil List.nil (mkAppN (.const c' us') bs.toArray)) ∨
    ∃ b', s = .lambda (binderNameOf x) b' ∧
      ErasesMR E B lps σ .nil List.nil (mkAppN (.const c' us') (bs ++ [f]).toArray)
        (csubst .box 0 b') := by
  have hok := SrcDefeq.nil_ok (E := E) (lps := lps)
  have hord := henv.metaOrderOK
  obtain ⟨X, Y, hl, hka, -⟩ := happ.app_inv
  have hevη : SrcEvalMA σ (SrcConv E B lps) (mkAppN (.const c' us') bs.toArray) (.lam x A b bi) :=
    .eta heta
  obtain ⟨tl, htl, hdl⟩ := sr halt₀ hl hevη
  rcases ErasesMR.lam_inv hse with ⟨rfl, hbL⟩ | ⟨A', b', rfl, hA', hA't, hb'⟩
  · left
    refine ⟨rfl, ?_⟩
    obtain ⟨w, hw, Tw, hwT, hwA⟩ := hbL
    have hwt := SimCases.trM_defeq hE hw htl hwT hdl.right
    exact ⟨alt₀, halt₀, _, (Defeq.retype hE hok hdl.symm hwt.right).right, hwA⟩
  right
  obtain ⟨A₀, b₀, rfl, hA₀, hb₀⟩ := SimCases.trM_lam_inv htl
  have hda' := SimCases.trM_defeq hE hf₀ hf₀ hka hka
  have h1 : E[.nil] ⊢ .app alt₀ f₀ ≡ .app (.lam A₀ b₀) f₀ : T :=
    DCong.defeq hE not_false (.app (.leaf hdl) (.leaf hda')) hok (DCong.CtxConv.refl hok) happ
  obtain ⟨X', Y', hl', hta'', -⟩ := h1.right.app_inv
  obtain ⟨T₀, -, hb₀T, hπ⟩ := hl'.lam_inv
  have htaA : E[.nil] ⊢ f₀ : A₀ := (TypeEq.forallE_inj hE hok hπ).1.conv hta''
  obtain ⟨u, hA₀u⟩ := htaA.regular
  obtain ⟨l, hl''⟩ := hA't
  have hAA : E[.nil] ⊢ A₀ ≡ _ : .sort u := SimCases.trM_defeq hE hA₀ hA' hA₀u hl''
  have hb₀T'' := Defeq.snocConv hAA hb₀T
  have hokA : E[Metalean.Ctx.nil.snoc _] ⊢ ok := .snoc hok ⟨l, hl''⟩
  have htb'' := InstPre.PreTr.recover hord (InstPre.PreTr.ofTrM hb₀) (InstPre.Thin.id _) hokA
    ⟨T₀, by rw [Metalean.Expr.rename_id]; exact hb₀T''⟩
  have hsubst := ErasesMR.instS henv hE hok hsub hval hb' htb'' hb₀T'' (.box hfE) hf₀
    (Defeq.defeqDF hAA htaA) rfl fun _ => rfl
  refine ⟨b', rfl, ?_⟩
  obtain ⟨ar, -, hlt, hshort, hsat⟩ := SimIota.etaSpine?_snoc f heta
  by_cases hlt' : bs.length + 1 < ar
  · exact .eta (hshort hlt') hsubst
  · rw [← hsat (by omega)]
    exact hsubst




/-- **The fields of a reduced `casesOn` at a short special-spine alternative** (under `EtaTotal`):
from an erasure `s` of `c' bs`, either `c' (bs ++ fs)` is erasable and λ□ evaluates `s □ … □` to
`□`, or some erasure `s'` of `c' (bs ++ fs)` has every value of `s'` a value of `s □ … □`. The
η-steps (`erasesM_eta_box_step`) and the recursor-of-`Nat` steps (`ErasesMR.natRec_inv`) consume
the fields while the spine is short; once it is saturated, `erasesM_boxes_sat_or` (or, at a
constructor, ill-typedness). -/
theorem shortDrive (H : MachineEnv E B lps σ lenv) (henv : ProgEnv P ζ E B) (hE : EnvWF E)
    (hsub : SubEnv σ.decls P) (sr : SubjRedMA E B lps σ) (hT : EtaTotal σ)
    {c' : Name} {us' : List Level} {ar : Nat} (har : specialArity σ c' = some ar) :
    ∀ (fs bs : List Lean.Expr) (s : LBTerm) (X₀ T : Metalean.Expr ζ lps.length 0)
      (fs₀ : List (Metalean.Expr ζ lps.length 0)),
      ErasesMR E B lps σ .nil List.nil (mkAppN (.const c' us') bs.toArray) s →
      TrM E B lps .nil List.nil (mkAppN (.const c' us') bs.toArray) X₀ →
      List.Forall₂ (TrM E B lps .nil List.nil) fs fs₀ → E[.nil] ⊢ X₀.appList fs₀ : T →
      (∀ f ∈ fs, ErasableS E B lps .nil List.nil f ∧ (SpecialSpine σ f → ShapeM σ f)) →
      (ErasableS E B lps .nil List.nil (mkAppN (.const c' us') (bs ++ fs).toArray) ∧
        LBEvalS RNatS defaultFlags lenv (mkApps s (List.replicate fs.length .box)) .box) ∨
      ∃ s', ErasesMR E B lps σ .nil List.nil (mkAppN (.const c' us') (bs ++ fs).toArray) s' ∧
        (∀ w, LBEvalS RNatS defaultFlags lenv s' w →
          LBEvalS RNatS defaultFlags lenv (mkApps s (List.replicate fs.length .box)) w) ∧
        (ErasesDepsMR E B σ lenv s → ErasesDepsMR E B σ lenv s')
  | [], bs, s, X₀, T, fs₀, hs, _, _, _, _ =>
    .inr ⟨s, by simpa using hs, fun _ h => h, id⟩
  | f :: fs, bs, s, X₀, T, fs₀, hs, hX, hfs₀, hTy, hfv => by
    obtain ⟨f₀, fs₀', hf₀, hfs₀', rfl⟩ : ∃ f₀ fs₀', TrM E B lps .nil List.nil f f₀ ∧
        List.Forall₂ (TrM E B lps .nil List.nil) fs fs₀' ∧ fs₀ = f₀ :: fs₀' := by
      cases hfs₀ with
      | cons h1 h2 => exact ⟨_, _, h1, h2, rfl⟩
    have hfE := (hfv f (List.mem_cons_self ..)).1
    have hfv' : ∀ g ∈ fs, ErasableS E B lps .nil List.nil g ∧ (SpecialSpine σ g → ShapeM σ g) :=
      fun g hg => hfv g (List.mem_cons_of_mem _ hg)
    -- the erasable outcome from an erasable prefix `c' bs`
    have hbox : ErasableS E B lps .nil List.nil (mkAppN (.const c' us') bs.toArray) → s = .box →
        (ErasableS E B lps .nil List.nil (mkAppN (.const c' us') (bs ++ f :: fs).toArray) ∧
          LBEvalS RNatS defaultFlags lenv (mkApps s (List.replicate (f :: fs).length .box)) .box) := by
      intro hb hsb
      subst hsb
      refine ⟨?_, evalS_box_chain (.atom rfl) _⟩
      rw [← mkAppN_mkAppN']
      exact erasable_extend hE 0 hX (.cons hf₀ hfs₀') hTy (by rw [List.take_zero]; exact hb)
    -- the next prefix's translation
    obtain ⟨X₁, hX₁, hTy₁⟩ := trM_step hE hX hf₀ hTy
    rw [← SrcDefeq.mkAppN_snoc] at hX₁
    -- recursion from an erasure `s₁` of `c' (bs ++ [f])` with `s □ rest` evaluating as `s₁ rest`
    have hrec : ∀ s₁ : LBTerm, ErasesMR E B lps σ .nil List.nil
          (mkAppN (.const c' us') (bs ++ [f]).toArray) s₁ →
        (∀ w, LBEvalS RNatS defaultFlags lenv (mkApps s₁ (List.replicate fs.length .box)) w →
          LBEvalS RNatS defaultFlags lenv (mkApps s (List.replicate (f :: fs).length .box)) w) →
        (ErasesDepsMR E B σ lenv s → ErasesDepsMR E B σ lenv s₁) →
        (ErasableS E B lps .nil List.nil (mkAppN (.const c' us') (bs ++ f :: fs).toArray) ∧
          LBEvalS RNatS defaultFlags lenv (mkApps s (List.replicate (f :: fs).length .box)) .box) ∨
        ∃ s', ErasesMR E B lps σ .nil List.nil (mkAppN (.const c' us') (bs ++ f :: fs).toArray) s' ∧
          (∀ w, LBEvalS RNatS defaultFlags lenv s' w →
            LBEvalS RNatS defaultFlags lenv (mkApps s (List.replicate (f :: fs).length .box)) w) ∧
          (ErasesDepsMR E B σ lenv s → ErasesDepsMR E B σ lenv s') := by
      intro s₁ hs₁ hev hdep
      rcases shortDrive H henv hE hsub sr hT har fs (bs ++ [f]) s₁ X₁ T fs₀' hs₁ hX₁ hfs₀' hTy₁
        hfv' with ⟨h1, h2⟩ | ⟨s', h1, h2, h3⟩
      · exact .inl ⟨by simpa using h1, hev _ h2⟩
      · exact .inr ⟨s', by simpa using h1, fun w hw => hev w (h2 w hw), fun h => h3 (hdep h)⟩
    by_cases hshort : bs.length < ar
    · -- a short spine: its η-expansion exists under `EtaTotal`
      obtain ⟨ci, hci⟩ := findDecl_of_specialArity har
      obtain ⟨e', heta⟩ := Option.isSome_iff_exists.mp
        (etaSpine?_isSome (us := us') hci har hshort (hT c' ci ar hci har))
      obtain ⟨x, A, b, bi, rfl⟩ := SimInd.etaSpine?_lam heta
      have hstepL : ErasesMR E B lps σ .nil List.nil (.lam x A b bi) s →
          (ErasableS E B lps .nil List.nil (mkAppN (.const c' us') (bs ++ f :: fs).toArray) ∧
            LBEvalS RNatS defaultFlags lenv (mkApps s (List.replicate (f :: fs).length .box)) .box) ∨
          ∃ s', ErasesMR E B lps σ .nil List.nil (mkAppN (.const c' us') (bs ++ f :: fs).toArray) s' ∧
            (∀ w, LBEvalS RNatS defaultFlags lenv s' w →
              LBEvalS RNatS defaultFlags lenv (mkApps s (List.replicate (f :: fs).length .box)) w) ∧
            (ErasesDepsMR E B σ lenv s → ErasesDepsMR E B σ lenv s') := by
        intro hse
        obtain ⟨U, hU⟩ := appList_prefix_typed (X := X₀) fs₀' (ys := [f₀])
          (by simpa [Metalean.Expr.appList] using hTy)
        rcases erasesM_eta_box_step henv hE hsub sr heta hse hX hf₀
            (by simpa [Metalean.Expr.appList] using hU) hfE (hfv f (List.mem_cons_self ..)).2 with
          ⟨hsb, hb⟩ | ⟨b', rfl, hb'⟩
        · exact .inl (hbox hb hsb)
        · refine hrec _ hb' (fun w hw => ?_) (fun hd => ?_)
          · rw [List.length_cons, List.replicate_succ]
            exact evalS_mkApps_beta _ (encLit_none_of (binderNameOf_ne_limbs x)) hw
          · cases hd with
            | lambda hdb => exact ErasesDepsMR.csubst .box hdb
      by_cases hnr : ∃ rv, findDecl σ.decls c' = some (.recInfo rv) ∧ rv.all = [``Nat]
      · obtain ⟨rv, hcr, hall⟩ := hnr
        rcases ErasesMR.natRec_inv H hcr hall heta hs (ErasesMR.box hfE) with
          ⟨hsb, hb⟩ | hse | hext
        · exact .inl (hbox hb hsb)
        · exact hstepL hse
        · rw [← SrcDefeq.mkAppN_snoc] at hext
          exact hrec _ hext (fun w hw => hw) (fun hd => .app hd .box)
      · rcases ErasesMR.eta_inv_nr H (findFix_nil (ζ := ζ) (lps := lps)) heta
            (fun rv h1 h2 => hnr ⟨rv, h1, h2⟩) hs with ⟨hsb, hb⟩ | hse
        · exact .inl (hbox hb hsb)
        · exact hstepL hse
    · -- a saturated spine
      by_cases hct : ∃ cv, findDecl σ.decls c' = some (.ctorInfo cv)
      · exfalso
        obtain ⟨cv, hcv⟩ := hct
        have har' : specialArity σ c' = some (cv.numParams + cv.numFields) := by
          unfold specialArity; rw [hcv]
        rw [har'] at har
        cases har
        obtain ⟨_, _, _, _, _, _, _, _, rest₀, hr⟩ := ctorNode_tr_over henv hsub hcv (by omega) hX
        obtain ⟨A', B', hpi⟩ := appList_head_pi hTy (by simp)
        rw [hr] at hpi
        exact appList_ctor_not_pi hE rest₀ hpi
      have hz : c' ≠ ``Nat.zero := fun h => by
        subst h; obtain ⟨⟨cz, hcz, -⟩, -⟩ := H.natDecl; exact hct ⟨cz, hcz⟩
      have hsu : c' ≠ ``Nat.succ := fun h => by
        subst h; obtain ⟨-, ⟨cs, hcs, -⟩⟩ := H.natDecl; exact hct ⟨cs, hcs⟩
      rcases erasesM_boxes_sat_or har hz hsu (f :: fs) bs (by omega) hs
          (fun g hg => (hfv g hg).1) with hG | ⟨k, hk, heq⟩
      · refine .inr ⟨_, by rw [← mkAppN_mkAppN']; exact hG, fun _ h => h, fun hd => ?_⟩
        exact ErasesDepsMR.mkApps_iff.2 ⟨hd, fun a ha => by
          rw [List.eq_of_mem_replicate ha]; exact .box⟩
      · refine .inl ⟨?_, by rw [heq]; exact evalS_box_chain (.atom rfl) _⟩
        rw [← mkAppN_mkAppN']
        exact erasable_extend hE k hX (.cons hf₀ hfs₀') hTy (by rw [mkAppN_mkAppN']; exact hk)

end EraseProof.MachineMR
