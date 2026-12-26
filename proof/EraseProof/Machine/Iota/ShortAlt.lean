import EraseProof.Machine.CasesIotaFieldsA
import EraseProof.Machine.Iota.MotiveInd

/-!
# Typed spines and λ□ applications to `□`

A `casesOn` erased in its reduced form (`ErasesM.casesReduced`) is the erased alternative applied to
one `□` per field. This file has the general facts for its simulation.

* λ□: a λ applied to `□` β-reduces at the head under further arguments (`evalS_mkApps_beta`), and a
  term that evaluates to `□` still does so when applied to boxes (`evalS_box_chain`).
* Typing: the head of a typed application has a Π-type (`appList_head_pi`), prefixes of a typed
  spine are typed (`appList_prefix_typed`), and spines of equal heads are equal (`appList_congr`).
* Erasability: an application is erasable when a prefix of it is (`erasable_extend`).
-/

open Lean Erasure EraseProof AsmNat
open LcnfProof.PassB.N
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF WHRedS)

namespace EraseProof.Machine

variable {lenv : GlobalDeclarations}

/-- **λ□ β at the head under further arguments**: `(λ b) □ rest` evaluates as `b[□] rest`. -/
theorem evalS_mkApps_beta {na : BinderName} {b w : LBTerm} (rest : List LBTerm)
    (hna : encLit? (.lambda na b) = none)
    (h : LBEvalS RNatS defaultFlags lenv (mkApps (csubst .box 0 b) rest) w) :
    LBEvalS RNatS defaultFlags lenv (mkApps (.lambda na b) (.box :: rest)) w :=
  evalS_mkApps_head (X := csubst .box 0 b) (Y := .app (.lambda na b) .box)
    (fun _ hv => LBEvalS.beta (.atom rfl) hna (.atom rfl) hv) rest w h

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
  {lps : List Name} {σ : EvalEnv}

/-- The head of a typed application to at least one argument has a Π-type. -/
theorem appList_head_pi {E : Metalean.Env ζ} {lps : List Name} {X : Metalean.Expr ζ lps.length 0} :
    ∀ {ys : List (Metalean.Expr ζ lps.length 0)} {T : Metalean.Expr ζ lps.length 0},
      E[.nil] ⊢ X.appList ys : T → ys ≠ List.nil →
      ∃ A B, E[.nil] ⊢ X : Metalean.Expr.forallE A B := by
  intro ys
  induction ys using List.reverseRecOn with
  | nil => intro _ _ h; exact absurd rfl h
  | append_singleton zs z ih =>
    intro T h _
    rw [Metalean.Expr.appList, List.foldl_append] at h
    obtain ⟨A, B, hl, -, -⟩ := h.app_inv
    by_cases hz : zs = List.nil
    · subst hz
      exact ⟨A, B, by simpa [Metalean.Expr.appList] using hl⟩
    · exact ih hl hz

/-- A spine of a spine. -/
theorem mkAppN_mkAppN' (f : Lean.Expr) (l₁ l₂ : List Lean.Expr) :
    mkAppN (mkAppN f l₁.toArray) l₂.toArray = mkAppN f (l₁ ++ l₂).toArray := by
  rw [mkAppN_eq_foldl, mkAppN_eq_foldl, mkAppN_eq_foldl, List.foldl_append]

/-- `erasesM_mkAppN_boxes_sat` without the premise on the prefixes: the erasure of the spine with
the erasable arguments, or `□` applied to boxes from the first erasable prefix on. -/
theorem erasesM_boxes_sat_or {c : Name} {us : List Level} {ar : Nat}
    (har : specialArity σ c = some ar) (hz : c ≠ ``Nat.zero) (hsu : c ≠ ``Nat.succ) :
    ∀ (fs bs : List Lean.Expr) {alt' : LBTerm}, ar ≤ bs.length →
      ErasesM E B lps σ .nil List.nil (mkAppN (.const c us) bs.toArray) alt' →
      (∀ f ∈ fs, ErasableS E B lps .nil List.nil f) →
      ErasesM E B lps σ .nil List.nil (mkAppN (mkAppN (.const c us) bs.toArray) fs.toArray)
        (mkApps alt' (List.replicate fs.length .box)) ∨
      ∃ k, ErasableS E B lps .nil List.nil (mkAppN (.const c us) (bs ++ fs.take k).toArray) ∧
        mkApps alt' (List.replicate fs.length .box) =
          mkApps .box (List.replicate (fs.length - k) .box)
  | [], _, _, _, h, _ => .inl h
  | f :: fs, bs, alt', hge, h, hfs => by
    rcases ErasesM.app_extend har hge hz hsu h (.box (hfs f (List.mem_cons_self ..))) with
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

/-- λ□ evaluates `□` applied to boxes to `□`. -/
theorem evalS_box_chain {t : LBTerm} (ht : LBEvalS RNatS defaultFlags lenv t .box) :
    ∀ n, LBEvalS RNatS defaultFlags lenv (mkApps t (List.replicate n .box)) .box
  | 0 => ht
  | n + 1 => by
    rw [List.replicate_succ]
    exact evalS_box_chain (.box ht (.atom rfl)) n

/-- A prefix of a typed application is typed. -/
theorem appList_prefix_typed {X : Metalean.Expr ζ lps.length 0} :
    ∀ (zs : List (Metalean.Expr ζ lps.length 0)) {ys : List (Metalean.Expr ζ lps.length 0)}
      {T : Metalean.Expr ζ lps.length 0}, E[.nil] ⊢ X.appList (ys ++ zs) : T →
      ∃ T', E[.nil] ⊢ X.appList ys : T' := by
  intro zs
  induction zs using List.reverseRecOn with
  | nil => intro ys T h; exact ⟨T, by simpa using h⟩
  | append_singleton zs z ih =>
    intro ys T h
    rw [← List.append_assoc, Metalean.Expr.appList, List.foldl_append] at h
    obtain ⟨A, B, hl, -, -⟩ := h.app_inv
    exact ih hl

/-- An erasable head stays erasable under further typed applications. -/
theorem isErasable_appList_append (hE : EnvWF E) {X : Metalean.Expr ζ lps.length 0} :
    ∀ (zs : List (Metalean.Expr ζ lps.length 0)) {ys : List (Metalean.Expr ζ lps.length 0)}
      {T : Metalean.Expr ζ lps.length 0}, IsErasable E .nil (X.appList ys) →
      E[.nil] ⊢ X.appList (ys ++ zs) : T → IsErasable E .nil (X.appList (ys ++ zs)) := by
  intro zs
  induction zs using List.reverseRecOn with
  | nil => intro ys T he _; simpa using he
  | append_singleton zs z ih =>
    intro ys T he h
    rw [← List.append_assoc, Metalean.Expr.appList, List.foldl_append] at h ⊢
    obtain ⟨A, B, hl, -, -⟩ := h.app_inv
    exact IsErasable.app hE SrcDefeq.nil_ok (ih he hl) h

/-- **One η-step of a short special spine at an erasable argument**: the erasure of the
η-expansion of `c' bs` is `□` (then `c' bs` is erasable) or a λ□ λ whose body, with `□`
substituted, erases `c' (bs ++ [f])` (`ErasesM.instS`, `SimIota.etaSpine?_snoc`; the step of
`simM_casesLitSucc_eta` at an erasable argument in place of a literal). -/
theorem erasesM_eta_box_step (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P)
    (sr : SubjRedMA E B lps σ) {c' : Name} {us' : List Level} {bs : List Lean.Expr}
    {x : Name} {A b : Lean.Expr} {bi : BinderInfo} {s : LBTerm} {f : Lean.Expr}
    {alt₀ f₀ T : Metalean.Expr ζ lps.length 0}
    (heta : σ.etaSpine? c' us' bs = some (.lam x A b bi))
    (hse : ErasesM E B lps σ .nil List.nil (.lam x A b bi) s)
    (halt₀ : TrM E B lps .nil List.nil (mkAppN (.const c' us') bs.toArray) alt₀)
    (hf₀ : TrM E B lps .nil List.nil f f₀) (happ : E[.nil] ⊢ .app alt₀ f₀ : T)
    (hfE : ErasableS E B lps .nil List.nil f) (hval : SpecialSpine σ f → ShapeM σ f) :
    (s = .box ∧ ErasableS E B lps .nil List.nil (mkAppN (.const c' us') bs.toArray)) ∨
    ∃ b', s = .lambda (binderNameOf x) b' ∧
      ErasesM E B lps σ .nil List.nil (mkAppN (.const c' us') (bs ++ [f]).toArray)
        (csubst .box 0 b') := by
  have hok := SrcDefeq.nil_ok (E := E) (lps := lps)
  have hord := henv.metaOrderOK
  obtain ⟨X, Y, hl, hka, -⟩ := happ.app_inv
  have hevη : SrcEvalMA σ (SrcConv E B lps) (mkAppN (.const c' us') bs.toArray) (.lam x A b bi) :=
    .eta heta
  obtain ⟨tl, htl, hdl⟩ := sr halt₀ hl hevη
  rcases ErasesM.lam_inv hse with ⟨rfl, hbL⟩ | ⟨A', b', rfl, hA', hA't, hb'⟩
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
  have hsubst := ErasesM.instS henv hE hok hsub hval hb' htb'' hb₀T'' (.box hfE) hf₀
    (Defeq.defeqDF hAA htaA) rfl fun _ => rfl
  refine ⟨b', rfl, ?_⟩
  obtain ⟨ar, -, hlt, hshort, hsat⟩ := SimIota.etaSpine?_snoc f heta
  by_cases hlt' : bs.length + 1 < ar
  · exact .eta (hshort hlt') hsubst
  · rw [← hsat (by omega)]
    exact hsubst

/-- Definitional equality of heads lifts to applications. -/
theorem appList_congr (hE : EnvWF E) {X X' U : Metalean.Expr ζ lps.length 0}
    (hX : E[.nil] ⊢ X ≡ X' : U) :
    ∀ (ys : List (Metalean.Expr ζ lps.length 0)) {T : Metalean.Expr ζ lps.length 0},
      E[.nil] ⊢ X.appList ys : T → E[.nil] ⊢ X.appList ys ≡ X'.appList ys : T := by
  intro ys
  induction ys using List.reverseRecOn with
  | nil => intro T h; exact Defeq.retype hE SrcDefeq.nil_ok hX h
  | append_singleton zs z ih =>
    intro T h
    rw [Metalean.Expr.appList, List.foldl_append] at h ⊢
    rw [Metalean.Expr.appList, List.foldl_append]
    obtain ⟨A, B', hl, hz, -⟩ := h.app_inv
    exact DCong.defeq hE not_false (.app (.leaf (ih hl)) (.leaf hz)) SrcDefeq.nil_ok
      (DCong.CtxConv.refl SrcDefeq.nil_ok) h

/-- A translation of the head applied to one more argument, typed at the rest. -/
theorem trM_step (hE : EnvWF E) {X f : Lean.Expr} {X₀ f₀ T : Metalean.Expr ζ lps.length 0}
    {fs₀ : List (Metalean.Expr ζ lps.length 0)}
    (hX : TrM E B lps .nil List.nil X X₀) (hf : TrM E B lps .nil List.nil f f₀)
    (hT : E[.nil] ⊢ X₀.appList (f₀ :: fs₀) : T) :
    ∃ X₁, TrM E B lps .nil List.nil (.app X f) X₁ ∧ E[.nil] ⊢ X₁.appList fs₀ : T := by
  have hok := SrcDefeq.nil_ok (E := E) (lps := lps)
  obtain ⟨t', ht', hred⟩ := TrM.apps hX (.cons hf .nil)
  rw [SimIota.mkAppN_single] at ht'
  have hT' : E[.nil] ⊢ (Metalean.Expr.app X₀ f₀).appList fs₀ : T := hT
  obtain ⟨U, hU⟩ := appList_prefix_typed (X := X₀) fs₀ (ys := [f₀])
    (by simpa [Metalean.Expr.appList] using hT)
  have hd := WHRedS.defeq hE hok hred hU
  refine ⟨t', ht', (appList_congr hE (by simpa [Metalean.Expr.appList] using hd) fs₀ hT').right⟩

/-- An application is erasable when a prefix of it is (`isErasable_appList_append`). -/
theorem erasable_extend (hE : EnvWF E) {X : Lean.Expr} {fs : List Lean.Expr}
    {X₀ T : Metalean.Expr ζ lps.length 0} {fs₀ : List (Metalean.Expr ζ lps.length 0)} (k : Nat)
    (hX : TrM E B lps .nil List.nil X X₀) (hfs₀ : List.Forall₂ (TrM E B lps .nil List.nil) fs fs₀)
    (hT : E[.nil] ⊢ X₀.appList fs₀ : T)
    (hk : ErasableS E B lps .nil List.nil (mkAppN X (fs.take k).toArray)) :
    ErasableS E B lps .nil List.nil (mkAppN X fs.toArray) := by
  have hok := SrcDefeq.nil_ok (E := E) (lps := lps)
  have hfk := List.forall₂_take k hfs₀
  obtain ⟨tk, htk, hredk⟩ := TrM.apps hX hfk
  have hT2 := hT
  rw [← List.take_append_drop k fs₀] at hT2
  obtain ⟨Tk, hTk⟩ := appList_prefix_typed _ hT2
  have hdk := WHRedS.defeq hE hok hredk hTk
  obtain ⟨w, hw, Tw, hwT, hwA⟩ := hk
  have hwk := SimCases.trM_defeq hE hw htk hwT hdk.right
  have hEk : IsErasable E .nil (X₀.appList (fs₀.take k)) :=
    ⟨Tw, (Defeq.retype hE hok hdk.symm hwk.right).right, hwA⟩
  have hEall := isErasable_appList_append hE _ hEk hT2
  rw [List.take_append_drop] at hEall
  obtain ⟨T', hT', hA'⟩ := hEall
  obtain ⟨tA, htA, hredA⟩ := TrM.apps hX hfs₀
  have hd' := WHRedS.defeq hE hok hredA hT'
  exact ⟨tA, htA, T', hd'.right, hA'⟩

/-- **The fields of a reduced `casesOn` at a short special-spine alternative** (under `EtaTotal`):
from an erasure `s` of `c' bs`, either `c' (bs ++ fs)` is erasable and λ□ evaluates `s □ … □` to
`□`, or some erasure `s'` of `c' (bs ++ fs)` has every value of `s'` a value of `s □ … □`. The
η-steps (`erasesM_eta_box_step`) and the recursor-of-`Nat` steps (`ErasesM.natRec_inv`) consume
the fields while the spine is short; once it is saturated, `erasesM_boxes_sat_or` (or, at a
constructor, ill-typedness). -/
theorem shortDrive (H : MachineEnv E B lps σ lenv) (henv : ProgEnv P ζ E B) (hE : EnvWF E)
    (hsub : SubEnv σ.decls P) (sr : SubjRedMA E B lps σ) (hT : EtaTotal σ)
    {c' : Name} {us' : List Level} {ar : Nat} (har : specialArity σ c' = some ar) :
    ∀ (fs bs : List Lean.Expr) (s : LBTerm) (X₀ T : Metalean.Expr ζ lps.length 0)
      (fs₀ : List (Metalean.Expr ζ lps.length 0)),
      ErasesM E B lps σ .nil List.nil (mkAppN (.const c' us') bs.toArray) s →
      TrM E B lps .nil List.nil (mkAppN (.const c' us') bs.toArray) X₀ →
      List.Forall₂ (TrM E B lps .nil List.nil) fs fs₀ → E[.nil] ⊢ X₀.appList fs₀ : T →
      (∀ f ∈ fs, ErasableS E B lps .nil List.nil f ∧ (SpecialSpine σ f → ShapeM σ f)) →
      (ErasableS E B lps .nil List.nil (mkAppN (.const c' us') (bs ++ fs).toArray) ∧
        LBEvalS RNatS defaultFlags lenv (mkApps s (List.replicate fs.length .box)) .box) ∨
      ∃ s', ErasesM E B lps σ .nil List.nil (mkAppN (.const c' us') (bs ++ fs).toArray) s' ∧
        (∀ w, LBEvalS RNatS defaultFlags lenv s' w →
          LBEvalS RNatS defaultFlags lenv (mkApps s (List.replicate fs.length .box)) w) ∧
        (ErasesDepsM E B σ lenv s → ErasesDepsM E B σ lenv s')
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
    have hrec : ∀ s₁ : LBTerm, ErasesM E B lps σ .nil List.nil
          (mkAppN (.const c' us') (bs ++ [f]).toArray) s₁ →
        (∀ w, LBEvalS RNatS defaultFlags lenv (mkApps s₁ (List.replicate fs.length .box)) w →
          LBEvalS RNatS defaultFlags lenv (mkApps s (List.replicate (f :: fs).length .box)) w) →
        (ErasesDepsM E B σ lenv s → ErasesDepsM E B σ lenv s₁) →
        (ErasableS E B lps .nil List.nil (mkAppN (.const c' us') (bs ++ f :: fs).toArray) ∧
          LBEvalS RNatS defaultFlags lenv (mkApps s (List.replicate (f :: fs).length .box)) .box) ∨
        ∃ s', ErasesM E B lps σ .nil List.nil (mkAppN (.const c' us') (bs ++ f :: fs).toArray) s' ∧
          (∀ w, LBEvalS RNatS defaultFlags lenv s' w →
            LBEvalS RNatS defaultFlags lenv (mkApps s (List.replicate (f :: fs).length .box)) w) ∧
          (ErasesDepsM E B σ lenv s → ErasesDepsM E B σ lenv s') := by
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
      have hstepL : ErasesM E B lps σ .nil List.nil (.lam x A b bi) s →
          (ErasableS E B lps .nil List.nil (mkAppN (.const c' us') (bs ++ f :: fs).toArray) ∧
            LBEvalS RNatS defaultFlags lenv (mkApps s (List.replicate (f :: fs).length .box)) .box) ∨
          ∃ s', ErasesM E B lps σ .nil List.nil (mkAppN (.const c' us') (bs ++ f :: fs).toArray) s' ∧
            (∀ w, LBEvalS RNatS defaultFlags lenv s' w →
              LBEvalS RNatS defaultFlags lenv (mkApps s (List.replicate (f :: fs).length .box)) w) ∧
            (ErasesDepsM E B σ lenv s → ErasesDepsM E B σ lenv s') := by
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
            | lambda hdb => exact ErasesDepsM.csubst .box hdb
      by_cases hnr : ∃ rv, findDecl σ.decls c' = some (.recInfo rv) ∧ rv.all = [``Nat]
      · obtain ⟨rv, hcr, hall⟩ := hnr
        rcases ErasesM.natRec_inv H hcr hall heta hs (ErasesM.box hfE) with
          ⟨hsb, hb⟩ | hse | hext
        · exact .inl (hbox hb hsb)
        · exact hstepL hse
        · rw [← SrcDefeq.mkAppN_snoc] at hext
          exact hrec _ hext (fun w hw => hw) (fun hd => .app hd .box)
      · rcases ErasesM.eta_inv H (findFix_nil (ζ := ζ) (lps := lps)) heta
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
        exact ErasesDepsM.mkApps_iff.2 ⟨hd, fun a ha => by
          rw [List.eq_of_mem_replicate ha]; exact .box⟩
      · refine .inl ⟨?_, by rw [heq]; exact evalS_box_chain (.atom rfl) _⟩
        rw [← mkAppN_mkAppN']
        exact erasable_extend hE k hX (.cons hf₀ hfs₀') hTy (by rw [mkAppN_mkAppN']; exact hk)

end EraseProof.Machine
