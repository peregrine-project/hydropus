import CLAccept.Accept
import EraseProof.Spec
import EraseProof.Bridge.CasesWhred
import CLB.Statement
import CLAccept.Carve.LeanTr

/-!
# `TrM` (Lean terms) against `TrX` (con-leche terms) on the core fragment

lean-to-lambdabox's translation `TrM` reads Lean's terms; con-leche reads `CLB.conv` of them
(names, binder information and metadata dropped). On the *core fragment* (`CoreTerm`: no `let`,
no projection, no free variable, and constants bound to Metalean constants rather than to
saturating inductive heads) the two translations give the same Metalean term (`trM_trX`), at the
level context `leanLv lps` of the Lean level-parameter list, whose size is `lps.length`.
-/

namespace CLAccept

open Metalean (Sigs Env Ctx Head ConstKind Expr Defeq IsType)

/-! ## Names and levels -/

theorem trLevel_trL {lps : List Lean.Name} :
    ∀ {u : Lean.Level} {l : Metalean.Level lps.length}, EraseProof.TrLevel lps u = some l →
      TrL (leanLv lps) (CLB.convLevel u) = some l
  | .zero, l, h => by simp [EraseProof.TrLevel] at h; subst h; rfl
  | .succ u, l, h => by
    simp only [EraseProof.TrLevel, Option.map_eq_some_iff] at h
    obtain ⟨l', hl', rfl⟩ := h
    show (TrL (leanLv lps) (CLB.convLevel u)).map _ = _
    rw [trLevel_trL hl']; rfl
  | .max a b, l, h => by
    simp only [EraseProof.TrLevel, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨la, ha, lb, hb, rfl⟩ := h
    show (do pure (Metalean.Level.max (← TrL (leanLv lps) (CLB.convLevel a))
      (← TrL (leanLv lps) (CLB.convLevel b)))) = _
    rw [trLevel_trL ha, trLevel_trL hb]; rfl
  | .imax a b, l, h => by
    simp only [EraseProof.TrLevel, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨la, ha, lb, hb, rfl⟩ := h
    show (do pure (Metalean.Level.imax (← TrL (leanLv lps) (CLB.convLevel a))
      (← TrL (leanLv lps) (CLB.convLevel b)))) = _
    rw [trLevel_trL ha, trLevel_trL hb]; rfl
  | .param n, l, h => by
    simp only [EraseProof.TrLevel, Option.map_eq_some_iff] at h
    obtain ⟨p, hp, rfl⟩ := h
    have hv := finIdxOf?_map_val ofLeanName_injective lps n
    rw [hp] at hv
    cases hq : (lps.map ConLeche.Name.ofLeanName).finIdxOf? (ConLeche.Name.ofLeanName n) with
    | none => rw [hq] at hv; cases hv
    | some q =>
      rw [hq] at hv
      simp only [Option.map_some, Option.some.injEq] at hv
      show ((leanLv lps).idx (ConLeche.Name.ofLeanName n)).map _ = _
      simp only [leanLv, hq, Option.map_some]
      congr 2; exact Fin.ext hv
  | .mvar _, l, h => by simp [EraseProof.TrLevel] at h

theorem trLevels_trLs {lps : List Lean.Name} {us : List Lean.Level} {k : Nat}
    {ls : Fin k → Metalean.Level lps.length} (h : EraseProof.TrLevels lps us k = some ls) :
    TrLs (leanLv lps) (us.map CLB.convLevel) k = some ls := by
  have hm : ∀ {us : List Lean.Level} {L : List (Metalean.Level lps.length)},
      us.mapM (EraseProof.TrLevel lps) = some L →
      (us.map CLB.convLevel).mapM (TrL (leanLv lps)) = some L := by
    intro us
    induction us with
    | nil => intro L h; simp at h; subst h; rfl
    | cons u us ih =>
      intro L h
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq] at h
      obtain ⟨l, hl, L', hL', rfl⟩ := h
      rw [List.map_cons, List.mapM_cons, trLevel_trL hl, ih hL']; rfl
  simp only [EraseProof.TrLevels, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨L, hL, hL'⟩ := h
  simp only [TrLs, Option.bind_eq_bind, hm hL]
  exact hL'

/-! ## The core fragment -/

/-- A binding to an inductive type former without parameters and indices (`Nat`, `Bool`): its
saturated node is the bare `.ind` node, applied to the spine's arguments, the same term on both
sides. -/
def bindInd0 {ζ : Sigs} : EraseProof.MBinding ζ → Bool
  | .ind (ι := ι) _ s => ι.nparams == 0 && ι.nindices s == 0
  | _ => false

/-- Lean terms on which `TrM` and `TrX ∘ conv` agree: no projection, free variable or
metavariable, and no constant that `B` binds to a saturating head other than an inductive type
former without parameters and indices (`bindInd0`). -/
def CoreTerm {ζ : Sigs} (B : EraseProof.Binds ζ) : Lean.Expr → Prop
  | .bvar _ | .sort _ | .lit _ => True
  | .const c _ => ∀ b, B c = some b → b.isSpecial = false ∨ bindInd0 b = true
  | .app f a => CoreTerm B f ∧ CoreTerm B a
  | .lam _ t b _ | .forallE _ t b _ => CoreTerm B t ∧ CoreTerm B b
  | .letE _ t v b _ => CoreTerm B t ∧ CoreTerm B v ∧ CoreTerm B b
  | .mdata _ e => CoreTerm B e
  | _ => False

/-- A term of the core fragment has no projections (the full-grade premise `WPT`
holds of every translation of it). -/
theorem noProj_conv_of_coreTerm {ζ : Sigs} {B : EraseProof.Binds ζ} :
    ∀ {e : Lean.Expr}, CoreTerm B e → NoProj (CLB.conv e)
  | .bvar _, _ | .sort _, _ | .const _ _, _ => trivial
  | .lit (.natVal _), _ | .lit (.strVal _), _ => trivial
  | .app _ _, h => ⟨noProj_conv_of_coreTerm h.1, noProj_conv_of_coreTerm h.2⟩
  | .lam _ _ _ _, h => ⟨noProj_conv_of_coreTerm h.1, noProj_conv_of_coreTerm h.2⟩
  | .forallE _ _ _ _, h => ⟨noProj_conv_of_coreTerm h.1, noProj_conv_of_coreTerm h.2⟩
  | .letE _ _ _ _ _, h =>
    ⟨noProj_conv_of_coreTerm h.1, noProj_conv_of_coreTerm h.2.1, noProj_conv_of_coreTerm h.2.2⟩
  | .mdata _ e, h => noProj_conv_of_coreTerm (e := e) h
  | .fvar _, h | .mvar _, h | .proj _ _ _, h => h.elim

theorem coreTerm_mkAppN_fn {ζ : Sigs} {B : EraseProof.Binds ζ} :
    ∀ (as : List Lean.Expr) (f : Lean.Expr), CoreTerm B (Lean.mkAppN f as.toArray) → CoreTerm B f
  | [], f, h => by simpa [Lean.mkAppN] using h
  | a :: as, f, h => by
    have he : Lean.mkAppN f (a :: as).toArray = Lean.mkAppN (.app f a) as.toArray := by
      simp [Lean.mkAppN]; rfl
    have h' : CoreTerm B (Lean.mkAppN (.app f a) as.toArray) := he ▸ h
    exact (coreTerm_mkAppN_fn as (.app f a) h').1

theorem coreTerm_mkAppN {ζ : Sigs} {B : EraseProof.Binds ζ} :
    ∀ (as : List Lean.Expr) (f : Lean.Expr), CoreTerm B (Lean.mkAppN f as.toArray) →
      CoreTerm B f ∧ ∀ a ∈ as, CoreTerm B a
  | [], f, h => ⟨by simpa [Lean.mkAppN] using h, fun _ h => nomatch h⟩
  | a :: as, f, h => by
    have he : Lean.mkAppN f (a :: as).toArray = Lean.mkAppN (.app f a) as.toArray := by
      simp [Lean.mkAppN]; rfl
    have h' : CoreTerm B (Lean.mkAppN (.app f a) as.toArray) := he ▸ h
    obtain ⟨⟨hf, ha⟩, has⟩ := coreTerm_mkAppN as (.app f a) h'
    exact ⟨hf, fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ha
      · exact has x hx⟩

theorem conv_mkAppN : ∀ (as : List Lean.Expr) (f : Lean.Expr),
    CLB.conv (Lean.mkAppN f as.toArray) = as.foldl (fun g a => .app g (CLB.conv a)) (CLB.conv f)
  | [], f => by simp [Lean.mkAppN]
  | a :: as, f => by
    have he : Lean.mkAppN f (a :: as).toArray = Lean.mkAppN (.app f a) as.toArray := by
      simp [Lean.mkAppN]; rfl
    rw [he, conv_mkAppN as (.app f a)]
    rfl

/-- The locals of `n` λ/Π binders and nothing else. -/
def lamCtx {ζ : Sigs} {ℓ : Nat} : (n : Nat) → EraseProof.MLCtx ζ ℓ n
  | 0 => []
  | n + 1 => (lamCtx n).pushLam none

theorem denote_wk {ζ : Sigs} {ℓ n : Nat} (d : EraseProof.MLDecl ζ ℓ n) :
    d.wk.denote = d.denote.wk := by
  cases d with
  | vlam v =>
    simp only [EraseProof.MLDecl.wk, EraseProof.MLDecl.denote, Expr.wk, Expr.wkFrom_var]
    rw [ite_eq_left v.isLt]
  | vlet e => rfl
  | vfix e => rfl

theorem findB_map_wk {ζ : Sigs} {ℓ n : Nat} :
    ∀ (Δ : EraseProof.MLCtx ζ ℓ n) (i : Nat),
      EraseProof.MLCtx.findB (Δ.map fun (y, d) => (y, d.wk)) i =
        (EraseProof.MLCtx.findB Δ i).map Expr.wk
  | [], _ => rfl
  | (none, d) :: Δ, 0 => by
    simp only [List.map_cons, EraseProof.MLCtx.findB, Option.map_some, denote_wk]
  | (none, _) :: Δ, i + 1 => findB_map_wk Δ i
  | (some _, _) :: Δ, i => findB_map_wk Δ i

theorem findF_map_wk {ζ : Sigs} {ℓ n : Nat} (x : Lean.FVarId) :
    ∀ (Δ : EraseProof.MLCtx ζ ℓ n),
      EraseProof.MLCtx.findF (Δ.map fun (y, d) => (y, d.wk)) x =
        (EraseProof.MLCtx.findF Δ x).map Expr.wk
  | [] => rfl
  | (none, _) :: Δ => findF_map_wk x Δ
  | (some y, d) :: Δ => by
    simp only [List.map_cons, EraseProof.MLCtx.findF]
    split
    · simp [denote_wk]
    · exact findF_map_wk x Δ

theorem findB_lamCtx {ζ : Sigs} {ℓ : Nat} :
    ∀ (n i : Nat), EraseProof.MLCtx.findB (lamCtx (ζ := ζ) (ℓ := ℓ) n) i =
      if h : i < n then some (.var ⟨n - 1 - i, by omega⟩) else none
  | 0, i => rfl
  | n + 1, 0 => by
    simp only [lamCtx, EraseProof.MLCtx.pushLam, EraseProof.MLCtx.findB,
      EraseProof.MLDecl.denote]
    rw [dite_eq_left (Nat.succ_pos n)]; rfl
  | n + 1, i + 1 => by
    simp only [lamCtx, EraseProof.MLCtx.pushLam, EraseProof.MLCtx.findB]
    rw [findB_map_wk, findB_lamCtx n i]
    by_cases h : i < n
    · rw [dite_eq_left h, dite_eq_left (by omega)]
      simp only [Option.map_some, Expr.wk, Expr.wkFrom_var]
      rw [ite_eq_left (show n - 1 - i < n by omega)]
      congr 2; apply Fin.ext; simp; omega
    · rw [dite_eq_right h, dite_eq_right (by omega)]; rfl

theorem findF_lamCtx {ζ : Sigs} {ℓ : Nat} :
    ∀ (n : Nat) (x : Lean.FVarId), EraseProof.MLCtx.findF (lamCtx (ζ := ζ) (ℓ := ℓ) n) x = none
  | 0, _ => rfl
  | n + 1, x => by
    simp only [lamCtx, EraseProof.MLCtx.pushLam, EraseProof.MLCtx.findF]
    rw [findF_map_wk, findF_lamCtx n x]; rfl

/-! ## The bindings -/

theorem natLitM_rename {ζ : Sigs} {ℓ : Nat} (η : Head ζ (.inductive EraseProof.natSig)) :
    ∀ (k : Nat) {m m' : Nat} (ρ : Metalean.Ren m m'),
      (EraseProof.natLitM (ℓ := ℓ) (n := m) η k).rename ρ = EraseProof.natLitM η k
  | 0, _, _, _ => by
    show Expr.ctor _ _ _ _ _ _ _ = _
    simp only [EraseProof.natLitM]
    congr 1 <;> funext i <;> exact Fin.elim0 i
  | k + 1, _, _, ρ => by
    show Expr.ctor _ _ _ _ _ _ _ = _
    simp only [EraseProof.natLitM]
    congr 1
    · funext i; exact Fin.elim0 i
    · funext i; exact Fin.elim0 i
    · funext i
      have : i = 0 := Subsingleton.elim _ _
      subst this
      exact natLitM_rename η k ρ

theorem natLitM_wkClosed {ζ : Sigs} {ℓ : Nat} (η : Head ζ (.inductive EraseProof.natSig))
    (k n : Nat) :
    (EraseProof.natLitM (ℓ := ℓ) (n := 0) η k).wkClosed (n := n) = EraseProof.natLitM η k :=
  Expr.wkClosed_of_rename (f := fun _ => EraseProof.natLitM η k)
    (fun ρ => natLitM_rename η k ρ) n

theorem natLitM_instL {ζ : Sigs} {ℓ ℓ' : Nat} (η : Head ζ (.inductive EraseProof.natSig))
    (σ : Metalean.Param ℓ → Metalean.Level ℓ') :
    ∀ (k : Nat) {m : Nat}, (EraseProof.natLitM (ℓ := ℓ) (n := m) η k){σ} = EraseProof.natLitM η k
  | 0, _ => by
    show Expr.ctor _ _ _ _ _ _ _ = _
    simp only [EraseProof.natLitM]
    congr 1 <;> funext i <;> exact Fin.elim0 i
  | k + 1, _ => by
    show Expr.ctor _ _ _ _ _ _ _ = _
    simp only [EraseProof.natLitM]
    congr 1
    · funext i; exact Fin.elim0 i
    · funext i; exact Fin.elim0 i
    · funext i; exact Fin.elim0 i
    · funext i
      have : i = 0 := Subsingleton.elim _ _
      subst this
      exact natLitM_instL η σ k

/-- The literal `k` read as Metalean's unary numeral. -/
def natLitHead {ζ : Sigs} (η : Head ζ (.inductive EraseProof.natSig)) (k : Nat) : LitHead ζ where
  term := EraseProof.natLitM η k
  term_inst σ := natLitM_instL η σ k

/-- The two bindings agree on the core fragment: a name bound to a Metalean constant reads, after
`ofLeanName`, that constant's head, and `Nat` literals read the unary numerals of the `Nat` that
`B` names. -/
structure BindsCorr {ζ : Sigs} (B : EraseProof.Binds ζ) (B' : CBinds ζ) : Prop where
  const : ∀ {c : Lean.Name} {kind : ConstKind} {nl : Nat} {η : Head ζ (.const kind nl)},
    B c = some (.const η) → B'.const (ConLeche.Name.ofLeanName c) = some (constHead η)
  lit : ∀ {ηNat : Head ζ (.inductive EraseProof.natSig)} {o₀ o₁ : List Nat} (k : Nat),
    B ``Nat = some (.ind ηNat 0) → B ``Nat.zero = some (.ctor ηNat 0 0 o₀) →
    B ``Nat.succ = some (.ctor ηNat 0 1 o₁) → B'.lit (.natVal k) = some (natLitHead ηNat k)
  /-- An inductive type former without parameters and indices reads its bare
  node. -/
  ind0 : ∀ {c : Lean.Name} {ι : Metalean.IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts},
    B c = some (.ind η s) → (hp : ι.nparams = 0) → (hi : ι.nindices s = 0) →
    B'.const (ConLeche.Name.ofLeanName c) = some (indHead0 η s hp hi)

/-- The locals of λ/Π binders and `let`s, with the substitution that reads `TrX`'s variables (one
per binder, a `let` included) as `TrM`'s terms (a `let`-bound variable as its value: `TrM`
inlines it). -/
inductive DRel {ζ : Sigs} {ℓ : Nat} : {m n : Nat} → EraseProof.MLCtx ζ ℓ n →
    Metalean.Subst ζ ℓ m n → Prop
  | nil : DRel ([] : EraseProof.MLCtx ζ ℓ 0) Metalean.Subst.id
  | lam {m n : Nat} {Δ : EraseProof.MLCtx ζ ℓ n} {σ : Metalean.Subst ζ ℓ m n} :
      DRel Δ σ → DRel (Δ.pushLam none) σ.lift
  | letE {m n : Nat} {Δ : EraseProof.MLCtx ζ ℓ n} {σ : Metalean.Subst ζ ℓ m n} (v : Expr ζ ℓ n) :
      DRel Δ σ → DRel ((none, .vlet v) :: Δ) (σ.extend v)

theorem DRel.findB {ζ : Sigs} {ℓ : Nat} {m n : Nat} {Δ : EraseProof.MLCtx ζ ℓ n}
    {σ : Metalean.Subst ζ ℓ m n} (h : DRel Δ σ) :
    ∀ i, EraseProof.MLCtx.findB Δ i = if hi : i < m then some (σ ⟨m - 1 - i, by omega⟩) else none := by
  induction h with
  | nil => intro i; rfl
  | @lam m n Δ σ _ ih =>
    intro i
    cases i with
    | zero =>
      simp only [EraseProof.MLCtx.pushLam, EraseProof.MLCtx.findB, EraseProof.MLDecl.denote]
      rw [dite_eq_left (Nat.succ_pos m)]
      have : (⟨m + 1 - 1 - 0, by omega⟩ : Fin (m + 1)) = Fin.last m := Fin.ext (by simp)
      rw [this, Metalean.Subst.lift_last]
    | succ i =>
      simp only [EraseProof.MLCtx.pushLam, EraseProof.MLCtx.findB]
      rw [findB_map_wk, ih i]
      by_cases hi : i < m
      · rw [dite_eq_left hi, dite_eq_left (by omega), Option.map_some]
        have : (⟨m + 1 - 1 - (i + 1), by omega⟩ : Fin (m + 1)) =
            (⟨m - 1 - i, by omega⟩ : Fin m).castSucc := Fin.ext (by simp; omega)
        rw [this, Metalean.Subst.lift_castSucc]
      · rw [dite_eq_right hi, dite_eq_right (by omega)]; rfl
  | @letE m n Δ σ v _ ih =>
    intro i
    cases i with
    | zero =>
      simp only [EraseProof.MLCtx.findB, EraseProof.MLDecl.denote]
      rw [dite_eq_left (Nat.succ_pos m)]
      have : (⟨m + 1 - 1 - 0, by omega⟩ : Fin (m + 1)) = Fin.last m := Fin.ext (by simp)
      rw [this, Metalean.Subst.extend_last]
    | succ i =>
      simp only [EraseProof.MLCtx.findB]
      rw [ih i]
      by_cases hi : i < m
      · rw [dite_eq_left hi, dite_eq_left (by omega)]
        have : (⟨m + 1 - 1 - (i + 1), by omega⟩ : Fin (m + 1)) =
            (⟨m - 1 - i, by omega⟩ : Fin m).castSucc := Fin.ext (by simp; omega)
        rw [this, Metalean.Subst.extend_castSucc]
      · rw [dite_eq_right hi, dite_eq_right (by omega)]

theorem DRel.findF {ζ : Sigs} {ℓ : Nat} {m n : Nat} {Δ : EraseProof.MLCtx ζ ℓ n}
    {σ : Metalean.Subst ζ ℓ m n} (h : DRel Δ σ) (x : Lean.FVarId) :
    EraseProof.MLCtx.findF Δ x = none := by
  induction h with
  | nil => rfl
  | lam _ ih =>
    simp only [EraseProof.MLCtx.pushLam, EraseProof.MLCtx.findF]
    rw [findF_map_wk, ih]; rfl
  | letE _ _ ih => exact ih

/-- The spine of an inductive type former without parameters and indices: `TrM`'s saturated
node applied to the arguments is the substitution instance of `TrX`'s head applied to theirs. -/
theorem special_ind0 {ζ : Sigs} {E : Env ζ} {B : EraseProof.Binds ζ} {B' : CBinds ζ}
    (hB : BindsCorr B B') {lps : List Lean.Name} {n m : Nat} {σ : Metalean.Subst ζ lps.length m n}
    {c : Lean.Name} {us : List Lean.Level} {as : List Lean.Expr}
    {as' : List (Expr ζ lps.length n)} {b : EraseProof.MBinding ζ} {t : Expr ζ lps.length n}
    (hBc : B c = some b) (h0 : bindInd0 b = true) (hlen : as.length = as'.length)
    (hsat : EraseProof.SatTr E lps b us as' t)
    (ih : ∀ (i : Nat) a a', as[i]? = some a → as'[i]? = some a' →
      ∃ x, TrX B' (leanLv lps) 0 m (CLB.conv a) x ∧ a' = x.subst σ) :
    ∃ x, TrX B' (leanLv lps) 0 m (CLB.conv (Lean.mkAppN (.const c us) as.toArray)) x ∧
      t = x.subst σ := by
  cases b with
  | ind η s =>
    simp only [bindInd0, Bool.and_eq_true, beq_iff_eq] at h0
    obtain ⟨hp, hi⟩ := h0
    cases hsat with
    | indSat ps is rest hls =>
      have hps : List.ofFn ps = [] := List.eq_nil_of_length_eq_zero (by simp [hp])
      have his : List.ofFn is = [] := List.eq_nil_of_length_eq_zero (by simp [hi])
      rw [hps, his, List.nil_append, List.nil_append] at hlen ih
      obtain ⟨xs, hxl, hxs, rfl⟩ := collect_witnesses _ _ hlen ih
      rename_i ls
      refine ⟨((indHead0 η s hp hi).term ls).wkClosed.appList xs, ?_, ?_⟩
      · rw [conv_mkAppN, ← List.foldl_map]
        exact TrX.appList _ xs (by simp [hxl]) (fun i a x ha hx => by
            rw [List.getElem?_map, Option.map_eq_some_iff] at ha
            obtain ⟨a₀, ha₀, rfl⟩ := ha
            exact hxs i a₀ x ha₀ hx)
          (TrX.const (Nat.zero_le _) (hB.ind0 hBc hp hi) (trLevels_trLs hls))
      · rw [EraseProof.CasesWhred.subst_appList, Expr.wkClosed_subst]
        simp only [indHead0, indNode0_wkClosed]
        congr 1
        simp only [indNode0]
        congr 1 <;> funext i <;> exact absurd i.isLt (by omega)
    | indEta hls hlt => rw [hp, hi] at hlt; exact absurd hlt (Nat.not_lt_zero _)
  | _ => simp [bindInd0] at h0

/-- **`TrM` is `TrX ∘ conv` on the core fragment**, up to the substitution of the `let`-bound
locals that `TrM` inlines. -/
theorem trM_trX_subst {ζ : Sigs} {E : Env ζ} {B : EraseProof.Binds ζ} {B' : CBinds ζ}
    (hB : BindsCorr B B') {lps : List Lean.Name} {n : Nat} {Γ : Ctx ζ lps.length 0 n}
    {Δ : EraseProof.MLCtx ζ lps.length n} {e : Lean.Expr} {t : Expr ζ lps.length n}
    (h : EraseProof.TrM E B lps Γ Δ e t) :
    ∀ {m : Nat} {σ : Metalean.Subst ζ lps.length m n}, DRel Δ σ → CoreTerm B e →
      ∃ x, TrX B' (leanLv lps) 0 m (CLB.conv e) x ∧ t = x.subst σ := by
  induction h with
  | bvar hf =>
    intro m σ hΔ _
    rw [hΔ.findB] at hf
    split at hf
    · rename_i hi
      rw [Option.some.injEq] at hf
      exact ⟨_, .bvar (by omega), by simp only [Expr.subst]; exact hf.symm⟩
    · cases hf
  | fvar hf => intro m σ hΔ _; rw [hΔ.findF] at hf; cases hf
  | sort hl => intro m σ hΔ _; exact ⟨_, .sort (Nat.zero_le _) (trLevel_trL hl), rfl⟩
  | const hBc hls =>
    intro m σ hΔ _
    refine ⟨_, TrX.const (h := constHead _) (Nat.zero_le _) (hB.const hBc) (trLevels_trLs hls), ?_⟩
    rw [Expr.wkClosed_subst]; simp [constHead]
  | special hBc hsp hlen _ hsat ih =>
    intro m σ hΔ hc
    obtain ⟨hhead, has⟩ := coreTerm_mkAppN _ _ hc
    rcases hhead _ hBc with h | h
    · rw [h] at hsp; cases hsp
    · exact special_ind0 hB hBc h hlen hsat fun i a a' h₁ h₂ =>
        ih i a a' h₁ h₂ hΔ (has a (List.mem_of_getElem? h₁))
  | app _ _ _ ihf iha =>
    intro m σ hΔ hc
    obtain ⟨xf, hxf, rfl⟩ := ihf hΔ hc.1
    obtain ⟨xa, hxa, rfl⟩ := iha hΔ hc.2
    exact ⟨_, .app hxf hxa, rfl⟩
  | lam _ _ ihA ihb =>
    intro m σ hΔ hc
    obtain ⟨xA, hxA, rfl⟩ := ihA hΔ hc.1
    obtain ⟨xb, hxb, rfl⟩ := ihb (.lam hΔ) hc.2
    exact ⟨_, .lam hxA hxb, rfl⟩
  | forallE _ _ ihA ihb =>
    intro m σ hΔ hc
    obtain ⟨xA, hxA, rfl⟩ := ihA hΔ hc.1
    obtain ⟨xb, hxb, rfl⟩ := ihb (.lam hΔ) hc.2
    exact ⟨_, .forallE hxA hxb, rfl⟩
  | letE _ _ _ ihT ihv ihb =>
    intro m σ hΔ hc
    obtain ⟨xT, hxT, rfl⟩ := ihT hΔ hc.1
    obtain ⟨xv, hxv, rfl⟩ := ihv hΔ hc.2.1
    obtain ⟨xb, hxb, rfl⟩ := ihb (.letE _ hΔ) hc.2.2
    refine ⟨_, .letE hxT hxv hxb, ?_⟩
    simp only [Expr.subst]
    rw [Expr.wk_subst_lift, Expr.inst_subst, Expr.inst_subst_lift]
  | mdata _ ih => intro m σ hΔ hc; exact ih hΔ hc
  | lit hN hz hs =>
    intro m σ hΔ _
    refine ⟨_, TrX.lit (h := natLitHead _ _) (Nat.zero_le _) (hB.lit _ hN hz hs), ?_⟩
    rw [Expr.wkClosed_subst]; simp only [natLitHead, natLitM_wkClosed]
  | projStruct => intro m σ hΔ hc; exact hc.elim
  | projProof => intro m σ hΔ hc; exact hc.elim

/-- **`TrM` is `TrX ∘ conv` on the core fragment**, for closed terms. -/
theorem trM_trX {ζ : Sigs} {E : Env ζ} {B : EraseProof.Binds ζ} {B' : CBinds ζ}
    (hB : BindsCorr B B') {lps : List Lean.Name} {e : Lean.Expr} {t : Expr ζ lps.length 0}
    (h : EraseProof.TrM E B lps Ctx.nil List.nil e t) (hc : CoreTerm B e) :
    TrX B' (leanLv lps) 0 0 (CLB.conv e) t := by
  obtain ⟨x, hx, rfl⟩ := trM_trX_subst hB h .nil hc
  rwa [Expr.subst_id]

end CLAccept
