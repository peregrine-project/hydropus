import CLAccept.LeanAccept
import CLAccept.Ind.Formers
import CLAccept.Ind.AppCongr
import EraseProof.Bridge.SatTyped
import EraseProof.Bridge.CasesWhred
import EraseProof.Bridge.Det
import CLAccept.Carve.Ind.Adequacy

/-!
# `TrM` against `TrX ∘ conv` at inductive-type heads

lean-to-lambdabox's `TrM` translates a spine headed by a constant bound to an inductive type
(`MBinding.ind`) by saturation (`TrM.special`, `SatTr.indSat`: the node `.ind η s ls ps is`
applied to the rest) or, when the spine is short, by Metalean's η-term (`SatTr.indEta`); con-leche's
side `TrX ∘ conv` reads the constant as its head (`indHead`, the η-term) applied to the translated
arguments. The two agree up to definitional equality, by β on the η-term (`SatTyped.indEta_defeq`)
and congruence; not syntactically, so `trM_trX` (equality on `CoreTerm`, which excludes
every inductive head, `Nat` included) does not cover them.

`trM_conv`: on `IndTerm` (the fragment `CoreTerm` with inductive-type heads allowed), every typed `TrM`
translation is definitionally equal, at its type, to the `TrX` translation of `conv e` under any
substitution pointwise definitionally equal to the one that reads `TrX`'s variables as `TrM`'s
(a `let`-bound variable as its value, `DRel`). `Adequate.ofInd`: the hypothesis `Adequate` from it.

The proof is by induction on `TrM`, each case inversion (`app_inv`, `lam_inv`,
`forallE_ty_inv`, `letE_inv`) followed by the congruence rule (`appDF`, `lamDF`, `forallEDF`;
`zeta` for `let`). Reference: lean4lean's `TrExprS` against the typed translation
(`L4 Typing/Basic.lean:19`); MetaRocq's `PCUICEtaExpand` for the η-expanded heads.
-/

namespace CLAccept

open Metalean (Sigs Env Ctx Head ConstKind Expr Defeq IsType TypeEq EnvWF Subst)

variable {ζ : Sigs}

/-! ## The fragment and the bindings -/

/-- The saturating bindings of an inductive block: a type former, a constructor, a recursor. -/
def SatHead : EraseProof.MBinding ζ → Prop
  | .ind .. | .ctor .. | .recr .. => True
  | _ => False

/-- Lean terms whose special heads are those of inductive blocks: no projection, free variable or
metavariable, and no constant bound to a quotient. -/
def IndTerm (B : EraseProof.Binds ζ) : Lean.Expr → Prop
  | .bvar _ | .sort _ | .lit _ => True
  | .const c _ => ∀ b, B c = some b → b.isSpecial = true → SatHead b
  | .app f a => IndTerm B f ∧ IndTerm B a
  | .lam _ t b _ | .forallE _ t b _ => IndTerm B t ∧ IndTerm B b
  | .letE _ t v b _ => IndTerm B t ∧ IndTerm B v ∧ IndTerm B b
  | .mdata _ e => IndTerm B e
  | _ => False

theorem coreTerm_indTerm {B : EraseProof.Binds ζ} : ∀ {e : Lean.Expr}, CoreTerm B e → IndTerm B e
  | .bvar _, _ | .sort _, _ | .lit _, _ => trivial
  | .const _ _, h => fun b hb hs => by
    rcases h b hb with h' | h'
    · rw [h'] at hs; cases hs
    · cases b <;> simp_all [bindInd0, SatHead]
  | .app _ _, h => ⟨coreTerm_indTerm h.1, coreTerm_indTerm h.2⟩
  | .lam _ _ _ _, h => ⟨coreTerm_indTerm h.1, coreTerm_indTerm h.2⟩
  | .forallE _ _ _ _, h => ⟨coreTerm_indTerm h.1, coreTerm_indTerm h.2⟩
  | .letE _ _ _ _ _, h => ⟨coreTerm_indTerm h.1, coreTerm_indTerm h.2.1, coreTerm_indTerm h.2.2⟩
  | .mdata _ e, h => coreTerm_indTerm (e := e) h
  | .fvar _, h | .mvar _, h | .proj _ _ _, h => h.elim

/-- A term of the inductive fragment has no projections (`TrX` is a function on such terms,
`TrX.det_np`). -/
theorem noProj_conv_of_indTerm {B : EraseProof.Binds ζ} :
    ∀ {e : Lean.Expr}, IndTerm B e → NoProj (CLB.conv e)
  | .bvar _, _ | .sort _, _ | .const _ _, _ => trivial
  | .lit (.natVal _), _ | .lit (.strVal _), _ => trivial
  | .app _ _, h => ⟨noProj_conv_of_indTerm h.1, noProj_conv_of_indTerm h.2⟩
  | .lam _ _ _ _, h => ⟨noProj_conv_of_indTerm h.1, noProj_conv_of_indTerm h.2⟩
  | .forallE _ _ _ _, h => ⟨noProj_conv_of_indTerm h.1, noProj_conv_of_indTerm h.2⟩
  | .letE _ _ _ _ _, h =>
    ⟨noProj_conv_of_indTerm h.1, noProj_conv_of_indTerm h.2.1, noProj_conv_of_indTerm h.2.2⟩
  | .mdata _ e, h => noProj_conv_of_indTerm (e := e) h
  | .fvar _, h | .mvar _, h | .proj _ _ _, h => h.elim

/-- The bindings agree on constants and literals (`BindsCorr`), and an inductive type
reads the η-term of its former. -/
structure BindsCorrI (E : Env ζ) (B : EraseProof.Binds ζ) (B' : CBinds ζ) : Prop
    extends BindsCorr B B' where
  ind : ∀ {c : Lean.Name} {ι : Metalean.IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts},
    B c = some (.ind η s) → ∃ I : Metalean.Inductive ζ ι, (E.get η).block = I ∧
      B'.const (ConLeche.Name.ofLeanName c) = some (indHead I η s)
  ctor : ∀ {c : Lean.Name} {ι : Metalean.IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts}
    {k : Fin (ι.nctors s)} {o : List Nat}, B c = some (.ctor η s k o) →
    ∃ (I : Metalean.Inductive ζ ι) (t₀ : Expr ζ ι.nlevels 0)
      (hok : Metalean.Frontend.ctorTerm I η s k (paramLs ι.nlevels) o = .ok t₀),
      (E.get η).block = I ∧ B'.const (ConLeche.Name.ofLeanName c) = some (ctorHead I η s k o hok)
  recr : ∀ {c : Lean.Name} {ι : Metalean.IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts}
    {orders : List (List (List Nat))}, B c = some (.recr η s orders) →
    ∃ (I : Metalean.Inductive ζ ι) (mo : (t : Fin ι.nsorts) → Fin (ι.nctors t) → List Nat),
      (E.get η).block = I ∧ (∀ t k, (orders[t.val]?.bind (·[k.val]?)) = some (mo t k)) ∧
      (EraseProof.LeanLargeElim I → ∃ (t₀ : Expr ζ (ι.nlevels + 1) 0)
        (hok : Metalean.Frontend.recrTerm I η s
          (fun i => paramLs (ι.nlevels + 1) i.succ) (paramLs (ι.nlevels + 1) 0) mo = .ok t₀),
        B'.const (ConLeche.Name.ofLeanName c) = some (recrHeadL I η s mo hok)) ∧
      (¬ EraseProof.LeanLargeElim I → ∃ (t₀ : Expr ζ ι.nlevels 0)
        (hok : Metalean.Frontend.recrTerm I η s (paramLs ι.nlevels) .zero mo = .ok t₀),
        B'.const (ConLeche.Name.ofLeanName c) = some (recrHead0 I η s mo hok))

/-! ## Spines -/

theorem indTerm_mkAppN {B : EraseProof.Binds ζ} :
    ∀ (as : List Lean.Expr) (f : Lean.Expr), IndTerm B (Lean.mkAppN f as.toArray) →
      IndTerm B f ∧ ∀ a ∈ as, IndTerm B a
  | [], f, h => ⟨by simpa [Lean.mkAppN] using h, fun _ h => nomatch h⟩
  | a :: as, f, h => by
    have he : Lean.mkAppN f (a :: as).toArray = Lean.mkAppN (.app f a) as.toArray := by
      simp [Lean.mkAppN]; rfl
    have h' : IndTerm B (Lean.mkAppN (.app f a) as.toArray) := he ▸ h
    obtain ⟨⟨hf, ha⟩, has⟩ := indTerm_mkAppN as (.app f a) h'
    exact ⟨hf, fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ha
      · exact has x hx⟩

/-! ## The saturated heads -/

theorem satTr_ind_det {E : Env ζ} {lps : List Lean.Name} {n : Nat} {ι : Metalean.IndSig}
    {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts} {us : List Lean.Level}
    {as : List (Expr ζ lps.length n)} {t₁ t₂ : Expr ζ lps.length n}
    (h₁ : EraseProof.SatTr E lps (.ind η s) us as t₁)
    (h₂ : EraseProof.SatTr E lps (.ind η s) us as t₂) (hK : ι.nparams + ι.nindices s ≤ as.length) :
    t₁ = t₂ := by
  cases h₁ with
  | indSat ps₁ is₁ rest₁ hl₁ =>
    generalize hA : List.ofFn ps₁ ++ List.ofFn is₁ ++ rest₁ = A at h₂
    cases h₂ with
    | indSat ps₂ is₂ rest₂ hl₂ =>
      obtain rfl : _ = _ := Option.some.inj (hl₁.symm.trans hl₂)
      have e := hA
      rw [List.append_assoc, List.append_assoc] at e
      obtain ⟨hp, e'⟩ := List.append_inj e (by simp)
      obtain ⟨hi, hr⟩ := List.append_inj e' (by simp)
      obtain rfl := List.ofFn_inj.mp hp
      obtain rfl := List.ofFn_inj.mp hi
      subst hr; rfl
    | indEta _ hlt => subst hA; simp at hlt
  | indEta _ hlt => omega

theorem satTr_ctor_det {E : Env ζ} {lps : List Lean.Name} {n : Nat} {ι : Metalean.IndSig}
    {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts} {k : Fin (ι.nctors s)} {o : List Nat}
    {us : List Lean.Level} {as : List (Expr ζ lps.length n)} {t₁ t₂ : Expr ζ lps.length n}
    (h₁ : EraseProof.SatTr E lps (.ctor η s k o) us as t₁)
    (h₂ : EraseProof.SatTr E lps (.ctor η s k o) us as t₂)
    (hK : ι.nparams + ((ι.ctors s k).nfields + (ι.ctors s k).nrecFields) ≤ as.length) :
    t₁ = t₂ := by
  cases h₁ with
  | ctorSat ps₁ fs₁ rest₁ fds₁ recFds₁ hl₁ hfl₁ _ hord₁ =>
    generalize hA : List.ofFn ps₁ ++ fs₁ ++ rest₁ = A at h₂
    cases h₂ with
    | ctorSat ps₂ fs₂ rest₂ fds₂ recFds₂ hl₂ hfl₂ _ hord₂ =>
      obtain rfl : _ = _ := Option.some.inj (hl₁.symm.trans hl₂)
      have e := hA
      rw [List.append_assoc, List.append_assoc] at e
      obtain ⟨hp, e'⟩ := List.append_inj e (by simp)
      obtain ⟨rfl, rfl⟩ := List.append_inj e' (by rw [hfl₁, hfl₂])
      obtain rfl := List.ofFn_inj.mp hp
      have hfa : Fin.append fds₁ recFds₁ = Fin.append fds₂ recFds₂ := by
        funext q
        obtain ⟨j₁, a₁, ho₁, hf₁, he₁⟩ := hord₁ q
        obtain ⟨j₂, a₂, ho₂, hf₂, he₂⟩ := hord₂ q
        rw [ho₁] at ho₂; cases ho₂
        rw [hf₁] at hf₂; cases hf₂
        rw [he₁, he₂]
      have hf : fds₁ = fds₂ := by
        funext q; have := congrFun hfa (Fin.castAdd _ q); simpa using this
      have hr : recFds₁ = recFds₂ := by
        funext q; have := congrFun hfa (Fin.natAdd _ q); simpa using this
      subst hf hr; rfl
    | ctorEta _ hlt _ => subst hA; simp at hlt; omega
  | ctorEta _ hlt _ => omega

theorem satTr_recr_det {E : Env ζ} {lps : List Lean.Name} {n : Nat} {ι : Metalean.IndSig}
    {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts} {orders : List (List (List Nat))}
    {us : List Lean.Level} {as : List (Expr ζ lps.length n)} {t₁ t₂ : Expr ζ lps.length n}
    (h₁ : EraseProof.SatTr E lps (.recr η s orders) us as t₁)
    (h₂ : EraseProof.SatTr E lps (.recr η s orders) us as t₂) (hK : ι.recrEnd s ≤ as.length) :
    t₁ = t₂ := by
  cases h₁ with
  | recrSat mo₁ A₁ rest₁ mins₁ hrl₁ hl₁ hmo₁ hw₁ =>
    generalize hA : List.ofFn A₁ ++ rest₁ = A at h₂
    cases h₂ with
    | recrSat mo₂ A₂ rest₂ mins₂ hrl₂ hl₂ hmo₂ hw₂ =>
      obtain ⟨rfl, rfl⟩ := EraseProof.TrDet.RecrLevels.det hrl₁ hrl₂
      obtain rfl : _ = _ := Option.some.inj (hl₁.symm.trans hl₂)
      obtain ⟨hp, rfl⟩ := List.append_inj hA (by simp)
      obtain rfl := List.ofFn_inj.mp hp
      have hmo : mo₁ = mo₂ := by
        funext t k; exact Option.some.inj ((hmo₁ t k).symm.trans (hmo₂ t k))
      subst hmo
      have hmins : mins₁ = mins₂ := by
        funext t k; exact Except.ok.inj ((hw₁ t k).symm.trans (hw₂ t k))
      subst hmins; rfl
    | recrEta _ _ _ _ hlt _ => subst hA; simp at hlt
  | recrEta _ _ _ _ hlt _ => omega

theorem trLevels_cons {lps : List Lean.Name} {u : Lean.Level} {us : List Lean.Level} {k : Nat}
    {l : Metalean.Level lps.length} {ls : Fin k → Metalean.Level lps.length}
    (hu : EraseProof.TrLevel lps u = some l) (h : EraseProof.TrLevels lps us k = some ls) :
    EraseProof.TrLevels lps (u :: us) (k + 1) = some (Fin.cons l ls) := by
  unfold EraseProof.TrLevels at h ⊢
  cases hm : us.mapM (EraseProof.TrLevel lps) with
  | none => rw [hm] at h; cases h
  | some L =>
    rw [hm] at h
    by_cases hk : L.length = k
    · simp only [Option.bind_eq_bind, Option.bind_some, dite_eq_left hk, Option.some.injEq] at h
      subst h
      simp only [List.mapM_cons, hu, hm, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
        List.length_cons, hk, dite_true, Option.some.injEq]
      funext i
      cases i using Fin.cases <;> rfl
    · simp only [Option.bind_eq_bind, Option.bind_some, dite_eq_right hk] at h; cases h

/-- The arguments of a spine, translated. -/
theorem spine_args {E : Env ζ} {B : EraseProof.Binds ζ} {B' : CBinds ζ} {lps : List Lean.Name}
    {n m : Nat} {Γ : Ctx ζ lps.length 0 n} {σ : Subst ζ lps.length m n} {as : List Lean.Expr}
    {as' : List (Expr ζ lps.length n)} (hlen : as.length = as'.length)
    (has : ∀ a ∈ as, IndTerm B a)
    (ih : ∀ (i : Nat) a a', as[i]? = some a → as'[i]? = some a' → IndTerm B a →
      ∃ x, TrX B' (leanLv lps) 0 m (CLB.conv a) x ∧ ConvTo E Γ a' x σ) :
    ∃ xs : List (Expr ζ lps.length m), xs.length = as.length ∧
      ∀ (i : Nat) a x, as[i]? = some a → xs[i]? = some x →
        TrX B' (leanLv lps) 0 m (CLB.conv a) x ∧ ∀ a', as'[i]? = some a' → ConvTo E Γ a' x σ := by
  apply exists_list (P := fun i a x => TrX B' (leanLv lps) 0 m (CLB.conv a) x ∧
      ∀ a', as'[i]? = some a' → ConvTo E Γ a' x σ) as
  intro i a ha
  obtain ⟨a', ha'⟩ : ∃ a', as'[i]? = some a' := by
    have := (List.getElem?_eq_some_iff.mp ha).1
    exact ⟨as'[i], List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨x, hx, hconv⟩ := ih i a a' ha ha' (has a (List.mem_of_getElem? ha))
  exact ⟨x, hx, fun a'' ha'' => by rw [ha'] at ha''; cases ha''; exact hconv⟩

/-- The spine of a head term over translated arguments, against the spine over the `TrM`
arguments. -/
theorem spine_conv {E : Env ζ} {B' : CBinds ζ} {lps : List Lean.Name} {n m : Nat}
    {Γ : Ctx ζ lps.length 0 n} {σ : Subst ζ lps.length m n} {as : List Lean.Expr}
    {as' : List (Expr ζ lps.length n)} (hlen : as.length = as'.length)
    {xs : List (Expr ζ lps.length m)} (hxl : xs.length = as.length)
    (hxs : ∀ (i : Nat) a x, as[i]? = some a → xs[i]? = some x →
      TrX B' (leanLv lps) 0 m (CLB.conv a) x ∧ ∀ a', as'[i]? = some a' → ConvTo E Γ a' x σ)
    (Y : Expr ζ lps.length 0) {σ' : Subst ζ lps.length m n} (hΓ : E[Γ] ⊢ ok)
    (hσ : SubstConv E Γ σ σ') {T : Expr ζ lps.length n}
    (hT : E[Γ] ⊢ (Y.wkClosed.appList xs).subst σ' : T) :
    E[Γ] ⊢ Y.wkClosed.appList (xs.map (·.subst σ')) ≡ Y.wkClosed.appList as' : T := by
  rw [EraseProof.CasesWhred.subst_appList, Expr.wkClosed_subst] at hT
  exact appList_congr_args (xs.map (·.subst σ')) as' (by simp [hxl, hlen])
    (fun i a₁ a₂ h₁ h₂ A hA => by
      simp only [List.getElem?_map, Option.map_eq_some_iff] at h₁
      obtain ⟨x, hx, rfl⟩ := h₁
      obtain ⟨a, ha⟩ : ∃ a, as[i]? = some a := by
        have := (List.getElem?_eq_some_iff.mp hx).1
        exact ⟨as[i], List.getElem?_eq_getElem (by omega)⟩
      exact ((hxs i a x ha hx).2 a₂ h₂ σ' hΓ hσ A hA).symm) hT

/-- The translated spine of a head. -/
theorem spine_tr {B' : CBinds ζ} {lps : List Lean.Name} {m : Nat} {c : Lean.Name}
    {us : List Lean.Level} {as : List Lean.Expr} {xs : List (Expr ζ lps.length m)}
    (hxl : xs.length = as.length)
    (hxs : ∀ (i : Nat) a x, as[i]? = some a → xs[i]? = some x →
      TrX B' (leanLv lps) 0 m (CLB.conv a) x ∧ True)
    {Y : Expr ζ lps.length m} (hhd : TrX B' (leanLv lps) 0 m (CLB.conv (.const c us)) Y) :
    TrX B' (leanLv lps) 0 m (CLB.conv (Lean.mkAppN (.const c us) as.toArray)) (Y.appList xs) := by
  rw [conv_mkAppN, ← List.foldl_map]
  exact TrX.appList (as.map CLB.conv) xs (by simp [hxl]) (fun i a x ha hx => by
    simp only [List.getElem?_map, Option.map_eq_some_iff] at ha
    obtain ⟨a₀, ha₀, rfl⟩ := ha
    exact (hxs i a₀ x ha₀ hx).1) hhd

/-- The head of a spine: its `TrX` translation is a closed term `Y`, and the `TrM` translation of
the spine is definitionally equal to `Y` applied to the `TrM` arguments. -/
theorem head_conv {E : Env ζ} (hE : EnvWF E) {B : EraseProof.Binds ζ} {B' : CBinds ζ}
    (hB : BindsCorrI E B B') {lps : List Lean.Name} {n : Nat} {c : Lean.Name}
    {us : List Lean.Level} {as' : List (Expr ζ lps.length n)} {b : EraseProof.MBinding ζ}
    {t : Expr ζ lps.length n} (hBc : B c = some b) (hb : SatHead b)
    (hsat : EraseProof.SatTr E lps b us as' t) :
    ∃ Y : Expr ζ lps.length 0, (∀ m, TrX B' (leanLv lps) 0 m (CLB.conv (.const c us)) Y.wkClosed) ∧
      ∀ {Γ : Ctx ζ lps.length 0 n} {T : Expr ζ lps.length n}, E[Γ] ⊢ ok →
        E[Γ] ⊢ Y.wkClosed.appList as' : T → E[Γ] ⊢ t ≡ Y.wkClosed.appList as' : T := by
  cases b with
  | const => exact hb.elim
  | quot => exact hb.elim
  | @ind ι η s =>
    obtain ⟨ls, hls⟩ : ∃ ls, EraseProof.TrLevels lps us _ = some ls := by
      cases hsat with
      | indSat _ _ _ hl => exact ⟨_, hl⟩
      | indEta hl _ => exact ⟨_, hl⟩
    obtain ⟨I, hI, hBc'⟩ := hB.ind hBc
    subst hI
    refine ⟨Metalean.Frontend.indTerm (E.get η).block η s ls, fun m =>
      TrX.const (h := indHead (E.get η).block η s) (Nat.zero_le _) hBc'
        (trLevels_trLs hls), fun hΓ hT => ?_⟩
    by_cases hK : ι.nparams + ι.nindices s ≤ as'.length
    · obtain ⟨t'', hsat'', hred⟩ := EraseProof.indEta_sat (E := E) hls as' hK
      obtain rfl := satTr_ind_det hsat hsat'' hK
      exact (Metalean.WHRedS.defeq hE hΓ hred hT).symm
    · cases hsat with
      | indSat ps is rest _ => simp at hK
      | indEta hl _ => rw [Option.some.inj (hl.symm.trans hls)]; exact hT
  | @ctor ι η s k o =>
    obtain ⟨I, t₀, hok, hI, hBc'⟩ := hB.ctor hBc
    subst hI
    obtain ⟨ls, hls⟩ : ∃ ls, EraseProof.TrLevels lps us _ = some ls := by
      cases hsat with
      | ctorSat _ _ _ _ _ hl => exact ⟨_, hl⟩
      | ctorEta hl _ _ => exact ⟨_, hl⟩
    have hct := ctorTerm_ok_all hok ls
    refine ⟨t₀{ls}, fun m => ?_, fun hΓ hT => ?_⟩
    · have := TrX.const (B := B') (d := 0) (n := m) (h := ctorHead (E.get η).block η s k o hok)
        (Nat.zero_le _) hBc' (trLevels_trLs hls)
      have e : (ctorHead (E.get η).block η s k o hok).term ls = t₀{ls} := ctorTermD_eq hok ls
      rw [e] at this; exact this
    by_cases hK : ι.nparams + ((ι.ctors s k).nfields + (ι.ctors s k).nrecFields) ≤ as'.length
    · obtain ⟨t'', hsat'', hred⟩ := EraseProof.ctorEta_sat (E := E) hls hct as' hK
      obtain rfl := satTr_ctor_det hsat hsat'' hK
      exact (Metalean.WHRedS.defeq hE hΓ hred hT).symm
    · cases hsat with
      | ctorSat ps fs rest _ _ _ hfl => simp at hK; omega
      | ctorEta hl _ hct' =>
        rw [Option.some.inj (hl.symm.trans hls), hct] at hct'
        cases hct'; exact hT
  | @recr ι η s orders =>
    obtain ⟨I, mo, hI, hmo, hL, h0⟩ := hB.recr hBc
    subst hI
    -- the levels: those of the motive and of the block
    obtain ⟨l, us', ls, hrl, hls⟩ : ∃ l us' ls, EraseProof.RecrLevels (E.get η).block lps us l us' ∧
        EraseProof.TrLevels lps us' _ = some ls := by
      cases hsat with
      | recrSat _ _ _ _ hrl hl _ _ => exact ⟨_, _, _, hrl, hl⟩
      | recrEta _ hrl hl _ _ _ => exact ⟨_, _, _, hrl, hl⟩
    -- the η-term at these levels, and the head's term
    obtain ⟨t₀, hrt, hhd⟩ : ∃ t₀, Metalean.Frontend.recrTerm (E.get η).block η s ls l mo = .ok t₀ ∧
        ∀ m, TrX B' (leanLv lps) 0 m (CLB.conv (.const c us)) t₀.wkClosed := by
      rcases hrl with ⟨hlarge, u, rfl, hu⟩ | ⟨hsmall, rfl, rfl⟩
      · obtain ⟨t₁, hok, hBc'⟩ := hL hlarge
        let lsF : Fin (ι.nlevels + 1) → Metalean.Level lps.length := Fin.cons l ls
        have hls' : EraseProof.TrLevels lps (u :: us') (ι.nlevels + 1) = some lsF :=
          trLevels_cons hu hls
        refine ⟨t₁{lsF}, ?_, fun m => ?_⟩
        · have := EraseProof.recrTerm_instL _ η s _ _ mo lsF hok
          exact this
        · have := TrX.const (B := B') (d := 0) (n := m) (h := recrHeadL (E.get η).block η s mo hok)
            (Nat.zero_le _) hBc' (trLevels_trLs hls')
          have e : (recrHeadL (E.get η).block η s mo hok).term lsF = t₁{lsF} := recrTermL_eq hok lsF
          rw [e] at this; exact this
      · obtain ⟨t₁, hok, hBc'⟩ := h0 hsmall
        refine ⟨t₁{ls}, ?_, fun m => ?_⟩
        · have := EraseProof.recrTerm_instL _ η s _ _ mo ls hok
          rw [paramLs_instV] at this
          exact this
        · have := TrX.const (B := B') (d := 0) (n := m) (h := recrHead0 (E.get η).block η s mo hok)
            (Nat.zero_le _) hBc' (trLevels_trLs hls)
          have e : (recrHead0 (E.get η).block η s mo hok).term ls = t₁{ls} := recrTerm0_eq hok ls
          rw [e] at this; exact this
    refine ⟨t₀, hhd, fun hΓ hT => ?_⟩
    by_cases hK : ι.recrEnd s ≤ as'.length
    · obtain ⟨t'', hsat'', hred⟩ := EraseProof.recrEta_sat (E := E) hrl hls hmo hrt as' hK
      obtain rfl := satTr_recr_det hsat hsat'' hK
      exact (Metalean.WHRedS.defeq hE hΓ hred hT).symm
    · cases hsat with
      | recrSat _ A rest _ _ _ _ _ => simp at hK
      | recrEta mo' hrl' hl' hmo' _ hrt' =>
        obtain ⟨rfl, rfl⟩ := EraseProof.TrDet.RecrLevels.det hrl hrl'
        rw [Option.some.inj (hl'.symm.trans hls)] at hrt'
        have : mo' = mo := by
          funext t k; exact Option.some.inj ((hmo' t k).symm.trans (hmo t k))
        subst this
        rw [hrt] at hrt'; cases hrt'; exact hT

/-- **One spine headed by a saturating head of an inductive block.** -/
theorem special_conv {E : Env ζ} (hE : EnvWF E) {B : EraseProof.Binds ζ} {B' : CBinds ζ}
    (hB : BindsCorrI E B B') {lps : List Lean.Name} {n : Nat} {Γ : Ctx ζ lps.length 0 n}
    {c : Lean.Name} {us : List Lean.Level} {as : List Lean.Expr}
    {as' : List (Expr ζ lps.length n)} {b : EraseProof.MBinding ζ} {t : Expr ζ lps.length n}
    {m : Nat} {σ : Subst ζ lps.length m n}
    (hBc : B c = some b) (hsp : b.isSpecial = true) (hlen : as.length = as'.length)
    (hsat : EraseProof.SatTr E lps b us as' t)
    (ih : ∀ (i : Nat) a a', as[i]? = some a → as'[i]? = some a' → IndTerm B a →
      ∃ x, TrX B' (leanLv lps) 0 m (CLB.conv a) x ∧ ConvTo E Γ a' x σ)
    (hc : IndTerm B (Lean.mkAppN (.const c us) as.toArray)) :
    ∃ x, TrX B' (leanLv lps) 0 m (CLB.conv (Lean.mkAppN (.const c us) as.toArray)) x ∧
      ConvTo E Γ t x σ := by
  obtain ⟨hhead, has⟩ := indTerm_mkAppN as _ hc
  obtain ⟨xs, hxl, hxs⟩ := spine_args hlen has ih
  obtain ⟨Y, hY, hYt⟩ := head_conv hE hB hBc (hhead b hBc hsp) hsat
  refine ⟨Y.wkClosed.appList xs, spine_tr hxl (fun i a x ha hx => ⟨(hxs i a x ha hx).1, trivial⟩)
    (hY m), fun σ' hΓ hσ T hT => ?_⟩
  have hcong := spine_conv hlen hxl hxs Y hΓ hσ hT
  have hsub : (Y.wkClosed.appList xs).subst σ' = Y.wkClosed.appList (xs.map (·.subst σ')) := by
    rw [EraseProof.CasesWhred.subst_appList, Expr.wkClosed_subst]
  rw [hsub]
  exact (hYt hΓ hcong.right).trans hcong.symm

/-! ## The translation -/

/-- **`TrM` against `TrX ∘ conv` at inductive-type heads**, up to definitional equality. -/
theorem trM_conv {E : Env ζ} (hE : EnvWF E) {B : EraseProof.Binds ζ} {B' : CBinds ζ}
    (hB : BindsCorrI E B B') {lps : List Lean.Name} {n : Nat} {Γ : Ctx ζ lps.length 0 n}
    {Δ : EraseProof.MLCtx ζ lps.length n} {e : Lean.Expr} {t : Expr ζ lps.length n}
    (h : EraseProof.TrM E B lps Γ Δ e t) :
    ∀ {m : Nat} {σ : Subst ζ lps.length m n}, DRel Δ σ → IndTerm B e →
      ∃ x, TrX B' (leanLv lps) 0 m (CLB.conv e) x ∧ ConvTo E Γ t x σ := by
  induction h with
  | bvar hf =>
    intro m σ hΔ _
    rw [hΔ.findB] at hf
    split at hf
    · rename_i hi
      rw [Option.some.injEq] at hf
      refine ⟨_, .bvar (by omega), fun σ' hΓ hσ T hT => ?_⟩
      subst hf
      simp only [Expr.subst] at hT ⊢
      obtain ⟨A, hA⟩ := hσ ⟨_, _⟩
      exact (Defeq.uniqTy hE hΓ hA.right hT).conv hA
    · cases hf
  | fvar hf => intro m σ hΔ _; rw [hΔ.findF] at hf; cases hf
  | sort hl =>
    intro m σ hΔ _
    exact ⟨_, .sort (Nat.zero_le _) (trLevel_trL hl), fun _ _ _ T hT => hT⟩
  | const hBc hls =>
    intro m σ hΔ _
    refine ⟨_, TrX.const (h := constHead _) (Nat.zero_le _) (hB.const hBc) (trLevels_trLs hls),
      fun σ' _ _ T hT => ?_⟩
    rw [Expr.wkClosed_subst] at hT ⊢
    simp only [constHead, Expr.wkClosed_const] at hT ⊢
    exact hT
  | special hBc hsp hlen _ hsat ih =>
    intro m σ hΔ hc
    exact special_conv hE hB hBc hsp hlen hsat (fun i a a' h₁ h₂ hc' => ih i a a' h₁ h₂ hΔ hc') hc
  | app _ _ _ ihf iha =>
    intro m σ hΔ hc
    obtain ⟨xf, hxf, hcf⟩ := ihf hΔ hc.1
    obtain ⟨xa, hxa, hca⟩ := iha hΔ hc.2
    refine ⟨_, .app hxf hxa, fun σ' hΓ hσ T hT => ?_⟩
    simp only [Expr.subst] at hT ⊢
    obtain ⟨A, B₀, hf, ha, hTB⟩ := hT.app_inv
    have hf' := hcf σ' hΓ hσ _ hf
    have ha' := hca σ' hΓ hσ _ ha
    obtain ⟨⟨_, hA⟩, ⟨_, hB₀⟩⟩ := hf.regular.choose_spec.forallE_inv
    have happ := Defeq.appDF hA hB₀ hf' ha' (hB₀.inst_congr ha')
    exact (hTB.trans (TypeEq.ofDefEq (hB₀.inst_congr ha').symm)).symm.conv happ
  | lam _ _ ihA ihb =>
    intro m σ hΔ hc
    obtain ⟨xA, hxA, hcA⟩ := ihA hΔ hc.1
    obtain ⟨xb, hxb, hcb⟩ := ihb (.lam hΔ) hc.2
    refine ⟨_, .lam hxA hxb, fun σ' hΓ hσ T hT => ?_⟩
    simp only [Expr.subst] at hT ⊢
    obtain ⟨B₀, -, hb, hTB⟩ := hT.lam_inv
    obtain ⟨_, hpi'⟩ := hTB.right
    obtain ⟨⟨u, hxA'⟩, -⟩ := hpi'.forallE_inv
    have hA := hcA σ' hΓ hσ _ hxA'
    have hΓA : E[_] ⊢ ok := hΓ.snoc ⟨u, hA.left⟩
    have hb₁ := hcb σ'.lift hΓA (hσ.lift hΓA) _ (Defeq.snocConv hA.symm hb)
    obtain ⟨v, hB₀⟩ := hb₁.regular
    have hlam := Defeq.lamDF hA hB₀ (Defeq.snocConv hA hB₀) hb₁ (Defeq.snocConv hA hb₁)
    have hpi : E[_] ⊢ Expr.forallE _ B₀ ≡ .forallE _ B₀ : _ :=
      Defeq.forallEDF hA hB₀ (Defeq.snocConv hA hB₀)
    exact (hTB.trans (TypeEq.ofDefEq hpi).symm).symm.conv hlam
  | forallE _ _ ihA ihb =>
    intro m σ hΔ hc
    obtain ⟨xA, hxA, hcA⟩ := ihA hΔ hc.1
    obtain ⟨xb, hxb, hcb⟩ := ihb (.lam hΔ) hc.2
    refine ⟨_, .forallE hxA hxb, fun σ' hΓ hσ T hT => ?_⟩
    simp only [Expr.subst] at hT ⊢
    obtain ⟨l₁, l₂, hxA', hxb', hTs⟩ := hT.forallE_ty_inv
    have hA := hcA σ' hΓ hσ _ hxA'
    have hΓA : E[_] ⊢ ok := hΓ.snoc ⟨l₁, hA.left⟩
    have hb₁ := hcb σ'.lift hΓA (hσ.lift hΓA) _ (Defeq.snocConv hA.symm hxb')
    exact hTs.symm.conv (Defeq.forallEDF hA hb₁ (Defeq.snocConv hA hb₁))
  | letE _ _ _ ihT ihv ihb =>
    intro m σ hΔ hc
    obtain ⟨xT, hxT, hcT⟩ := ihT hΔ hc.1
    obtain ⟨xv, hxv, hcv⟩ := ihv hΔ hc.2.1
    obtain ⟨xb, hxb, hcb⟩ := ihb (.letE _ hΔ) hc.2.2
    refine ⟨_, .letE hxT hxv hxb, fun σ' hΓ hσ T hT => ?_⟩
    have hsub : (Expr.letE xT xv (xb.inst xv).wk).subst σ' =
        .letE (xT.subst σ') (xv.subst σ') (xb.subst (σ'.extend (xv.subst σ'))).wk := by
      simp only [Expr.subst]
      rw [Expr.wk_subst_lift, Expr.inst_subst, Expr.inst_subst_lift]
    rw [hsub] at hT ⊢
    obtain ⟨r, ⟨u, hxT'⟩, hxv', hb', hTr⟩ := hT.letE_inv
    rw [Expr.inst_wk] at hb'
    have hT₁ := hcT σ' hΓ hσ _ hxT'
    have hv₁ := (TypeEq.ofDefEq hT₁).symm.conv (hcv σ' hΓ hσ _ hxv')
    have hb₁ := hcb (σ'.extend (xv.subst σ')) hΓ (hσ.extend hv₁) _ hb'
    obtain ⟨w, hr⟩ := hb'.regular
    have hzL := Defeq.zeta hT₁.left hv₁.left hr (by rw [Expr.inst_wk]; exact hb₁.left)
    have hzR := Defeq.zeta hxT' hxv' hr (by rw [Expr.inst_wk]; exact hb')
    rw [Expr.inst_wk] at hzL hzR
    exact hTr.symm.conv ((hzL.trans hb₁).trans hzR.symm)
  | mdata _ ih => intro m σ hΔ hc; exact ih hΔ hc
  | lit hN hz hs =>
    intro m σ hΔ _
    refine ⟨_, TrX.lit (h := natLitHead _ _) (Nat.zero_le _) (hB.lit _ hN hz hs),
      fun σ' _ _ T hT => ?_⟩
    rw [Expr.wkClosed_subst] at hT ⊢
    simp only [natLitHead, natLitM_wkClosed] at hT ⊢
    exact hT
  | projStruct => intro m σ hΔ hc; exact hc.elim
  | projProof => intro m σ hΔ hc; exact hc.elim

/-- **`TrM` against `TrX ∘ conv` at inductive-type heads**, for closed terms: the `TrX`
translation exists, and at each of its types the `TrM` translation is definitionally equal
to it. -/
theorem trM_trX_ind {E : Env ζ} (hE : EnvWF E) {B : EraseProof.Binds ζ} {B' : CBinds ζ}
    (hB : BindsCorrI E B B') {lps : List Lean.Name} {e : Lean.Expr} {t : Expr ζ lps.length 0}
    (h : EraseProof.TrM E B lps Ctx.nil List.nil e t) (hc : IndTerm B e) :
    ∃ x, TrX B' (leanLv lps) 0 0 (CLB.conv e) x ∧ ∀ T, E[.nil] ⊢ x : T → E[.nil] ⊢ t ≡ x : T := by
  obtain ⟨x, hx, hconv⟩ := trM_conv hE hB h .nil hc
  refine ⟨x, hx, fun T hT => ?_⟩
  have := hconv Subst.id .nil (fun i => Fin.elim0 i) T (by rwa [Expr.subst_id])
  rwa [Expr.subst_id] at this

/-- **`Adequate` at inductive-type heads.** -/
theorem Adequate.ofInd {E : Env ζ} (hE : EnvWF E) {B : EraseProof.Binds ζ} {B' : CBinds ζ}
    (hB : BindsCorrI E B B') {v : Lean.DefinitionVal} (hct : IndTerm B v.type)
    (hcv : IndTerm B v.value) {t e : Expr ζ v.levelParams.length 0}
    (htM : EraseProof.TrM E B v.levelParams Ctx.nil List.nil v.type t)
    (heM : EraseProof.TrM E B v.levelParams Ctx.nil List.nil v.value e) :
    Adequate E B B' v := by
  obtain ⟨t', ht', hct'⟩ := trM_trX_ind hE hB htM hct
  obtain ⟨e', he', hce'⟩ := trM_trX_ind hE hB heM hcv
  exact ⟨t, e, t', e', htM, heM, ht', he', fun u hu => hct' _ hu, fun T hT => hce' T hT,
    .noProj (noProj_conv_of_indTerm hct), .noProj (noProj_conv_of_indTerm hcv)⟩

end CLAccept
