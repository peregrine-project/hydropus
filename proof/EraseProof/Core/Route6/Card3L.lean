import EraseProof.Core.Route6.Card3M
import EraseProof.Oracle.InferRecr
import EraseProof.Source.Defeq
import EraseProof.Bridge.Lookup
import EraseProof.Bridge.Apps

/-!
# Telescope lemmas toward the Lean-side discharge of `Route6Inh`

`Route6Inh` (`Card3R.lean`) asks for inhabitants of the ordinary fields of a block's constructors in
Metalean's form. The Lean declarations give the constructor's type only through the typing of the
constructor's wrapper (`Frontend.ctorTerm`, a `λ` over the parameters and the fields in Lean's
order) at the translated Lean type (`ConstTyped`). Two generic steps of that link:
`pi_tele_congr` (conversion under a `Π`-telescope, from `TypeEq.forallE_cod`) and
`lam_tele_typeEq` (the type of a `λ` over a telescope converts to the `Π` over the same telescope
of its body's type, from `Defeq.lam_inv`), and `pi_tele_inj` (`TypeEq.forallE_inj` along a
telescope, with the binderwise relation `TeleTypeEq` and its entrywise form `TeleTypeEq.entry`),
and `trM_peelForalls` (a Lean type with
`k` leading `Π`s translates to a `Π` over `k` translated binders). Composed at a constructor
(`ctorTerm_eq_lam`, `ctor_type_teleTypeEq`, and from the program's typing of the constant
`ctor_type_teleTypeEq_of_lookup`): the translated binders of its Lean type convert binderwise to
Metalean's parameters followed by its fields in Lean's order. The rest of the link
(the entries of `Ctx.permute?`, Metalean's ordinary field at its Lean position, through
`SatTyped.permuteAux?_entry` and `rename?_subst`, and the substitution of the parameters and
earlier fields) is not done in this file. Counterpart: PCUIC's `inversion_Lambda` (`MR P/PCUICInversion.v`), iterated over
a context.
-/

open Metalean (EnvWF Defeq TypeEq Head)

namespace Middle.Feat.BrecOn

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ}

/-- **Conversion under a `Π`-telescope**: types convertible in `Γ ++ Δ` give convertible
`Π`-types over `Δ` in `Γ` (`TypeEq.forallE_cod` binder by binder). -/
theorem pi_tele_congr {ℓ n : Nat} {Γ : Metalean.Ctx ζ ℓ 0 n} :
    ∀ {m : Nat} (Δ : Metalean.Ctx ζ ℓ n m) {B₁ B₂ : Metalean.Expr ζ ℓ m},
      E[Γ ++ Δ] ⊢ ok → E[Γ ++ Δ] ⊢ B₁ ≡ B₂ typ →
        E[Γ] ⊢ Metalean.Ctx.pi B₁ Δ ≡ Metalean.Ctx.pi B₂ Δ typ
  | _, .nil, _, _, _, h => h
  | _, .snoc Δ t, _, _, hok, h => by
    cases hok with
    | snoc hok' ht' =>
      obtain ⟨u, ht⟩ := ht'
      exact pi_tele_congr Δ hok' (TypeEq.forallE_cod ht h)

/-- **The type of a `λ` over a telescope** converts to the `Π` over the telescope of its body's
type (`Defeq.lam_inv` binder by binder, `pi_tele_congr`). -/
theorem lam_tele_typeEq {ℓ n : Nat} {Γ : Metalean.Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) :
    ∀ {m : Nat} (Δ : Metalean.Ctx ζ ℓ n m) (b : Metalean.Expr ζ ℓ m) {A : Metalean.Expr ζ ℓ n},
      E[Γ] ⊢ Metalean.Ctx.lam b Δ : A →
        ∃ B, E[Γ ++ Δ] ⊢ b : B ∧ E[Γ] ⊢ A ≡ Metalean.Ctx.pi B Δ typ
  | _, .nil, b, A, h => by
    obtain ⟨l, hl⟩ := h.regular
    exact ⟨A, h, TypeEq.ofDefEq hl⟩
  | _, .snoc Δ t, b, A, h => by
    obtain ⟨B', hB', hAB'⟩ := lam_tele_typeEq hΓ Δ (.lam t b) h
    obtain ⟨hok, -⟩ := lam_tele_inv hΓ Δ (.lam t b) h
    obtain ⟨t', -, hb, hte⟩ := Metalean.Defeq.lam_inv hB'
    exact ⟨t', hb, hAB'.trans (pi_tele_congr Δ hok hte)⟩

/-- **Binderwise conversion of two telescopes over `Γ`**: each binder of `Δ` converts to the
binder of `Δ'` at the same position, in `Γ` extended by the binders of `Δ` before it. -/
inductive TeleTypeEq (E : Metalean.Env ζ) {ℓ n : Nat} (Γ : Metalean.Ctx ζ ℓ 0 n) :
    {m : Nat} → Metalean.Ctx ζ ℓ n m → Metalean.Ctx ζ ℓ n m → Prop
  | nil : TeleTypeEq E Γ .nil .nil
  | snoc {m : Nat} {Δ Δ' : Metalean.Ctx ζ ℓ n m} {t t' : Metalean.Expr ζ ℓ m} :
      TeleTypeEq E Γ Δ Δ' → E[Γ ++ Δ] ⊢ t ≡ t' typ → TeleTypeEq E Γ (Δ.snoc t) (Δ'.snoc t')

/-- **`TeleTypeEq` entrywise** (in the form of `Ctx.entry`, as `permuteAux?_entry` states the
entries of a permuted telescope): the entries at position `p` convert in `Γ` extended by a
telescope `Δp` of the binders before `p`. -/
theorem TeleTypeEq.entry {ℓ n : Nat} {Γ : Metalean.Ctx ζ ℓ 0 n} :
    ∀ {m : Nat} {Δ Δ' : Metalean.Ctx ζ ℓ n m}, TeleTypeEq E Γ Δ Δ' →
      ∀ {p : Nat} (hn : n ≤ p) (hp : p < m),
        ∃ Δp : Metalean.Ctx ζ ℓ n p, E[Γ ++ Δp] ⊢ Δ.entry hn hp ≡ Δ'.entry hn hp typ
  | _, _, _, .nil, p, hn, hp => absurd hp (by omega)
  | _, _, _, .snoc (m := m₀) (Δ := Δ) (Δ' := Δ') (t := t) (t' := t') hΔ ht, p, hn, hp => by
    by_cases hpm : p = m₀
    · subst hpm
      exact ⟨Δ, by simpa only [Metalean.Ctx.entry_snoc_self] using ht⟩
    · obtain ⟨Δp, h⟩ := TeleTypeEq.entry hΔ hn (by omega : p < m₀)
      refine ⟨Δp, ?_⟩
      rw [Metalean.Ctx.entry_snoc_of_lt _ _ _ _ (by omega),
        Metalean.Ctx.entry_snoc_of_lt _ _ _ _ (by omega)]
      exact h

/-- **Injectivity of `Π` along a telescope** (`TypeEq.forallE_inj` binder by binder): convertible
`Π`-types over telescopes of the same length have binderwise convertible telescopes and
convertible bodies. -/
theorem pi_tele_inj (hE : EnvWF E) {ℓ n : Nat} {Γ : Metalean.Ctx ζ ℓ 0 n} :
    ∀ {m : Nat} (Δ Δ' : Metalean.Ctx ζ ℓ n m) {B B' : Metalean.Expr ζ ℓ m},
      E[Γ ++ Δ] ⊢ ok → E[Γ] ⊢ Metalean.Ctx.pi B Δ ≡ Metalean.Ctx.pi B' Δ' typ →
        TeleTypeEq E Γ Δ Δ' ∧ E[Γ ++ Δ] ⊢ B ≡ B' typ
  | _, .nil, Δ', _, _, _, h => by
    obtain rfl : Δ' = .nil := ctx_zero_nil Δ'
    exact ⟨.nil, h⟩
  | _, .snoc Δ t, Δ', _, _, hok, h => by
    cases Δ' with
    | nil =>
      have := tele_le Δ
      omega
    | snoc Δ' t' =>
      cases hok with
      | snoc hok' _ =>
        obtain ⟨hΔ, hB⟩ := pi_tele_inj hE Δ Δ' hok' h
        obtain ⟨h1, h2, -⟩ := TypeEq.forallE_inj hE hok' hB
        exact ⟨.snoc hΔ h1, h2⟩

/-- **The translation of a Lean type with `k` leading `Π`s is a `Π` over a telescope of `k`
translated binders** (`SrcDefeq.trM_forallE_inv` binder by binder, outer binder first): the body
under the `Π`s (`peelForalls`) translates in `Γ` extended by the telescope. -/
theorem trM_peelForalls {B : EraseProof.Binds ζ} {lps : List Lean.Name} :
    ∀ (k : Nat) {n : Nat} {Γ : Metalean.Ctx ζ lps.length 0 n}
      {Δ : EraseProof.MLCtx ζ lps.length n} {e body : Lean.Expr}
      {T : Metalean.Expr ζ lps.length n},
      EraseProof.peelForalls k e = some body → EraseProof.TrM E B lps Γ Δ e T →
      ∃ (m : Nat) (Θ : Metalean.Ctx ζ lps.length n m) (C : Metalean.Expr ζ lps.length m)
        (Δ' : EraseProof.MLCtx ζ lps.length m),
        m = n + k ∧ T = Metalean.Ctx.pi C Θ ∧ EraseProof.TrM E B lps (Γ ++ Θ) Δ' body C
  | 0, n, Γ, Δ, e, body, T, hp, he => by
    rw [EraseProof.OracleInfer.peelForalls_zero] at hp
    cases hp
    exact ⟨n, .nil, T, Δ, rfl, rfl, he⟩
  | k + 1, n, Γ, Δ, e, body, T, hp, he => by
    obtain ⟨x, A, b, bi, rfl, hp'⟩ := EraseProof.OracleInfer.peelForalls_succ hp
    obtain ⟨A', b', rfl, -, hb⟩ := EraseProof.SrcDefeq.trM_forallE_inv he
    obtain ⟨m, Θ', C, Δ', hm, rfl, hC⟩ := trM_peelForalls k hp' hb
    refine ⟨m, (Tele.nil.snoc A' : Metalean.Ctx ζ lps.length n (n + 1)) ++ Θ', C, Δ', by omega,
      ?_, ?_⟩
    · show Metalean.Expr.forallE A' (Tele.foldr Metalean.Expr.forallE C Θ') =
        Tele.foldr Metalean.Expr.forallE C ((Tele.nil.snoc A' : Metalean.Ctx ζ lps.length n (n + 1)) ++ Θ')
      rw [Tele.foldr_append]
      rfl
    · rw [← Tele.append_assoc]
      exact hC

/-- **A constructor's wrapper is a `λ` over the parameters and a telescope of its fields**
(`Frontend.ctorTerm`, which permutes the field telescope to Lean's order by `Ctx.permute?`). -/
theorem ctorTerm_eq_lam {ι : Metalean.IndSig} (I : Metalean.Inductive ζ ι)
    (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) {ℓ : Nat}
    (ls : Fin ι.nlevels → Metalean.Level ℓ) (o : List Nat) {t₀ : Metalean.Expr ζ ℓ 0}
    (h : Metalean.Frontend.ctorTerm I η s c ls o = .ok t₀) :
    ∃ (fields' : Metalean.Ctx ζ ℓ ι.nparams
        (ι.nparams + ((ι.ctors s c).nfields + (ι.ctors s c).nrecFields)))
      (body : Metalean.Expr ζ ℓ (ι.nparams + ((ι.ctors s c).nfields + (ι.ctors s c).nrecFields))),
      t₀ = Metalean.Ctx.lam body (I.params{ls} ++ fields') := by
  unfold Metalean.Frontend.ctorTerm at h
  dsimp only at h
  split at h
  · split at h
    · split at h
      · split at h
        · exact ⟨_, _, (Except.ok.inj h).symm⟩
        · cases h
      · cases h
    · cases h
  · cases h

/-- **The translated binders of a constructor's Lean type convert binderwise to Metalean's
parameters followed by the constructor's fields in Lean's order** (`ConstTyped` of a constructor:
its wrapper `t₀ = Frontend.ctorTerm …` typed at the translation `T` of its Lean type `ty`):
`ctorTerm_eq_lam`, `lam_tele_typeEq`, `trM_peelForalls` and `pi_tele_inj`. The telescope `Θ`
of translated binders is the one under which the Lean body translates. -/
theorem ctor_type_teleTypeEq (hE : EnvWF E) {B : EraseProof.Binds ζ} {lps : List Lean.Name}
    {ι : Metalean.IndSig} {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
    {ls : Fin ι.nlevels → Metalean.Level lps.length} {o : List Nat}
    {t₀ T : Metalean.Expr ζ lps.length 0} {ty body : Lean.Expr}
    {Δ : EraseProof.MLCtx ζ lps.length 0}
    (hT : EraseProof.TrM E B lps .nil Δ ty T)
    (hpeel : EraseProof.peelForalls
      (ι.nparams + ((ι.ctors s c).nfields + (ι.ctors s c).nrecFields)) ty = some body)
    (hct : Metalean.Frontend.ctorTerm (E.get η).block η s c ls o = .ok t₀)
    (ht : E[.nil] ⊢ t₀ : T) :
    ∃ (fields' : Metalean.Ctx ζ lps.length ι.nparams
        (ι.nparams + ((ι.ctors s c).nfields + (ι.ctors s c).nrecFields)))
      (Θ : Metalean.Ctx ζ lps.length 0
        (ι.nparams + ((ι.ctors s c).nfields + (ι.ctors s c).nrecFields))),
      TeleTypeEq E .nil ((E.get η).block.params{ls} ++ fields') Θ ∧
        ∃ (Δ' : EraseProof.MLCtx ζ lps.length
            (ι.nparams + ((ι.ctors s c).nfields + (ι.ctors s c).nrecFields)))
          (C : Metalean.Expr ζ lps.length
            (ι.nparams + ((ι.ctors s c).nfields + (ι.ctors s c).nrecFields))),
          EraseProof.TrM E B lps ((.nil : Metalean.Ctx ζ lps.length 0 0) ++ Θ) Δ' body C := by
  obtain ⟨fields', bodyM, rfl⟩ := ctorTerm_eq_lam (E.get η).block η s c ls o hct
  have hnil : E[(.nil : Metalean.Ctx ζ lps.length 0 0)] ⊢ ok := .nil
  obtain ⟨Bt, -, hTeq⟩ := lam_tele_typeEq hnil _ bodyM ht
  obtain ⟨hok, -⟩ := lam_tele_inv hnil _ bodyM ht
  obtain ⟨m, Θ, C, Δ', hm, rfl, hC⟩ := trM_peelForalls _ hpeel hT
  have hm' : m = ι.nparams + ((ι.ctors s c).nfields + (ι.ctors s c).nrecFields) := by omega
  subst hm'
  obtain ⟨hΘ, -⟩ := pi_tele_inj hE _ Θ hok hTeq.symm
  exact ⟨fields', Θ, hΘ, Δ', C, hC⟩

/-- **`ctor_type_teleTypeEq` at a constructor of the program**: for a constructor `cv` of `P` with
at least one field, its constant's typing (`ProgEnv.lookup`: `ConstTyped`) translates the constant
to the wrapper `Frontend.ctorTerm` (`TrM.special_inv`, `SatTr.ctorEta`; the saturated case needs
no field), so the translated binders of its Lean type convert binderwise to Metalean's
parameters followed by its fields in Lean's order. -/
theorem ctor_type_teleTypeEq_of_lookup (hE : EnvWF E) {B : EraseProof.Binds ζ}
    {P : List Lean.ConstantInfo} (henv : EraseProof.ProgEnv P ζ E B) {c : Lean.Name}
    {cv : Lean.ConstructorVal} (hc : EraseProof.findDecl P c = some (.ctorInfo cv))
    (hpos : 0 < cv.numFields) {body : Lean.Expr}
    (hpeel : EraseProof.peelForalls (cv.numParams + cv.numFields) cv.type = some body) :
    ∃ (ι : Metalean.IndSig) (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts)
      (k : Fin (ι.nctors s)) (order : List Nat)
      (ls : Fin ι.nlevels → Metalean.Level cv.levelParams.length),
      B c = some (.ctor η s k order) ∧
      ∃ (fields' : Metalean.Ctx ζ cv.levelParams.length ι.nparams
          (ι.nparams + ((ι.ctors s k).nfields + (ι.ctors s k).nrecFields)))
        (Θ : Metalean.Ctx ζ cv.levelParams.length 0
          (ι.nparams + ((ι.ctors s k).nfields + (ι.ctors s k).nrecFields))),
        TeleTypeEq E .nil ((E.get η).block.params{ls} ++ fields') Θ ∧
          ∃ (Δ' : EraseProof.MLCtx ζ cv.levelParams.length
              (ι.nparams + ((ι.ctors s k).nfields + (ι.ctors s k).nrecFields)))
            (C : Metalean.Expr ζ cv.levelParams.length
              (ι.nparams + ((ι.ctors s k).nfields + (ι.ctors s k).nrecFields))),
            EraseProof.TrM E B cv.levelParams
              ((.nil : Metalean.Ctx ζ cv.levelParams.length 0 0) ++ Θ) Δ' body C := by
  obtain ⟨b, hb, hct⟩ := henv.lookup hE hc
  obtain ⟨ι, η, s, k, order, hB, -, hnp, hnf, -, -⟩ := henv.lookup_ctor hc
  have hcn : cv.name = c := (EraseProof.findDecl_eq_some hc).2
  obtain ⟨T, t₀, hT, ht₀, hty⟩ := hct
  have ht₀' : EraseProof.TrM E B cv.levelParams .nil List.nil
      (Lean.mkAppN (.const c (cv.levelParams.map Lean.Level.param)) ([] : List Lean.Expr).toArray)
      t₀ := by
    rw [← hcn]; exact ht₀
  obtain ⟨bs', hlen, -, hsat⟩ := EraseProof.TrM.special_inv hB rfl ht₀'
  have hbs : bs' = [] := List.eq_nil_of_length_eq_zero hlen.symm
  subst hbs
  generalize hnil : ([] : List (Metalean.Expr ζ cv.levelParams.length 0)) = bs at hsat
  cases hsat with
  | ctorSat ps fs rest fds recFds hls hfs _ _ =>
    have := congrArg List.length hnil
    simp only [List.length_nil, List.length_append, List.length_ofFn] at this
    omega
  | ctorEta hls _ hct' =>
    subst hnil
    have hpeel' : EraseProof.peelForalls
        (ι.nparams + ((ι.ctors s k).nfields + (ι.ctors s k).nrecFields)) cv.type = some body := by
      rw [← hnp, ← hnf]; exact hpeel
    exact ⟨ι, η, s, k, order, _, hB, ctor_type_teleTypeEq hE hT hpeel' hct' hty⟩

end Middle.Feat.BrecOn
