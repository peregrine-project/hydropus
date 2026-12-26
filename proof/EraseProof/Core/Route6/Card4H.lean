import EraseProof.Core.Route6.Card5N
import EraseProof.Bridge.Order
import EraseProof.Oracle.InferProj

/-!
# `CtorTeleSorts` from a constructor of the program

* `trM_peelForalls_entry`: `trM_peelForalls` with the entries of the telescope `Θ` (a
  translation of the Lean binder's type).
* `LeanFieldInh`, `entryInh_of_leanFieldInh`: the Lean field types covered (a sort `Sort 0` or
  `Sort (u + 1)`, an inductive type of the program without indices, applied to its parameters,
  that has a constructor without fields; an inductive type alone in its block, without indices,
  with a constructor without recursive fields whose fields have such types; or a function type
  into such a type), and `EntryInh` of their translations.
* `ctorTeleSorts_of_lookupQ`: `ctorTeleSorts_of_lookup` from translations in `EntryInh`.
* `pi_surj_of_perm`: for an order that is a permutation, every Metalean field has a Lean position
  (`Frontend.orderMaps?`).
* `ctorTerm_perm`: the telescope of `Frontend.ctorTerm` is the field telescope permuted by the
  order's maps.
* `sortInhI_of_trLevel`: the translation of a Lean level `0` or `u + 1` is in `SortInhI`.
* `ctorTeleSorts_of_lookup`: for a constructor of the program with a field and distinct universe
  parameters (its order is a permutation, `ProgEnv.metaOrderOK`), whose Lean field types at the positions of
  Metalean's ordinary fields are in `LeanFieldInh`: `CtorTeleSorts` at every universe levels.

Counterpart: none in MetaRocq (see `Card4G.lean`).
-/

open Metalean

namespace Middle.Feat.BrecOn

variable {ζ : Sigs} {E : Env ζ}

/-- The first `q` bound variables of `Δ` denote the last `q` variables. -/
def LastVars {ℓ n : Nat} (Δ : EraseProof.MLCtx ζ ℓ n) (q : Nat) : Prop :=
  ∀ i, i < q → ∃ v : Fin n, v.val + i + 1 = n ∧ Δ.findB i = some (.var v)

/-- Entering a binder keeps `LastVars`, with one more variable. -/
theorem LastVars.pushLam {ℓ n : Nat} {Δ : EraseProof.MLCtx ζ ℓ n} {q : Nat}
    (h : LastVars Δ q) : LastVars (Δ.pushLam none) (q + 1) := by
  intro i hi
  cases i with
  | zero =>
    exact ⟨Fin.last n, by simp,
      by simp [EraseProof.MLCtx.pushLam, EraseProof.MLCtx.findB, EraseProof.MLDecl.denote]⟩
  | succ i =>
    obtain ⟨v, hv, hf⟩ := h i (by omega)
    refine ⟨v.castSucc, by simp only [Fin.val_castSucc]; omega, ?_⟩
    simp only [EraseProof.MLCtx.pushLam, EraseProof.MLCtx.findB]
    rw [EraseProof.MLCtx.findB_map_wk, hf]
    simp only [Option.map_some, Expr.wk, Expr.wkFrom]
    congr 2
    simp [Expr.rename, Ren.wkFrom]

/-- **`trM_peelForalls` with the entries of the telescope**: the entry of `Θ` at a Lean binder
is a translation of the binder's Lean type (in the context of the earlier binders, whose bound
variables denote the last variables: `LastVars`). -/
theorem trM_peelForalls_entry {B : EraseProof.Binds ζ} {lps : List Lean.Name} :
    ∀ (k : Nat) {n : Nat} {Γ : Ctx ζ lps.length 0 n}
      {Δ : EraseProof.MLCtx ζ lps.length n} {e body : Lean.Expr} {T : Expr ζ lps.length n}
      {q : Nat},
      EraseProof.peelForalls k e = some body → EraseProof.TrM E B lps Γ Δ e T → LastVars Δ q →
      ∃ (m : Nat) (Θ : Ctx ζ lps.length n m) (C : Expr ζ lps.length m)
        (Δ' : EraseProof.MLCtx ζ lps.length m),
        m = n + k ∧ T = Ctx.pi C Θ ∧ EraseProof.TrM E B lps (Γ ++ Θ) Δ' body C ∧
        ∀ (j : Nat) (x : Lean.Name) (A b : Lean.Expr) (bi : Lean.BinderInfo),
          EraseProof.peelForalls j e = some (.forallE x A b bi) →
          ∀ (p : Nat) (_ : p = n + j) (h1 : n ≤ p) (h2 : p < m),
            ∃ (Γ' : Ctx ζ lps.length 0 p) (Δ'' : EraseProof.MLCtx ζ lps.length p),
              EraseProof.TrM E B lps Γ' Δ'' A (Θ.entry (p := p) h1 h2) ∧ LastVars Δ'' (q + j)
  | 0, n, Γ, Δ, e, body, T, q, hp, he, _ => by
    rw [EraseProof.OracleInfer.peelForalls_zero] at hp
    cases hp
    exact ⟨n, .nil, T, Δ, rfl, rfl, he, fun j x A b bi _ p hp h1 h2 => absurd h2 (by omega)⟩
  | k + 1, n, Γ, Δ, e, body, T, q, hp, he, hq => by
    obtain ⟨x, A, b, bi, rfl, hp'⟩ := EraseProof.OracleInfer.peelForalls_succ hp
    obtain ⟨A', b', rfl, hA, hb⟩ := EraseProof.SrcDefeq.trM_forallE_inv he
    obtain ⟨m, Θ', C, Δ', hm, rfl, hC, hent⟩ := trM_peelForalls_entry k hp' hb hq.pushLam
    refine ⟨m, (Tele.nil.snoc A' : Ctx ζ lps.length n (n + 1)) ++ Θ', C, Δ', by omega, ?_, ?_,
      ?_⟩
    · show Expr.forallE A' (Tele.foldr Expr.forallE C Θ') =
        Tele.foldr Expr.forallE C ((Tele.nil.snoc A' : Ctx ζ lps.length n (n + 1)) ++ Θ')
      rw [Tele.foldr_append]
      rfl
    · rw [← Tele.append_assoc]
      exact hC
    · intro j x₀ A₀ b₀ bi₀ hj p hpe h1 h2
      cases j with
      | zero =>
        rw [EraseProof.OracleInfer.peelForalls_zero] at hj
        cases hj
        subst hpe
        refine ⟨Γ, Δ, ?_, hq⟩
        rw [Ctx.entry_append_left _ _ _ (by omega), Ctx.entry_snoc_self]
        exact hA
      | succ j =>
        obtain ⟨x₁, A₁, b₁, bi₁, heq, hj'⟩ := EraseProof.OracleInfer.peelForalls_succ hj
        cases heq
        obtain ⟨Γ', Δ'', hent', hq'⟩ := hent j x₀ A₀ b₀ bi₀ hj' p (by omega) (by omega) h2
        refine ⟨Γ', Δ'', ?_, by rw [show q + (j + 1) = q + 1 + j by omega]; exact hq'⟩
        rw [Ctx.entry_append_right _ _ _ (by omega) _]
        exact hent'

/-- The translation of a Lean level `0` or `u + 1` is in `SortInhI`. -/
theorem sortInhI_of_trLevel {lps : List Lean.Name} {u : Lean.Level} {u' : Level lps.length}
    (h : EraseProof.TrLevel lps u = some u') (hu : u = .zero ∨ ∃ v, u = .succ v) :
    NaturalModel.AdeqUni.Strengthen1.SortInhI u' := by
  rcases hu with rfl | ⟨v, rfl⟩
  · simp only [EraseProof.TrLevel, Option.some.injEq] at h
    subst h
    exact .zero
  · simp only [EraseProof.TrLevel, Option.map_eq_some_iff] at h
    obtain ⟨w, -, rfl⟩ := h
    exact .succ _

/-- **Every Metalean field has a Lean position** when the order is a permutation
(`Frontend.orderMaps?`: `π j` is the index of `j` in the order). -/
theorem pi_surj_of_perm {order : List Nat} {k : Nat} (hperm : order.Perm (List.range k))
    {π πinv : Fin k → Option (Fin k)} (hπ : Frontend.orderMaps? order k = some (π, πinv))
    (o : Fin k) : ∃ (j : Nat) (hj : j < k), π ⟨j, hj⟩ = some o := by
  have hlen : order.length = k := by rw [hperm.length_eq, List.length_range]
  have ho : o.val < order.length := by rw [hlen]; exact o.isLt
  have hjk : order[o.val] < k := List.mem_range.1 (hperm.mem_iff.1 (List.getElem_mem ho))
  have hnd : order.Nodup := hperm.nodup_iff.2 List.nodup_range
  refine ⟨order[o.val], hjk, ?_⟩
  unfold Frontend.orderMaps? at hπ
  simp only [hlen, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hπ
  obtain ⟨rfl, -⟩ := hπ
  have hidx : order.idxOf? order[o.val] = some o.val :=
    List.idxOf?_eq_some_iff.2 ⟨ho, rfl, fun i hi heq => by
      have := (List.Nodup.getElem_inj_iff hnd (hi := by omega) (hj := ho)).1 heq
      omega⟩
  simp [hidx]

/-- **The telescope of `Frontend.ctorTerm` is the field telescope permuted by the order's
maps.** -/
theorem ctorTerm_perm {ι : IndSig} (I : Inductive ζ ι) (η : Head ζ (.inductive ι))
    (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) {ℓ : Nat} (ls : Fin ι.nlevels → Level ℓ)
    (o : List Nat) {t₀ : Expr ζ ℓ 0} (h : Frontend.ctorTerm I η s c ls o = .ok t₀) :
    ∃ (π πinv : Fin ((ι.ctors s c).nfields + (ι.ctors s c).nrecFields) →
        Option (Fin ((ι.ctors s c).nfields + (ι.ctors s c).nrecFields)))
      (fields' : Ctx ζ ℓ ι.nparams
        (ι.nparams + ((ι.ctors s c).nfields + (ι.ctors s c).nrecFields)))
      (body : Expr ζ ℓ (ι.nparams + ((ι.ctors s c).nfields + (ι.ctors s c).nrecFields))),
      Frontend.orderMaps? o ((ι.ctors s c).nfields + (ι.ctors s c).nrecFields) = some (π, πinv) ∧
      Ctx.permute? (k := (ι.ctors s c).nfields + (ι.ctors s c).nrecFields)
        (Nat.add_assoc _ _ _) π πinv ((I.ctors s c).fieldTele η ls fun p => .var p) =
          some fields' ∧
      t₀ = Ctx.lam body (I.params{ls} ++ fields') := by
  unfold Frontend.ctorTerm at h
  dsimp only at h
  split at h <;> try cases h
  rename_i π πinv hπ
  split at h <;> try cases h
  rename_i fields' hperm
  split at h
  · split at h
    · cases h
      exact ⟨π, πinv, fields', _, hπ, hperm, rfl⟩
    · cases h
  · cases h

/-- A translation of a bound variable is its denotation in the locals. -/
theorem trM_bvar_inv {B : EraseProof.Binds ζ} {lps : List Lean.Name} {n : Nat}
    {Γ : Ctx ζ lps.length 0 n} {Δ : EraseProof.MLCtx ζ lps.length n} {i : Nat}
    {t : Expr ζ lps.length n} (h : EraseProof.TrM E B lps Γ Δ (.bvar i) t) :
    Δ.findB i = some t := by
  generalize hX : Lean.Expr.bvar i = X at h
  cases h with
  | bvar hb => cases hX; exact hb
  | special => exact absurd hX (EraseProof.CasesWhred.ne_mkAppN_const fun _ _ h => by cases h)
  | _ => cases hX

/-- The translation of a Lean sort is the sort at the translated level. -/
theorem trM_sort_inv {B : EraseProof.Binds ζ} {lps : List Lean.Name} {n : Nat}
    {Γ : Ctx ζ lps.length 0 n} {Δ : EraseProof.MLCtx ζ lps.length n} {u : Lean.Level}
    {X : Expr ζ lps.length n} (h : EraseProof.TrM E B lps Γ Δ (.sort u) X) :
    ∃ l, EraseProof.TrLevel lps u = some l ∧ X = .sort l := by
  generalize hX : Lean.Expr.sort u = Y at h
  cases h with
  | sort hl =>
    cases hX
    exact ⟨_, hl, rfl⟩
  | special => exact absurd hX (EraseProof.CasesWhred.ne_mkAppN_const fun _ _ h => by cases h)
  | _ => cases hX

/-- **`CtorTeleSorts` at a constructor of the program, from translations in `EntryInh`**: for a
constructor `cv` of `P` with a field and distinct universe parameters, when every translation of
the Lean binder at the Lean position of every ordinary field of Metalean is in `EntryInh`, the
constructor has `CtorTeleSorts` at every universe levels
(`ctor_type_teleTypeEq_of_lookup` with the telescope's entries, `ctorTerm_perm`,
`pi_surj_of_perm`, `trM_peelForalls_entry`, and `CtorTeleSorts.instLevel` from the constructor's
own universe parameters, `SrcDefeq.trLevels_params_nodup`). -/
theorem ctorTeleSorts_of_lookupQ (hE : EnvWF E) {B : EraseProof.Binds ζ}
    {P : List Lean.ConstantInfo} (henv : EraseProof.ProgEnv P ζ E B) {c : Lean.Name}
    {cv : Lean.ConstructorVal} (hc : EraseProof.findDecl P c = some (.ctorInfo cv))
    (hpos : 0 < cv.numFields) (hnd : cv.levelParams.Nodup) {body : Lean.Expr}
    (hpeel : EraseProof.peelForalls (cv.numParams + cv.numFields) cv.type = some body)
    (RL : Nat → Prop) :
    ∃ (ι : IndSig) (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts) (k : Fin (ι.nctors s))
      (order : List Nat), B c = some (.ctor η s k order) ∧
      ((∀ (π πinv : Fin ((ι.ctors s k).nfields + (ι.ctors s k).nrecFields) →
            Option (Fin ((ι.ctors s k).nfields + (ι.ctors s k).nrecFields))),
          Frontend.orderMaps? order ((ι.ctors s k).nfields + (ι.ctors s k).nrecFields) =
            some (π, πinv) →
          ∀ (j : Nat) (hj : j < (ι.ctors s k).nfields + (ι.ctors s k).nrecFields)
            (o : Fin ((ι.ctors s k).nfields + (ι.ctors s k).nrecFields)), π ⟨j, hj⟩ = some o →
            o.val < (ι.ctors s k).nfields →
            ∃ (x : Lean.Name) (A b : Lean.Expr) (bi : Lean.BinderInfo),
              EraseProof.peelForalls (cv.numParams + j) cv.type = some (.forallE x A b bi) ∧
              ((∀ {n : Nat} {Γ : Ctx ζ cv.levelParams.length 0 n}
                {Δ : EraseProof.MLCtx ζ cv.levelParams.length n}
                {A' : Expr ζ cv.levelParams.length n},
                EraseProof.TrM E B cv.levelParams Γ Δ A A' → EntryInh E A') ∨
              (∃ i, A = .bvar i ∧ j ≤ i ∧ i < j + cv.numParams ∧
                RL (cv.numParams - 1 - (i - j))) ∨
              ∃ (q : Nat) (u : Lean.Level) (x' : Lean.Name) (b' : Lean.Expr)
                (bi' : Lean.BinderInfo), q < cv.numParams ∧ A = .sort u ∧
                EraseProof.peelForalls q cv.type = some (.forallE x' (.sort u) b' bi'))) →
        ∀ {ℓ : Nat} (ls : Fin ι.nlevels → Level ℓ),
          CtorTeleSorts E η s k ls (fun w => RL w.val)) := by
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
  generalize hnil : ([] : List (Expr ζ cv.levelParams.length 0)) = bs at hsat
  cases hsat with
  | ctorSat ps fs rest fds recFds hls hfs _ _ =>
    have := congrArg List.length hnil
    simp only [List.length_nil, List.length_append, List.length_ofFn] at this
    omega
  | ctorEta hls _ hct' =>
    subst hnil
    rename_i ls₀ _
    refine ⟨ι, η, s, k, order, hB, fun hL ℓ ls => ?_⟩
    obtain ⟨-, -, -, -, -, -, -, hperm⟩ := henv.metaOrderOK c η s k order hB
    have hpeel' : EraseProof.peelForalls
        (ι.nparams + ((ι.ctors s k).nfields + (ι.ctors s k).nrecFields)) cv.type = some body := by
      rw [← hnp, ← hnf]; exact hpeel
    obtain ⟨π, πinv, fields', bodyM, hπ, hpermF, rfl⟩ := ctorTerm_perm _ η s k _ order hct'
    have hnil : E[(.nil : Ctx ζ cv.levelParams.length 0 0)] ⊢ ok := .nil
    obtain ⟨Bt, -, hTeq⟩ := lam_tele_typeEq hnil _ bodyM hty
    obtain ⟨hok, -⟩ := lam_tele_inv hnil _ bodyM hty
    obtain ⟨m, Θ, C, Δ', hm, rfl, hC, hent⟩ := trM_peelForalls_entry (q := 0) _ hpeel' hT
      (fun i hi => absurd hi (by omega))
    have hm' : m = ι.nparams + ((ι.ctors s k).nfields + (ι.ctors s k).nrecFields) := by omega
    subst hm'
    obtain ⟨hΘ, -⟩ := pi_tele_inj hE _ Θ hok hTeq.symm
    have h₀ : CtorTeleSorts E η s k ls₀ (fun w => RL w.val) := by
      refine ⟨order, π, πinv, fields', Θ, hπ, hpermF, hΘ,
        fun f => pi_surj_of_perm hperm hπ _, fun j hj o ho hor => ?_⟩
      obtain ⟨x, A, b, bi, hpj, hA⟩ := hL π πinv hπ j hj o ho hor
      obtain ⟨Γ', Δ'', hent', hlv⟩ := hent (cv.numParams + j) x A b bi hpj
        (ι.nparams + j) (by omega) (Nat.zero_le _) (by omega)
      rcases hA with hA | ⟨i, rfl, hji, hij, hR⟩ | ⟨q, u, x', b', bi', hq, rfl, hpq⟩
      · exact .inl (.inl (hA hent'))
      · obtain ⟨v, hv, hf⟩ := hlv i (by omega)
        have hb := trM_bvar_inv hent'
        rw [hf] at hb
        injection hb with hb
        refine .inl (.inr ⟨v, by omega, hb.symm, ?_⟩)
        have hvi : v.val = cv.numParams - 1 - (i - j) := by omega
        show RL v.val
        rw [hvi]
        exact hR
      · obtain ⟨Γq, Δq, hentq, -⟩ := hent q x' (.sort u) b' bi' hpq q (by omega) (Nat.zero_le _)
          (by omega)
        obtain ⟨l, hl, h1⟩ := trM_sort_inv hent'
        obtain ⟨l', hl', h2⟩ := trM_sort_inv hentq
        rw [hl] at hl'
        cases hl'
        exact .inr (.inl ⟨l, ⟨q, by omega⟩, h1, h2⟩)
    obtain ⟨hk, hls₀⟩ := EraseProof.SrcDefeq.trLevels_params_nodup hnd hls
    have h₁ := CtorTeleSorts.instLevel
      (fun q : Param cv.levelParams.length => ls (q.cast hk.symm)) h₀
    have hfun : (fun p => (ls₀ p){fun q : Param cv.levelParams.length => ls (q.cast hk.symm)}) =
        ls := by
      funext p
      rw [hls₀ p]
      simp
    rw [hfun] at h₁
    exact h₁

/-- **The Lean field types that the field telescope's inhabitation covers**: a sort `Sort 0` or
`Sort (u + 1)`, an inductive type of the program without indices, applied to its parameters,
that has a constructor without fields (as `Bool`, `Nat`, `PUnit`, `List α`, `Option α`); an
inductive type of the program, alone in its block and without indices, applied to its parameters,
that has a constructor without recursive fields (`CtorNoRecL`, or `CtorNoRecLM` in a block of
several inductive types) each of whose fields has such a
type or the type of a parameter (`isP`) whose argument is such a type (as `Int`, `Nat × Bool`);
a function type into such a type; or a definition of the program whose value is such a type
(`Unit`, a type abbreviation). -/
inductive LeanFieldInh (P : List Lean.ConstantInfo) : Lean.Expr → Prop
  | sort (u : Lean.Level) : (u = .zero ∨ ∃ v, u = .succ v) → LeanFieldInh P (.sort u)
  | ind (I : Lean.Name) (us : List Lean.Level) (args : List Lean.Expr) (iv : Lean.InductiveVal)
      (cn : Lean.Name) (cv : Lean.ConstructorVal) :
      EraseProof.findDecl P I = some (.inductInfo iv) → args.length = iv.numParams →
      iv.numIndices = 0 → cn ∈ iv.ctors → EraseProof.findDecl P cn = some (.ctorInfo cv) →
      cv.numFields = 0 → LeanFieldInh P (Lean.mkAppN (.const I us) args.toArray)
  | indF (I : Lean.Name) (us : List Lean.Level) (args : List Lean.Expr) (iv : Lean.InductiveVal)
      (k : Nat) (cn : Lean.Name) (cv : Lean.ConstructorVal)
      (A : Fin cv.numFields → Lean.Expr) (isP : Fin cv.numFields → Bool) (RL : Nat → Prop) :
      EraseProof.findDecl P I = some (.inductInfo iv) → args.length = iv.numParams →
      iv.ctors[k]? = some cn → EraseProof.findDecl P cn = some (.ctorInfo cv) →
      cv.levelParams.Nodup → CtorNoRecL P iv k ∨ CtorNoRecLM P iv k →
      (∀ f : Fin cv.numFields, ∃ (x : Lean.Name) (b : Lean.Expr) (bi : Lean.BinderInfo),
        EraseProof.peelForalls (cv.numParams + f.val) cv.type = some (.forallE x (A f) b bi)) →
      (∀ f, isP f = true → ∃ i, A f = .bvar i ∧ f.val ≤ i ∧ i < f.val + cv.numParams ∧
        RL (cv.numParams - 1 - (i - f.val))) →
      (∀ f, isP f = false → LeanFieldInh P (A f)) →
      (∀ w : Fin args.length, RL w.val → LeanFieldInh P args[w]) →
      LeanFieldInh P (Lean.mkAppN (.const I us) args.toArray)
  | pi (x : Lean.Name) (A : Lean.Expr) {b : Lean.Expr} (bi : Lean.BinderInfo) :
      LeanFieldInh P b → LeanFieldInh P (.forallE x A b bi)
  | abbr (d : Lean.Name) (us : List Lean.Level) (dv : Lean.DefinitionVal) :
      EraseProof.findDecl P d = some (.defnInfo dv) → LeanFieldInh P dv.value →
      LeanFieldInh P (.const d us)

/-- **A translation of a `LeanFieldInh` type is in `EntryInh`** (`TrM.sort`;
`TrM.special_inv` with `SatTr.indSat`, `ProgEnv.lookup_ind`, `ProgEnv.lookup_ind_ctor`,
`ProgEnv.lookup_ctor`; `SrcDefeq.trM_forallE_inv`). -/
theorem entryInh_of_leanFieldInh (hE : EnvWF E) {B : EraseProof.Binds ζ}
    {P : List Lean.ConstantInfo} (henv : EraseProof.ProgEnv P ζ E B) {A : Lean.Expr}
    (hA : LeanFieldInh P A) :
    ∀ {lps : List Lean.Name} {n : Nat} {Γ : Ctx ζ lps.length 0 n}
      {Δ : EraseProof.MLCtx ζ lps.length n} {A' : Expr ζ lps.length n},
      EraseProof.TrM E B lps Γ Δ A A' → EntryInh E A' := by
  induction hA with
  | sort u hu =>
    intro lps n Γ Δ A' h
    generalize hX : Lean.Expr.sort u = X at h
    cases h with
    | sort hl =>
      cases hX
      exact .sort (sortInhI_of_trLevel hl hu)
    | special => exact absurd hX (EraseProof.CasesWhred.ne_mkAppN_const fun _ _ h => by cases h)
    | _ => cases hX
  | ind I us args iv cn cv hI hargs hni hcn hcv hnf =>
    intro lps n Γ Δ A' h
    obtain ⟨ι, η, s, hB, hp, hi, -⟩ := henv.lookup_ind hI
    obtain ⟨ι₂, η₂, s₂, k, order, hB₂, hBc⟩ := EraseProof.ProgEnv.lookup_ind_ctor henv hI hcn
    rw [hB] at hB₂
    cases hB₂
    obtain ⟨ι₃, η₃, s₃, k₃, order₃, hBc₃, -, -, hf₃, -, -⟩ := henv.lookup_ctor hcv
    rw [hBc] at hBc₃
    cases hBc₃
    obtain ⟨bs', hlen, -, hsat⟩ := EraseProof.TrM.special_inv hB rfl h
    cases hsat with
    | indSat ps is rest hls =>
      have hrest : rest = [] := by
        simp only [List.length_append, List.length_ofFn] at hlen
        exact List.eq_nil_of_length_eq_zero (by omega)
      subst hrest
      exact .ind η s _ ps is (fun _ => False)
        (indInh_of_nullary hE η s k (by omega) (by omega) (by omega) _) (fun _ h => h.elim)
    | indEta hls hlt => omega
  | indF I us args iv k cn cv A isP RL hI hargs hcn hcv hnd hNR hpeelA hPar _ _ ihF ihArgs =>
    intro lps n Γ Δ A' h
    obtain ⟨ι, η, s, hB, hp, hi, -⟩ := henv.lookup_ind hI
    obtain ⟨ι₂, η₂, s₂, c, order, hB₂, hBc⟩ :=
      EraseProof.ProgEnv.lookup_ind_ctor henv hI (List.mem_of_getElem? hcn)
    rw [hB] at hB₂
    cases hB₂
    obtain ⟨ι₃, η₃, s₃, c₃, order₃, hBc₃, hcidx, -, hf₃, -, -⟩ := henv.lookup_ctor hcv
    rw [hBc] at hBc₃
    cases hBc₃
    obtain ⟨hni, hr, body, hpeel⟩ := hNR.elim
      (fun h => ctorNoRec_of_lean henv hI h hcn hcv hB hBc hcidx)
      (fun h => ctorNoRec_of_leanM henv hI h hcn hcv hB hBc hcidx)
    have hInh : IndInh E η s (fun w => RL w.val) :=
      indInh_of_ctorTele hE hni s c hr (fun {ℓ} ls hpos => by
        obtain ⟨ι₄, η₄, s₄, c₄, order₄, hB₄, H⟩ :=
          ctorTeleSorts_of_lookupQ hE henv hcv (by omega) hnd hpeel RL
        rw [hBc] at hB₄
        cases hB₄
        exact H (fun π πinv hπ j hj o ho hor => by
          obtain ⟨x, b, bi, hpj⟩ := hpeelA ⟨j, by omega⟩
          cases hisP : isP ⟨j, by omega⟩ with
          | false => exact ⟨x, _, b, bi, hpj, .inl fun hA' => ihF ⟨j, by omega⟩ hisP hA'⟩
          | true => exact ⟨x, _, b, bi, hpj, .inr (.inl (hPar ⟨j, by omega⟩ hisP))⟩) ls)
    obtain ⟨bs', hlen, hargsT, hsat⟩ := EraseProof.TrM.special_inv hB rfl h
    have hni' := hni s
    cases hsat with
    | indSat ps is rest hls =>
      have hrest : rest = [] := by
        simp only [List.length_append, List.length_ofFn] at hlen
        exact List.eq_nil_of_length_eq_zero (by omega)
      subst hrest
      refine .ind η s _ ps is _ hInh fun w hR => ?_
      have hw : w.val < args.length := by have := w.isLt; omega
      refine ihArgs ⟨w.val, hw⟩ hR (hargsT w.val _ _ (List.getElem?_eq_getElem hw) ?_)
      rw [List.append_nil, List.getElem?_append_left (by simp), List.getElem?_ofFn]
      simp
    | indEta hls hlt => omega
  | pi x A bi _ ih =>
    intro lps n Γ Δ A' h
    obtain ⟨A₁, b', rfl, -, hb⟩ := EraseProof.SrcDefeq.trM_forallE_inv h
    exact .pi _ (ih hb)
  | abbr d us dv hd _ ih =>
    intro lps n Γ Δ A' h
    obtain ⟨η, hB, hval⟩ := EraseProof.ProgEnv.lookup_def henv hd
    obtain ⟨ls, rfl⟩ := EraseProof.CasesWhred.trM_const_inv hB h
    exact .delta η ls ((ih hval).instL ls)

/-- **A Lean field type in the condition of route 6 at a constructor**: in `LeanFieldInh`, or a
sort `Sort u` that is also the type of a parameter binder of the constructor (inhabited by that
parameter's value, `ctorTele_inhabitedT`). -/
def LeanFieldInhP (P : List Lean.ConstantInfo) (cv : Lean.ConstructorVal) (A : Lean.Expr) : Prop :=
  LeanFieldInh P A ∨ ∃ (q : Nat) (u : Lean.Level) (x' : Lean.Name) (b' : Lean.Expr)
    (bi' : Lean.BinderInfo), q < cv.numParams ∧ A = .sort u ∧
    EraseProof.peelForalls q cv.type = some (.forallE x' (.sort u) b' bi')

/-- **`CtorTeleSorts` at a constructor of the program**: for a constructor `cv` of `P` with a
field and distinct universe parameters, when the Lean
binder at the Lean position of every ordinary field of Metalean is in `LeanFieldInh`, the
constructor has `CtorTeleSorts` at every universe levels
(`ctorTeleSorts_of_lookupQ` with `entryInh_of_leanFieldInh`). -/
theorem ctorTeleSorts_of_lookup (hE : EnvWF E) {B : EraseProof.Binds ζ}
    {P : List Lean.ConstantInfo} (henv : EraseProof.ProgEnv P ζ E B) {c : Lean.Name}
    {cv : Lean.ConstructorVal} (hc : EraseProof.findDecl P c = some (.ctorInfo cv))
    (hpos : 0 < cv.numFields) (hnd : cv.levelParams.Nodup) {body : Lean.Expr}
    (hpeel : EraseProof.peelForalls (cv.numParams + cv.numFields) cv.type = some body) :
    ∃ (ι : IndSig) (η : Head ζ (.inductive ι)) (s : Fin ι.nsorts) (k : Fin (ι.nctors s))
      (order : List Nat), B c = some (.ctor η s k order) ∧
      ((∀ (π πinv : Fin ((ι.ctors s k).nfields + (ι.ctors s k).nrecFields) →
            Option (Fin ((ι.ctors s k).nfields + (ι.ctors s k).nrecFields))),
          Frontend.orderMaps? order ((ι.ctors s k).nfields + (ι.ctors s k).nrecFields) =
            some (π, πinv) →
          ∀ (j : Nat) (hj : j < (ι.ctors s k).nfields + (ι.ctors s k).nrecFields)
            (o : Fin ((ι.ctors s k).nfields + (ι.ctors s k).nrecFields)), π ⟨j, hj⟩ = some o →
            o.val < (ι.ctors s k).nfields →
            ∃ (x : Lean.Name) (A b : Lean.Expr) (bi : Lean.BinderInfo),
              EraseProof.peelForalls (cv.numParams + j) cv.type =
                some (.forallE x A b bi) ∧ LeanFieldInhP P cv A) →
        ∀ {ℓ : Nat} (ls : Fin ι.nlevels → Level ℓ), CtorTeleSorts E η s k ls) := by
  obtain ⟨ι, η, s, k, order, hB, H⟩ :=
    ctorTeleSorts_of_lookupQ hE henv hc hpos hnd hpeel (fun _ => False)
  refine ⟨ι, η, s, k, order, hB, fun hL ℓ ls => H (fun π πinv hπ j hj o ho hor => ?_) ls⟩
  obtain ⟨x, A, b, bi, hpj, hA | hS⟩ := hL π πinv hπ j hj o ho hor
  · exact ⟨x, A, b, bi, hpj, .inl fun hA' => entryInh_of_leanFieldInh hE henv hA hA'⟩
  · exact ⟨x, A, b, bi, hpj, .inr (.inr hS)⟩

end Middle.Feat.BrecOn
