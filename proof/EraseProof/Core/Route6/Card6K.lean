import EraseProof.Core.Route6.Card5D
import EraseProof.Core.Route6.Card5K
import EraseProof.Core.Route6.Card6R
import LeanToLambdaBox.Erasure.Route6Test

/-!
# Soundness of the eraser's structural equality

`Erasure.exprEqE` compares two Lean expressions by recursion on their structure. If it answers
`true`, the two expressions are equal (`exprEqE_sound`). The same holds for its comparisons of
universe levels, lists of levels, binder infos and literals (`levelEqE_soundR`, `levelsEqE_sound`,
`binderInfoEqE_sound`, `literalEqE_sound`). The converse fails: the test answers `false` on free
variables, metavariables and metadata. Counterpart: none.
-/

open Metalean

namespace Middle.Feat.BrecOn

variable {ζ : Sigs} {E : Env ζ}

/-- **`CtorTeleSorts` at a constructor of the program, with closed fields**:
`ctorTeleSorts_of_lookupQ` whose field condition has a fourth case, a Lean field type with a
typed translation in the empty context that has a closed inhabitant. -/
theorem ctorTeleSorts_of_lookupC (hE : EnvWF E) {B : EraseProof.Binds ζ}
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
              (∃ (q : Nat) (u : Lean.Level) (x' : Lean.Name) (b' : Lean.Expr)
                (bi' : Lean.BinderInfo), q < cv.numParams ∧ A = .sort u ∧
                EraseProof.peelForalls q cv.type = some (.forallE x' (.sort u) b' bi')) ∨
              ∃ (A₀ x₀ : Expr ζ cv.levelParams.length 0) (u₀ : Level cv.levelParams.length),
                EraseProof.TrM E B cv.levelParams .nil List.nil A A₀ ∧
                E[.nil] ⊢ A₀ : .sort u₀ ∧ E[.nil] ⊢ x₀ : A₀)) →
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
    obtain ⟨m, Θ, C, Δ', hm, rfl, hC, hent⟩ := trM_peelForalls_entryC (q := 0) _ hpeel' hT
      (fun i hi => absurd hi (by omega))
    have hm' : m = ι.nparams + ((ι.ctors s k).nfields + (ι.ctors s k).nrecFields) := by omega
    subst hm'
    obtain ⟨hΘ, -⟩ := pi_tele_inj hE _ Θ hok hTeq.symm
    have hLok : E[(E.get η).block.params{ls₀} ++ fields'] ⊢ ok := by
      rw [← Tele.nil_append ((E.get η).block.params{ls₀} ++ fields')]; exact hok
    have hΘok : E[Θ] ⊢ ok := by
      obtain ⟨l, hl⟩ := hty.regular
      rw [← Tele.nil_append Θ]
      exact (pi_tele_ok hnil Θ C hl).1
    -- the positions of the closed fields
    let S : Nat → Prop := fun p => ∃ (j : Nat)
      (hj : j < (ι.ctors s k).nfields + (ι.ctors s k).nrecFields)
      (o : Fin ((ι.ctors s k).nfields + (ι.ctors s k).nrecFields)) (x : Lean.Name)
      (A b : Lean.Expr) (bi : Lean.BinderInfo), p = ι.nparams + j ∧ π ⟨j, hj⟩ = some o ∧
      o.val < (ι.ctors s k).nfields ∧
      EraseProof.peelForalls (cv.numParams + j) cv.type = some (.forallE x A b bi) ∧
      ∃ (A₀ x₀ : Expr ζ cv.levelParams.length 0) (u₀ : Level cv.levelParams.length),
        EraseProof.TrM E B cv.levelParams .nil List.nil A A₀ ∧
        E[.nil] ⊢ A₀ : .sort u₀ ∧ E[.nil] ⊢ x₀ : A₀
    have hS : ∀ (p : Nat) (hp : p < ι.nparams + ((ι.ctors s k).nfields +
        (ι.ctors s k).nrecFields)), S p →
        ClosedAt E ((E.get η).block.params{ls₀} ++ fields') Θ p hp := by
      rintro p hp ⟨j, hj, o, x, A, b, bi, rfl, -, -, hpj, A₀, x₀, u₀, hA₀, hA₀u, hx₀⟩
      obtain ⟨Γ', Δ'', hent', -, hag⟩ := hent (cv.numParams + j) x A b bi hpj
        (ι.nparams + j) (by omega) (Nat.zero_le _) hp
      obtain ⟨Δp₀, hag₀, hconv⟩ := closed_field_conv hE henv.metaOrderOK hΘ hLok hΘok hp
        (fun r h0 hr => by
          have := hag r h0 hr; simp only [Tele.nil_append] at this; exact this) hent' hA₀ hA₀u
      exact ⟨A₀, x₀, Δp₀, hx₀, hag₀, hconv⟩
    obtain ⟨Θ', hΘ', hset, hkeep⟩ := @TeleTypeEq.setClosed _ _ _ _ _ _ hΘ S (Classical.decPred S) hS
    have h₀ : CtorTeleSorts E η s k ls₀ (fun w => RL w.val) := by
      refine ⟨order, π, πinv, fields', Θ', hπ, hpermF, hΘ',
        fun f => pi_surj_of_perm hperm hπ _, fun j hj o ho hor => ?_⟩
      by_cases hSj : S (ι.nparams + j)
      · obtain ⟨A₀, x₀, hx₀, he⟩ := hset (ι.nparams + j) (by omega) hSj
        exact .inr (.inr ⟨A₀, x₀, hx₀, he⟩)
      show FieldInhR E _ (Θ'.entry (p := ι.nparams + j) (Nat.zero_le _) (by omega)) ∨ _
      rw [hkeep (ι.nparams + j) (by omega) hSj]
      obtain ⟨x, A, b, bi, hpj, hA⟩ := hL π πinv hπ j hj o ho hor
      obtain ⟨Γ', Δ'', hent', hlv, -⟩ := hent (cv.numParams + j) x A b bi hpj
        (ι.nparams + j) (by omega) (Nat.zero_le _) (by omega)
      rcases hA with hA | ⟨i, rfl, hji, hij, hR⟩ | ⟨q, u, x', b', bi', hq, rfl, hpq⟩ | hCl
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
      · obtain ⟨Γq, Δq, hentq, -, -⟩ := hent q x' (.sort u) b' bi' hpq q (by omega)
          (Nat.zero_le _) (by omega)
        obtain ⟨l, hl, h1⟩ := trM_sort_inv hent'
        obtain ⟨l', hl', h2⟩ := trM_sort_inv hentq
        rw [hl] at hl'
        cases hl'
        have hq' : Θ'.entry (p := q) (Nat.zero_le _) (by omega) =
            Θ.entry (p := q) (Nat.zero_le _) (by omega) := by
          refine hkeep q (by omega) ?_
          rintro ⟨j', hj', o', -, -, -, -, hqj, -⟩
          omega
        have hj' : Θ'.entry (p := ι.nparams + j) (Nat.zero_le _) (by omega) =
            Θ.entry (p := ι.nparams + j) (Nat.zero_le _) (by omega) :=
          hkeep (ι.nparams + j) (by omega) hSj
        exact .inr (.inl ⟨l, ⟨q, by omega⟩, hj'.trans h1, hq'.trans h2⟩)
      · exact absurd ⟨j, hj, o, x, A, b, bi, rfl, ho, hor, hpj, hCl⟩ hSj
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

/-- **A Lean field type that is the type of a closed constant of the program**, with the
constructor's universe parameters: inhabited by that constant's translation. -/
def LeanFieldClosed (P : List Lean.ConstantInfo) (cv : Lean.ConstructorVal) (A : Lean.Expr) :
    Prop :=
  ∃ (d : Lean.Name) (ci : Lean.ConstantInfo), EraseProof.findDecl P d = some ci ∧
    ci.type = A ∧ ci.levelParams = cv.levelParams

/-- **The translation and inhabitant of a `LeanFieldClosed` type** (`ProgEnv.lookup`: the
constant's type and the constant are translated in the empty context, the constant typed;
`Defeq.regular` gives the type's sort). -/
theorem closedData_of_lookup (hE : EnvWF E) {B : EraseProof.Binds ζ}
    {P : List Lean.ConstantInfo} (henv : EraseProof.ProgEnv P ζ E B) {cv : Lean.ConstructorVal}
    {A : Lean.Expr} (h : LeanFieldClosed P cv A) :
    ∃ (A₀ x₀ : Expr ζ cv.levelParams.length 0) (u₀ : Level cv.levelParams.length),
      EraseProof.TrM E B cv.levelParams .nil List.nil A A₀ ∧
      E[.nil] ⊢ A₀ : .sort u₀ ∧ E[.nil] ⊢ x₀ : A₀ := by
  obtain ⟨d, ci, hd, hty, hlp⟩ := h
  obtain ⟨-, -, hct⟩ := henv.lookup hE hd
  obtain ⟨T, t₀, hT, -, ht₀⟩ := hct
  obtain ⟨l, hl⟩ := ht₀.regular
  revert T t₀ l
  rw [hlp, hty]
  intro T t₀ hT ht₀ l hl
  exact ⟨T, t₀, l, hT, hl, ht₀⟩

/-- Soundness of the eraser's structural equality of levels (`Erasure.levelEqE`). -/
theorem levelEqE_soundR : ∀ {a b : Lean.Level}, Erasure.levelEqE a b = true → a = b
  | .zero, .zero, _ => rfl
  | .succ a, .succ b, h => by
    rw [Erasure.levelEqE] at h; rw [levelEqE_soundR h]
  | .max a b, .max c d, h => by
    rw [Erasure.levelEqE, Bool.and_eq_true] at h; rw [levelEqE_soundR h.1, levelEqE_soundR h.2]
  | .imax a b, .imax c d, h => by
    rw [Erasure.levelEqE, Bool.and_eq_true] at h; rw [levelEqE_soundR h.1, levelEqE_soundR h.2]
  | .param n, .param m, h => by
    rw [Erasure.levelEqE, decide_eq_true_eq] at h; rw [h]
  | .mvar ⟨n⟩, .mvar ⟨m⟩, h => by
    rw [Erasure.levelEqE, decide_eq_true_eq] at h; simp only at h; rw [h]
  | .zero, .succ _, h | .zero, .max .., h | .zero, .imax .., h | .zero, .param _, h
  | .zero, .mvar _, h | .succ _, .zero, h | .succ _, .max .., h | .succ _, .imax .., h
  | .succ _, .param _, h | .succ _, .mvar _, h | .max .., .zero, h | .max .., .succ _, h
  | .max .., .imax .., h | .max .., .param _, h | .max .., .mvar _, h | .imax .., .zero, h
  | .imax .., .succ _, h | .imax .., .max .., h | .imax .., .param _, h | .imax .., .mvar _, h
  | .param _, .zero, h | .param _, .succ _, h | .param _, .max .., h | .param _, .imax .., h
  | .param _, .mvar _, h | .mvar _, .zero, h | .mvar _, .succ _, h | .mvar _, .max .., h
  | .mvar _, .imax .., h | .mvar _, .param _, h => by simp [Erasure.levelEqE] at h

theorem levelsEqE_sound : ∀ {us vs : List Lean.Level}, Erasure.levelsEqE us vs = true → us = vs
  | [], [], _ => rfl
  | u :: us, v :: vs, h => by
    rw [Erasure.levelsEqE, Bool.and_eq_true] at h
    rw [levelEqE_soundR h.1, levelsEqE_sound h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [Erasure.levelsEqE] at h

theorem binderInfoEqE_sound {a b : Lean.BinderInfo} (h : Erasure.binderInfoEqE a b = true) :
    a = b := by
  cases a <;> cases b <;> simp_all [Erasure.binderInfoEqE]

theorem literalEqE_sound {a b : Lean.Literal} (h : Erasure.literalEqE a b = true) : a = b := by
  cases a <;> cases b <;> simp_all [Erasure.literalEqE]

/-- **Soundness of the eraser's structural equality of expressions.** -/
theorem exprEqE_sound : ∀ {a b : Lean.Expr}, Erasure.exprEqE a b = true → a = b := by
  intro a
  induction a with
  | bvar i => intro b h; cases b <;> simp_all [Erasure.exprEqE]
  | fvar _ => intro b h; cases b <;> simp [Erasure.exprEqE] at h
  | mvar _ => intro b h; cases b <;> simp [Erasure.exprEqE] at h
  | sort u =>
    intro b h; cases b <;> simp [Erasure.exprEqE] at h
    rw [levelEqE_soundR h]
  | const c us =>
    intro b h; cases b <;> simp [Erasure.exprEqE] at h
    obtain ⟨rfl, h⟩ := h
    rw [levelsEqE_sound h]
  | app f a ihf iha =>
    intro b h; cases b <;> simp [Erasure.exprEqE] at h
    rw [ihf h.1, iha h.2]
  | lam x t b bi iht ihb =>
    intro b' h; cases b' <;> simp [Erasure.exprEqE] at h
    obtain ⟨⟨⟨rfl, hbi⟩, ht⟩, hb⟩ := h
    rw [binderInfoEqE_sound hbi, iht ht, ihb hb]
  | forallE x t b bi iht ihb =>
    intro b' h; cases b' <;> simp [Erasure.exprEqE] at h
    obtain ⟨⟨⟨rfl, hbi⟩, ht⟩, hb⟩ := h
    rw [binderInfoEqE_sound hbi, iht ht, ihb hb]
  | letE x t v b nd iht ihv ihb =>
    intro b' h; cases b' <;> simp [Erasure.exprEqE] at h
    obtain ⟨⟨⟨⟨rfl, rfl⟩, ht⟩, hv⟩, hb⟩ := h
    rw [iht ht, ihv hv, ihb hb]
  | lit l =>
    intro b h; cases b <;> simp [Erasure.exprEqE] at h
    rw [literalEqE_sound h]
  | mdata _ _ _ => intro b h; cases b <;> simp [Erasure.exprEqE] at h
  | proj S i e ih =>
    intro b h; cases b <;> simp [Erasure.exprEqE] at h
    obtain ⟨⟨rfl, rfl⟩, he⟩ := h
    rw [ih he]

/-- **Soundness of `closedConstE`.** -/
theorem closedConstE_sound {P : List Lean.ConstantInfo} {cv : Lean.ConstructorVal}
    {A : Lean.Expr} (h : Erasure.closedConstE P cv A = true) : LeanFieldClosed P cv A := by
  unfold Erasure.closedConstE at h
  obtain ⟨ci, -, h⟩ := List.any_eq_true.1 h
  split at h
  · rename_i ci' hf
    rw [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨ci.name, ci', hf, exprEqE_sound h.1, h.2⟩
  · cases h

/-- **A Lean field type in the condition of route 6 at a constructor, with closed fields**:
`LeanFieldInhP` or `LeanFieldClosed`. -/
def LeanFieldInhPC (P : List Lean.ConstantInfo) (cv : Lean.ConstructorVal) (A : Lean.Expr) :
    Prop :=
  LeanFieldInhP P cv A ∨ LeanFieldClosed P cv A

/-- **`ctorTeleSorts_of_lookup` at `LeanFieldInhPC`**: `ctorTeleSorts_of_lookupC` with
`entryInh_of_leanFieldInh` and `closedData_of_lookup`. -/
theorem ctorTeleSorts_of_lookupPC (hE : EnvWF E) {B : EraseProof.Binds ζ}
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
                some (.forallE x A b bi) ∧ LeanFieldInhPC P cv A) →
        ∀ {ℓ : Nat} (ls : Fin ι.nlevels → Level ℓ), CtorTeleSorts E η s k ls) := by
  obtain ⟨ι, η, s, k, order, hB, H⟩ :=
    ctorTeleSorts_of_lookupC hE henv hc hpos hnd hpeel (fun _ => False)
  refine ⟨ι, η, s, k, order, hB, fun hL ℓ ls => H (fun π πinv hπ j hj o ho hor => ?_) ls⟩
  obtain ⟨x, A, b, bi, hpj, (hA | hS) | hC⟩ := hL π πinv hπ j hj o ho hor
  · exact ⟨x, A, b, bi, hpj, .inl fun hA' => entryInh_of_leanFieldInh hE henv hA hA'⟩
  · exact ⟨x, A, b, bi, hpj, .inr (.inr (.inl hS))⟩
  · exact ⟨x, A, b, bi, hpj, .inr (.inr (.inr (closedData_of_lookup hE henv hC)))⟩

end Middle.Feat.BrecOn
