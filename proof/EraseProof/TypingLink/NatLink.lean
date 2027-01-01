import EraseProof.TypingLink.Stage
import EraseProof.TypingLink.OldHead

/-!
# Hole 6: `Nat` is bound to a block with the signature of `Nat`

The counts of `NatShape` leave one question: is the field of `Nat.succ` a recursive field of Metalean's block, or an ordinary field whose
type is convertible to `Nat`? The type of an ordinary field is over the heads before the block, so it is not convertible to the new
head (`ind_old`).
-/

set_option autoImplicit false

namespace TypingLink

open Metalean (Sigs Sig Env Ctx Head ConstKind Expr Defeq EnvWF EntryWF Level Inductive IndSig Entry TypeEq)
open Lean (ConstantInfo InductiveVal ConstructorVal RecursorVal)
open EraseProof (TrM ProgEnv Binds MBinding findDecl IndBlock ConstTyped SatTr)
open EraseProof.Test.NVL (nSig mN)

variable {ζ : Sigs}

/-- The block at a head comes from an environment without this head. -/
theorem block_before {ι : IndSig} : ∀ {ζ : Sigs} (E : Env ζ) (η : Head ζ (.inductive ι)),
    ∃ (ζ₀ : Sigs) (E₀ : Env ζ₀) (pre : E₀.as ⟶ E.as) (I₀ : Inductive ζ₀ ι), (E.get η).block = I₀.map pre.sigs ∧
      ∀ η₀ : Head ζ₀ (.inductive ι), η₀.map pre.sigs ≠ η
  | _, .snoc E ent, .here => by
    refine ⟨_, E, .step .refl, ent.block, block_map _ ent, fun η₀ h => ?_⟩
    cases h
  | _, .snoc E ent, .there η => by
    obtain ⟨ζ₀, E₀, pre, I₀, h1, h2⟩ := block_before E η
    refine ⟨ζ₀, E₀, .step pre, I₀, ?_, fun η₀ h => ?_⟩
    · show ((E.get η).map _).block = _
      rw [block_map, h1]
      exact ((Inductive.functor ι).map_comp_apply pre.sigs (.step .refl) I₀).symm
    · exact h2 η₀ (Head.there.inj h)

/-- The type of the first ordinary field of a block without parameters is not convertible to a type of the block. -/
theorem ordinary_ne_ind {E : Env ζ} (hE : EnvWF E) {ι : IndSig} (hp : ι.nparams = 0) (η : Head ζ (.inductive ι)) {s : Fin ι.nsorts}
    {c : Fin (ι.nctors s)} (f : Fin (ι.ctors s c).nfields) (hf : f.val = 0) {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok)
    {ls ls' : Fin ι.nlevels → Level ℓ} (σ : Metalean.Subst ζ ℓ (ι.nparams + f.val) n) {t : Fin ι.nsorts} {ps : Fin ι.nparams → Expr ζ ℓ n}
    {is : Fin (ι.nindices t) → Expr ζ ℓ n} :
    ¬ E[Γ] ⊢ (((E.get η).block.ctors s c).ordinary f).type{ls}.subst σ ≡ .ind η t ls' ps is typ := by
  intro h
  obtain ⟨ζ₀, E₀, pre, I₀, h1, h2⟩ := block_before E η
  have ho : Old pre ((((E.get η).block.ctors s c).ordinary f).type{ls}.subst σ) := by
    refine ⟨((I₀.ctors s c).ordinary f).type{ls}.subst fun i => absurd i.isLt (by omega), ?_⟩
    rw [Expr.map_subst, Expr.map_instL, h1]
    congr 1
    funext i; exact absurd i.isLt (by omega)
  obtain ⟨η₀, h3⟩ := ind_old hE pre hΓ ho h
  exact h2 η₀ h3

theorem pi_isForall {ℓ : Nat} : ∀ {n m : Nat} (Θ : Ctx ζ ℓ n m) (T : Expr ζ ℓ m), (∃ A C, T = .forallE A C) → ∃ A C, Θ.pi T = .forallE A C
  | _, _, .nil, _, h => h
  | _, _, .snoc Θ A, T, _ => pi_isForall Θ (.forallE A T) ⟨_, _, rfl⟩

/-- A telescope that is not empty is not convertible to an inductive type. -/
theorem pi_ne_ind {E : Env ζ} (hE : EnvWF E) {ℓ n : Nat} {Γ : Ctx ζ ℓ 0 n} (hΓ : E[Γ] ⊢ ok) {k : Nat} (hk : k ≠ 0) (Θ : Ctx ζ ℓ n (n + k))
    (T : Expr ζ ℓ (n + k)) {ι : IndSig} {η : Head ζ (.inductive ι)} {t : Fin ι.nsorts} {ls : Fin ι.nlevels → Level ℓ}
    {ps : Fin ι.nparams → Expr ζ ℓ n} {is : Fin (ι.nindices t) → Expr ζ ℓ n} : ¬ E[Γ] ⊢ Θ.pi T ≡ .ind η t ls ps is typ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  cases Θ with
  | snoc Θ A =>
    obtain ⟨A', C, h⟩ := pi_isForall Θ (.forallE A T) ⟨_, _, rfl⟩
    show ¬ E[Γ] ⊢ Metalean.Ctx.pi (.forallE A T) Θ ≡ _ typ
    rw [h]
    exact EraseProof.TypeEq.forallE_ne_ind hE hΓ

/-- A constant bound to a type without parameters and indices. -/
theorem trM_ind0 {E : Env ζ} {B : Binds ζ} {lps : List Lean.Name} {n : Nat} {Γ : Ctx ζ lps.length 0 n} {Δ} {c : Lean.Name}
    {us : List Lean.Level} {t : Expr ζ lps.length n} (h : TrM E B lps Γ Δ (.const c us) t) {ι : IndSig} {η : Head ζ (.inductive ι)}
    {s : Fin ι.nsorts} (hb : B c = some (.ind η s)) (h0 : ι.nparams + ι.nindices s = 0) : ∃ ls ps is, t = .ind η s ls ps is := by
  have h := EraseProof.RegisterInd.satTr_of_const_ind h hb
  generalize hA : List.nil = as at h
  cases h with
  | indSat ps is rest hls =>
    have hr : rest = List.nil := by
      have h3 := congrArg List.length hA
      simp at h3
      exact List.eq_nil_of_length_eq_zero (by omega)
    subst hr
    exact ⟨_, _, _, rfl⟩
  | indEta _ hlt => omega

/-- A constant bound to a constructor with fields is its η-term. -/
theorem trM_ctor0 {E : Env ζ} {B : Binds ζ} {lps : List Lean.Name} {n : Nat} {Γ : Ctx ζ lps.length 0 n} {Δ} {c : Lean.Name}
    {us : List Lean.Level} {t : Expr ζ lps.length n} (h : TrM E B lps Γ Δ (.const c us) t) {ι : IndSig} {η : Head ζ (.inductive ι)}
    {s : Fin ι.nsorts} {k : Fin (ι.nctors s)} {o : List Nat} (hb : B c = some (.ctor η s k o))
    (h0 : (ι.ctors s k).nfields + (ι.ctors s k).nrecFields ≠ 0) :
    ∃ t₁ ls, EraseProof.TrLevels lps us ι.nlevels = some ls ∧
      Metalean.Frontend.ctorTerm (E.get η).block η s k ls o = .ok t₁ ∧ t = t₁.wkClosed := by
  generalize he : Lean.Expr.const c us = e at h
  cases h with
  | const hb' _ => cases he; rw [hb] at hb'; cases hb'
  | special hb' _ hlen _ hsat =>
    obtain ⟨rfl, rfl, rfl⟩ := EraseProof.SrcDefeq.spine_const he.symm
    rw [hb] at hb'
    cases hb'
    obtain rfl := List.eq_nil_of_length_eq_zero hlen.symm
    generalize hA : List.nil = as at hsat
    cases hsat with
    | ctorSat ps fs rest fds recFds _ hfl =>
      have := congrArg List.length hA
      simp at this; omega
    | ctorEta hls _ hct => subst hA; exact ⟨_, _, hls, hct, rfl⟩
  | _ => cases he

/-- **The field of a constructor `c : T → T` with one field is a recursive field without arguments**, when `T` has no parameters. -/
theorem succ_recursive {E : Env ζ} {B : Binds ζ} (hE : EnvWF E) {v : ConstructorVal} (ht : ConstTyped E B (.ctorInfo v)) {T : Lean.Name}
    {us us' : List Lean.Level} {n : Lean.Name} {bi} (hty : v.type = .forallE n (.const T us) (.const T us') bi) {ι : IndSig}
    {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)} {o : List Nat} (hB : B v.name = some (.ctor η s c o))
    (hT : B T = some (.ind η s)) (hp : ι.nparams = 0) (hi : ι.nindices s = 0)
    (hf : (ι.ctors s c).nfields + (ι.ctors s c).nrecFields = 1) :
    (ι.ctors s c).nfields = 0 ∧ ∀ r, (ι.ctors s c).recursiveArity r = 0 := by
  obtain ⟨X, t₀, hX, h0, htt⟩ := ht
  change TrM E B v.levelParams .nil List.nil v.type X at hX
  change TrM E B v.levelParams .nil List.nil (.const v.name _) t₀ at h0
  -- the type is `Π (_ : ind η s), ind η s`
  rw [hty] at hX
  obtain ⟨A, C, rfl, hA⟩ : ∃ A C, X = .forallE A C ∧ TrM E B v.levelParams .nil List.nil (.const T us) A := by
    generalize he : Lean.Expr.forallE n (.const T us) (.const T us') bi = e at hX
    cases hX with
    | forallE hA _ => cases he; exact ⟨_, _, rfl, hA⟩
    | special => exact absurd he (EraseProof.ne_mkAppN_const fun _ _ h => by cases h)
    | _ => cases he
  obtain ⟨ls₁, ps₁, is₁, rfl⟩ := trM_ind0 hA hT (by omega)
  -- the constructor is its η-term
  obtain ⟨t₁, ls, hls, hct, h1⟩ := trM_ctor0 h0 hB (by omega)
  obtain rfl : t₀ = t₁ := h1
  -- applied to a variable it is a constructor node over the variable
  let N : Expr ζ v.levelParams.length 0 := .ind η s ls₁ ps₁ is₁
  let Γ : Ctx ζ v.levelParams.length 0 1 := Ctx.nil.snoc N
  obtain ⟨_, hTy⟩ := htt.regular
  obtain ⟨hN, -⟩ := hTy.forallE_inv
  have hΓ : E[Γ] ⊢ ok := .snoc .nil hN
  have hx : E[Γ] ⊢ .var 0 : N.wk := hΓ.var 0
  obtain ⟨C', hfn⟩ : ∃ C', E[Γ] ⊢ t₀.wkClosed : .forallE N.wk C' := ⟨_, htt.wk N⟩
  have happ := EraseProof.Test.NV1.app_typed hfn hx
  obtain ⟨t', hsat, hred⟩ := EraseProof.ctorEta_sat (E := E) hls hct (List.cons (.var (0 : Fin 1)) List.nil) (by simp; omega)
  have ht' := (Metalean.WHRedS.defeq hE hΓ hred happ).right
  -- each field is the variable, whose type is `ind η s`
  have key : ∀ (A : Expr ζ v.levelParams.length 1) (a : Expr ζ v.levelParams.length 1), E[Γ] ⊢ a ≡ .var 0 : A → E[Γ] ⊢ A ≡ N.wk typ :=
    fun A a h => Defeq.uniqTy hE hΓ h.right hx
  generalize hA : [Expr.var (0 : Fin 1)] = as at hsat
  cases hsat with
  | ctorEta _ hlt _ => subst hA; simp at hlt; omega
  | ctorSat ps fs rest fds recFds _ hfl _ hord =>
    have hall : ∀ a ∈ fs, a = .var 0 := fun a ha => by
      have : a ∈ [Expr.var (0 : Fin 1)] := by rw [hA]; simp [ha]
      simpa using this
    have hfa : ∀ q, Fin.append fds recFds q = .var 0 := fun q => by
      obtain ⟨j, a, -, h1, h2⟩ := hord q
      rw [h2]; exact hall a (List.mem_of_getElem? h1)
    have hrest : rest = List.nil := by
      have := congrArg List.length hA
      simp at this
      exact List.eq_nil_of_length_eq_zero (by omega)
    subst hrest
    obtain ⟨ps', fds', recFds', -, h1, h2, -⟩ := Defeq.ctor_inv ht'
    have hz : (ι.ctors s c).nfields = 0 := by
      by_contra hne
      have h3 := h1 ⟨0, by omega⟩
      have h4 := hfa (Fin.castAdd _ ⟨0, by omega⟩)
      rw [Fin.append_left] at h4
      rw [h4] at h3
      exact ordinary_ne_ind hE hp η _ rfl hΓ _ (key _ _ h3)
    refine ⟨hz, fun r => ?_⟩
    by_contra hne
    have h3 := h2 r
    have h4 := hfa (Fin.natAdd _ r)
    rw [Fin.append_right] at h4
    rw [h4] at h3
    exact pi_ne_ind hE hΓ hne _ _ (key _ _ h3)

/-- A signature with the counts of `Nat` is the one of `Nat`. -/
theorem sig_eq_nSig (ι : IndSig) (h1 : ι.nlevels = 0) (h2 : ι.nparams = 0) (h3 : ι.nsorts = 1) (h4 : ∀ s, ι.nindices s = 0)
    (h5 : ∀ s, ι.nctors s = 2) (h6 : ∀ s (c : Fin (ι.nctors s)), c.val = 0 → (ι.ctors s c).nfields = 0 ∧ (ι.ctors s c).nrecFields = 0)
    (h7 : ∀ s (c : Fin (ι.nctors s)), c.val = 1 → (ι.ctors s c).nfields = 0 ∧ (ι.ctors s c).nrecFields = 1 ∧
      ∀ r, (ι.ctors s c).recursiveArity r = 0) : ι = nSig := by
  obtain ⟨nl, np, ns, ni, nc, cs⟩ := ι
  dsimp only at *
  subst h1 h2 h3
  obtain rfl : ni = fun _ => 0 := funext h4
  obtain rfl : nc = fun _ => 2 := funext h5
  congr
  funext s c
  match c with
  | ⟨0, _⟩ =>
    obtain ⟨a, b⟩ := h6 s ⟨0, by omega⟩ rfl
    generalize cs s _ = x at a b
    obtain ⟨nf, nr, ra, rt⟩ := x
    dsimp only at a b
    subst a b
    congr <;> funext i <;> exact i.elim0
  | ⟨1, _⟩ =>
    obtain ⟨a, b, d⟩ := h7 s ⟨1, by omega⟩ rfl
    generalize cs s _ = x at a b d
    obtain ⟨nf, nr, ra, rt⟩ := x
    dsimp only at a b d
    subst a b
    congr
    · funext i; rw [d i]; fin_cases i; rfl
    · funext i; exact Subsingleton.elim _ _

/-- **Hole 6, closed.** -/
theorem natLink : NatLink := by
  intro P ζ E B hP hE hS
  obtain ⟨v, hv, hall, hct, hlp, hnp, hni⟩ := hS.ind
  obtain ⟨vz, hz, -, hzf⟩ := hS.zero
  obtain ⟨vs, nm, bi, hs, hsf, hsty⟩ := hS.succ
  obtain ⟨ι, η, s, hB, h1, h2, h3⟩ := hP.lookup_ind hv
  obtain ⟨lps, Is, Cs, Rs, orders, ⟨_, _, _, _, hblk⟩, -, hfd, -, hind, -⟩ := EraseProof.CasesWhred.ProgEnv.block hP η
  have hIs : Is s = v := by
    have h4 := hfd (.inductInfo (Is s)) (by simp [IndBlock.decls, List.mem_ofFn])
    have h5 : (ConstantInfo.inductInfo (Is s)).name = ``Nat := (hind _ _ hB).symm
    rw [h5, hv] at h4
    exact (ConstantInfo.inductInfo.inj (Option.some.inj h4)).symm
  obtain ⟨-, hl, ha, -, -, hc, -⟩ := hblk.ind s
  rw [hIs] at hl ha hc
  have hns : ι.nsorts = 1 := by
    have := congrArg List.length (hall.symm.trans ha); simpa using this.symm
  have hnc : ι.nctors s = 2 := by
    have := congrArg List.length (hct.symm.trans hc); simpa using this.symm
  have hnl : ι.nlevels = 0 := by rw [← hblk.levels, ← hl, hlp]; rfl
  have hu : ∀ t, t = s := fun t => Fin.ext (by omega)
  have hC : ∀ k, .ctorInfo (Cs s k) ∈ IndBlock.decls Is Cs Rs := fun k => by
    simp only [IndBlock.decls, List.mem_append, List.mem_flatten, List.mem_ofFn]
    exact .inl (.inr ⟨_, ⟨s, rfl⟩, List.mem_ofFn.mpr ⟨k, rfl⟩⟩)
  have hname : ∀ k : Fin (ι.nctors s), [``Nat.zero, ``Nat.succ][k.val]? = some (Cs s k).name := fun k => by
    rw [hct.symm.trans hc]; simp
  have hCz : ∀ k : Fin (ι.nctors s), k.val = 0 → Cs s k = vz := fun k hk => by
    have h4 := hfd _ (hC k)
    have h5 := hname k
    rw [hk] at h5
    have h6 : (ConstantInfo.ctorInfo (Cs s k)).name = ``Nat.zero := (Option.some.inj h5).symm
    rw [h6, hz] at h4
    exact (ConstantInfo.ctorInfo.inj (Option.some.inj h4)).symm
  have hCs : ∀ k : Fin (ι.nctors s), k.val = 1 → Cs s k = vs := fun k hk => by
    have h4 := hfd _ (hC k)
    have h5 := hname k
    rw [hk] at h5
    have h6 : (ConstantInfo.ctorInfo (Cs s k)).name = ``Nat.succ := (Option.some.inj h5).symm
    rw [h6, hs] at h4
    exact (ConstantInfo.ctorInfo.inj (Option.some.inj h4)).symm
  have hι : ι = nSig := by
    refine sig_eq_nSig ι hnl (h1.symm.trans hnp) hns (fun t => by rw [hu t, ← h2, hni]) (fun t => by rw [hu t, hnc]) ?_ ?_
    · intro t k hk
      obtain rfl := hu t
      have h4 := (hblk.ctor t k).2.2.2.2.2.1
      rw [hCz k hk, hzf] at h4
      omega
    · intro t k hk
      obtain rfl := hu t
      have h4 := (hblk.ctor t k).2.2.2.2.2.1
      rw [hCs k hk, hsf] at h4
      obtain ⟨ι', η', s', k', o, hB', hk', -, -, -, hI⟩ := hP.lookup_ctor hs
      have hin : vs.induct = ``Nat := by
        have h5 := (hblk.ctor t k).2.2.1
        have h6 : (Is t).name = ``Nat := (hind _ _ hB).symm
        rw [hCs k hk, h6] at h5; exact h5
      rw [hin, hB] at hI
      cases hI
      have hkk : k' = k := Fin.ext (by
        have h5 := (hblk.ctor t k).2.2.2.1
        rw [hCs k hk] at h5; omega)
      subst hkk
      obtain ⟨-, -, hty⟩ := hP.lookup hE hs
      have hn : vs.name = ``Nat.succ := (EraseProof.findDecl_eq_some hs).2
      obtain ⟨h5, h6⟩ := succ_recursive hE hty hsty (hn ▸ hB') hB (h1.symm.trans hnp) (h2.symm.trans hni) h4.symm
      exact ⟨h5, by omega, h6⟩
  subst hι
  exact ⟨η, by rw [hB]; congr 2; exact Subsingleton.elim (α := Fin 1) _ _⟩

end TypingLink
