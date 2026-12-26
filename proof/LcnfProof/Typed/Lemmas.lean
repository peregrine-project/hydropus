import LcnfProof.Typed.Judgement
import LcnfProof.Sim.Simulation

/-!
# Lemmas on the typing judgement: inversion, environments, arguments, alternatives
-/

open Lean Lean.Compiler.LCNF

namespace LcnfProof.Typed

open Sim (ctorInduct inductOf propLike allErased)

section
variable {S : Sig}

theorem Res.bind_ok' {α β} {x : Res α} {f : α → Res β} {b : β} (h : (x >>= f) = .ok b) :
    ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | ok a => exact ⟨a, rfl, h⟩
  | stuck => cases h
  | timeout => cases h

theorem Res.ofOption_ok' {α} {o : Option α} {a : α} (h : Res.ofOption o = .ok a) : o = some a := by
  cases o with
  | some b => cases h; rfl
  | none => cases h

/-! ## Subsumption -/

theorem VT.mono {v : Val} {A B : Ty} (h : VT S v A) (hl : Le A B) : VT S v B := by
  rcases hl with hl | hl
  · subst hl; exact .top
  · subst hl; exact h

/-! ## Lists of typed values -/

theorem VTs.length : ∀ {vs : List Val} {As : List Ty}, VTs S vs As → vs.length = As.length
  | _, _, .nil => rfl
  | _, _, .cons _ h => by simp [VTs.length h]

theorem VTs.take : ∀ {vs : List Val} {As : List Ty}, VTs S vs As → ∀ k,
    VTs S (vs.take k) (As.take k)
  | _, _, .nil, k => by simpa using VTs.nil
  | _, _, .cons hv h, 0 => by simpa using VTs.nil
  | _, _, .cons hv h, k + 1 => .cons hv (VTs.take h k)

theorem VTs.drop : ∀ {vs : List Val} {As : List Ty}, VTs S vs As → ∀ k,
    VTs S (vs.drop k) (As.drop k)
  | _, _, .nil, k => by simpa using VTs.nil
  | _, _, .cons hv h, 0 => .cons hv h
  | _, _, .cons hv h, k + 1 => VTs.drop h k

theorem VTs.append : ∀ {vs ws : List Val} {As Bs : List Ty}, VTs S vs As → VTs S ws Bs →
    VTs S (vs ++ ws) (As ++ Bs)
  | _, _, _, _, .nil, h2 => h2
  | _, _, _, _, .cons hv h, h2 => .cons hv (VTs.append h h2)

theorem VTs.get : ∀ {vs : List Val} {As : List Ty}, VTs S vs As →
    ∀ i v, vs[i]? = some v → VT S v (As.getD i .top)
  | _, _, .nil, i, v, hv => by simp at hv
  | _, _, .cons hv h, 0, v, h' => by simp at h'; subst h'; simpa using hv
  | _, _, .cons hv h, i + 1, v, h' => by simpa using VTs.get h i v (by simpa using h')

theorem VTs.replicate_erased {As : List Ty} (h : ∀ A ∈ As, erasedOk S.F A = true) :
    VTs S (List.replicate As.length .erased) As := by
  induction As with
  | nil => exact .nil
  | cons A As ih =>
    exact .cons (.erased (h A (.head _))) (ih fun B hB => h B (.tail _ hB))

/-! ## Inversion -/

theorem VT.erased_inv {T : Ty} (h : VT S .erased T) :
    T = .top ∨ (∃ x, T = .var x) ∨ erasedOk S.F T = true := by
  cases h with
  | top => exact .inl rfl
  | var => exact .inr (.inl ⟨_, rfl⟩)
  | erased h => exact .inr (.inr h)

theorem VT.nat_inv {n : Nat} {T : Ty} (h : VT S (.nat n) T) :
    T = .top ∨ (∃ x, T = .var x) ∨ natOk T = true := by
  cases h with
  | top => exact .inl rfl
  | var => exact .inr (.inl ⟨_, rfl⟩)
  | nat h => exact .inr (.inr h)

theorem VT.ctor_inv {c : Name} {args : List Val} {t : Name} {as : List Ty}
    (h : VT S (.ctor c args) (.ind t as)) :
    t ≠ ``Nat ∧ ctorInduct S.F c = some t ∧ ∃ iv np nf, inductOf S.F t = some iv ∧
      c ∈ iv.ctors ∧ S.P.ctor? c = some (np, nf) ∧ args.length = np + nf ∧
      (t ≠ ``Decidable → propLike S.F t = true → allErased (args.drop np) = true) ∧
      VTs S (args.drop np) (fieldTy S c as) := by
  cases h with
  | ctor h1 h2 h3 h4 h5 h6 h7 h8 => exact ⟨h2, h1, _, _, _, h3, h4, h5, h6, h7, h8⟩

theorem VT.clo_inv {ρ : Env} {ps : List FVarId} {body : Code .pure} {T : Ty}
    (h : VT S (.clo ρ ps body) T) :
    T = .top ∨ (∃ x, T = .var x) ∨ ∃ Δ σ As B, EnvT S ρ Δ σ ∧ ps.length = As.length ∧ ps ≠ [] ∧
      CodeTy S (bindTy Δ ps As) body B ∧ T = arrows (As.map (·.subst σ)) (B.subst σ) := by
  cases h with
  | top => exact .inl rfl
  | var => exact .inr (.inl ⟨_, rfl⟩)
  | clo h1 h2 h3 h4 => exact .inr (.inr ⟨_, _, _, _, h1, h2, h3, h4, rfl⟩)

theorem VT.fn_inv {c : Name} {us : List Val} {T : Ty} (h : VT S (.fn c us) T) :
    T = .top ∨ (∃ x, T = .var x) ∨
    (∃ d body θ, S.P.decl? c = some d ∧ d.value = .code body ∧ us.length < d.params.size ∧
      VTs S us (((pTys S d.params).take us.length).map (·.subst θ)) ∧
      T = arrows (((pTys S d.params).drop us.length).map (·.subst θ)) ((declRet S d).subst θ)) ∨
    (∃ ar f As R, S.P.decl? c = none ∧ S.P.prim? c = some (ar, f) ∧ primSig c = some (As, R) ∧
      As.length = ar ∧ us.length < ar ∧ VTs S us (As.take us.length) ∧
      T = arrows (As.drop us.length) R) := by
  cases h with
  | top => exact .inl rfl
  | var => exact .inr (.inl ⟨_, rfl⟩)
  | fnDecl h1 h2 h3 h4 => exact .inr (.inr (.inl ⟨_, _, _, h1, h2, h3, h4, rfl⟩))
  | fnPrim h1 h2 h3 h4 h5 h6 => exact .inr (.inr (.inr ⟨_, _, _, _, h1, h2, h3, h4, h5, h6, rfl⟩))

/-! ## Environments -/

theorem TCtx.find?_cons (x y : FVarId) (b : Bnd) (Δ : TCtx) :
    TCtx.find? ((x, b) :: Δ) y = if x = y then some b else TCtx.find? Δ y := by
  by_cases h : x = y
  · subst h; simp [TCtx.find?]
  · simp [TCtx.find?, h]

theorem EnvT.find_val {σ : FVarId → Ty} {x : FVarId} {T : Ty} : ∀ {ρ : Env} {Δ : TCtx},
    EnvT S ρ Δ σ → Δ.find? x = some (.val T) → ∃ v, ρ.find? x = some v ∧ VT S v (T.subst σ)
  | _, _, .nil, hx => by simp [TCtx.find?] at hx
  | _, _, .val hv h, hx => by
    rw [TCtx.find?_cons] at hx
    rw [Sim.Env.find?_cons]
    split at hx
    · rename_i hy; simp only [hy, ite_true]
      simp only [Option.some.injEq, Bnd.val.injEq] at hx
      subst hx; exact ⟨_, rfl, hv⟩
    · rename_i hy; simp only [hy, ite_false]; exact EnvT.find_val h hx
  | _, _, .jp h _ _, hx => by
    rw [TCtx.find?_cons] at hx
    rw [Sim.Env.find?_cons]
    split at hx
    · cases hx
    · rename_i hy; simp only [hy, ite_false]; exact EnvT.find_val h hx

theorem EnvT.find_jp {σ : FVarId → Ty} {x : FVarId} {As : List Ty} {B : Ty} :
    ∀ {ρ : Env} {Δ : TCtx}, EnvT S ρ Δ σ → Δ.find? x = some (.jp As B) →
    ∃ ρ' Δ' ps body, ρ.find? x = some (.clo ρ' ps body) ∧ EnvT S ρ' Δ' σ ∧
      ps.length = As.length ∧ CodeTy S (bindTy Δ' ps As) body B
  | _, _, .nil, hx => by simp [TCtx.find?] at hx
  | _, _, .val hv h, hx => by
    rw [TCtx.find?_cons] at hx
    rw [Sim.Env.find?_cons]
    split at hx
    · cases hx
    · rename_i hy; simp only [hy, ite_false]; exact EnvT.find_jp h hx
  | _, _, .jp h1 h2 h3, hx => by
    rw [TCtx.find?_cons] at hx
    rw [Sim.Env.find?_cons]
    split at hx
    · rename_i hy; simp only [hy, ite_true]
      simp only [Option.some.injEq, Bnd.jp.injEq] at hx
      obtain ⟨rfl, rfl⟩ := hx
      exact ⟨_, _, _, _, rfl, h1, h2, h3⟩
    · rename_i hy; simp only [hy, ite_false]; exact EnvT.find_jp h1 hx

theorem bindTy_cons (Δ : TCtx) (p : FVarId) (ps : List FVarId) (A : Ty) (As : List Ty) :
    bindTy Δ (p :: ps) (A :: As) = bindTy ((p, .val A) :: Δ) ps As := by
  simp [bindTy]

theorem EnvT.bind {σ : FVarId → Ty} : ∀ {ρ : Env} {Δ : TCtx} (ps : List FVarId) {vs : List Val}
    {As : List Ty}, EnvT S ρ Δ σ → VTs S vs (As.map (·.subst σ)) → ps.length = As.length →
    EnvT S (bindParams ρ ps vs) (bindTy Δ ps As) σ
  | ρ, Δ, [], vs, As, h, _, hl => by
    cases As with
    | nil => simpa [bindParams, bindTy] using h
    | cons => simp at hl
  | ρ, Δ, p :: ps, vs, As, h, hv, hl => by
    cases As with
    | nil => simp at hl
    | cons A As =>
      cases hv with
      | cons hv hvs =>
        rw [Sim.bindParams_cons, bindTy_cons]
        exact EnvT.bind ps (.val hv h) hvs (by simpa using hl)

theorem bindTy_append (Δ : TCtx) : ∀ (ps qs : List FVarId) (As Bs : List Ty), ps.length = As.length →
    bindTy (bindTy Δ ps As) qs Bs = bindTy Δ (ps ++ qs) (As ++ Bs)
  | [], qs, [], Bs, _ => by simp [bindTy]
  | p :: ps, qs, A :: As, Bs, hl => by
    simp only [List.cons_append, bindTy_cons]
    exact bindTy_append _ ps qs As Bs (by simpa using hl)
  | [], _, _ :: _, _, hl | _ :: _, _, [], _, hl => by simp at hl

/-! ## Arguments -/

theorem argVal_ty {ρ : Env} {Δ : TCtx} {σ : FVarId → Ty} (hρ : EnvT S ρ Δ σ) {a : Arg .pure}
    {A : Ty} (ha : ArgTy S Δ a A) {v : Val} (hv : argVal ρ a = .ok v) : VT S v (A.subst σ) := by
  cases ha with
  | fvar hx hl =>
    obtain ⟨w, hw, hwt⟩ := hρ.find_val hx
    simp only [argVal, hw] at hv; cases hv
    exact hwt.mono (hl.subst σ)
  | erased h => cases hv; exact .erased (erasedOk_subst _ _ h)
  | type h => cases hv; exact .erased (erasedOk_subst _ _ h)

theorem argVals_ty {ρ : Env} {Δ : TCtx} {σ : FVarId → Ty} (hρ : EnvT S ρ Δ σ) :
    ∀ {args : List (Arg .pure)} {As : List Ty}, ArgsTy S Δ args As → ∀ {vs : List Val},
    args.mapM (argVal ρ) = .ok vs → VTs S vs (As.map (·.subst σ))
  | [], _, .nil, vs, h => by cases h; exact .nil
  | a :: as, _, .cons ha has, vs, h => by
    rw [List.mapM_cons] at h
    obtain ⟨v, hv, h⟩ := Res.bind_ok' h
    obtain ⟨vs', hvs, h⟩ := Res.bind_ok' h
    cases h
    exact .cons (argVal_ty hρ ha hv) (argVals_ty hρ has hvs)

theorem appS_ty {ρ : Env} {Δ : TCtx} {σ : FVarId → Ty} (hρ : EnvT S ρ Δ σ) :
    ∀ {T : Ty} {args : List (Arg .pure)} {D : Ty}, AppS S Δ T args D → ∀ {vs : List Val},
    args.mapM (argVal ρ) = .ok vs →
    ∃ As R, T.subst σ = arrows As R ∧ VTs S vs As ∧ Le R (D.subst σ)
  | _, [], _, .nil hl, vs, h => by
    cases h; exact ⟨[], _, rfl, .nil, hl.subst σ⟩
  | _, a :: as, _, .cons ha has, vs, h => by
    rw [List.mapM_cons] at h
    obtain ⟨v, hv, h⟩ := Res.bind_ok' h
    obtain ⟨vs', hvs, h⟩ := Res.bind_ok' h
    cases h
    obtain ⟨As, R, hT, hvs', hl⟩ := appS_ty hρ has hvs
    exact ⟨_ :: As, R, by simp [Ty.subst, hT], .cons (argVal_ty hρ ha hv) hvs', hl⟩

theorem argVals_nonFVar {ρ : Env} : ∀ {args : List (Arg .pure)},
    (∀ a ∈ args, isFVarArg a = false) → ∀ {vs : List Val}, args.mapM (argVal ρ) = .ok vs →
    allErased vs = true
  | [], _, vs, h => by cases h; rfl
  | a :: as, ha, vs, h => by
    rw [List.mapM_cons] at h
    obtain ⟨v, hv, h⟩ := Res.bind_ok' h
    obtain ⟨vs', hvs, h⟩ := Res.bind_ok' h
    cases h
    have h1 := ha a (.head _)
    have h2 := argVals_nonFVar (fun b hb => ha b (.tail _ hb)) hvs
    cases a with
    | fvar => simp [isFVarArg] at h1
    | erased => cases hv; exact h2
    | type => cases hv; exact h2

theorem mapM_drop {ρ : Env} : ∀ (k : Nat) {args : List (Arg .pure)} {vs : List Val},
    args.mapM (argVal ρ) = .ok vs → (args.drop k).mapM (argVal ρ) = .ok (vs.drop k)
  | 0, _, _, h => h
  | k + 1, [], vs, h => by cases h; rfl
  | k + 1, a :: as, vs, h => by
    rw [List.mapM_cons] at h
    obtain ⟨v, hv, h⟩ := Res.bind_ok' h
    obtain ⟨vs', hvs, h⟩ := Res.bind_ok' h
    cases h
    exact mapM_drop k hvs

/-! ## Alternatives -/

theorem altFor_mem {alts : List (Alt .pure)} {c : Name} {ps : List FVarId} {code : Code .pure}
    (h : altFor alts c = some (ps, code)) :
    (∃ ps' h', Alt.alt c ps' code h' ∈ alts ∧ ps = altPs ps') ∨ (Alt.default code ∈ alts ∧ ps = []) := by
  unfold altFor Option.orElse at h
  split at h
  · rename_i x h1
    cases h
    obtain ⟨a, ha, hfa⟩ := List.exists_of_findSome?_eq_some h1
    left
    split at hfa
    · rename_i n ps' code' h'
      split at hfa
      · rename_i hn
        simp only [Option.some.injEq, Prod.mk.injEq] at hfa
        obtain ⟨rfl, rfl⟩ := hfa
        simp only [beq_iff_eq] at hn; subst hn
        exact ⟨ps', h', ha, rfl⟩
      · cases hfa
    · cases hfa
  · obtain ⟨a, ha, hfa⟩ := List.exists_of_findSome?_eq_some h
    right
    split at hfa
    · simp only [Option.some.injEq, Prod.mk.injEq] at hfa
      obtain ⟨rfl, rfl⟩ := hfa
      exact ⟨ha, rfl⟩
    · cases hfa

theorem onlyAlt_mem {alts : List (Alt .pure)} {ps : List FVarId} {code : Code .pure}
    (h : onlyAlt alts = some (ps, code)) :
    (∃ c ps' h', Alt.alt c ps' code h' ∈ alts ∧ ps = altPs ps') ∨ (Alt.default code ∈ alts ∧ ps = []) := by
  unfold onlyAlt at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .inl ⟨_, _, _, .head _, rfl⟩
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .inr ⟨.head _, rfl⟩
  · cases h

end

end LcnfProof.Typed
