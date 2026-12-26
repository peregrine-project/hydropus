import LcnfProof.Typed.Lemmas

/-!
# Type soundness: a successful run of a well-typed program is a run of `evalCodeT`

`sound : ProgTy S → PrimTy S → ∀ n, SAll S n`: for every clock `n`, a successful run of
`evalCode`, `evalLet`, `applyVal` on well-typed code (values) in a typed environment is a
successful run of `evalCodeT`, `evalLetT`, `applyValT` with the same result, and the result has
the type. By induction on the clock; one lemma per construct.
-/

open Lean Lean.Compiler.LCNF

namespace LcnfProof.Typed

open Sim (ctorInduct inductOf propLike allErased evalCodeT evalLetT applyValT evalDeclT)

def SCode (S : Sig) (n : Nat) : Prop :=
  ∀ ρ Δ σ c B r, EnvT S ρ Δ σ → CodeTy S Δ c B → evalCode S.P n ρ c = .ok r →
    evalCodeT S.F S.P n ρ c = .ok r ∧ VT S r (B.subst σ)

def SLet (S : Sig) (n : Nat) : Prop :=
  ∀ ρ Δ σ v D r, EnvT S ρ Δ σ → LetTy S Δ v D → evalLet S.P n ρ v = .ok r →
    evalLetT S.F S.P n ρ v = .ok r ∧ VT S r (D.subst σ)

def SApp (S : Sig) (n : Nat) : Prop :=
  ∀ f As R vs r, VT S f (arrows As R) → VTs S vs As → applyVal S.P n f vs = .ok r →
    applyValT S.F S.P n f vs = .ok r ∧ VT S r R

def SAll (S : Sig) (n : Nat) : Prop := SCode S n ∧ SLet S n ∧ SApp S n

theorem arrows_ne_top {As : List Ty} {R : Ty} (h : As ≠ []) : arrows As R ≠ .top := by
  cases As with
  | nil => exact absurd rfl h
  | cons => simp

theorem arrows_ne_var {As : List Ty} {R : Ty} (h : As ≠ []) (x : FVarId) : arrows As R ≠ .var x := by
  cases As with
  | nil => exact absurd rfl h
  | cons => simp

theorem take_append_left {α} (l1 l2 : List α) : (l1 ++ l2).take l1.length = l1 := by simp
theorem drop_append_left {α} (l1 l2 : List α) : (l1 ++ l2).drop l1.length = l2 := by simp

section
variable {S : Sig}

theorem vts_partial {L As : List Ty} {us vs : List Val}
    (hus : VTs S us (L.take us.length)) (hvs : VTs S vs As)
    (hA : (L.drop us.length).take vs.length = As) :
    VTs S (us ++ vs) (L.take (us ++ vs).length) := by
  rw [List.length_append, List.take_add, hA]
  exact hus.append hvs

theorem vts_full {L As : List Ty} {us vs : List Val}
    (hus : VTs S us (L.take us.length)) (hvs : VTs S vs As) (hu : us.length ≤ L.length)
    (hA : As.take (L.length - us.length) = L.drop us.length) :
    VTs S ((us ++ vs).take L.length) L ∧
      VTs S ((us ++ vs).drop L.length) (As.drop (L.length - us.length)) := by
  have hall := hus.append hvs
  have e : L.take us.length ++ As = L ++ As.drop (L.length - us.length) := by
    conv => lhs; rw [← List.take_append_drop (L.length - us.length) As, hA]
    rw [← List.append_assoc, List.take_append_drop]
  rw [e] at hall
  have hl : (us ++ vs).length = (L ++ As.drop (L.length - us.length)).length := by
    rw [← e, List.length_append, List.length_append, hvs.length]; simp; omega
  constructor
  · have := hall.take L.length
    rwa [take_append_left] at this
  · have := hall.drop L.length
    rwa [drop_append_left] at this

variable (hprog : ProgTy S) (hprim : PrimTy S)

/-- Application of a closure: partial, full and over-application. -/
theorem sApp_clo {n : Nat} (ih : SAll S n) {ρ : Env} {ps : List FVarId} {body : Code .pure}
    {As : List Ty} {R : Ty} {vs : List Val} {r : Val} (hne : vs ≠ [])
    (hf : VT S (.clo ρ ps body) (arrows As R)) (hvs : VTs S vs As)
    (h : applyVal S.P (n + 1) (.clo ρ ps body) vs = .ok r) :
    applyValT S.F S.P (n + 1) (.clo ρ ps body) vs = .ok r ∧ VT S r R := by
  have hAs : As ≠ [] := by
    intro e; subst e; cases hvs; exact hne rfl
  obtain ⟨v0, vs', rfl⟩ := List.exists_cons_of_ne_nil hne
  rcases hf.clo_inv with h1 | ⟨x, h1⟩ | ⟨Δ, σ, Ac, B, hρ, hlen, hpne, hbody, hT⟩
  · exact absurd h1 (arrows_ne_top hAs)
  · exact absurd h1 (arrows_ne_var hAs x)
  have hpe : ps.isEmpty = false := by cases ps <;> simp_all
  have hvl := hvs.length
  simp only [applyVal] at h
  simp only [applyValT, hpe, Bool.false_eq_true, ite_false]
  split at h
  · rename_i hlt
    cases h
    simp only [hlt, ↓reduceIte]
    refine ⟨trivial, ?_⟩
    generalize hk : (v0 :: vs').length = k at hlt hvl ⊢
    obtain ⟨h1, h2⟩ := arrows_eq_le hT.symm (by simp; omega)
    simp only [List.length_map, ← hvl] at h1 h2
    rw [h2, ← List.map_drop]
    refine .clo (Δ := bindTy Δ (ps.take k) (Ac.take k)) ?_ (by simp [hlen]) ?_ ?_
    · refine EnvT.bind _ hρ ?_ (by simp [hlen])
      rw [List.map_take, h1]; exact hvs
    · intro e; simp at e; omega
    · rw [bindTy_append _ _ _ _ _ (by simp [hlen]), List.take_append_drop, List.take_append_drop]
      exact hbody
  · rename_i hlt
    simp only [hlt, ↓reduceIte]
    obtain ⟨r1, h1, h2⟩ := Res.bind_ok' h
    obtain ⟨e1, e2⟩ := arrows_eq_ge hT.symm (by simp; omega)
    simp only [List.length_map] at e1 e2
    have hv1 := hvs.take ps.length
    rw [hlen, e1, ← hlen] at hv1
    have hρ' := EnvT.bind ps hρ hv1 hlen
    obtain ⟨t1, v1⟩ := ih.1 _ _ _ _ _ _ hρ' hbody h1
    rw [e2, ← hlen] at v1
    obtain ⟨t2, v2⟩ := ih.2.2 _ _ _ _ _ v1 (hvs.drop _) h2
    rw [t1]
    exact ⟨t2, v2⟩

include hprog in
/-- Application of a partial application of a declaration. -/
theorem sApp_fnDecl {n : Nat} (ih : SAll S n) {c : Name} {us : List Val} {d : Decl .pure}
    {body : Code .pure} {θ : FVarId → Ty} {As : List Ty} {R : Ty} {vs : List Val} {r : Val}
    (hne : vs ≠ []) (hd : S.P.decl? c = some d) (hb : d.value = .code body)
    (hlt : us.length < d.params.size)
    (hus : VTs S us (((pTys S d.params).take us.length).map (·.subst θ)))
    (hT : arrows As R = arrows (((pTys S d.params).drop us.length).map (·.subst θ))
      ((declRet S d).subst θ))
    (hvs : VTs S vs As) (h : applyVal S.P (n + 1) (.fn c us) vs = .ok r) :
    applyValT S.F S.P (n + 1) (.fn c us) vs = .ok r ∧ VT S r R := by
  obtain ⟨v0, vs', rfl⟩ := List.exists_cons_of_ne_nil hne
  have hpl : (pTys S d.params).length = d.params.size := by simp [pTys]
  have hdl : (declParams d).length = d.params.size := by simp [declParams]
  rw [List.map_take] at hus
  rw [List.map_drop] at hT
  generalize hL : (pTys S d.params).map (·.subst θ) = L at hus hT
  have hLl : L.length = d.params.size := by rw [← hL]; simp [hpl]
  have hvl := hvs.length
  simp only [applyVal, hd, hb] at h
  simp only [applyValT, hd, hb]
  generalize v0 :: vs' = vs at h hvs hvl ⊢
  split at h
  · rename_i hlt2
    cases h
    simp only [hlt2, ↓reduceIte]
    refine ⟨trivial, ?_⟩
    obtain ⟨h1, h2⟩ := arrows_eq_le hT.symm (by simp at hlt2 ⊢; omega)
    have hv := vts_partial hus hvs (by rw [hvl]; exact h1)
    have := VT.fnDecl (S := S) (θ := θ) hd hb hlt2 (by rw [List.map_take, hL]; exact hv)
    rw [List.map_drop, hL] at this
    have e : (L.drop us.length).drop As.length = L.drop (us ++ vs).length := by
      rw [List.drop_drop, List.length_append, hvl]
    rw [h2, e]; exact this
  · rename_i hge
    simp only [hge, ↓reduceIte]
    obtain ⟨r1, h1, h2⟩ := Res.bind_ok' h
    obtain ⟨e1, e2⟩ := arrows_eq_ge hT.symm (by simp at hge ⊢; omega)
    simp only [List.length_drop, hLl] at e1 e2
    obtain ⟨hv1, hv2⟩ := vts_full hus hvs (by omega) (by rw [hLl]; exact e1)
    rw [hLl] at hv1 hv2
    have hv1' : VTs S ((us ++ vs).take d.params.size) ((pTys S d.params).map (·.subst θ)) := by
      rw [hL]; exact hv1
    have hρ' := EnvT.bind (declParams d) (EnvT.nil (S := S) (σ := θ)) hv1' (by rw [hdl, hpl])
    obtain ⟨t1, v1⟩ := ih.1 _ _ _ _ _ _ hρ' (hprog c d hd body hb) h1
    rw [e2] at v1
    obtain ⟨t2, v2⟩ := ih.2.2 _ _ _ _ _ v1 hv2 h2
    rw [t1]
    exact ⟨t2, v2⟩

include hprim in
/-- Application of a partial application of a builtin. -/
theorem sApp_fnPrim {n : Nat} (ih : SAll S n) {c : Name} {us : List Val} {ar : Nat}
    {f : List Val → Option Val} {Ap : List Ty} {Rp : Ty} {As : List Ty} {R : Ty} {vs : List Val}
    {r : Val} (hne : vs ≠ []) (hd : S.P.decl? c = none) (hp : S.P.prim? c = some (ar, f))
    (hsig : primSig c = some (Ap, Rp)) (hlen : Ap.length = ar) (hlt : us.length < ar)
    (hus : VTs S us (Ap.take us.length)) (hT : arrows As R = arrows (Ap.drop us.length) Rp)
    (hvs : VTs S vs As) (h : applyVal S.P (n + 1) (.fn c us) vs = .ok r) :
    applyValT S.F S.P (n + 1) (.fn c us) vs = .ok r ∧ VT S r R := by
  obtain ⟨v0, vs', rfl⟩ := List.exists_cons_of_ne_nil hne
  have hvl := hvs.length
  simp only [applyVal, hd, hp] at h
  simp only [applyValT, hd, hp]
  generalize v0 :: vs' = vs at h hvs hvl ⊢
  split at h
  · rename_i hlt2
    cases h
    simp only [hlt2, ↓reduceIte]
    refine ⟨trivial, ?_⟩
    obtain ⟨h1, h2⟩ := arrows_eq_le hT.symm (by simp at hlt2 ⊢; omega)
    have hv := vts_partial hus hvs (by rw [hvl]; exact h1)
    have := VT.fnPrim (S := S) hd hp hsig hlen hlt2 hv
    have e : (Ap.drop us.length).drop As.length = Ap.drop (us ++ vs).length := by
      rw [List.drop_drop, List.length_append, hvl]
    rw [h2, e]; exact this
  · rename_i hge
    simp only [hge, ↓reduceIte]
    obtain ⟨r1, h1, h2⟩ := Res.bind_ok' h
    obtain ⟨e1, e2⟩ := arrows_eq_ge hT.symm (by simp at hge ⊢; omega)
    simp only [List.length_drop, hlen] at e1 e2
    obtain ⟨hv1, hv2⟩ := vts_full hus hvs (by omega) (by rw [hlen]; exact e1)
    rw [hlen] at hv1 hv2
    have v1 := hprim c ar f Ap Rp hp hsig _ _ hv1 (Res.ofOption_ok' h1)
    rw [e2] at v1
    obtain ⟨t2, v2⟩ := ih.2.2 _ _ _ _ _ v1 hv2 h2
    rw [h1]
    exact ⟨t2, v2⟩

include hprog hprim in
theorem sApp_succ {n : Nat} (ih : SAll S n) : SApp S (n + 1) := by
  intro f As R vs r hf hvs h
  cases vs with
  | nil =>
    cases hvs
    simp only [applyVal] at h; cases h
    exact ⟨by simp [applyValT], hf⟩
  | cons v0 vs' =>
    have hne : v0 :: vs' ≠ [] := by simp
    have hAs : As ≠ [] := by intro e; subst e; cases hvs
    cases f with
    | erased =>
      simp only [applyVal] at h; cases h
      refine ⟨by simp [applyValT], ?_⟩
      rcases hf.erased_inv with h1 | ⟨x, h1⟩ | h1
      · exact absurd h1 (arrows_ne_top hAs)
      · exact absurd h1 (arrows_ne_var hAs x)
      · exact .erased (erasedOk_arrows _ _ _ h1)
    | nat => simp [applyVal] at h
    | str => simp [applyVal] at h
    | ctor => simp [applyVal] at h
    | clo ρ ps body => exact sApp_clo ih hne hf hvs h
    | fn c us =>
      rcases hf.fn_inv with h1 | ⟨x, h1⟩ | ⟨d, body, θ, hd, hb, hlt, hus, hT⟩ |
          ⟨ar, f, Ap, Rp, hd, hp, hsig, hlen, hlt, hus, hT⟩
      · exact absurd h1 (arrows_ne_top hAs)
      · exact absurd h1 (arrows_ne_var hAs x)
      · exact sApp_fnDecl hprog ih hne hd hb hlt hus hT hvs h
      · exact sApp_fnPrim hprim ih hne hd hp hsig hlen hlt hus hT hvs h

end

theorem Res.ok_bind {α β} (a : α) (f : α → Res β) : (Res.ok a >>= f) = f a := rfl

theorem fieldTy_getD_subst (S : Sig) {c : Name} {i : Nat} (as : List Ty) (σ : FVarId → Ty)
    (hi : i < (ctorFields S.F c).length) :
    (fieldTy S c (Ty.substL σ as)).getD i .top = ((fieldTy S c as).getD i .top).subst σ := by
  simp only [fieldTy, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi,
    Option.map_some, Option.getD_some]
  rw [subst_ctorσ]

theorem fieldTy_subst (S : Sig) (c : Name) (as : List Ty) (σ : FVarId → Ty) :
    (fieldTy S c as).map (·.subst σ) = fieldTy S c (Ty.substL σ as) := by
  simp only [fieldTy, List.map_map]
  congr 1; funext A; exact subst_ctorσ A as σ

theorem primSig_closed {c : Name} {As : List Ty} {R : Ty} (h : primSig c = some (As, R))
    (σ : FVarId → Ty) : (arrows As R).subst σ = arrows As R := by
  unfold primSig at h
  repeat (split at h; (cases h; rfl))
  cases h

section
variable {S : Sig} (hprog : ProgTy S) (hprim : PrimTy S)

theorem sLet_app {n : Nat} (ih : SAll S n) {ρ : Env} {Δ : TCtx} {σ : FVarId → Ty} {v : Val}
    {T D : Ty} {args : List (Arg .pure)} {vs : List Val} {r : Val} (hρ : EnvT S ρ Δ σ)
    (hv : VT S v (T.subst σ)) (hap : AppS S Δ T args D) (hvs : args.mapM (argVal ρ) = .ok vs)
    (h : applyVal S.P n v vs = .ok r) :
    applyValT S.F S.P n v vs = .ok r ∧ VT S r (D.subst σ) := by
  obtain ⟨As, R, hT, hvs', hl⟩ := appS_ty hρ hap hvs
  rw [hT] at hv
  obtain ⟨t, v'⟩ := ih.2.2 _ _ _ _ _ hv hvs' h
  exact ⟨t, v'.mono hl⟩

include hprog in
theorem sLet_succ {n : Nat} (ih : SAll S n) : SLet S (n + 1) := by
  intro ρ Δ σ lv D r hρ ht h
  cases ht with
  | nat hn => simp only [evalLet] at h; cases h; exact ⟨rfl, .nat (natOk_subst σ hn)⟩
  | str => simp only [evalLet] at h; cases h; exact ⟨rfl, .str⟩
  | erased he => simp only [evalLet] at h; cases h; exact ⟨rfl, .erased (erasedOk_subst _ σ he)⟩
  | proj hx hiv hcs hpc hi hfl hle =>
    rename_i x s as iv c np nf i u
    obtain ⟨v, hv, hvt⟩ := hρ.find_val hx
    simp only [evalLet, hv] at h
    simp only [evalLetT, hv]
    split at h
    · rename_i c' args heq
      cases heq
      have hvt' : VT S (.ctor c' args) (.ind s (Ty.substL σ as)) := hvt
      obtain ⟨hsN, hci, iv', np', nf', hiv', hmem, hpc', hlen, -, hfs⟩ := hvt'.ctor_inv
      rw [hiv] at hiv'; cases hiv'
      rw [hcs] at hmem
      simp only [List.mem_singleton] at hmem; subst hmem
      rw [hpc] at hpc'; cases hpc'
      simp only [hpc] at h
      simp only [hci, beq_self_eq_true, ↓reduceIte, hpc]
      refine ⟨h, ?_⟩
      have hr := Res.ofOption_ok' h
      have := hfs.get i r (by rw [List.getElem?_drop]; exact hr)
      rw [fieldTy_getD_subst S as σ (by omega)] at this
      exact this.mono (hle.subst σ)
    · cases h
  | zero hpc hn =>
    simp only [evalLet] at h
    obtain ⟨vs, hvs, h⟩ := Res.bind_ok' h
    simp only [hpc] at h
    simp only [evalLetT]
    rw [hvs, Res.ok_bind]; simp only [hpc]
    split at h
    · rename_i hl
      simp only [hl, ↓reduceIte]
      simp only [mkCtor, ↓reduceIte] at h ⊢
      cases h
      exact ⟨rfl, .nat (natOk_subst σ hn)⟩
    · cases h
  | ctor hpc hz hs hci htN hiv hmem hfl hsz hprop hargs hle =>
    rename_i c np nf t iv us args u
    simp only [evalLet] at h
    obtain ⟨vs, hvs, h⟩ := Res.bind_ok' h
    simp only [hpc] at h
    simp only [evalLetT]
    rw [hvs, Res.ok_bind]; simp only [hpc]
    split at h
    · rename_i hl
      simp only [hl, ↓reduceIte]
      have hmk : mkCtor c vs = .ok (.ctor c vs) := by simp [mkCtor, hz, hs]
      rw [hmk] at h ⊢; cases h
      refine ⟨rfl, ?_⟩
      have hl' : vs.length = np + nf := by simpa using hl
      have hvs' : argVals ρ args = .ok vs := hvs
      unfold argVals at hvs'
      have hfs := argVals_ty hρ hargs (mapM_drop np hvs')
      rw [fieldTy_subst] at hfs
      have hv : VT S (.ctor c vs) (.ind t (Ty.substL σ (paramTys S args.toList np))) :=
        .ctor hci htN hiv hmem hpc hl' (fun _ hp => argVals_nonFVar (hprop hp) (mapM_drop np hvs')) hfs
      exact hv.mono (hle.subst σ)
    · cases h
  | declNoParams hpc hd hpe hap =>
    rename_i c d us args u
    simp only [evalLet] at h
    obtain ⟨vs, hvs, h⟩ := Res.bind_ok' h
    simp only [hpc, hd] at h
    simp only [evalLetT]
    rw [hvs, Res.ok_bind]; simp only [hpc, hd]
    split at h
    · rename_i body hb
      simp only [hb, hpe, ↓reduceIte] at h ⊢
      obtain ⟨v1, h1, h2⟩ := Res.bind_ok' h
      have hdp : declParams d = [] := by simp_all [declParams]
      have hpt : pTys S d.params = [] := by simp_all [pTys]
      have hbody := hprog c d hd body hb
      rw [hdp, hpt] at hbody
      obtain ⟨t1, v1t⟩ := ih.1 _ _ σ _ _ _ (EnvT.nil (S := S)) hbody h1
      rw [t1, Res.ok_bind]
      exact sLet_app ih hρ v1t hap hvs h2
    · cases h
  | decl hpc hd hpe hap =>
    rename_i c d us args u
    simp only [evalLet] at h
    obtain ⟨vs, hvs, h⟩ := Res.bind_ok' h
    simp only [hpc, hd] at h
    simp only [evalLetT]
    rw [hvs, Res.ok_bind]; simp only [hpc, hd]
    split at h
    · rename_i body hb
      simp only [hb, hpe, Bool.false_eq_true, ↓reduceIte] at h ⊢
      refine sLet_app ih hρ ?_ hap hvs h
      rw [arrows_subst, List.map_map]
      have := VT.fnDecl (S := S) (us := []) (θ := fun x => (instθ S (declParams d) args.toList x).subst σ)
        hd hb (by cases hp : d.params.size <;> simp_all) .nil
      simp only [List.length_nil, List.drop_zero] at this
      have e1 : ((fun x => Ty.subst σ x) ∘ fun x => Ty.subst (instθ S (declParams d) args.toList) x) =
          fun x => Ty.subst (fun x => Ty.subst σ (instθ S (declParams d) args.toList x)) x := by
        funext A; exact Ty.subst_subst _ _ A
      rw [e1, Ty.subst_subst]; exact this
    · cases h
  | prim hpc hd hp hsig hlen hpos hap =>
    rename_i c ar f As R us args u
    simp only [evalLet] at h
    obtain ⟨vs, hvs, h⟩ := Res.bind_ok' h
    simp only [hpc, hd] at h
    simp only [evalLetT]
    rw [hvs, Res.ok_bind]; simp only [hpc, hd]
    refine sLet_app ih hρ ?_ hap hvs h
    rw [primSig_closed hsig]
    have := VT.fnPrim (S := S) (us := []) hd hp hsig hlen (by simpa using hpos) .nil
    simpa using this
  | fvar hx hap =>
    rename_i f T args
    obtain ⟨v, hv, hvt⟩ := hρ.find_val hx
    simp only [evalLet] at h
    obtain ⟨vs, hvs, h⟩ := Res.bind_ok' h
    simp only [hv] at h
    simp only [evalLetT]
    rw [hvs, Res.ok_bind]; simp only [hv]
    exact sLet_app ih hρ hvt hap hvs h

end

/-! ## `cases` -/

section
variable {S : Sig}

theorem NatAltTy.inv_alt {Δ : TCtx} {n : Name} {ps : Array (Param .pure)} {k : Code .pure} {h}
    {B : Ty} (ht : NatAltTy S Δ (.alt n ps k h) B) :
    (n = ``Nat.zero ∧ CodeTy S Δ k B) ∨
    (n = ``Nat.succ ∧ ps.size = 1 ∧ natOk ((pTys S ps).getD 0 .top) = true ∧
      CodeTy S (bindTy Δ (altPs ps) (pTys S ps)) k B) := by
  cases ht with
  | zero hk => exact .inl ⟨rfl, hk⟩
  | succ h1 h2 h3 => exact .inr ⟨rfl, h1, h2, h3⟩

theorem NatAltTy.inv_default {Δ : TCtx} {k : Code .pure} {B : Ty}
    (ht : NatAltTy S Δ (.default k) B) : CodeTy S Δ k B := by
  cases ht with
  | default hk => exact hk

theorem AltTy.inv_alt {Δ : TCtx} {t : Name} {iv : InductiveVal} {as : List Ty} {c' : Name}
    {ps : Array (Param .pure)} {k : Code .pure} {h} {B : Ty}
    (ht : AltTy S Δ t iv as (.alt c' ps k h) B) :
    c' ∈ iv.ctors ∧ ∃ np nf, S.P.ctor? c' = some (np, nf) ∧ ps.size = nf ∧
      (ctorFields S.F c').length = nf ∧ List.Forall₂ Le (fieldTy S c' as) (pTys S ps) ∧
      (propLike S.F t = true → ∀ D ∈ pTys S ps, erasedOk S.F D = true) ∧
      CodeTy S (bindTy Δ (altPs ps) (pTys S ps)) k B := by
  cases ht with
  | alt h1 h2 h3 h4 h5 h6 h7 => exact ⟨h1, _, _, h2, h3, h4, h5, h6, h7⟩

theorem AltTy.inv_default {Δ : TCtx} {t : Name} {iv : InductiveVal} {as : List Ty} {k : Code .pure}
    {B : Ty} (ht : AltTy S Δ t iv as (.default k) B) : CodeTy S Δ k B := by
  cases ht with
  | default hk => exact hk

theorem VTs.mono : ∀ {vs : List Val} {As Bs : List Ty}, VTs S vs As → List.Forall₂ Le As Bs →
    VTs S vs Bs
  | _, _, _, .nil, .nil => .nil
  | _, _, _, .cons hv hvs, .cons hl hls => .cons (hv.mono hl) (VTs.mono hvs hls)

theorem forall₂_le_subst (σ : FVarId → Ty) : ∀ {As Bs : List Ty}, List.Forall₂ Le As Bs →
    List.Forall₂ Le (As.map (·.subst σ)) (Bs.map (·.subst σ))
  | _, _, .nil => .nil
  | _, _, .cons hl hls => .cons (hl.subst σ) (forall₂_le_subst σ hls)

theorem altPs_length (ps : Array (Param .pure)) : (altPs ps).length = (pTys S ps).length := by
  simp [altPs, pTys]

theorem bindTy_nil (Δ : TCtx) : bindTy Δ [] [] = Δ := rfl

theorem bindParams_nil (ρ : Env) (vs : List Val) : bindParams ρ [] vs = ρ := by
  simp [bindParams]

end

section
variable {S : Sig}

/-- `cases` on `Nat`. -/
theorem sCases_nat {n : Nat} (ih : SAll S n) {ρ : Env} {Δ : TCtx} {σ : FVarId → Ty}
    {c : Cases .pure} {B : Ty} {r : Val} {as : List Ty} (hρ : EnvT S ρ Δ σ)
    (hT : c.typeName = ``Nat) (hx : Δ.find? c.discr = some (.val (.ind ``Nat as)))
    (halts : ∀ alt ∈ c.alts.toList, NatAltTy S Δ alt B)
    (h : evalCode S.P (n + 1) ρ (.cases c) = .ok r) :
    evalCodeT S.F S.P (n + 1) ρ (.cases c) = .ok r ∧ VT S r (B.subst σ) := by
  obtain ⟨v, hv, hvt⟩ := hρ.find_val hx
  simp only [evalCode, hv] at h
  simp only [evalCodeT, hv]
  split at h
  · rename_i ctor args heq
    cases heq
    obtain ⟨hne, -⟩ := VT.ctor_inv (as := Ty.substL σ as) hvt
    exact absurd rfl hne
  · rename_i heq
    cases heq
    simp only [hT, beq_self_eq_true, ↓reduceIte]
    split at h
    · rename_i ps code halt
      simp only [halt]
      rcases altFor_mem halt with ⟨ps', h', hmem, rfl⟩ | ⟨hmem, rfl⟩
      · rcases (halts _ hmem).inv_alt with ⟨-, hk⟩ | ⟨he, -⟩
        · exact ih.1 _ _ _ _ _ _ hρ hk h
        · exact absurd he (by decide)
      · exact ih.1 _ _ _ _ _ _ hρ (halts _ hmem).inv_default h
    · cases h
  · rename_i m heq
    cases heq
    simp only [hT, beq_self_eq_true, ↓reduceIte]
    split at h
    · rename_i ps code halt
      simp only [halt]
      rcases altFor_mem halt with ⟨ps', h', hmem, rfl⟩ | ⟨hmem, rfl⟩
      · rcases (halts _ hmem).inv_alt with ⟨he, -⟩ | ⟨-, hsz, hn, hk⟩
        · exact absurd he (by decide)
        · have hpl : (pTys S ps').length = 1 := by simp [pTys, hsz]
          obtain ⟨A, hA⟩ : ∃ A, pTys S ps' = [A] := by
            match hp : pTys S ps', hpl with
            | [A], _ => exact ⟨A, rfl⟩
          rw [hA] at hn hk
          have hρ' := EnvT.bind (altPs ps') hρ (vs := [.nat m])
            (.cons (.nat (natOk_subst σ hn)) .nil) (by rw [altPs_length, hA])
          exact ih.1 _ _ _ _ _ _ hρ' hk h
      · rw [bindParams_nil] at h ⊢
        exact ih.1 _ _ _ _ _ _ hρ (halts _ hmem).inv_default h
    · cases h
  · rename_i heq
    cases heq
    rcases hvt.erased_inv with h1 | ⟨_, h1⟩ | h1
    · cases h1
    · cases h1
    · simp [Ty.subst, erasedOk] at h1
  · cases h

/-- `cases` on an inductive other than `Nat`. -/
theorem sCases_ind {n : Nat} (ih : SAll S n) {ρ : Env} {Δ : TCtx} {σ : FVarId → Ty}
    {c : Cases .pure} {B : Ty} {r : Val} {as : List Ty} {iv : InductiveVal} (hρ : EnvT S ρ Δ σ)
    (hT : c.typeName ≠ ``Nat) (hTD : c.typeName ≠ ``Decidable)
    (hx : Δ.find? c.discr = some (.val (.ind c.typeName as)))
    (hiv : inductOf S.F c.typeName = some iv)
    (halts : ∀ alt ∈ c.alts.toList, AltTy S Δ c.typeName iv as alt B)
    (h : evalCode S.P (n + 1) ρ (.cases c) = .ok r) :
    evalCodeT S.F S.P (n + 1) ρ (.cases c) = .ok r ∧ VT S r (B.subst σ) := by
  obtain ⟨v, hv, hvt⟩ := hρ.find_val hx
  simp only [evalCode, hv] at h
  simp only [evalCodeT, hv]
  split at h
  · rename_i ctor args heq
    cases heq
    have hvt' : VT S (.ctor ctor args) (.ind c.typeName (Ty.substL σ as)) := hvt
    obtain ⟨-, hci, iv', np, nf, hiv', hmem, hpc, hlen, hprop, hfs⟩ := hvt'.ctor_inv
    simp only [hci, beq_self_eq_true, Bool.true_and, bne_iff_ne, ne_eq, hT, not_false_eq_true,
      decide_true, ↓reduceIte]
    split at h
    · rename_i ps code np' nf' halt hpc'
      rw [hpc] at hpc'; cases hpc'
      simp only [halt, hpc]
      have hae : (propLike S.F c.typeName && !allErased (args.drop np)) = false := by
        cases hp : propLike S.F c.typeName
        · rfl
        · simp [hprop hTD hp]
      simp only [hae, Bool.false_eq_true, ↓reduceIte]
      rcases altFor_mem halt with ⟨ps', h', hmem, rfl⟩ | ⟨hmem, rfl⟩
      · obtain ⟨-, np2, nf2, hpc2, hsz, hfl, hle, -, hk⟩ := (halts _ hmem).inv_alt
        rw [hpc] at hpc2; cases hpc2
        split at h
        · rename_i hemp
          have hps : ps'.size = 0 := by simpa [altPs] using hemp
          have hnil : ps'.toList = [] := List.eq_nil_of_length_eq_zero (by simpa using hps)
          have hpt : pTys S ps' = [] := by simp [pTys, hnil]
          have hap : altPs ps' = [] := by simp [altPs, hnil]
          rw [hpt, hap, bindTy_nil] at hk
          simp only [hemp, ↓reduceIte]
          exact ih.1 _ _ _ _ _ _ hρ hk h
        · rename_i hemp
          simp only [hemp, Bool.false_eq_true, ↓reduceIte]
          have hfs' := hfs.mono (by rw [← fieldTy_subst]; exact forall₂_le_subst σ hle)
          have hρ' := EnvT.bind (altPs ps') hρ hfs' (altPs_length ps')
          exact ih.1 _ _ _ _ _ _ hρ' hk h
      · simp only [List.isEmpty_nil, ↓reduceIte] at h ⊢
        exact ih.1 _ _ _ _ _ _ hρ (halts _ hmem).inv_default h
    · cases h
  · rename_i heq
    cases heq
    rcases hvt.nat_inv with h1 | ⟨_, h1⟩ | h1
    · cases h1
    · cases h1
    · simp [Ty.subst, natOk] at h1; exact absurd h1 hT
  · rename_i m heq
    cases heq
    rcases hvt.nat_inv with h1 | ⟨_, h1⟩ | h1
    · cases h1
    · cases h1
    · simp [Ty.subst, natOk] at h1; exact absurd h1 hT
  · rename_i heq
    cases heq
    rcases hvt.erased_inv with h1 | ⟨_, h1⟩ | h1
    · cases h1
    · cases h1
    simp only [Ty.subst, erasedOk, Bool.and_eq_true] at h1
    replace h1 := h1.2
    simp only [h1, ↓reduceIte]
    split at h
    · rename_i ps code halt
      simp only [halt]
      rw [List.map_const'] at h ⊢
      rcases onlyAlt_mem halt with ⟨c', ps', h', hmem, rfl⟩ | ⟨hmem, rfl⟩
      · obtain ⟨-, np2, nf2, hpc2, hsz, hfl, hle, hpe, hk⟩ := (halts _ hmem).inv_alt
        have hrep := VTs.replicate_erased (S := S)
          (As := (pTys S ps').map (·.subst σ)) (fun A hA => by
            obtain ⟨D, hD, rfl⟩ := List.mem_map.1 hA
            exact erasedOk_subst _ σ (hpe h1 D hD))
        rw [List.length_map, ← altPs_length] at hrep
        have hρ' := EnvT.bind (altPs ps') hρ hrep (altPs_length ps')
        exact ih.1 _ _ _ _ _ _ hρ' hk h
      · simp only [List.length_nil, List.replicate_zero, bindParams_nil] at h ⊢
        exact ih.1 _ _ _ _ _ _ hρ (halts _ hmem).inv_default h
    · cases h
  · cases h

end

section
variable {S : Sig}

theorem sCode_succ {n : Nat} (ih : SAll S n) (hl : SLet S (n + 1)) : SCode S (n + 1) := by
  intro ρ Δ σ code B r hρ ht h
  cases ht with
  | let_ hv hk =>
    simp only [evalCode] at h
    obtain ⟨v, h1, h2⟩ := Res.bind_ok' h
    obtain ⟨t1, v1⟩ := ih.2.1 _ _ _ _ _ _ hρ hv h1
    obtain ⟨t2, v2⟩ := ih.1 _ _ _ _ _ _ (.val v1 hρ) hk h2
    simp only [evalCodeT]; rw [t1]; exact ⟨t2, v2⟩
  | fun_ hne hb hk =>
    rename_i d k u
    simp only [evalCode] at h
    have hlen : (funParams d).length = (pTys S d.params).length := by simp [funParams, pTys]
    have hv : VT S (.clo ρ (funParams d) d.value)
        ((arrows (pTys S d.params) (funRet S d)).subst σ) := by
      rw [arrows_subst]; exact .clo hρ hlen hne hb
    obtain ⟨t2, v2⟩ := ih.1 _ _ _ _ _ _ (.val hv hρ) hk h
    simp only [evalCodeT]; exact ⟨t2, v2⟩
  | jp hb hk =>
    rename_i d k
    simp only [evalCode] at h
    have hlen : (funParams d).length = (pTys S d.params).length := by simp [funParams, pTys]
    obtain ⟨t2, v2⟩ := ih.1 _ _ _ _ _ _ (.jp hρ hlen hb) hk h
    simp only [evalCodeT]; exact ⟨t2, v2⟩
  | jmp hj hargs hle =>
    rename_i j As Bj args
    simp only [evalCode] at h
    obtain ⟨vs, hvs, h⟩ := Res.bind_ok' h
    obtain ⟨ρ', Δ', ps, body, hf, hρ', hlen, hbody⟩ := hρ.find_jp hj
    simp only [hf] at h
    simp only [evalCodeT]; rw [hvs, Res.ok_bind]; simp only [hf]
    have hvt := argVals_ty hρ hargs hvs
    split at h
    · rename_i heq
      simp only [heq, ↓reduceIte]
      obtain ⟨t, v⟩ := ih.1 _ _ _ _ _ _ (EnvT.bind ps hρ' hvt hlen) hbody h
      exact ⟨t, v.mono (hle.subst σ)⟩
    · cases h
  | return_ hx hle =>
    obtain ⟨v, hv, hvt⟩ := hρ.find_val hx
    simp only [evalCode, hv] at h
    simp only [evalCodeT, hv]
    cases h
    exact ⟨rfl, hvt.mono (hle.subst σ)⟩
  | unreach => simp [evalCode] at h
  | casesNat hT hx halts => exact sCases_nat ih hρ hT hx halts h
  | cases hT hTD hx hiv halts => exact sCases_ind ih hρ hT hTD hx hiv halts h

variable (hprog : ProgTy S) (hprim : PrimTy S)
include hprog hprim

/-- Type soundness, for every clock. -/
theorem sound : ∀ n, SAll S n
  | 0 => ⟨fun _ _ _ _ _ _ _ _ h => by simp [evalCode] at h,
    fun _ _ _ _ _ _ _ _ h => by simp [evalLet] at h,
    fun _ _ _ _ _ _ _ h => by simp [applyVal] at h⟩
  | n + 1 =>
    have ih := sound n
    have hl := sLet_succ hprog ih
    ⟨sCode_succ ih hl, hl, sApp_succ hprog hprim ih⟩

/-- A successful run of a declaration of a well-typed program is a run of `evalDeclT`. -/
theorem evalDeclT_of_typed {fuel : Nat} {f : Name} {v : Val}
    (h : evalDecl S.P fuel f = .ok v) : evalDeclT S.F S.P fuel f = .ok v := by
  unfold evalDecl at h
  unfold evalDeclT
  split at h
  · rename_i d hd
    simp only [hd]
    split at h
    · rename_i body hb
      simp only [hb]
      split at h
      · rename_i hpe
        simp only [hpe, ↓reduceIte]
        have hdp : declParams d = [] := by simp_all [declParams]
        have hpt : pTys S d.params = [] := by simp_all [pTys]
        have hbody := hprog f d hd body hb
        rw [hdp, hpt] at hbody
        exact ((sound hprog hprim fuel).1 _ _ (fun x => .var x) _ _ _ .nil hbody h).1
      · rename_i hpe
        simp only [hpe, Bool.false_eq_true, ↓reduceIte]; exact h
    · cases h
  · cases h

end

end LcnfProof.Typed
