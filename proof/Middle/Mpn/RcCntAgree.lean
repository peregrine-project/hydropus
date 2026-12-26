import PureVeir.Proof.RcMain.ErasedP

/-!
# Runs of the reached part of a program with the builtins `natPrimsC`

The front gives a run of the whole program with the builtins `specPrims`; the counted route takes the declarations that
are reached, with the builtins `natPrimsC`. `closedB R ds` computes that `R` is closed: a name of `R` is declared, with
code that refers to names of `R` only, or is a builtin of `natPrimsC`. `callDecl_reached`: then a numeric run of a name of
`R` is a run of the declarations in `R`. `callDecl_emDs` adds the pass that binds the erased arguments.

`PureVeir.Proof.RcFront.Prog` of pure-veir has a lemma of this kind (`callDecl_agree`), which `Rc0/Rename.lean` uses.

-/

namespace Middle.Mpn.RcCat

open Lean Lean.Compiler.LCNF PureVeir PureVeir.Impure PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcMain

/-! ## The names of a code -/

/-- The global name of a value is in `R`; false outside the counted fragment. -/
def refL (R : List Name) : LetValue .impure → Bool
  | .fap f _ _ => R.contains f
  | .pap f _ _ => R.contains f
  | .lit _ => true
  | .erased => true
  | .ctor .. => true
  | .oproj .. => true
  | .fvar .. => true
  | _ => false

/-- The global names of a code are in `R`; false outside the counted fragment. -/
def refC (R : List Name) : Code .impure → Bool
  | .let d k => refL R d.value && refC R k
  | .jp d k => refC R d.value && refC R k
  | .jmp _ _ => true
  | .cases cs => cs.alts.attach.toList.all fun ⟨a, _⟩ => refC R a.getCode
  | .return _ => true
  | _ => false
termination_by c => sizeOf c
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (cases d; simp [FunDecl.value]; omega)
    | (rename_i h; have := Array.sizeOf_lt_of_mem h; have := Alt.sizeOf_getCode_lt a
       have := Cases.sizeOf_alts_lt cs; omega)

/-- The values of a run whose closures and join points refer to names of `R` only. -/
inductive VOK (R : List Name) : IVal → Prop
  | num (n : Nat) : VOK R (.num n)
  | str (s : String) : VOK R (.str s)
  | erased : VOK R .erased
  | ctor (ci : CtorInfo) (os : List IVal) (sc : List (Nat × Nat)) : (∀ v ∈ os, VOK R v) → VOK R (.ctor ci os sc)
  | pap (f : Name) (us : List IVal) : f ∈ R → (∀ v ∈ us, VOK R v) → VOK R (.pap f us)
  | jp (ρ : List (FVarId × IVal)) (ps : List FVarId) (c : Code .impure) : refC R c = true →
      (∀ x v, IEnv.find? ρ x = some v → VOK R v) → VOK R (.jp ρ ps c)

def EOK (R : List Name) (ρ : IEnv) : Prop := ∀ x v, ρ.find? x = some v → VOK R v

variable {R : List Name}

theorem EOK.insert {ρ : IEnv} (h : EOK R ρ) {x : FVarId} {v : IVal} (hv : VOK R v) : EOK R ((x, v) :: ρ) := by
  intro y u hu
  rw [IEnv.find?_cons] at hu
  split at hu
  · cases hu; exact hv
  · exact h y u hu

theorem EOK.params : ∀ {ps : List FVarId} {vs : List IVal} {ρ : IEnv}, EOK R ρ → (∀ v ∈ vs, VOK R v) →
    EOK R (bindParams ρ ps vs)
  | [], _, _, h, _ => by simpa [bindParams] using h
  | _ :: _, [], _, h, _ => by simpa [bindParams] using h
  | p :: ps, v :: vs, _, h, hv => by
    rw [RcMain.bindParams_cons]
    exact EOK.params (h.insert (hv v List.mem_cons_self)) fun u hu => hv u (List.mem_cons_of_mem _ hu)

theorem argVals_ok {ρ : IEnv} (h : EOK R ρ) {args : Array (Arg .impure)} : ∀ {vs : List IVal},
    argVals ρ args = .ok vs → ∀ v ∈ vs, VOK R v := by
  unfold argVals
  induction args.toList with
  | nil =>
    intro vs hvs v hv
    rw [List.mapM_nil] at hvs
    cases hvs; cases hv
  | cons a as ih =>
    intro vs hvs v hv
    rw [List.mapM_cons] at hvs
    obtain ⟨u, hu, hk⟩ := RCPass.Res.bind_eq_ok' hvs
    obtain ⟨us, hus, hk'⟩ := RCPass.Res.bind_eq_ok' hk
    cases hk'
    rcases List.mem_cons.1 hv with rfl | hv
    · cases a with
      | fvar x =>
        simp only [argVal] at hu
        cases hx : IEnv.find? ρ x with
        | none => rw [hx] at hu; cases hu
        | some w => rw [hx] at hu; cases hu; exact h x _ hx
      | erased => cases hu; exact .erased
      | type t => cases hu; exact .erased
    · exact ih hus v hv

/-! ## Two programs that agree on `R` -/

/-- `Q'` has the declarations and the builtins of `Q` at the names of `R`, and `R` is closed in `Q`. -/
structure AgreeOn (R : List Name) (Q Q' : IProg) : Prop where
  decl : ∀ f ∈ R, Q'.decl? f = Q.decl? f
  prim : ∀ f ∈ R, Q.decl? f = none → Q'.prim? f = Q.prim? f
  closed : ∀ f ∈ R, ∀ d b, Q.decl? f = some d → d.value = .code b → refC R b = true
  num : ∀ f ∈ R, Q.decl? f = none → ∀ ar g, Q.prim? f = some (ar, g) → ∀ vs w, g vs = some w → ∃ m, w = .num m

theorem AgreeOn.arity {Q Q' : IProg} (H : AgreeOn R Q Q') {f : Name} (hf : f ∈ R) : Q'.arity? f = Q.arity? f := by
  unfold IProg.arity?
  rw [H.decl f hf]
  cases h : Q.decl? f with
  | none => rw [H.prim f hf h]
  | some d => rfl

/-- **A run that returns is a run of the other program**, with the same fuel. -/
theorem agree_aux {Q Q' : IProg} (H : AgreeOn R Q Q') : ∀ n,
    (∀ ρ c v, EOK R ρ → refC R c = true → evalCode Q n ρ c = .ok v → evalCode Q' n ρ c = .ok v ∧ VOK R v) ∧
    (∀ ρ l v, EOK R ρ → refL R l = true → evalLet Q n ρ l = .ok v → evalLet Q' n ρ l = .ok v ∧ VOK R v) ∧
    (∀ f vs v, f ∈ R → (∀ u ∈ vs, VOK R u) → callDecl Q n f vs = .ok v → callDecl Q' n f vs = .ok v ∧ VOK R v) ∧
    (∀ u vs v, VOK R u → (∀ u ∈ vs, VOK R u) → applyVal Q n u vs = .ok v →
      applyVal Q' n u vs = .ok v ∧ VOK R v) := by
  intro n
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro _ _ _ _ _ h; simp [evalCode] at h
    · intro _ _ _ _ _ h; simp [evalLet] at h
    · intro _ _ _ _ _ h; simp [callDecl] at h
    · intro _ _ _ _ _ h; simp [applyVal] at h
  | succ n ih =>
    obtain ⟨ihC, ihL, ihD, ihA⟩ := ih
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro ρ c v hE hc h
      cases c with
      | «let» d k =>
        rw [refC] at hc
        simp only [Bool.and_eq_true] at hc
        rw [evalCode_let] at h
        obtain ⟨a, ha, hk⟩ := RCPass.Res.bind_eq_ok' h
        obtain ⟨h1, h2⟩ := ihL ρ _ a hE hc.1 ha
        rw [evalCode_let, h1, Res.bind_ok]
        exact ihC _ k v (hE.insert h2) hc.2 hk
      | jp d k =>
        rw [refC] at hc
        simp only [Bool.and_eq_true] at hc
        rw [evalCode_jp] at h ⊢
        exact ihC _ k v (hE.insert (.jp _ _ _ hc.1 hE)) hc.2 h
      | jmp j args =>
        rw [evalCode_jmp] at h ⊢
        obtain ⟨vs, hvs, hb⟩ := RCPass.Res.bind_eq_ok' h
        rw [hvs, Res.bind_ok]
        cases hj : IEnv.find? ρ j with
        | none => rw [hj] at hb; cases hb
        | some w =>
          rw [hj] at hb
          have hw := hE j w hj
          cases hw with
          | jp ρ1 ps c1 hc1 hE1 =>
            simp only at hb ⊢
            split at hb
            · rename_i hl
              rw [ite_eq_left hl]
              exact ihC _ c1 v (EOK.params hE1 (argVals_ok hE hvs)) hc1 hb
            · cases hb
          | _ => cases hb
      | cases cs =>
        rw [refC] at hc
        rw [evalCode_cases] at h ⊢
        cases ht : (IEnv.find? ρ cs.discr).bind tagOf with
        | none => rw [ht] at h; cases h
        | some t =>
          rw [ht] at h
          simp only at h ⊢
          cases ha : altForTag cs.alts.toList t with
          | none => rw [ha] at h; cases h
          | some code =>
            rw [ha] at h
            simp only at h ⊢
            obtain ⟨a, ham, hac⟩ := RcMain.altForTag_mem ha
            have hcode : refC R code = true := by
              have := List.all_eq_true.1 hc ⟨a, by simpa using ham⟩ (by simpa using ham)
              rw [← hac]; exact this
            exact ihC ρ code v hE hcode h
      | «return» x =>
        rw [evalCode_return] at h ⊢
        cases hx : IEnv.find? ρ x with
        | none => rw [hx] at h; cases h
        | some w => rw [hx] at h; cases h; exact ⟨rfl, hE x _ hx⟩
      | _ => simp [refC] at hc
    · intro ρ l v hE hl h
      cases l with
      | lit l =>
        rw [Impure.evalLet_lit] at h ⊢; cases h
        exact ⟨rfl, by cases l <;> constructor⟩
      | erased => rw [Impure.evalLet_erased] at h ⊢; cases h; exact ⟨rfl, .erased⟩
      | ctor i args =>
        rw [Impure.evalLet_ctor] at h ⊢
        obtain ⟨vs, hvs, hb⟩ := RCPass.Res.bind_eq_ok' h
        rw [hvs, Res.bind_ok]
        split at hb
        · cases hb; rename_i hl; rw [ite_eq_left hl]; exact ⟨rfl, .ctor i vs [] (argVals_ok hE hvs)⟩
        · cases hb
      | oproj i x =>
        rw [Impure.evalLet_oproj] at h ⊢
        cases hx : IEnv.find? ρ x with
        | none => rw [hx] at h; cases h
        | some w =>
          rw [hx] at h
          have hw := hE x w hx
          cases hw with
          | ctor ci os sc hos =>
            simp only at h ⊢
            cases ho : os[i]? with
            | none => rw [ho] at h; cases h
            | some u => rw [ho] at h; cases h; exact ⟨rfl, hos _ (List.mem_of_getElem? ho)⟩
          | _ => cases h
      | fap f args =>
        rw [Impure.evalLet_fap] at h ⊢
        obtain ⟨vs, hvs, hb⟩ := RCPass.Res.bind_eq_ok' h
        rw [hvs, Res.bind_ok]
        exact ihD f vs v (by simpa [refL] using hl) (argVals_ok hE hvs) hb
      | pap f args =>
        have hf : f ∈ R := by simpa [refL] using hl
        rw [Impure.evalLet_pap] at h ⊢
        obtain ⟨vs, hvs, hb⟩ := RCPass.Res.bind_eq_ok' h
        rw [hvs, Res.bind_ok, H.arity hf]
        cases ha : Q.arity? f with
        | none => rw [ha] at hb; cases hb
        | some ar =>
          rw [ha] at hb
          simp only at hb ⊢
          split at hb
          · cases hb; rename_i hl; rw [ite_eq_left hl]; exact ⟨rfl, .pap f vs hf (argVals_ok hE hvs)⟩
          · cases hb
      | fvar f args =>
        rw [Impure.evalLet_fvar] at h ⊢
        obtain ⟨vs, hvs, hb⟩ := RCPass.Res.bind_eq_ok' h
        rw [hvs, Res.bind_ok]
        cases hx : IEnv.find? ρ f with
        | none => rw [hx] at hb; cases hb
        | some u => rw [hx] at hb; exact ihA u vs v (hE f u hx) (argVals_ok hE hvs) hb
      | _ => simp [refL] at hl
    · intro f vs v hf hvs h
      rw [callDecl_succ] at h ⊢
      rw [H.decl f hf]
      cases hdf : Q.decl? f with
      | some d =>
        rw [hdf] at h
        simp only at h ⊢
        cases hv : d.value with
        | extern _ => simp only [hv] at h; cases h
        | code body =>
          simp only [hv] at h ⊢
          split at h
          · rename_i hl
            rw [ite_eq_left hl]
            exact ihC _ body v (EOK.params (fun x v hx => (by cases hx)) hvs) (H.closed f hf d body hdf hv) h
          · cases h
      | none =>
        rw [hdf] at h
        simp only at h ⊢
        rw [H.prim f hf hdf]
        cases hpf : Q.prim? f with
        | none => rw [hpf] at h; cases h
        | some p =>
          obtain ⟨ar, g⟩ := p
          rw [hpf] at h
          simp only at h ⊢
          split at h
          · rename_i hl
            rw [ite_eq_left hl]
            cases hg : g vs with
            | none => rw [hg] at h; cases h
            | some w =>
              rw [hg] at h; cases h
              obtain ⟨m, rfl⟩ := H.num f hf hdf ar g hpf vs _ hg
              exact ⟨rfl, .num m⟩
          · cases h
    · intro u vs v hu hvs h
      cases vs with
      | nil => rw [applyVal_nil] at h ⊢; cases h; exact ⟨rfl, hu⟩
      | cons w ws =>
        cases hu with
        | pap f us hf hus =>
          rw [applyVal_cons] at h ⊢
          rw [H.arity hf]
          have hall : ∀ x ∈ us ++ w :: ws, VOK R x := fun x hx =>
            (List.mem_append.1 hx).elim (hus x) (hvs x)
          cases ha : Q.arity? f with
          | none => rw [ha] at h; cases h
          | some ar =>
            rw [ha] at h
            simp only at h ⊢
            split at h
            · cases h; rename_i hl; rw [ite_eq_left hl]; exact ⟨rfl, .pap f _ hf hall⟩
            · rename_i hl
              rw [ite_eq_right hl]
              obtain ⟨r, hr, hk⟩ := RCPass.Res.bind_eq_ok' h
              obtain ⟨h1, h2⟩ := ihD f _ r hf (fun x hx => hall x (List.mem_of_mem_take hx)) hr
              rw [h1, Res.bind_ok]
              exact ihA r _ v h2 (fun x hx => hall x (List.mem_of_mem_drop hx)) hk
        | _ => simp [applyVal] at h

/-! ## The reached part of a program -/

/-- The declarations with a name in `R`. -/
def reached (R : List Name) (ds : List (Decl .impure)) : List (Decl .impure) := ds.filter fun d => R.contains d.name

/-- **`R` is closed in `ds`**: a name of `R` is declared, with code that refers to names of `R` only, or is a builtin of
    `natPrimsC`. -/
def closedB (R : List Name) (ds : List (Decl .impure)) : Bool :=
  R.all fun f => match ds.find? (fun d => d.name == f) with
    | some d => match d.value with
      | .code b => refC R b
      | .extern _ => true
    | none => decide (f ∈ natPrimsC)

theorem natPrimsC_specPrims : ∀ f ∈ natPrimsC, specPrims.contains f = true := by decide +kernel

theorem reached_find {ds : List (Decl .impure)} {f : Name} (hf : f ∈ R) :
    (reached R ds).find? (fun d => d.name == f) = ds.find? (fun d => d.name == f) := by
  unfold reached
  rw [List.find?_filter]
  congr 1
  funext d
  by_cases h : d.name = f
  · simp [h, hf]
  · simp [h]

theorem agree_reached {ds : List (Decl .impure)} (h : closedB R ds = true) :
    AgreeOn R (IProg.ofDeclsP ds) (progC (reached R ds)) := by
  have hall := List.all_eq_true.1 h
  have hprim : ∀ f ∈ R, (IProg.ofDeclsP ds).decl? f = none →
      (progC (reached R ds)).prim? f = (IProg.ofDeclsP ds).prim? f := fun f hf hn => by
    have h1 := hall f hf
    have hn' : ds.find? (fun d => d.name == f) = none := hn
    rw [hn'] at h1
    simp only [decide_eq_true_eq] at h1
    show (if f ∈ natPrimsC then _ else _) = primsP f
    unfold primsP
    rw [ite_eq_left h1, ite_eq_left (natPrimsC_specPrims f h1)]
  refine ⟨fun f hf => reached_find hf, hprim, fun f hf d b hd hv => ?_, fun f hf hn ar g hg vs w hw => ?_⟩
  · have h1 := hall f hf
    have hd' : ds.find? (fun d => d.name == f) = some d := hd
    rw [hd'] at h1
    simpa only [hv] using h1
  · exact (primNum_progC (reached R ds) f ar g (by rw [hprim f hf hn]; exact hg) vs w hw).2

/-- **A numeric run of a name of `R` is a run of the declarations in `R` with the builtins `natPrimsC`.** -/
theorem callDecl_reached {ds : List (Decl .impure)} (h : closedB R ds = true) {root : Name} (hr : root ∈ R)
    {n k : Nat} (hev : callDecl (IProg.ofDeclsP ds) n root [] = .ok (.num k)) :
    callDecl (progC (reached R ds)) n root [] = .ok (.num k) :=
  ((agree_aux (agree_reached h) n).2.2.1 root [] _ hr (fun _ h => by cases h) hev).1

/-- **The program for the counted emitter**: the reached declarations, with the erased arguments bound to `e`. -/
def emDs (e : FVarId) (R : List Name) (ds : List (Decl .impure)) : List (Decl .impure) := (reached R ds).map (subD e)

theorem callDecl_emDs {e : FVarId} {ds : List (Decl .impure)} (h : closedB R ds = true)
    (hok : (reached R ds).all (okD e) = true) {root : Name} (hr : root ∈ R)
    {n k : Nat} (hev : callDecl (IProg.ofDeclsP ds) n root [] = .ok (.num k)) :
    callDecl (progC (emDs e R ds)) (2 * n) root [] = .ok (.num k) :=
  callDecl_subD hok (callDecl_reached h hr hev)

end Middle.Mpn.RcCat
