import Middle.Inline.Hyd.Rel

/-!
# An accepted program returns the same value

`ProgOK P P'`: every declaration of `P'` is that of `P`, or `chkDecl P` accepted it. `sim_all`: a source run with the result `v`
gives a target run with the result `v`, for code (`Sim`, up to a continuation), calls, applications and unchanged code. The proof
is by strong induction on the fuel of the source.

There is no condition on the builtins: arrays, numbers of any size and further builtins are covered.
-/

open Lean Lean.Compiler.LCNF

namespace Middle.Inline.Hyd

open LcnfProof (Res)
open LcnfProof.Impure
open Middle.M4 (ofOption_eq_ok)
open Middle.Known (find?_cons_eq find?_cons_ne)

theorem jpParams_mk (j : FVarId) (bn : Name) (ps : Array (Param .impure)) (ty : Expr) (b : Cd) :
    jpParams (.mk j bn ps ty b) = ps.toList.map (·.fvarId) := rfl

/-- `P'` has the declarations of `P`, some of them replaced by one that the checker accepts. -/
structure ProgOK (P P' : IProg) : Prop where
  prim : P'.prim? = P.prim?
  none : ∀ f, P.decl? f = none → P'.decl? f = none
  some : ∀ f d, P.decl? f = some d → ∃ d', P'.decl? f = some d' ∧ d'.params.size = d.params.size ∧
    (d' = d ∨ ∃ g, chkDecl P g d d' = true)

theorem ProgOK.arity {P P' : IProg} (h : ProgOK P P') (f : Name) : P'.arity? f = P.arity? f := by
  unfold IProg.arity?
  cases e : P.decl? f with
  | none => rw [h.none f e, h.prim]
  | some d =>
    obtain ⟨d', h1, h2, _⟩ := h.some f d e
    rw [h1]; simp [h2]

/-- The value `u` of the source code, given to the continuation, leads to the result `w`. -/
def RetOK (P P' : IProg) (κ : Kt) (u w : IVal) (ρ' : IEnv) : Prop :=
  ∀ ρ'', Ext ρ' ρ'' → ∀ g K B s c'', DomB ρ'' B → KOK ρ'' K → Den ρ'' s u → chkRet (chk P g) κ s K B c'' = true →
    T P' ρ'' c'' w

theorem RetOK.ext {P P' : IProg} {κ : Kt} {u w : IVal} {ρ' ρ'' : IEnv} (h : RetOK P P' κ u w ρ') (e : Ext ρ' ρ'') :
    RetOK P P' κ u w ρ'' := fun ρ3 e3 => h ρ3 (e.trans e3)

theorem RetOK.ret (P P' : IProg) (v : IVal) (ρ' : IEnv) : RetOK P P' .ret v v ρ' := by
  intro ρ'' _ g K B s c'' _ _ hs hc
  simp only [chkRet] at hc
  split at hc
  · exact T.return (hs.var (eq_of_beq hc))
  · cases hc

theorem RetOK.jmp {P P' : IProg} {j' : FVarId} {keep : Bool} {u w : IVal} {ρ' ρj' : IEnv} {ps' : List FVarId} {b' : Cd}
    (hj : ρ'.find? j' = some (.jp ρj' ps' b')) (hl : ps'.length = (if keep then [u] else []).length)
    (hT : T P' (bindParams ρj' ps' (if keep then [u] else [])) b' w) : RetOK P P' (.jmp j' keep) u w ρ' := by
  intro ρ'' e g K B s c'' _ _ hs hc
  simp only [chkRet] at hc
  refine jmpEq_ok hc ?_ (e _ _ hj) hl hT
  cases keep
  · simp [DenL]
  · simp [DenL, hs]

/-- The join points in scope of code that returns `v`, where the target returns `w` after the continuation. Both values are
fixed in the scope of a join point. -/
abbrev JV (P P' : IProg) (n : Nat) (v w : IVal) : IEnv → JS → IEnv → Prop :=
  JOK (fun m ρ c => evalCode P m ρ c = .ok v) (fun _ ρ c => T P' ρ c w) n

/-- The simulation of code at the fuel `n`. -/
def Sim (P P' : IProg) (n : Nat) : Prop :=
  ∀ g σ J κ K B ρ ρ' c c' v w, evalCode P n ρ c = .ok v → chk P g σ J κ K B c c' = true → SOK ρ' σ ρ →
    JV P P' n v w ρ' J ρ → KOK ρ' K → DomB ρ' B → RetOK P P' κ v w ρ' → T P' ρ' c' w

def SCall (P P' : IProg) (n : Nat) : Prop :=
  ∀ f vs v, callDecl P n f vs = .ok v → ∃ m, callDecl P' m f vs = .ok v

def SApp (P P' : IProg) (n : Nat) : Prop :=
  ∀ u vs v, applyVal P n u vs = .ok v → ∃ m, applyVal P' m u vs = .ok v

def SCode (P P' : IProg) (n : Nat) : Prop := ∀ ρ c v, evalCode P n ρ c = .ok v → T P' ρ c v
def SLet (P P' : IProg) (n : Nat) : Prop := ∀ ρ e v, evalLet P n ρ e = .ok v → TL P' ρ e v

/-! ## The symbolic value -/

/-- What `sym` says about the value `v` of the `let` value. -/
def SvOK (P P' : IProg) (n : Nat) (ρ' : IEnv) (v : IVal) : Sv → Prop
  | .sa s => Den ρ' s v
  | .val e s => Den ρ' s v ∧ TL P' ρ' e v
  | .call f ss => ∃ m vs, m < n ∧ DenL ρ' ss vs ∧ callDecl P m f vs = .ok v
  | .app x as => ∃ m u vs, m < n ∧ ρ'.find? x = some u ∧ as.mapM (argVal ρ') = .ok vs ∧ applyVal P m u vs = .ok v
  | .bad => True

variable {P P' : IProg}

theorem sym_ok (hP : ProgOK P P') {n : Nat} {σ : Sub} {K : Facts} {ρ ρ' : IEnv} {e : LetValue .impure} {v : IVal}
    (h : evalLet P n ρ e = .ok v) (hS : SOK ρ' σ ρ) (hK : KOK ρ' K) : SvOK P P' n ρ' v (sym σ K e) := by
  cases n with
  | zero => simp only [evalLet] at h; cases h
  | succ n =>
  cases e with
  | lit l =>
    simp only [evalLet] at h; cases h
    simp only [sym, SvOK, Den]
    exact ⟨trivial, 1, by simp only [evalLet]⟩
  | erased =>
    simp only [evalLet] at h; cases h
    simp only [sym, SvOK, Den]; rfl
  | ctor i as _ =>
    simp only [evalLet, argVals] at h
    obtain ⟨vs, h1, h2⟩ := bind_eq_ok.mp h
    split at h2
    · rename_i hl
      cases h2
      have hd := DenL.map hS h1
      simp only [sym, symCtor]
      split
      · rename_i bs hb
        simp only [SvOK, Den]
        refine ⟨⟨vs, rfl, hd⟩, 1, ?_⟩
        simp only [evalLet, argVals]
        rw [allAr_ok hb hd]
        simp only [bind, Res.bind, hl, ite_true]
      · simp only [SvOK, Den]; exact ⟨vs, rfl, hd⟩
    · cases h2
  | oproj i x _ =>
    simp only [evalLet] at h
    split at h
    · rename_i i' objs sc hx
      have ho := ofOption_eq_ok h
      have hd := hS x _ hx
      simp only [sym, symProj]
      split
      · rename_i i2 ss e
        have := hd.res hK
        rw [e] at this
        simp only [Den, IVal.ctor.injEq] at this
        obtain ⟨vs, ⟨_, h2, _⟩, h3⟩ := this
        subst h2
        exact h3.get ho
      · split
        · rename_i x' hx'
          simp only [SvOK, Den]
          refine ⟨trivial, 1, ?_⟩
          simp only [evalLet]
          rw [hd.var hx']
          exact h
        · simp only [SvOK, Den]
    · cases h
  | uproj i x _ =>
    simp only [evalLet] at h
    simp only [sym]
    split
    · rename_i x' hx'
      simp only [SvOK, Den]
      refine ⟨trivial, 1, ?_⟩
      simp only [evalLet]
      cases hx : ρ.find? x with
      | none => rw [hx] at h; cases h
      | some u => rw [hx] at h; rw [(hS x _ hx).var hx']; exact h
    · simp only [SvOK, Den]
  | sproj m o x _ =>
    simp only [evalLet] at h
    simp only [sym]
    split
    · rename_i x' hx'
      simp only [SvOK, Den]
      refine ⟨trivial, 1, ?_⟩
      simp only [evalLet]
      cases hx : ρ.find? x with
      | none => rw [hx] at h; cases h
      | some u => rw [hx] at h; rw [(hS x _ hx).var hx']; exact h
    · simp only [SvOK, Den]
  | fap f as _ =>
    simp only [evalLet, argVals] at h
    obtain ⟨vs, h1, h2⟩ := bind_eq_ok.mp h
    simp only [sym, SvOK]
    exact ⟨n, vs, Nat.lt_succ_self n, DenL.map hS h1, h2⟩
  | pap f as _ =>
    simp only [evalLet, argVals] at h
    obtain ⟨vs, h1, h2⟩ := bind_eq_ok.mp h
    simp only [sym, symPap]
    split
    · rename_i bs hb
      simp only [SvOK, Den]
      refine ⟨trivial, 1, ?_⟩
      simp only [evalLet, argVals]
      rw [allAr_ok hb (DenL.map hS h1), hP.arity]
      exact h2
    · simp only [SvOK, Den]
  | fvar x as =>
    simp only [evalLet, argVals] at h
    obtain ⟨vs, h1, h2⟩ := bind_eq_ok.mp h
    split at h2
    · rename_i u hx
      simp only [sym]
      split
      · rename_i ha
        rw [ha] at h1
        cases h1
        cases n with
        | zero => simp only [applyVal] at h2; cases h2
        | succ n =>
          have h2 : applyVal P (n + 1) u [] = .ok v := h2
          rw [applyVal_nil] at h2
          cases h2
          exact hS x _ hx
      · rename_i b bs ha
        rw [ha] at h1
        simp only [symApp]
        split
        · rename_i x' zs hx' hz
          simp only [SvOK]
          exact ⟨n, u, vs, Nat.lt_succ_self n, (hS x _ hx).var hx', allAr_ok hz (DenL.map hS h1), h2⟩
        · simp only [SvOK]
    · cases h2
  | _ => simp only [evalLet] at h; cases h

theorem valEq_ok {e e' : LetValue .impure} (h : valEq e e' = true) (m : Nat) (ρ' : IEnv) :
    evalLet P' m ρ' e' = evalLet P' m ρ' e := by
  cases m with
  | zero => simp only [evalLet]
  | succ m =>
  unfold valEq at h
  split at h
  · simp only [evalLet]; rw [ivEq_ok h]
  · simp only [Bool.and_eq_true] at h
    simp only [evalLet, argVals]; rw [ciEq_ok h.1, asEq_ok h.2]
  · simp only [Bool.and_eq_true] at h
    simp only [evalLet]; rw [eq_of_beq h.1, eq_of_beq h.2]
  · simp only [Bool.and_eq_true] at h
    simp only [evalLet]; rw [eq_of_beq h.1, eq_of_beq h.2]
  · simp only [Bool.and_eq_true] at h
    simp only [evalLet]; rw [eq_of_beq h.1.1, eq_of_beq h.1.2, eq_of_beq h.2]
  · simp only [Bool.and_eq_true] at h
    simp only [evalLet, argVals]; rw [eq_of_beq h.1, asEq_ok h.2]
  · cases h

theorem foldV_ok {n : Nat} {K : Facts} {f : Name} {ss : List Sa} {vs : List IVal} {v w : IVal} {ρ' : IEnv}
    (h : callDecl P n f vs = .ok v) (hd : DenL ρ' ss vs) (hK : KOK ρ' K) (hf : foldV P K f ss = some w) : v = w := by
  cases n with
  | zero => simp only [callDecl] at h; cases h
  | succ n =>
  unfold foldV at hf
  simp only [callDecl] at h
  split at hf
  · cases hf
  · rename_i e
    rw [e] at h
    split at hf
    · rename_i m g ws hp hc
      have := cstArgs_ok hK hc hd
      subst this
      rw [hp] at h
      split at hf
      · rename_i hl
        simp only [hl, beq_self_eq_true, ite_true] at h
        have := ofOption_eq_ok h
        rw [hf] at this; cases this; rfl
      · cases hf
    · cases hf

theorem foldV_den {n : Nat} {K : Facts} {f : Name} {ss : List Sa} {vs : List IVal} {v : IVal} {ρ' ρ'' : IEnv}
    (h : callDecl P n f vs = .ok v) (hd : DenL ρ' ss vs) (hK : KOK ρ' K) :
    Den ρ'' (((foldV P K f ss).map .cst).getD .none) v := by
  cases e : foldV P K f ss with
  | none => simp [Den]
  | some w => simpa [Den] using foldV_ok h hd hK e

/-! ## The simulation -/

theorem chkKeep_ok {n g : Nat} {σ : Sub} {J : JS} {κ : Kt} {K : Facts} {B : List FVarId} {ρ ρ' : IEnv} {x : FVarId}
    {k k' : Cd} {d' : LetDecl .impure} {s : Sa} {u v w : IVal} (ih : Sim P P' n)
    (hk : evalCode P n ((x, u) :: ρ) k = .ok v) (h : chkKeep (chk P g) σ J κ K B x k d'.fvarId s k' = true)
    (hx : notKey J x = true) (hu : TL P' ρ' d'.value u) (hs : Den ρ' s u) (hS : SOK ρ' σ ρ) (hJ : JV P P' n v w ρ' J ρ)
    (hK : KOK ρ' K) (hB : DomB ρ' B) (hR : RetOK P P' κ v w ρ') : T P' ρ' (.let d' k') w := by
  simp only [chkKeep, Bool.and_eq_true, Bool.not_eq_true'] at h
  have e := Ext.cons hB h.1 u
  refine T.let hu (ih _ _ _ _ _ _ _ _ _ _ _ _ hk h.2 ?_ ((hJ.ext e).cons hx) ?_ (hB.cons _ _) (hR.ext e))
  · exact (hS.ext e).cons (by simp only [Den, argVal]; exact ofOption_some find?_cons_eq)
  · exact (hK.ext e).cons find?_cons_eq (hs.ext e)

theorem chkInl_ok {n m g : Nat} {σ : Sub} {J : JS} {κ : Kt} {K : Facts} {B : List FVarId} {ρ ρ' : IEnv} {x : FVarId}
    {k c' : Cd} {f : Name} {ss : List Sa} {vs : List IVal} {u v w : IVal} (ih : Sim P P' n) (ih' : ∀ i, i < n → Sim P P' i)
    (hm : m ≤ n) (hc : callDecl P m f vs = .ok u) (hd : DenL ρ' ss vs)
    (hk : evalCode P n ((x, u) :: ρ) k = .ok v) (h : chkInl P (chk P g) σ J κ K B x k f ss c' = true)
    (hx : notKey J x = true) (hS : SOK ρ' σ ρ) (hJ : JV P P' n v w ρ' J ρ) (hK : KOK ρ' K) (hB : DomB ρ' B)
    (hR : RetOK P P' κ v w ρ') : T P' ρ' c' w := by
  unfold chkInl at h
  split at h
  · exact ih _ _ _ _ _ _ _ _ _ _ _ _ hk h (hS.cons (foldV_den hc hd hK)) (hJ.cons hx) hK hB hR
  · rename_i d hdf
    cases m with
    | zero => simp only [callDecl] at hc; cases hc
    | succ m =>
    simp only [callDecl, hdf] at hc
    split at h
    · cases h
    · rename_i b hb
      rw [hb] at hc
      simp only at hc
      split at hc
      · split at h
        · cases h
        · rename_i σb B1 c1 hA
          obtain ⟨ρ1, e1, hB1, hS1, hT, -⟩ := bindA_ok (P' := P') hA hd (SOK.nil ρ' []) hB
          apply hT
          have hmn : m < n := hm
          -- the body, with the rest as the continuation
          have key : chk P g σb [] (.bind x k σ J κ) K B1 b c1 = true → T P' ρ1 c1 w := by
            intro h
            refine ih' m hmn _ _ _ _ _ _ _ _ _ _ _ _ hc h hS1 (by simp only [JV, JOK]) (hK.ext e1) hB1 ?_
            intro ρ2 e2 g2 K2 B2 s c2 hB2 hK2 hs h2
            simp only [chkRet, Bool.and_eq_true] at h2
            exact ih _ _ _ _ _ _ _ _ _ _ _ _ hk h2.2 ((hS.ext (e1.trans e2)).cons hs) ((hJ.ext (e1.trans e2)).cons hx) hK2 hB2
              (hR.ext (e1.trans e2))
          split at h
          · rename_i j' bn ps' ty v' k'
            split at h
            · simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
              obtain ⟨hj', h⟩ := h
              have e2 := Ext.cons hB1 hj' (.jp ρ1 (ps'.toList.map (·.fvarId)) v')
              apply T.jp
              split at h
              · rename_i hq
                simp only [Bool.and_eq_true] at h
                refine ih' m hmn _ _ _ _ _ _ _ _ _ _ _ _ hc h.2 (hS1.ext e2) (by simp only [JV, JOK]) ((hK.ext e1).ext e2)
                  (hB1.cons _ _) (RetOK.jmp find?_cons_eq (by simp [jpParams_mk, hq]) ?_)
                simp only [jpParams_mk, hq, List.map_nil, bindParams_nil]
                exact ih _ _ _ _ _ _ _ _ _ _ _ _ hk h.1 ((hS.ext e1).cons (by simp only [Den])) ((hJ.ext e1).cons hx)
                  (hK.ext e1) hB1 (hR.ext e1)
              · rename_i q hq
                simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
                have e3 := Ext.cons hB1 h.1.1 u
                refine ih' m hmn _ _ _ _ _ _ _ _ _ _ _ _ hc h.2 (hS1.ext e2) (by simp only [JV, JOK]) ((hK.ext e1).ext e2)
                  (hB1.cons _ _) (RetOK.jmp find?_cons_eq (by simp [jpParams_mk, hq]) ?_)
                simp only [jpParams_mk, hq, List.map_cons, List.map_nil, ite_true, bindParams_cons, bindParams_nil]
                exact ih _ _ _ _ _ _ _ _ _ _ _ _ hk h.1.2
                  ((hS.ext (e1.trans e3)).cons (by simp only [Den, argVal]; exact ofOption_some find?_cons_eq))
                  ((hJ.ext (e1.trans e3)).cons hx) (hK.ext (e1.trans e3)) (hB1.cons _ _) (hR.ext (e1.trans e3))
              · cases h
            · exact key h
          · exact key h
      · cases hc

theorem callEq_ok {f : Name} {ss : List Sa} {e : LetValue .impure} {vs : List IVal} {ρ' : IEnv} {u : IVal}
    (h : callEq f ss e = true) (hd : DenL ρ' ss vs) (hc : ∃ m, callDecl P' m f vs = .ok u) : TL P' ρ' e u := by
  unfold callEq at h
  split at h
  · simp only [Bool.and_eq_true] at h
    obtain ⟨hf, h⟩ := h
    have hf := eq_of_beq hf
    subst hf
    split at h
    · rename_i bs hb
      obtain ⟨m, hc⟩ := hc
      refine ⟨m + 1, ?_⟩
      simp only [evalLet, argVals]
      rw [← asEq_ok h, allAr_ok hb hd]
      exact hc
    · cases h
  · cases h

theorem appEq_ok {x : FVarId} {as : List Ar} {e : LetValue .impure} {vs : List IVal} {ρ' : IEnv} {u v : IVal}
    (h : appEq x as e = true) (hx : ρ'.find? x = some u) (ha : as.mapM (argVal ρ') = .ok vs)
    (hc : ∃ m, applyVal P' m u vs = .ok v) : TL P' ρ' e v := by
  unfold appEq at h
  split at h
  · simp only [Bool.and_eq_true] at h
    obtain ⟨hf, h⟩ := h
    have hf := eq_of_beq hf
    subst hf
    obtain ⟨m, hc⟩ := hc
    refine ⟨m + 1, ?_⟩
    simp only [evalLet, argVals]
    rw [← asEq_ok h, ha]
    show (match ρ'.find? x with | some v => applyVal P' m v vs | none => .stuck) = _
    rw [hx]
    exact hc
  · cases h

theorem cstEq_ok {o : Option IVal} {e : LetValue .impure} {ρ' : IEnv} (h : cstEq o e = true) :
    ∃ w, o = some w ∧ TL P' ρ' e w := by
  unfold cstEq at h
  split at h
  · exact ⟨_, rfl, 1, by simp only [evalLet]; rw [ivEq_ok h]⟩
  · cases h

theorem chkLet_ok (hP : ProgOK P P') {n g : Nat} {σ : Sub} {J : JS} {κ : Kt} {K : Facts} {B : List FVarId} {ρ ρ' : IEnv}
    {x : FVarId} {e : LetValue .impure} {k c' : Cd} {u v w : IVal} (ih : Sim P P' n) (ih' : ∀ i, i < n → Sim P P' i)
    (ihC : ∀ i, i ≤ n → SCall P P' i) (ihA : ∀ i, i ≤ n → SApp P P' i) (he : evalLet P n ρ e = .ok u)
    (hk : evalCode P n ((x, u) :: ρ) k = .ok v) (h : chkLet P (chk P g) σ J κ K B x e k c' = true)
    (hS : SOK ρ' σ ρ) (hJ : JV P P' n v w ρ' J ρ) (hK : KOK ρ' K) (hB : DomB ρ' B) (hR : RetOK P P' κ v w ρ') :
    T P' ρ' c' w := by
  have hs := sym_ok hP he hS hK
  simp only [chkLet, Bool.and_eq_true] at h
  obtain ⟨hx, h⟩ := h
  -- the target has no `let` for `x`
  have drop : ∀ s, Den ρ' s u → chk P g ((x, s) :: σ) J κ K B k c' = true → T P' ρ' c' w := fun s hs h =>
    ih _ _ _ _ _ _ _ _ _ _ _ _ hk h (hS.cons hs) (hJ.cons hx) hK hB hR
  split at h
  · cases h
  · rename_i s e1
    rw [e1] at hs
    simp only [SvOK] at hs
    split at h
    · rename_i d' k'
      split at h
      · rename_i hc
        have := isErasedSa_den hs hc.1.1
        subst this
        exact chkKeep_ok ih hk h hx (isErased_ok hc.2) (by simp only [Den]) hS hJ hK hB hR
      · exact drop _ hs h
    · exact drop _ hs h
  · rename_i e' s e1
    rw [e1] at hs
    simp only [SvOK] at hs
    split at h
    · rename_i d' k'
      split at h
      · rename_i hc
        obtain ⟨m, hm⟩ := hs.2
        exact chkKeep_ok ih hk h hx ⟨m, by rw [valEq_ok hc.2]; exact hm⟩ hs.1 hS hJ hK hB hR
      · exact drop _ hs.1 h
    · exact drop _ hs.1 h
  · rename_i y as e1
    rw [e1] at hs
    simp only [SvOK] at hs
    obtain ⟨m, t, vs, hm, h1, h2, h3⟩ := hs
    split at h
    · simp only [Bool.and_eq_true] at h
      exact chkKeep_ok ih hk h.2 hx (appEq_ok h.1 h1 h2 (ihA m (Nat.le_of_lt hm) _ _ _ h3)) (by simp only [Den]) hS hJ hK hB hR
    · cases h
  · rename_i f ss e1
    rw [e1] at hs
    simp only [SvOK] at hs
    obtain ⟨m, vs, hm, hd, hc⟩ := hs
    have hm := Nat.le_of_lt hm
    split at h
    · split at h
      · rename_i hh
        exact chkKeep_ok ih hk h hx (callEq_ok hh.2 hd (ihC m hm _ _ _ hc)) (by simp only [Den]) hS hJ hK hB hR
      · split at h
        · rename_i hh
          obtain ⟨t, ht, hT⟩ := cstEq_ok (P' := P') (ρ' := ρ') hh.2
          have := foldV_ok hc hd hK ht
          subst this
          exact chkKeep_ok ih hk h hx hT (foldV_den hc hd hK) hS hJ hK hB hR
        · exact chkInl_ok ih ih' hm hc hd hk h hx hS hJ hK hB hR
    · exact chkInl_ok ih ih' hm hc hd hk h hx hS hJ hK hB hR

theorem chkJp_ok {n g : Nat} {σ : Sub} {J : JS} {κ : Kt} {K : Facts} {B : List FVarId} {ρ ρ' : IEnv} {j : FVarId}
    {ps : List FVarId} {b k c' : Cd} {v w : IVal} (ih : Sim P P' n) (ih' : ∀ i, i < n → Sim P P' i)
    (hk : evalCode P n ((j, .jp ρ ps b) :: ρ) k = .ok v) (h : chkJp (chk P g) σ J κ K B j ps b k c' = true)
    (hS : SOK ρ' σ ρ) (hJ : JV P P' n v w ρ' J ρ) (hK : KOK ρ' K) (hB : DomB ρ' B) (hR : RetOK P P' κ v w ρ') :
    T P' ρ' c' w := by
  simp only [chkJp, Bool.and_eq_true] at h
  obtain ⟨⟨hj, hps⟩, h⟩ := h
  have copy : chk P g ((j, .none) :: σ) ((j, .copy σ ps b) :: J) κ K B k c' = true → T P' ρ' c' w := fun h =>
    ih _ _ _ _ _ _ _ _ _ _ _ _ hk h (hS.cons (by simp only [Den]))
      (by simp only [JV, JOK]; exact ⟨hJ.cons hj, ρ, find?_cons_eq, hS, hJ⟩) hK hB hR
  split at h
  · rename_i j' bn ps' ty v' k'
    split at h
    · simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
      obtain ⟨hj', h⟩ := h
      split at h
      · rename_i mask σv Bv hp
        simp only [Bool.and_eq_true] at h
        have e := Ext.cons hB hj' (.jp ρ' (ps'.toList.map (·.fvarId)) v')
        refine T.jp (ih _ _ _ _ _ _ _ _ _ _ _ _ hk h.2 ((hS.ext e).cons (by simp only [Den])) ?_ (hK.ext e) (hB.cons _ _)
          (hR.ext e))
        simp only [JV, JOK]
        refine ⟨(hJ.ext e).cons hj, ρ, ps, b, ρ', _, v', find?_cons_eq, find?_cons_eq, ?_⟩
        intro m hm vs hl hb
        obtain ⟨h1, _, h3, h4, h5⟩ := pairP_ok hp hl hS hB
        refine ⟨by simpa [jpParams_mk] using h1, ?_⟩
        exact ih' m hm _ _ _ _ _ _ _ _ _ _ _ _ hb h.1 h3 (((hJ.le (Nat.le_of_lt hm)).ext h5).bindParams hps) (hK.ext h5) h4
          (hR.ext h5)
      · cases h
    · exact copy h
  · exact copy h

theorem sim_step (hP : ProgOK P P') {n : Nat} (ihS : ∀ i, i ≤ n → Sim P P' i)
    (ihC : ∀ i, i ≤ n → SCall P P' i) (ihA : ∀ i, i ≤ n → SApp P P' i) : Sim P P' (n + 1) := by
  intro g σ J κ K B ρ ρ' c c' v w hc h hS hJ hK hB hR
  have ih := ihS n (Nat.le_refl n)
  have ih' : ∀ i, i < n → Sim P P' i := fun i hi => ihS i (Nat.le_of_lt hi)
  have hJ' := hJ.le (Nat.le_succ n)
  cases g with
  | zero => simp [chk] at h
  | succ g =>
  unfold chk at h
  split at h
  · rename_i d k
    simp only [evalCode] at hc
    obtain ⟨u, h1, h2⟩ := bind_eq_ok.mp hc
    exact chkLet_ok hP ih ih' ihC ihA h1 h2 h hS hJ' hK hB hR
  · simp only [evalCode] at hc
    exact chkJp_ok ih ih' hc h hS hJ' hK hB hR
  · rename_i j as
    simp only [evalCode, argVals] at hc
    obtain ⟨vs, h1, h2⟩ := bind_eq_ok.mp hc
    have hd := DenL.map hS h1
    simp only [chkJmp] at h
    split at h
    · cases h
    · rename_i j' mask Jt e
      obtain ⟨ρj, ps, b, ρj', ps', b', h3, h4, h5⟩ := hJ.out e
      rw [h3] at h2
      simp only at h2
      split at h2
      · rename_i hl
        obtain ⟨h6, h7⟩ := h5 n (Nat.lt_succ_self n) vs (eq_of_beq hl) h2
        exact jmpEq_ok h hd.sel h4 h6 h7
      · cases h2
    · rename_i σj ps b Jt e
      obtain ⟨ρj, h3, h4, h5⟩ := hJ'.copy e
      rw [h3] at h2
      simp only at h2
      split at h2
      · split at h
        · rename_i σv B1 c1 hA
          simp only [Bool.and_eq_true] at h
          obtain ⟨ρ1, e1, hB1, hS1, hT, -⟩ := bindA_ok (P' := P') hA hd h4 hB
          exact hT _ (ih _ _ _ _ _ _ _ _ _ _ _ _ h2 h.2 hS1 ((h5.ext e1).bindParams h.1) (hK.ext e1) hB1 (hR.ext e1))
        · cases h
      · cases h2
  · rename_i tn rt x alts
    simp only [evalCode] at hc
    split at hc
    · rename_i t ht
      have ht : (ρ.find? x).bind tagOf = some t := ht
      cases hx : ρ.find? x with
      | none => rw [hx] at ht; cases ht
      | some u =>
      rw [hx] at ht
      simp only [Option.bind_some] at ht
      have hd := hS x _ hx
      split at hc
      · rename_i code ha
        have ha : altForTag alts.toList t = some code := ha
        simp only [chkCases] at h
        split at h
        · rename_i alts' e
          unfold casesOn at e
          split at e
          · rename_i x' tn' rt' y as' hv
            split at e
            · rename_i hy
              have hy := eq_of_beq hy
              subst hy
              cases e
              obtain ⟨code', h1, h2⟩ := chkAlts_ok h ha
              exact T.cases (hd.var hv) ht h1 (ih _ _ _ _ _ _ _ _ _ _ _ _ hc h2 hS hJ' hK hB hR)
            · cases e
          · cases e
        · split at h
          · rename_i t' ht'
            have := (hd.res hK).tag ht'
            rw [ht] at this; cases this
            rw [ha] at h
            exact ih _ _ _ _ _ _ _ _ _ _ _ _ hc h hS hJ' hK hB hR
          · cases h
      · cases hc
    · cases hc
  · rename_i y
    rw [evalCode_return] at hc
    exact hR ρ' (Ext.refl _) _ _ _ _ _ hB hK (hS _ _ (ofOption_eq_ok hc)) h
  · cases h

/-! ## Calls, applications and unchanged code -/

/-- The body of a function, also behind a new join point for its `return`s. -/
theorem chkTop_ok {n g : Nat} {σ : Sub} {B : List FVarId} {ρ ρ' : IEnv} {b b' : Cd} {v : IVal} (ihS : Sim P P' n)
    (hc : evalCode P n ρ b = .ok v) (h : chkTop P g σ B b b' = true) (hS : SOK ρ' σ ρ) (hB : DomB ρ' B) : T P' ρ' b' v := by
  simp only [chkTop, Bool.or_eq_true] at h
  rcases h with h | h
  · exact ihS _ _ _ _ _ _ _ _ _ _ _ _ hc h hS (by simp only [JV, JOK]) (KOK.nil _) hB (RetOK.ret P P' v _)
  · split at h
    · rename_i j' bn ps' ty y k'
      split at h
      · rename_i q hq
        simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
        obtain ⟨⟨hy, hj⟩, h⟩ := h
        subst hy
        have e := Ext.cons hB hj (.jp ρ' (ps'.toList.map (·.fvarId)) (.return q.fvarId))
        refine T.jp (ihS _ _ _ _ _ _ _ _ _ _ _ _ hc h (hS.ext e) (by simp only [JV, JOK]) (KOK.nil _) (hB.cons _ _)
          (RetOK.jmp find?_cons_eq (by simp [jpParams_mk, hq]) ?_))
        simp only [jpParams_mk, hq, List.map_cons, List.map_nil, ite_true, bindParams_cons, bindParams_nil]
        exact T.return find?_cons_eq
      · cases h
    · cases h

theorem call_step (hP : ProgOK P P') {n : Nat} (ihS : Sim P P' n) (ihU : SCode P P' n) : SCall P P' (n + 1) := by
  intro f vs v h
  simp only [callDecl] at h
  cases e : P.decl? f with
  | none =>
    refine ⟨1, ?_⟩
    simp only [callDecl, hP.none f e, hP.prim]
    rw [e] at h; exact h
  | some d =>
    obtain ⟨d', h1, h2, h3⟩ := hP.some f d e
    rw [e] at h
    simp only at h
    split at h
    · rename_i b hb
      split at h
      · rename_i hl
        rcases h3 with rfl | ⟨g, hg⟩
        · obtain ⟨m, hm⟩ := ihU _ _ _ h
          refine ⟨m + 1, ?_⟩
          simp only [callDecl, h1, hb, hl, ite_true]
          exact hm
        · unfold chkDecl at hg
          rw [hb] at hg
          split at hg
          · rename_i b0 b' h4 hb'
            cases h4
            split at hg
            · rename_i mask σ B hp
              have hl' : (declParams d).length = vs.length := by simpa [declParams] using hl
              obtain ⟨_, h6, h7, h8, _⟩ := pairP_ok hp hl' (SOK.nil [] []) (DomB.nil [])
              rw [h6 rfl] at h7 h8
              obtain ⟨m, hm⟩ := chkTop_ok ihS h hg h7 h8
              refine ⟨m + 1, ?_⟩
              simp only [callDecl, h1, hb', h2, hl, ite_true]
              exact hm
            · cases hg
          · cases hg
      · cases h
    · cases h

theorem app_step (hP : ProgOK P P') {n : Nat} (ihC : SCall P P' n) (ihA : SApp P P' n) : SApp P P' (n + 1) := by
  intro u vs v h
  cases vs with
  | nil => rw [applyVal_nil] at h; exact ⟨1, by rw [applyVal_nil]; exact h⟩
  | cons a vs =>
    cases u with
    | pap f us =>
      simp only [applyVal] at h
      split at h
      · rename_i ar har
        split at h
        · rename_i hl
          refine ⟨1, ?_⟩
          simp only [applyVal, hP.arity, har, hl, ite_true]
          exact h
        · rename_i hl
          obtain ⟨r, h1, h2⟩ := bind_eq_ok.mp h
          obtain ⟨m1, h1⟩ := ihC _ _ _ h1
          obtain ⟨m2, h2⟩ := ihA _ _ _ h2
          refine ⟨max m1 m2 + 1, ?_⟩
          simp only [applyVal, hP.arity, har, hl, ite_false]
          rw [callDecl_mono h1 (Nat.le_max_left ..)]
          exact applyVal_mono h2 (Nat.le_max_right ..)
      · cases h
    | _ => simp only [applyVal] at h; cases h

theorem let_step (hP : ProgOK P P') {n : Nat} (ihC : SCall P P' n) (ihA : SApp P P' n) : SLet P P' (n + 1) := by
  intro ρ e v h
  cases e with
  | fap f as _ =>
    simp only [evalLet] at h
    obtain ⟨vs, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨m, hm⟩ := ihC _ _ _ h2
    exact ⟨m + 1, by simp only [evalLet]; rw [h1]; exact hm⟩
  | fvar x as =>
    simp only [evalLet] at h
    obtain ⟨vs, h1, h2⟩ := bind_eq_ok.mp h
    split at h2
    · rename_i u hx
      obtain ⟨m, hm⟩ := ihA _ _ _ h2
      refine ⟨m + 1, ?_⟩
      simp only [evalLet]
      rw [h1, hx]
      exact hm
    · cases h2
  | pap f as _ =>
    refine ⟨1, ?_⟩
    simp only [evalLet, hP.arity] at h ⊢
    exact h
  | _ => exact ⟨1, by simp only [evalLet] at h ⊢; exact h⟩

theorem code_step {n : Nat} (ihU : SCode P P' n) (ihL : SLet P P' n) : SCode P P' (n + 1) := by
  intro ρ c v h
  cases c with
  | «let» d k =>
    simp only [evalCode] at h
    obtain ⟨u, h1, h2⟩ := bind_eq_ok.mp h
    exact T.let (ihL _ _ _ h1) (ihU _ _ _ h2)
  | jp d k => simp only [evalCode] at h; exact T.jp (ihU _ _ _ h)
  | jmp j as =>
    simp only [evalCode] at h
    obtain ⟨vs, h1, h2⟩ := bind_eq_ok.mp h
    split at h2
    · rename_i ρj ps b hj
      split at h2
      · rename_i hl; exact T.jmp hj h1 (eq_of_beq hl) (ihU _ _ _ h2)
      · cases h2
    · cases h2
  | cases cs =>
    simp only [evalCode] at h
    split at h
    · rename_i t ht
      obtain ⟨u, hx, ht⟩ := Option.bind_eq_some_iff.mp ht
      split at h
      · rename_i code ha; exact T.cases hx ht ha (ihU _ _ _ h)
      · cases h
    · cases h
  | «return» x => rw [evalCode_return] at h; exact ⟨1, by rw [evalCode_return]; exact h⟩
  | uset x i y k _ =>
    simp only [evalCode] at h
    obtain ⟨ρ1, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨m, hm⟩ := ihU _ _ _ h2
    exact ⟨m + 1, by simp only [evalCode]; rw [h1]; exact hm⟩
  | sset x i o y _ k _ =>
    simp only [evalCode] at h
    obtain ⟨ρ1, h1, h2⟩ := bind_eq_ok.mp h
    obtain ⟨m, hm⟩ := ihU _ _ _ h2
    exact ⟨m + 1, by simp only [evalCode]; rw [h1]; exact hm⟩
  | _ => simp only [evalCode] at h; cases h

/-- **The simulation** at every fuel. -/
theorem sim_all (hP : ProgOK P P') : ∀ n, Sim P P' n ∧ SCall P P' n ∧ SApp P P' n ∧ SCode P P' n ∧ SLet P P' n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  cases n with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro g σ J κ K B ρ ρ' c c' v w h; simp only [evalCode] at h; cases h
    · intro f vs v h; simp only [callDecl] at h; cases h
    · intro f vs v h; simp only [applyVal] at h; cases h
    · intro ρ c v h; simp only [evalCode] at h; cases h
    · intro ρ c v h; simp only [evalLet] at h; cases h
  | succ n =>
    have h : ∀ i, i ≤ n → _ := fun i hi => ih i (Nat.lt_succ_of_le hi)
    obtain ⟨h1, h2, h3, h4, h5⟩ := h n (Nat.le_refl n)
    exact ⟨sim_step hP (fun i hi => (h i hi).1) (fun i hi => (h i hi).2.1) (fun i hi => (h i hi).2.2.1),
      call_step hP h1 h4, app_step hP h2 h3, code_step h4 h5, let_step hP h2 h3⟩

/-- **An accepted program returns the value of the source**, for every table of builtins. -/
theorem evalDecl_ok (hP : ProgOK P P') {n : Nat} {f : Name} {v : IVal} (h : evalDecl P n f = .ok v) :
    ∃ m, evalDecl P' m f = .ok v := by
  unfold evalDecl at h
  split at h
  · rename_i d e
    obtain ⟨d', h1, h2, h3⟩ := hP.some f d e
    have hsz : d'.params.isEmpty = d.params.isEmpty := by simp only [Array.isEmpty, h2]
    split at h
    · rename_i b hb
      split at h
      · rename_i hd
        have hcall : callDecl P (n + 1) f [] = .ok v := by
          have h0 : d.params.size = 0 := by simpa [Array.isEmpty] using hd
          simp only [callDecl, e, hb, h0, List.length_nil, beq_self_eq_true, ite_true, bindParams_nil']
          exact h
        obtain ⟨m, hm⟩ := (sim_all hP (n + 1)).2.1 _ _ _ hcall
        cases m with
        | zero => simp only [callDecl] at hm; cases hm
        | succ m =>
          refine ⟨m, ?_⟩
          simp only [callDecl, h1] at hm
          simp only [evalDecl, h1, hsz, hd, ite_true]
          split at hm
          · split at hm
            · rw [bindParams_nil'] at hm; exact hm
            · cases hm
          · cases hm
      · rename_i hd
        rcases h3 with rfl | ⟨g, hg⟩
        · exact ⟨0, by simp only [evalDecl, h1, hb, hd]; exact h⟩
        · unfold chkDecl at hg
          rw [hb] at hg
          split at hg
          · rename_i b0 b' h4 hb'
            exact ⟨0, by simp only [evalDecl, h1, hb', hsz, hd]; exact h⟩
          · cases hg
    · cases h
  · cases h

end Middle.Inline.Hyd
