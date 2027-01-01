import LcnfProof.Keq.SimRec
import LcnfProof.Keq.SubstGen

/-!
# The simulation with variables

The data fragment of `SimData` extended by variables: kernel terms with free variables (`.fvar p`,
matched by the denotation `.var p`), evaluated under a substitution `θ` of source values that
corresponds to the run-time environment (`SubstRel`), and `casesOn` as `cases` with the fields of
the constructor bound to variables in the alternative (the minor premise applied to them, reduced
by `srcEval_betaN`).
-/

open Lean Lean.Compiler.LCNF EraseProof Erasure Erasure.FromLCNF

namespace LcnfProof.Keq

variable {σ : EvalEnv} {C : Expr → Expr → Prop} {N : List FVarId} {R : RCtx}


/-- The substitution corresponds to the run-time environment: each variable of `θ` stands for a
result of evaluation that is related to its value in `ρ`. -/
def SubstRel (σ : EvalEnv) (C : Expr → Expr → Prop) (θ : List (FVarId × Expr)) (ρ : Env) : Prop :=
  ∀ p a, sfind θ p = some a → SimIota.Res σ C a ∧ ∃ w, ρ.find? p = some w ∧ VRel σ a w

/-- The values of the substitution are results of evaluation. -/
def ResSubst (σ : EvalEnv) (C : Expr → Expr → Prop) (θ : List (FVarId × Expr)) : Prop :=
  ∀ p a, sfind θ p = some a → SimIota.Res σ C a

theorem SubstRel.res {θ : List (FVarId × Expr)} {ρ : Env} (h : SubstRel σ C θ ρ) :
    ResSubst σ C θ := fun p a hp => (h p a hp).1

/-- Every variable whose denotation is not itself is bound at run time. -/
def Bound (δ : DEnv) (ρ : Env) : Prop := ∀ x, look δ x ≠ .var x → ∃ w, ρ.find? x = some w

/-- Numerals: a raw literal, `Nat.zero`, `Nat.succ` of a numeral. -/
inductive NatShape : Expr → Prop
  | lit (n : Nat) : NatShape (.lit (.natVal n))
  | zero {us : List Level} : NatShape (.const ``Nat.zero us)
  | succ {us : List Level} {a : Expr} : NatShape a → NatShape (.app (.const ``Nat.succ us) a)

theorem srcErase_natShape : ∀ {a : Expr}, NatShape a → ∃ n, srcErase σ a [] = natTerm n
  | _, .lit n => ⟨_, by rw [srcErase]⟩
  | _, .zero => ⟨_, by rw [srcErase, if_pos rfl, if_pos rfl]⟩
  | _, .succ h => by
    obtain ⟨n, hn⟩ := srcErase_natShape h
    exact ⟨n + 1, by rw [srcErase, srcErase, if_neg (by decide), if_pos rfl, hn, natTerm_succ]⟩

/-- A term related to a number is a numeral. -/
theorem natShape_of_vrel' : ∀ {s : Expr} {w : Val}, VRel σ s w → ∀ n, w = .nat n → NatShape s
  | _, _, .lit _, _, _ => .lit _
  | _, _, .zero, _, _ => .zero
  | _, _, .succ h, _, _ => .succ (natShape_of_vrel' h _ rfl)
  | _, _, .ctor .., _, hw => by cases hw
  | _, _, .erased _, _, hw => by cases hw

theorem natShape_of_vrel (s : Expr) {n : Nat} (h : VRel σ s (.nat n)) : NatShape s :=
  natShape_of_vrel' h n rfl

/-- A Boolean test for numerals. -/
def isNum : Expr → Bool
  | .lit (.natVal _) => true
  | .const c _ => c == ``Nat.zero
  | .app (.const c _) a => c == ``Nat.succ && isNum a
  | _ => false

theorem natShape_isNum : ∀ {a : Expr}, NatShape a → isNum a = true
  | _, .lit _ => rfl
  | _, .zero => by simp [isNum]
  | _, .succ h => by simp [isNum, natShape_isNum h]

theorem isNum_foldl {c : Name} {us : List Level} (h0 : c ≠ ``Nat.zero) (h1 : c ≠ ``Nat.succ) :
    ∀ as : List Expr, isNum (as.foldl .app (.const c us)) = false := by
  intro as
  induction as using List.reverseRecOn with
  | nil => simpa [isNum] using h0
  | append_singleton as x _ =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    cases as using List.reverseRecOn with
    | nil => simp [isNum, h1]
    | append_singleton as' y _ =>
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      simp [isNum]

/-- A numeral is related to numbers only. -/
theorem vrel_natShape {a : Expr} {w : Val} (ha : NatShape a) (h : VRel σ a w) : ∃ n, w = .nat n := by
  cases h with
  | lit n => exact ⟨n, rfl⟩
  | zero => exact ⟨0, rfl⟩
  | succ _ => exact ⟨_, rfl⟩
  | ctor _ h0 h1 _ _ =>
    have := natShape_isNum ha
    rw [isNum_foldl h0 h1] at this
    cases this
  | erased hb =>
    obtain ⟨b, hb'⟩ := srcErase_natShape (σ := σ) ha
    rw [hb'] at hb; exact absurd hb (natTerm_ne_box _)

/-- The builtin `Nat.add` of the program adds numbers (as `SuccOK` for `Nat.succ`). -/
def AddOK (P : Prog) : Prop :=
  ∀ m n, ∃ k, constApp P k ``Nat.add [.nat m, .nat n] = .ok (.nat (m + n))

/-- `Nat.add` in the kernel semantics: the arguments of an application evaluate, and on numbers
the value is related to the sum. A property of `σ`. -/
def AddSem (σ : EvalEnv) (C : Expr → Expr → Prop) : Prop :=
  ∀ a b v, SrcEval σ C (mkAppN (.const ``Nat.add []) [a, b].toArray) v →
    ∃ va vb, SrcEval σ C a va ∧ SrcEval σ C b vb ∧
      ∀ m n, VRel σ va (.nat m) → VRel σ vb (.nat n) → VRel σ v (.nat (m + n))

/-- A binary builtin operation `op` on numbers in the program: its run on two numbers computes `f`
(`AddOK` for every operation). -/
def OpOK (P : Prog) (op : Name) (f : Nat → Nat → Nat) : Prop :=
  ∀ m n, ∃ k, constApp P k op [.nat m, .nat n] = .ok (.nat (f m n))

/-- A binary operation `op` on `Nat` in the kernel semantics: the arguments of an application
evaluate, and on numbers the value is related to `f` of them (`AddSem` for every operation). -/
def OpSemK (σ : EvalEnv) (C : Expr → Expr → Prop) (op : Name) (f : Nat → Nat → Nat) : Prop :=
  ∀ a b v, SrcEval σ C (mkAppN (.const op []) [a, b].toArray) v →
    ∃ va vb, SrcEval σ C a va ∧ SrcEval σ C b vb ∧
      ∀ m n, VRel σ va (.nat m) → VRel σ vb (.nat n) → VRel σ v (.nat (f m n))

/-- Every kernel value of `e` is a numeral, under every substitution of results that are numerals
at the number variables `N` (the semantic premise of `succV`, and of number parameters of calls). -/
def NumE (σ : EvalEnv) (C : Expr → Expr → Prop) (N : List FVarId) (e : Expr) : Prop :=
  ∀ θ, ResSubst σ C θ → (∀ q ∈ N, ∀ s, sfind θ q = some s → NatShape s) →
    ∀ v, SrcEval σ C (substF θ 0 e) v → NatShape v

/-- The run-time values of `d` are numbers wherever the variables of `N` hold numbers and those
of `Γ` values of their types (the run-time premise of `succR`, and of number parameters of
calls). -/
def RtNat (P : Prog) (N : List FVarId) (Γ : List (FVarId × Total.RTy)) (d : Den) : Prop :=
  ∀ ρ w, NatEnv N ρ → Total.TyEnv Γ ρ → DenVal P ρ d w → ∃ n, w = .nat n

/-- The run-time values of `d` have type `t` wherever the variables of `N` hold numbers and those
of `Γ` values of their types (the premise of typed parameters and of `casesT`). -/
def RtTy (P : Prog) (N : List FVarId) (Γ : List (FVarId × Total.RTy)) (d : Den) (t : Total.RTy) :
    Prop :=
  ∀ ρ w, NatEnv N ρ → Total.TyEnv Γ ρ → DenVal P ρ d w → Total.HasTy t w

/-- A variable replaced by its denotation in `δ`. -/
def resolve1 (δ : DEnv) : Den → Den
  | .var y => look δ y
  | d => d

/-- One level of the bindings of `δ` in a denotation: a variable, and each argument of a
constructor or call denotation that is a variable, replaced by its denotation. -/
def resolveD (δ : DEnv) : Den → Den
  | .var y => look δ y
  | .const c ds => .const c (ds.map (resolve1 δ))
  | d => d

theorem denVal_resolve1 {P : Prog} {δ : DEnv} {ρ : Env} (henv : EnvVal P δ ρ) :
    ∀ {d : Den} {w : Val}, DenVal P ρ d w → DenVal P ρ (resolve1 δ d) w
  | .var _, _, .var hw => henv.look hw
  | .erased, _, h | .lit _, _, h | .const .., _, h | .proj .., _, h | .app .., _, h
  | .clo .., _, h | .either .., _, h => h

theorem denValL_resolve1 {P : Prog} {δ : DEnv} {ρ : Env} (henv : EnvVal P δ ρ) :
    ∀ {ds : List Den} {ws : List Val}, DenValL P ρ ds ws → DenValL P ρ (ds.map (resolve1 δ)) ws
  | _, _, .nil => .nil
  | _, _, .cons hd hl => .cons (denVal_resolve1 henv hd) (denValL_resolve1 henv hl)

/-- Resolving keeps the denoted values. -/
theorem denVal_resolveD {P : Prog} {δ : DEnv} {ρ : Env} (henv : EnvVal P δ ρ) :
    ∀ {d : Den} {w : Val}, DenVal P ρ d w → DenVal P ρ (resolveD δ d) w
  | .var _, _, .var hw => henv.look hw
  | .const _ _, _, .const hl hc => .const (denValL_resolve1 henv hl) hc
  | .erased, _, h | .lit _, _, h | .proj .., _, h | .app .., _, h
  | .clo .., _, h | .either .., _, h => h

/-- The denotations of an alternative: with the discriminant `x` bound to `d` (`b`), or those of
the `cases` (the discriminant keeps its denotation). -/
def altDen (b : Bool) (x : FVarId) (d : Den) (δ : DEnv) : DEnv := if b then (x, d) :: δ else δ

mutual
/-- Denotations of data with variables. -/
inductive VConv (σ : EvalEnv) (C : Expr → Expr → Prop) (P : Prog) : List FVarId → RCtx → Den → Expr → Prop
  | nat {N : List FVarId} {R : RCtx} {d : Den} {e : Expr} : NatConv P d e → VConv σ C P N R d e
  | var {N : List FVarId} {R : RCtx} {p : FVarId} : VConv σ C P N R (.var p) (.fvar p)
  | erased {N : List FVarId} {R : RCtx} {e : Expr} : (∀ θ v, SrcEval σ C (substF θ 0 e) v → srcErase σ v [] = .box) →
      VConv σ C P N R .erased e
  /-- A variable of run-time type `erased` (a type parameter, to which LCNF passes `◾`). -/
  | erasedTy {N : List FVarId} {R : RCtx} {p : FVarId} : (p, Total.RTy.erased) ∈ R.ty →
      VConv σ C P N R .erased (.fvar p)
  | ctor {N : List FVarId} {R : RCtx} {c : Name} {cv : ConstructorVal} {us : List Level} {ds : List Den} {es : List Expr} :
      findDecl σ.decls c = some (.ctorInfo cv) → c ≠ ``Nat.zero → c ≠ ``Nat.succ →
      σ.propInd cv.induct = false → σ.casesOn? c = none →
      P.ctor? c = some (cv.numParams, cv.numFields) → es.length = cv.numParams + cv.numFields →
      VConvL σ C P N R ds es →
      (valParams σ cv.induct = true ∨ ∀ d ∈ ds.take cv.numParams, d = .erased) →
      VConv σ C P N R (.const c ds) (mkAppN (.const c us) es.toArray)
  | mdata {N : List FVarId} {R : RCtx} {d : Den} {e : Expr} {m : MData} : VConv σ C P N R d e → VConv σ C P N R d (.mdata m e)
  | proj {N : List FVarId} {R : RCtx} {S : Name} {i : Nat} {d : Den} {e : Expr} : VConv σ C P N R d e → σ.propInd S = false →
      (∀ c cv, findDecl σ.decls c = some (.ctorInfo cv) → cv.induct = S →
        c ≠ ``Nat.zero ∧ c ≠ ``Nat.succ ∧ P.ctor? c = some (cv.numParams, cv.numFields)) →
      VConv σ C P N R (.proj S i d) (.proj S i e)
  | call {N : List FVarId} {R : RCtx} {g : Name} {us : List Level} {dg : Decl .pure} {body : Code .pure} {ci : ConstantInfo}
      {eg : Expr} : P.ctor? g = none → P.decl? g = some dg → dg.params.isEmpty = true →
      dg.value = .code body → σ.unfold? g = some (ci, eg) → LetFresh [] body →
      DataCodeT σ C P [] (Pure.instLevels ci.levelParams us eg) body →
      VConv σ C P N R (.const g []) (.const g us)
  /-- A saturated application of a declaration of `P` with parameters: the code of the
  declaration, with its parameters as variables, computes the unfolding applied to them. -/
  | app {N Ng : List FVarId} {R : RCtx} {g : Name} {us : List Level} {dg : Decl .pure} {body : Code .pure} {ci : ConstantInfo}
      {Tg : List (FVarId × Total.RTy)}
      {eg : Expr} {ds : List Den} {es : List Expr} : P.ctor? g = none → P.decl? g = some dg →
      dg.value = .code body → σ.unfold? g = some (ci, eg) → ds.length = dg.params.size →
      0 < ds.length → ds.length ≤ lamArity (Pure.instLevels ci.levelParams us eg) →
      (declParams dg).Nodup → (∀ q, fvOcc q (Pure.instLevels ci.levelParams us eg) = false) →
      (∀ ws, LetFresh (bindParams [] (declParams dg) ws) body) →
      (∀ q ∈ Ng, ∃ (j : Nat) (d : Den), (declParams dg)[j]? = some q ∧ ds[j]? = some d ∧
        NatDen N d) →
      VCode σ C P Ng ⟨.none, [], [], [], Tg⟩ [] []
        (betaN (Pure.instLevels ci.levelParams us eg) ((declParams dg).map .fvar)) body →
      VConvL σ C P N R ds es →
      (hTg : ∀ qt ∈ Tg, ∃ (j : Nat) (d : Den), (declParams dg)[j]? = some qt.1 ∧ ds[j]? = some d ∧
        RtTy P N R.ty d qt.2 := by
          first | (intro qt hqt; cases hqt) | (simp; done) |
            (show ∀ qt ∈ ([] : List (FVarId × Total.RTy)), _; intro qt hqt; cases hqt)) →
      VConv σ C P N R (.const g ds) (mkAppN (.const g us) es.toArray)
  /-- `Nat.succ` on a number denotation. -/
  | succV {N : List FVarId} {R : RCtx} {d : Den} {a : Expr} {us : List Level} : SuccOK P →
      VConv σ C P N R d a →
      (∀ θ, ResSubst σ C θ → (∀ q ∈ N, ∀ s, sfind θ q = some s → NatShape s) →
        ∀ v, SrcEval σ C (substF θ 0 a) v → NatShape v) →
      VConv σ C P N R (.const ``Nat.succ [d]) (.app (.const ``Nat.succ us) a)
  /-- `Nat.succ` on a denotation whose run-time values are numbers. -/
  | succR {N : List FVarId} {R : RCtx} {d : Den} {a : Expr} {us : List Level} : SuccOK P →
      VConv σ C P N R d a → RtNat P N R.ty d →
      VConv σ C P N R (.const ``Nat.succ [d]) (.app (.const ``Nat.succ us) a)
  | succ {N : List FVarId} {R : RCtx} {d : Den} {a : Expr} {us : List Level} : SuccOK P →
      VConv σ C P N R d a →
      NatDen N d → VConv σ C P N R (.const ``Nat.succ [d]) (.app (.const ``Nat.succ us) a)
  /-- The builtin `Nat.add` on two denotations whose kernel values are numerals. -/
  | natAdd {N : List FVarId} {R : RCtx} {d1 d2 : Den} {a b : Expr} : AddSem σ C → AddOK P →
      VConv σ C P N R d1 a → VConv σ C P N R d2 b →
      (∀ θ, ResSubst σ C θ → (∀ q ∈ N, ∀ s, sfind θ q = some s → NatShape s) →
        ∀ v, SrcEval σ C (substF θ 0 a) v → NatShape v) →
      (∀ θ, ResSubst σ C θ → (∀ q ∈ N, ∀ s, sfind θ q = some s → NatShape s) →
        ∀ v, SrcEval σ C (substF θ 0 b) v → NatShape v) →
      VConv σ C P N R (.const ``Nat.add [d1, d2]) (mkAppN (.const ``Nat.add []) [a, b].toArray)
  /-- A builtin binary operation `op` on two denotations whose kernel values are numerals, with the
  kernel semantics `f` (`OpSemK`) and the program's run computing `f` (`OpOK`); `natAdd` for every
  operation (for example `Nat.sub`, `Nat.mul`). -/
  | natOp {N : List FVarId} {R : RCtx} {d1 d2 : Den} {a b : Expr} {op : Name}
      {f : Nat → Nat → Nat} : OpSemK σ C op f → OpOK P op f →
      VConv σ C P N R d1 a → VConv σ C P N R d2 b →
      (∀ θ, ResSubst σ C θ → (∀ q ∈ N, ∀ s, sfind θ q = some s → NatShape s) →
        ∀ v, SrcEval σ C (substF θ 0 a) v → NatShape v) →
      (∀ θ, ResSubst σ C θ → (∀ q ∈ N, ∀ s, sfind θ q = some s → NatShape s) →
        ∀ v, SrcEval σ C (substF θ 0 b) v → NatShape v) →
      VConv σ C P N R (.const op [d1, d2]) (mkAppN (.const op []) [a, b].toArray)
  /-- A call of the declaration to itself, on a variable whose value is smaller than the
  decreasing argument. -/
  | recCall {N : List FVarId} {R : RCtx} {s : RSelf} {ds : List Den} {es : List Expr} {y : FVarId}
      {ci : ConstantInfo} {pre : Expr} :
      R.self = some s → ds.length = s.ps.length → ds[s.i]? = some (.var y) → y ∈ R.lt →
      (∀ q ∈ s.Ng, ∃ (j : Nat) (d : Den), s.ps[j]? = some q ∧ ds[j]? = some d ∧
        (NatDen N d ∨ (∃ e, es[j]? = some e ∧ NumE σ C N e) ∨ RtNat P N R.ty d)) →
      findDecl σ.decls s.g = some ci → ci.isDefinition = true → σ.casesOn? s.g = none →
      σ.isAtom s.g = false → σ.recPre? ci = some pre →
      s.E = Pure.instLevels ci.levelParams s.us pre → ds.length = lamArity pre →
      VConvL σ C P N R ds es →
      (hfx : ∀ jt ∈ s.fx, es[jt.1]? = some jt.2 ∧ (∀ q, fvOcc q jt.2 = false) ∧
        SimIota.Fixed σ C jt.2 := by
          first | (intro jt hjt; cases hjt) | (simp; done) | (intro jt hjt; simp_all)) →
      (hTg : ∀ qt ∈ s.Tg, ∃ (j : Nat) (d : Den), s.ps[j]? = some qt.1 ∧ ds[j]? = some d ∧
        RtTy P N R.ty d qt.2 := by
          first | (intro qt hqt; cases hqt) | (simp; done) | (intro qt hqt; simp_all)) →
      VConv σ C P N R (.const s.g ds) (mkAppN (.const s.g s.us) es.toArray)
  /-- A call of the declaration to itself on a constructor rebuilt from the fields `ps` of a
  variable `y` of `lt` that a `cases` refined (`(y, np, ps) ∈ R.rb`): the kernel argument at the
  decreasing position is the constructor `k` applied to closed fixed arguments of size `0`
  (`pars`, its type arguments) and to the fields, so its value is no larger than that of `y`
  (`Total.vsz_rebuild_le`). -/
  | recCallC {N : List FVarId} {R : RCtx} {s : RSelf} {ds : List Den} {es : List Expr}
      {y : FVarId} {np : Nat} {ps : List FVarId} {k : Name} {kcv : ConstructorVal}
      {kus : List Level} {pars : List Expr} {ci : ConstantInfo} {pre : Expr} :
      R.self = some s → ds.length = s.ps.length → (y, np, ps) ∈ R.rb →
      es[s.i]? = some (mkAppN (.const k kus) (pars ++ ps.map Expr.fvar).toArray) →
      findDecl σ.decls k = some (.ctorInfo kcv) → σ.casesOn? k = none →
      pars.length + ps.length = kcv.numParams + kcv.numFields → pars.length = np →
      (∀ p ∈ pars, (∀ q, fvOcc q p = false) ∧ SimIota.Fixed σ C p ∧ Total.vsz p = 0) →
      (∀ q ∈ s.Ng, ∃ (j : Nat) (d : Den), s.ps[j]? = some q ∧ ds[j]? = some d ∧
        (NatDen N d ∨ (∃ e, es[j]? = some e ∧ NumE σ C N e) ∨ RtNat P N R.ty d)) →
      findDecl σ.decls s.g = some ci → ci.isDefinition = true → σ.casesOn? s.g = none →
      σ.isAtom s.g = false → σ.recPre? ci = some pre →
      s.E = Pure.instLevels ci.levelParams s.us pre → ds.length = lamArity pre →
      VConvL σ C P N R ds es →
      (hfx : ∀ jt ∈ s.fx, es[jt.1]? = some jt.2 ∧ (∀ q, fvOcc q jt.2 = false) ∧
        SimIota.Fixed σ C jt.2 := by
          first | (intro jt hjt; cases hjt) | (simp; done) | (intro jt hjt; simp_all)) →
      (hTg : ∀ qt ∈ s.Tg, ∃ (j : Nat) (d : Den), s.ps[j]? = some qt.1 ∧ ds[j]? = some d ∧
        RtTy P N R.ty d qt.2 := by
          first | (intro qt hqt; cases hqt) | (simp; done) | (intro qt hqt; simp_all)) →
      VConv σ C P N R (.const s.g ds) (mkAppN (.const s.g s.us) es.toArray)
  /-- A saturated application of a declaration of `P` evaluated through its pre-definition: the
  code of the declaration, with its parameters as variables and `p` (the `i`-th) as the
  decreasing parameter, computes the pre-definition applied to them. -/
  | appRec {N Ng : List FVarId} {R : RCtx} {g : Name} {us : List Level} {dg : Decl .pure}
      {Tg : List (FVarId × Total.RTy)}
      {body : Code .pure} {ci : ConstantInfo} {pre : Expr} {ds : List Den} {es : List Expr}
      {p : FVarId} {i : Nat} :
      P.ctor? g = none → P.decl? g = some dg → dg.value = .code body →
      findDecl σ.decls g = some ci → ci.isDefinition = true → σ.casesOn? g = none →
      σ.isAtom g = false → σ.recPre? ci = some pre →
      ds.length = dg.params.size → 0 < ds.length → ds.length = lamArity pre →
      ds.length ≤ lamArity (Pure.instLevels ci.levelParams us pre) → (declParams dg).Nodup →
      (∀ q, fvOcc q (Pure.instLevels ci.levelParams us pre) = false) →
      (∀ ws, LetFresh (bindParams [] (declParams dg) ws) body) →
      (∀ q ∈ Ng, ∃ (j : Nat) (d : Den), (declParams dg)[j]? = some q ∧ ds[j]? = some d ∧
        (NatDen N d ∨ (∃ e, es[j]? = some e ∧ NumE σ C N e) ∨ RtNat P N R.ty d)) →
      (declParams dg)[i]? = some p →
      VCode σ C P Ng ⟨some ⟨g, us, Pure.instLevels ci.levelParams us pre, declParams dg, Ng, i, [], Tg⟩,
          [p], [], [], Tg⟩ [] []
        (betaN (Pure.instLevels ci.levelParams us pre) ((declParams dg).map .fvar)) body →
      VConvL σ C P N R ds es →
      (hTg : ∀ qt ∈ Tg, ∃ (j : Nat) (d : Den), (declParams dg)[j]? = some qt.1 ∧ ds[j]? = some d ∧
        RtTy P N R.ty d qt.2 := by
          first | (intro qt hqt; cases hqt) | (simp; done) |
            (show ∀ qt ∈ ([] : List (FVarId × Total.RTy)), _; intro qt hqt; cases hqt)) →
      VConv σ C P N R (.const g ds) (mkAppN (.const g us) es.toArray)
  /-- `app` with fixed arguments: at the positions of `fx` the call's arguments are closed terms
that evaluate only to themselves (the type arguments of a polymorphic declaration at a monomorphic
call site), and the callee's code computes the unfolding at them there and at its parameters
elsewhere (`mixArgs`). -/
  | appF {N Ng : List FVarId} {R : RCtx} {g : Name} {us : List Level} {dg : Decl .pure} {body : Code .pure} {ci : ConstantInfo}
      {Tg : List (FVarId × Total.RTy)}
      {eg : Expr} {ds : List Den} {es : List Expr} {fx : List (Nat × Expr)} : P.ctor? g = none → P.decl? g = some dg →
      dg.value = .code body → σ.unfold? g = some (ci, eg) → ds.length = dg.params.size →
      0 < ds.length → ds.length ≤ lamArity (Pure.instLevels ci.levelParams us eg) →
      (declParams dg).Nodup → (∀ q, fvOcc q (Pure.instLevels ci.levelParams us eg) = false) →
      (∀ ws, LetFresh (bindParams [] (declParams dg) ws) body) →
      (∀ q ∈ Ng, ∃ (j : Nat) (d : Den), (declParams dg)[j]? = some q ∧ ds[j]? = some d ∧
        NatDen N d) →
      (∀ jt ∈ fx, es[jt.1]? = some jt.2 ∧ (∀ q, fvOcc q jt.2 = false) ∧ SimIota.Fixed σ C jt.2) →
      VCode σ C P Ng ⟨.none, [], [], [], Tg⟩ [] []
        (betaN (Pure.instLevels ci.levelParams us eg) (mixArgs (declParams dg) fx)) body →
      VConvL σ C P N R ds es →
      (hTg : ∀ qt ∈ Tg, ∃ (j : Nat) (d : Den), (declParams dg)[j]? = some qt.1 ∧ ds[j]? = some d ∧
        RtTy P N R.ty d qt.2 := by
          first | (intro qt hqt; cases hqt) | (simp; done) |
            (show ∀ qt ∈ ([] : List (FVarId × Total.RTy)), _; intro qt hqt; cases hqt)) →
      VConv σ C P N R (.const g ds) (mkAppN (.const g us) es.toArray)
  /-- `appRec` with fixed arguments (as `appF`); the recursive calls keep them (`RSelf.fx`). -/
  | appRecF {N Ng : List FVarId} {R : RCtx} {g : Name} {us : List Level} {dg : Decl .pure}
      {Tg : List (FVarId × Total.RTy)}
      {body : Code .pure} {ci : ConstantInfo} {pre : Expr} {ds : List Den} {es : List Expr}
      {p : FVarId} {i : Nat} {fx : List (Nat × Expr)} :
      P.ctor? g = none → P.decl? g = some dg → dg.value = .code body →
      findDecl σ.decls g = some ci → ci.isDefinition = true → σ.casesOn? g = none →
      σ.isAtom g = false → σ.recPre? ci = some pre →
      ds.length = dg.params.size → 0 < ds.length → ds.length = lamArity pre →
      ds.length ≤ lamArity (Pure.instLevels ci.levelParams us pre) → (declParams dg).Nodup →
      (∀ q, fvOcc q (Pure.instLevels ci.levelParams us pre) = false) →
      (∀ ws, LetFresh (bindParams [] (declParams dg) ws) body) →
      (∀ q ∈ Ng, ∃ (j : Nat) (d : Den), (declParams dg)[j]? = some q ∧ ds[j]? = some d ∧
        (NatDen N d ∨ (∃ e, es[j]? = some e ∧ NumE σ C N e) ∨ RtNat P N R.ty d)) →
      (declParams dg)[i]? = some p →
      (∀ jt ∈ fx, es[jt.1]? = some jt.2 ∧ (∀ q, fvOcc q jt.2 = false) ∧ SimIota.Fixed σ C jt.2) →
      VCode σ C P Ng ⟨some ⟨g, us, Pure.instLevels ci.levelParams us pre, declParams dg, Ng, i, fx, Tg⟩,
          [p], [], [], Tg⟩ [] []
        (betaN (Pure.instLevels ci.levelParams us pre) (mixArgs (declParams dg) fx)) body →
      VConvL σ C P N R ds es →
      (hTg : ∀ qt ∈ Tg, ∃ (j : Nat) (d : Den), (declParams dg)[j]? = some qt.1 ∧ ds[j]? = some d ∧
        RtTy P N R.ty d qt.2 := by
          first | (intro qt hqt; cases hqt) | (simp; done) |
            (show ∀ qt ∈ ([] : List (FVarId × Total.RTy)), _; intro qt hqt; cases hqt)) →
      VConv σ C P N R (.const g ds) (mkAppN (.const g us) es.toArray)
  /-- A call of a declaration given by its semantics: every value of the call on
  results related to run-time values is related to the run of the declaration on them (the
  declaration's code may bind function-typed variables, `Init/FunRec.lean`), and every value of the
  kernel call is a value of the call on values of its arguments. -/
  | callS {N : List FVarId} {R : RCtx} {g : Name} {us : List Level} {ds : List Den}
      {es : List Expr} :
      (∀ (vs : List Expr) (ws : List Val) (v : Expr), vs.length = es.length → VRelL σ vs ws →
        (∀ a ∈ vs, SimIota.Res σ C a) → SrcEval σ C (mkAppN (.const g us) vs.toArray) v →
        ∃ n w, constApp P n g ws = .ok w ∧ VRel σ v w) →
      (∀ θ v, ResSubst σ C θ → SrcEval σ C (substF θ 0 (mkAppN (.const g us) es.toArray)) v →
        ∃ vs : List Expr, es.length = vs.length ∧
          (∀ (i : Nat) a b, (es.map (substF θ 0))[i]? = some a → vs[i]? = some b →
            SrcEval σ C a b) ∧
          SrcEval σ C (mkAppN (.const g us) vs.toArray) v) →
      VConvL σ C P N R ds es →
      VConv σ C P N R (.const g ds) (mkAppN (.const g us) es.toArray)
  /-- A term whose values are values of a term that the denotation matches, under every
  substitution of results (`noConfusion`, `@[csimp]` replacements, δ and β on fixed arguments). -/
  | conv {N : List FVarId} {R : RCtx} {d : Den} {e e' : Expr} :
      (∀ θ, ResSubst σ C θ → ∀ v, SrcEval σ C (substF θ 0 e) v →
        SrcEval σ C (substF θ 0 e') v) →
      VConv σ C P N R d e' → VConv σ C P N R d e
/-- Argument by argument. -/
inductive VConvL (σ : EvalEnv) (C : Expr → Expr → Prop) (P : Prog) : List FVarId → RCtx → List Den → List Expr → Prop
  | nil {N : List FVarId} {R : RCtx} : VConvL σ C P N R [] []
  | cons {N : List FVarId} {R : RCtx} {d : Den} {e : Expr} {ds : List Den} {es : List Expr} :
      VConv σ C P N R d e → VConvL σ C P N R ds es → VConvL σ C P N R (d :: ds) (e :: es)
/-- Code with variables: `return`, `let`, and `cases` with the fields bound in the alternatives. -/
inductive VCode (σ : EvalEnv) (C : Expr → Expr → Prop) (P : Prog) :
    List FVarId → RCtx → KStack → DEnv → Expr → Code .pure → Prop
  | ret {N : List FVarId} {R : RCtx} {δ : DEnv} {e : Expr} {x : FVarId} : VConv σ C P N R (look δ x) e →
      VCode σ C P N R [] δ e (.return x)
  /-- `return x` with the denotation of `x` resolved one level through `δ` (`resolveD`): LCNF
  returns the outer discriminant after an inner `cases` refined one of its fields
  (`[x] => [x]`). -/
  | retR {N : List FVarId} {R : RCtx} {δ : DEnv} {e : Expr} {x : FVarId} :
      VConv σ C P N R (resolveD δ (look δ x)) e → VCode σ C P N R [] δ e (.return x)
  /-- A kernel `let` as LCNF's `let`: the value's denotation matches the kernel value, and the
  continuation computes the body at the variable, which the substitution binds to the kernel
  value of the value. -/
  | zeta {N : List FVarId} {R : RCtx} {κ : KStack} {δ : DEnv} {n : Name} {T v b : Expr} {nd : Bool}
      {d : LetDecl .pure} {k : Code .pure} :
      (∀ f args, d.value ≠ .fvar f args) → VConv σ C P N R (letDen δ d.value) v →
      fvOcc d.fvarId T = false → fvOcc d.fvarId b = false → look δ d.fvarId = .var d.fvarId →
      KFresh κ [d.fvarId] →
      VCode σ C P N R κ δ (b.instantiate1' (.fvar d.fvarId)) k →
      VCode σ C P N R κ δ (.letE n T v b nd) (.let d k)
  /-- `zeta` with a value whose run-time values are numbers: the variable holds a number in the
  continuation (for example in a loop that builds a list: `let next := modulo …` before the
  recursive call on `next`). -/
  | zetaN {N : List FVarId} {R : RCtx} {κ : KStack} {δ : DEnv} {n : Name} {T v b : Expr} {nd : Bool}
      {d : LetDecl .pure} {k : Code .pure} :
      (∀ f args, d.value ≠ .fvar f args) → VConv σ C P N R (letDen δ d.value) v →
      RtNat P N R.ty (letDen δ d.value) →
      fvOcc d.fvarId T = false → fvOcc d.fvarId b = false → look δ d.fvarId = .var d.fvarId →
      KFresh κ [d.fvarId] →
      VCode σ C P (d.fvarId :: N) R κ δ (b.instantiate1' (.fvar d.fvarId)) k →
      VCode σ C P N R κ δ (.letE n T v b nd) (.let d k)
  | let_ {N : List FVarId} {R : RCtx} {κ : KStack} {δ : DEnv} {e e' : Expr} {d : LetDecl .pure} {k : Code .pure} :
      (∀ f args, d.value ≠ .fvar f args) → VConv σ C P N R (letDen δ d.value) e' →
      (∀ θ ρ v, SubstRel σ C θ ρ → SrcEval σ C (substF θ 0 e) v → ∃ v', SrcEval σ C (substF θ 0 e') v') →
      VCode σ C P N R κ ((d.fvarId, letDen δ d.value) :: δ) e k → VCode σ C P N R κ δ e (.let d k)
  /-- `casesOn` as `cases` (an inductive not `Nat`, not in `Prop`, sort not evidently zero): the
  discriminant's denotation matches the major premise; the alternative of each constructor, with
  its fields bound to variables `ps` that the minor premise does not mention, computes the minor
  premise applied to them (`betaN`, the minor having at least as many leading λs). -/
  | cases {N : List FVarId} {R : RCtx} {κ : KStack} {δ : DEnv} {c : Name} {dv : DefinitionVal} {us : List Level} {iv : InductiveVal}
      {as : List Expr} {m : Expr} {cs : Cases .pure} :
      findDecl σ.decls c = some (.defnInfo dv) → σ.casesOn? c = some iv →
      as.length = casesArity iv → iv.name ≠ ``Nat → σ.propInd iv.name = false →
      (∀ l, casesSortLevel iv us = some l → EvidentZero l = false) →
      as[casesMajor iv]? = some m → VConv σ C P N R (look δ cs.discr) m →
      (∀ k cv, findDecl σ.decls k = some (.ctorInfo cv) → cv.induct = iv.name →
        k ≠ ``Nat.zero ∧ k ≠ ``Nat.succ ∧ P.ctor? k = some (cv.numParams, cv.numFields) ∧
        ∃ minor ps code, as[casesMajor iv + 1 + cv.cidx]? = some minor ∧
          altFor cs.alts.toList k = some (ps, code) ∧ ps.length = cv.numFields ∧ ps.Nodup ∧
          cv.numFields ≤ lamArity minor ∧ (∀ y ∈ ps, look δ y = .var y) ∧
          (∀ y ∈ ps, fvOcc y minor = false) ∧ KFresh κ ps) →
      (∀ k cv minor ps code, findDecl σ.decls k = some (.ctorInfo cv) → cv.induct = iv.name →
        as[casesMajor iv + 1 + cv.cidx]? = some minor → altFor cs.alts.toList k = some (ps, code) →
        VCode σ C P N (R.ext m ps) κ δ (betaN minor (ps.map .fvar)) code) →
      VCode σ C P N R κ δ (mkAppN (.const c us) as.toArray) (.cases cs)
  /-- `cases` on a `casesOn` applied to one argument more than its arity, a variable `x` (the
  hypothesis that a matcher generalizes, `match x with` under `h : P x`): the alternative of each
  constructor computes the minor premise, a λ, applied to the fields and to `x`. -/
  | casesX {N : List FVarId} {R : RCtx} {κ : KStack} {δ : DEnv} {c : Name} {dv : DefinitionVal} {us : List Level} {iv : InductiveVal}
      {as : List Expr} {m : Expr} {cs : Cases .pure} {x : FVarId} :
      findDecl σ.decls c = some (.defnInfo dv) → σ.casesOn? c = some iv →
      as.length = casesArity iv → iv.name ≠ ``Nat → σ.propInd iv.name = false →
      (∀ l, casesSortLevel iv us = some l → EvidentZero l = false) →
      as[casesMajor iv]? = some m → VConv σ C P N R (look δ cs.discr) m →
      (∀ k cv, findDecl σ.decls k = some (.ctorInfo cv) → cv.induct = iv.name →
        k ≠ ``Nat.zero ∧ k ≠ ``Nat.succ ∧ P.ctor? k = some (cv.numParams, cv.numFields) ∧
        ∃ minor ps code, as[casesMajor iv + 1 + cv.cidx]? = some minor ∧
          altFor cs.alts.toList k = some (ps, code) ∧ ps.length = cv.numFields ∧ ps.Nodup ∧
          cv.numFields + 1 ≤ lamArity minor ∧ (∀ y ∈ ps, look δ y = .var y) ∧
          (∀ y ∈ ps, fvOcc y minor = false) ∧ KFresh κ ps ∧ x ∉ ps ∧ minor.isLambda = true) →
      (∀ k cv minor ps code, findDecl σ.decls k = some (.ctorInfo cv) → cv.induct = iv.name →
        as[casesMajor iv + 1 + cv.cidx]? = some minor → altFor cs.alts.toList k = some (ps, code) →
        VCode σ C P N (R.ext m ps) κ δ (betaN minor (ps.map .fvar ++ [.fvar x])) code) →
      VCode σ C P N R κ δ (.app (mkAppN (.const c us) as.toArray) (.fvar x)) (.cases cs)
  /-- `cases` as `cases`, for an inductive whose constructors have no parameters, with the
  alternative of each constructor checked under the denotation of the discriminant as that
  constructor applied to the fields: the code may return the discriminant for the constructor
  (LCNF reuses it, `return b` for `b = false`; `Den.either` of `Impl`). -/
  | casesD {N : List FVarId} {R : RCtx} {κ : KStack} {δ : DEnv} {c : Name} {dv : DefinitionVal} {us : List Level} {iv : InductiveVal}
      {as : List Expr} {m : Expr} {cs : Cases .pure} :
      findDecl σ.decls c = some (.defnInfo dv) → σ.casesOn? c = some iv →
      as.length = casesArity iv → iv.name ≠ ``Nat → σ.propInd iv.name = false →
      (∀ l, casesSortLevel iv us = some l → EvidentZero l = false) →
      as[casesMajor iv]? = some m → VConv σ C P N R (look δ cs.discr) m →
      (∀ k cv, findDecl σ.decls k = some (.ctorInfo cv) → cv.induct = iv.name →
        k ≠ ``Nat.zero ∧ k ≠ ``Nat.succ ∧ P.ctor? k = some (cv.numParams, cv.numFields) ∧
        ∃ minor ps code, as[casesMajor iv + 1 + cv.cidx]? = some minor ∧
          altFor cs.alts.toList k = some (ps, code) ∧ ps.length = cv.numFields ∧ ps.Nodup ∧
          cv.numFields ≤ lamArity minor ∧ (∀ y ∈ ps, look δ y = .var y) ∧
          (∀ y ∈ ps, fvOcc y minor = false) ∧ KFresh κ ps ∧ cv.numParams = 0) →
      (∀ k cv minor ps code, findDecl σ.decls k = some (.ctorInfo cv) → cv.induct = iv.name →
        as[casesMajor iv + 1 + cv.cidx]? = some minor → altFor cs.alts.toList k = some (ps, code) →
        VCode σ C P N (R.ext m ps) κ ((cs.discr, .const k (ps.map .var)) :: δ)
          (betaN minor (ps.map .fvar)) code) →
      VCode σ C P N R κ δ (mkAppN (.const c us) as.toArray) (.cases cs)
  /-- `casesD` for constructors with parameters: the alternative of each constructor is checked
  with the discriminant denoting the constructor applied to erased parameters and the fields
  (the run-time parameters of a value related to a constructor spine are erased, `VRel.ctor`, for
  an inductive without value parameters, `valParams`).
  LCNF returns the discriminant for `[]` and builds `([], [])` from it. -/
  | casesDP {N : List FVarId} {R : RCtx} {κ : KStack} {δ : DEnv} {c : Name} {dv : DefinitionVal} {us : List Level} {iv : InductiveVal}
      {as : List Expr} {m : Expr} {cs : Cases .pure} :
      findDecl σ.decls c = some (.defnInfo dv) → σ.casesOn? c = some iv →
      as.length = casesArity iv → iv.name ≠ ``Nat → σ.propInd iv.name = false →
      (∀ l, casesSortLevel iv us = some l → EvidentZero l = false) →
      as[casesMajor iv]? = some m → VConv σ C P N R (look δ cs.discr) m →
      (∀ k cv, findDecl σ.decls k = some (.ctorInfo cv) → cv.induct = iv.name →
        k ≠ ``Nat.zero ∧ k ≠ ``Nat.succ ∧ P.ctor? k = some (cv.numParams, cv.numFields) ∧
        ∃ minor ps code, as[casesMajor iv + 1 + cv.cidx]? = some minor ∧
          altFor cs.alts.toList k = some (ps, code) ∧ ps.length = cv.numFields ∧ ps.Nodup ∧
          cv.numFields ≤ lamArity minor ∧ (∀ y ∈ ps, look δ y = .var y) ∧
          (∀ y ∈ ps, fvOcc y minor = false) ∧ KFresh κ ps) →
      (∀ k cv minor ps code, findDecl σ.decls k = some (.ctorInfo cv) → cv.induct = iv.name →
        as[casesMajor iv + 1 + cv.cidx]? = some minor → altFor cs.alts.toList k = some (ps, code) →
        VCode σ C P N (R.ext m ps) κ ((cs.discr, .const k (List.replicate cv.numParams .erased ++ ps.map .var)) :: δ)
          (betaN minor (ps.map .fvar)) code) →
      valParams σ iv.name = false →
      VCode σ C P N R κ δ (mkAppN (.const c us) as.toArray) (.cases cs)
  /-- `casesDP` with the alternatives checked under `RCtx.extR`: when the major premise is a
  variable of `lt`, its refinement into the constructor of the fields is recorded, for a
  recursive call on the constructor rebuilt from them (`VConv.recCallC`; for example
  `isSorted (y :: rest)`). -/
  | casesDPR {N : List FVarId} {R : RCtx} {κ : KStack} {δ : DEnv} {c : Name} {dv : DefinitionVal} {us : List Level} {iv : InductiveVal}
      {as : List Expr} {m : Expr} {cs : Cases .pure} :
      findDecl σ.decls c = some (.defnInfo dv) → σ.casesOn? c = some iv →
      as.length = casesArity iv → iv.name ≠ ``Nat → σ.propInd iv.name = false →
      (∀ l, casesSortLevel iv us = some l → EvidentZero l = false) →
      as[casesMajor iv]? = some m → VConv σ C P N R (look δ cs.discr) m →
      (∀ k cv, findDecl σ.decls k = some (.ctorInfo cv) → cv.induct = iv.name →
        k ≠ ``Nat.zero ∧ k ≠ ``Nat.succ ∧ P.ctor? k = some (cv.numParams, cv.numFields) ∧
        ∃ minor ps code, as[casesMajor iv + 1 + cv.cidx]? = some minor ∧
          altFor cs.alts.toList k = some (ps, code) ∧ ps.length = cv.numFields ∧ ps.Nodup ∧
          cv.numFields ≤ lamArity minor ∧ (∀ y ∈ ps, look δ y = .var y) ∧
          (∀ y ∈ ps, fvOcc y minor = false) ∧ KFresh κ ps) →
      (∀ k cv minor ps code, findDecl σ.decls k = some (.ctorInfo cv) → cv.induct = iv.name →
        as[casesMajor iv + 1 + cv.cidx]? = some minor → altFor cs.alts.toList k = some (ps, code) →
        VCode σ C P N (R.extR m cv.numParams ps) κ ((cs.discr, .const k (List.replicate cv.numParams .erased ++ ps.map .var)) :: δ)
          (betaN minor (ps.map .fvar)) code) →
      valParams σ iv.name = false →
      VCode σ C P N R κ δ (mkAppN (.const c us) as.toArray) (.cases cs)
  /-- `casesDPR` on a discriminant whose run-time values have the type `t`: the fields of the
  constructor `k` have the types `t.fieldTys k`, and the alternative is checked with the fields of
  type `nat` holding numbers and all fields in the typing context (`partition`: the head
  of a list of numbers is a number). -/
  | casesT {N : List FVarId} {R : RCtx} {κ : KStack} {δ : DEnv} {c : Name} {dv : DefinitionVal} {us : List Level} {iv : InductiveVal}
      {as : List Expr} {m : Expr} {cs : Cases .pure} {t : Total.RTy} :
      findDecl σ.decls c = some (.defnInfo dv) → σ.casesOn? c = some iv →
      as.length = casesArity iv → iv.name ≠ ``Nat → σ.propInd iv.name = false →
      (∀ l, casesSortLevel iv us = some l → EvidentZero l = false) →
      as[casesMajor iv]? = some m → VConv σ C P N R (look δ cs.discr) m →
      RtTy P N R.ty (look δ cs.discr) t →
      (∀ k cv, findDecl σ.decls k = some (.ctorInfo cv) → cv.induct = iv.name →
        k ≠ ``Nat.zero ∧ k ≠ ``Nat.succ ∧ P.ctor? k = some (cv.numParams, cv.numFields) ∧
        ∃ minor ps code, as[casesMajor iv + 1 + cv.cidx]? = some minor ∧
          altFor cs.alts.toList k = some (ps, code) ∧ ps.length = cv.numFields ∧ ps.Nodup ∧
          cv.numFields ≤ lamArity minor ∧ (∀ y ∈ ps, look δ y = .var y) ∧
          (∀ y ∈ ps, fvOcc y minor = false) ∧ KFresh κ ps ∧
          t.fields k = some (cv.numParams, t.fieldTys k) ∧ ps.length = (t.fieldTys k).length) →
      (∀ k cv minor ps code, findDecl σ.decls k = some (.ctorInfo cv) → cv.induct = iv.name →
        as[casesMajor iv + 1 + cv.cidx]? = some minor → altFor cs.alts.toList k = some (ps, code) →
        VCode σ C P (Total.natOfTy ps (t.fieldTys k) ++ N)
          ((R.extR m cv.numParams ps).withTy (ps.zip (t.fieldTys k))) κ
          ((cs.discr, .const k (List.replicate cv.numParams .erased ++ ps.map .var)) :: δ)
          (betaN minor (ps.map .fvar)) code) →
      valParams σ iv.name = false →
      VCode σ C P N R κ δ (mkAppN (.const c us) as.toArray) (.cases cs)
  /-- `casesT` with a choice per constructor `k` (`rb k`) of the discriminant's denotation in the
  alternative: the constructor applied to the fields, or the one of the `cases` (the kernel's
  alternative mentions the discriminant itself where LCNF passes it on, `x :: _ => f x l`, while
  `[] => return l` returns it for `[]`). -/
  | casesTV {N : List FVarId} {R : RCtx} {κ : KStack} {δ : DEnv} {c : Name} {dv : DefinitionVal} {us : List Level} {iv : InductiveVal}
      {as : List Expr} {m : Expr} {cs : Cases .pure} {t : Total.RTy} (rb : Name → Bool) :
      findDecl σ.decls c = some (.defnInfo dv) → σ.casesOn? c = some iv →
      as.length = casesArity iv → iv.name ≠ ``Nat → σ.propInd iv.name = false →
      (∀ l, casesSortLevel iv us = some l → EvidentZero l = false) →
      as[casesMajor iv]? = some m → VConv σ C P N R (look δ cs.discr) m →
      RtTy P N R.ty (look δ cs.discr) t →
      (∀ k cv, findDecl σ.decls k = some (.ctorInfo cv) → cv.induct = iv.name →
        k ≠ ``Nat.zero ∧ k ≠ ``Nat.succ ∧ P.ctor? k = some (cv.numParams, cv.numFields) ∧
        ∃ minor ps code, as[casesMajor iv + 1 + cv.cidx]? = some minor ∧
          altFor cs.alts.toList k = some (ps, code) ∧ ps.length = cv.numFields ∧ ps.Nodup ∧
          cv.numFields ≤ lamArity minor ∧ (∀ y ∈ ps, look δ y = .var y) ∧
          (∀ y ∈ ps, fvOcc y minor = false) ∧ KFresh κ ps ∧
          t.fields k = some (cv.numParams, t.fieldTys k) ∧ ps.length = (t.fieldTys k).length) →
      (∀ k cv minor ps code, findDecl σ.decls k = some (.ctorInfo cv) → cv.induct = iv.name →
        as[casesMajor iv + 1 + cv.cidx]? = some minor → altFor cs.alts.toList k = some (ps, code) →
        VCode σ C P (Total.natOfTy ps (t.fieldTys k) ++ N)
          ((R.extR m cv.numParams ps).withTy (ps.zip (t.fieldTys k))) κ
          (altDen (rb k) cs.discr (.const k (List.replicate cv.numParams .erased ++ ps.map .var)) δ)
          (betaN minor (ps.map .fvar)) code) →
      valParams σ iv.name = false →
      VCode σ C P N R κ δ (mkAppN (.const c us) as.toArray) (.cases cs)
  /-- `Nat.casesOn` as `cases` on a number denotation: the alternative of `Nat.zero` computes the
  first minor premise, with the discriminant denoting `Nat.zero` (LCNF may return it); that of
  `Nat.succ`, whose field `y` holds a number, computes the second minor premise applied to `y`. -/
  | natCases {N : List FVarId} {R : RCtx} {κ : KStack} {δ : DEnv} {c : Name} {dv : DefinitionVal} {us : List Level}
      {iv : InductiveVal} {as : List Expr} {m minor0 minor1 : Expr} {cs : Cases .pure}
      {ps0 : List FVarId} {code0 code1 : Code .pure} {y : FVarId} :
      findDecl σ.decls c = some (.defnInfo dv) → σ.casesOn? c = some iv →
      as.length = casesArity iv → iv.name = ``Nat →
      (∀ l, casesSortLevel iv us = some l → EvidentZero l = false) →
      as[casesMajor iv]? = some m → VConv σ C P N R (look δ cs.discr) m →
      NatDen N (look δ cs.discr) →
      as[casesMajor iv + 1]? = some minor0 → as[casesMajor iv + 2]? = some minor1 →
      altFor cs.alts.toList ``Nat.zero = some (ps0, code0) →
      altFor cs.alts.toList ``Nat.succ = some ([y], code1) →
      1 ≤ lamArity minor1 → look δ y = .var y → fvOcc y minor1 = false → KFresh κ [y] →
      VCode σ C P N R κ ((cs.discr, .const ``Nat.zero []) :: δ) minor0 code0 →
      VCode σ C P (y :: N) (R.ext m [y]) κ δ (betaN minor1 [.fvar y]) code1 →
      VCode σ C P N R κ δ (mkAppN (.const c us) as.toArray) (.cases cs)
  /-- `natCases` with the discriminant denoting `Nat.succ` of the field in the `succ` alternative
  (LCNF may return it), for a program whose successor is the unbounded one. -/
  | natCasesD {N : List FVarId} {R : RCtx} {κ : KStack} {δ : DEnv} {c : Name} {dv : DefinitionVal} {us : List Level}
      {iv : InductiveVal} {as : List Expr} {m minor0 minor1 : Expr} {cs : Cases .pure}
      {ps0 : List FVarId} {code0 code1 : Code .pure} {y : FVarId} :
      SuccOK P → findDecl σ.decls c = some (.defnInfo dv) → σ.casesOn? c = some iv →
      as.length = casesArity iv → iv.name = ``Nat →
      (∀ l, casesSortLevel iv us = some l → EvidentZero l = false) →
      as[casesMajor iv]? = some m → VConv σ C P N R (look δ cs.discr) m →
      NatDen N (look δ cs.discr) →
      as[casesMajor iv + 1]? = some minor0 → as[casesMajor iv + 2]? = some minor1 →
      altFor cs.alts.toList ``Nat.zero = some (ps0, code0) →
      altFor cs.alts.toList ``Nat.succ = some ([y], code1) →
      1 ≤ lamArity minor1 → look δ y = .var y → fvOcc y minor1 = false → KFresh κ [y] →
      VCode σ C P N R κ ((cs.discr, .const ``Nat.zero []) :: δ) minor0 code0 →
      VCode σ C P (y :: N) (R.ext m [y]) κ ((cs.discr, .const ``Nat.succ [.var y]) :: δ)
        (betaN minor1 [.fvar y]) code1 →
      VCode σ C P N R κ δ (mkAppN (.const c us) as.toArray) (.cases cs)
  /-- `natCases` on any discriminant, for an environment whose constructors of `Nat` are
  `Nat.zero` and `Nat.succ`: the major premise's value is then related only to a number
  (`natMajor_nat`), so the discriminant's run-time value is a number. -/
  | natCasesK {N : List FVarId} {R : RCtx} {κ : KStack} {δ : DEnv} {c : Name} {dv : DefinitionVal} {us : List Level}
      {iv : InductiveVal} {as : List Expr} {m minor0 minor1 : Expr} {cs : Cases .pure}
      {ps0 : List FVarId} {code0 code1 : Code .pure} {y : FVarId} :
      findDecl σ.decls c = some (.defnInfo dv) → σ.casesOn? c = some iv →
      as.length = casesArity iv → iv.name = ``Nat →
      (∀ l, casesSortLevel iv us = some l → EvidentZero l = false) →
      as[casesMajor iv]? = some m → VConv σ C P N R (look δ cs.discr) m →
      NatCtors σ →
      as[casesMajor iv + 1]? = some minor0 → as[casesMajor iv + 2]? = some minor1 →
      altFor cs.alts.toList ``Nat.zero = some (ps0, code0) →
      altFor cs.alts.toList ``Nat.succ = some ([y], code1) →
      1 ≤ lamArity minor1 → look δ y = .var y → fvOcc y minor1 = false → KFresh κ [y] →
      VCode σ C P N R κ ((cs.discr, .const ``Nat.zero []) :: δ) minor0 code0 →
      VCode σ C P (y :: N) (R.ext m [y]) κ δ (betaN minor1 [.fvar y]) code1 →
      VCode σ C P N R κ δ (mkAppN (.const c us) as.toArray) (.cases cs)
  /-- `natCasesD` on any discriminant (as `natCasesK`). -/
  | natCasesDK {N : List FVarId} {R : RCtx} {κ : KStack} {δ : DEnv} {c : Name} {dv : DefinitionVal} {us : List Level}
      {iv : InductiveVal} {as : List Expr} {m minor0 minor1 : Expr} {cs : Cases .pure}
      {ps0 : List FVarId} {code0 code1 : Code .pure} {y : FVarId} :
      SuccOK P → findDecl σ.decls c = some (.defnInfo dv) → σ.casesOn? c = some iv →
      as.length = casesArity iv → iv.name = ``Nat →
      (∀ l, casesSortLevel iv us = some l → EvidentZero l = false) →
      as[casesMajor iv]? = some m → VConv σ C P N R (look δ cs.discr) m →
      NatCtors σ →
      as[casesMajor iv + 1]? = some minor0 → as[casesMajor iv + 2]? = some minor1 →
      altFor cs.alts.toList ``Nat.zero = some (ps0, code0) →
      altFor cs.alts.toList ``Nat.succ = some ([y], code1) →
      1 ≤ lamArity minor1 → look δ y = .var y → fvOcc y minor1 = false → KFresh κ [y] →
      VCode σ C P N R κ ((cs.discr, .const ``Nat.zero []) :: δ) minor0 code0 →
      VCode σ C P (y :: N) (R.ext m [y]) κ ((cs.discr, .const ``Nat.succ [.var y]) :: δ)
        (betaN minor1 [.fvar y]) code1 →
      VCode σ C P N R κ δ (mkAppN (.const c us) as.toArray) (.cases cs)
  /-- A join point with one parameter `y` for the β-redex `(fun _ => b) s`: its body computes `b`
  at `y` (with the enclosing stack), and the code after it computes `s` with the join point on top
  of the stack. -/
  | jp {N : List FVarId} {R : RCtx} {κ : KStack} {δ : DEnv} {d : FunDecl .pure} {k : Code .pure} {n : Name}
      {T b s : Expr} {bi : BinderInfo} {y : FVarId} :
      funParams d = [y] → look δ y = .var y → fvOcc y b = false → KFresh κ [y] →
      VCode σ C P N R κ δ (b.instantiate1' (.fvar y)) d.value →
      VCode σ C P N R ((d.fvarId, b) :: κ) ((d.fvarId, .clo [y] d.value δ) :: δ) s k →
      VCode σ C P N R κ δ (.app (.lam n T b bi) s) (.jp d k)
  /-- A jump to the join point on top of the stack, with a variable whose denotation matches the
  term. -/
  | jmp {N : List FVarId} {R : RCtx} {κ : KStack} {δ : DEnv} {e b : Expr} {j x : FVarId} :
      VConv σ C P N R (look δ x) e → VCode σ C P N R ((j, b) :: κ) δ e (.jmp j #[.fvar x])
  /-- A term whose values are values of a term that the code computes, under every substitution
  of results. -/
  | conv {N : List FVarId} {R : RCtx} {κ : KStack} {δ : DEnv} {e e' : Expr} {c : Code .pure} :
      (∀ θ, ResSubst σ C θ → ∀ v, SrcEval σ C (substF θ 0 e) v →
        SrcEval σ C (substF θ 0 e') v) →
      VCode σ C P N R κ δ e' c → VCode σ C P N R κ δ e c
  /-- Any code for a term without a value under every substitution of results: LCNF's `⊥` for an
  alternative that the kernel proves impossible (`absurd`, `False.elim`, `noConfusion` on
  distinct constructors), whose kernel term ends at a recursor spine without ι (`NoVal.lean`). -/
  | noVal {N : List FVarId} {R : RCtx} {κ : KStack} {δ : DEnv} {e : Expr} {c : Code .pure} :
      (∀ θ, ResSubst σ C θ → ∀ v, ¬ SrcEval σ C (substF θ 0 e) v) → VCode σ C P N R κ δ e c
  /-- A `let` that renames a variable (`let x := a`; the parameters of an inlined local function,
  the continuation under the denotation of `a`, which matches a kernel term that has a
  value wherever the term has one. -/
  | alias {N : List FVarId} {R : RCtx} {κ : KStack} {δ : DEnv} {e e' : Expr} {d : LetDecl .pure}
      {k : Code .pure} {a : FVarId} :
      d.value = .fvar a #[] → VConv σ C P N R (look δ a) e' →
      (∀ θ ρ v, SubstRel σ C θ ρ → SrcEval σ C (substF θ 0 e) v → ∃ v', SrcEval σ C (substF θ 0 e') v') →
      VCode σ C P N R κ ((d.fvarId, look δ a) :: δ) e k → VCode σ C P N R κ δ e (.let d k)
  /-- Code whose every run returning a value is matched by a run of the code `c` to the same value,
  with binders fresh wherever those of `c` are (`c'` is `c` with its tail-called local
  functions inlined, `LcnfProof/Init/LocInl.lean`). -/
  | inl {N : List FVarId} {R : RCtx} {κ : KStack} {δ : DEnv} {e : Expr} {c c' : Code .pure} :
      (∀ ρ, LetFresh ρ c → LetFresh ρ c') →
      (∀ ρ n w, evalCode P n ρ c' = .ok w → ∃ n', evalCode P n' ρ c = .ok w) →
      VCode σ C P N R κ δ e c' → VCode σ C P N R κ δ e c
  /-- Code related to the term by the semantics: the conclusion of `vcode_sim` for
  these indices, proved outside the rules (`Init/FunFront.lean`: from `FSem`, for code that binds
  function-typed variables). -/
  | sem {N : List FVarId} {R : RCtx} {κ : KStack} {δ : DEnv} {e : Expr} {c : Code .pure} :
      (∀ (θ : List (FVarId × Expr)) (ρ : Env) (v vf : Expr), EnvVal P δ ρ → Bound δ ρ →
        NatEnv N ρ → Total.TyEnv R.ty ρ → SubstRel σ C θ ρ → RecHyp σ C P R θ →
        KOK σ C P θ ρ κ → LetFresh ρ c → SrcEval σ C (substF θ 0 e) v → Kont σ C θ κ v vf →
        ∃ n w, evalCode P n ρ c = .ok w ∧ VRel σ vf w) →
      VCode σ C P N R κ δ e c
end

theorem VConvL.length_eq {P : Prog} :
    ∀ {ds : List Den} {es : List Expr}, VConvL σ C P N R ds es → ds.length = es.length
  | _, _, .nil => rfl
  | _, _, .cons _ h => by simp [VConvL.length_eq h]

/-! ## Determinism, shapes, the `let` values -/

mutual
theorem vconv_det {P : Prog} (hN : NatOK σ P) :
    ∀ {d : Den} {e : Expr}, VConv σ C P N R d e → ∀ {ρ : Env} {w w' : Val},
      DenVal P ρ d w → DenVal P ρ d w' → w = w'
  | _, _, .nat hd, _, _, _, h1, h2 => natConv_det hN hd h1 h2
  | _, _, .var, _, _, _, h1, h2 => by
    cases h1 with
    | var h1 => cases h2 with
      | var h2 => rw [h1] at h2; cases h2; rfl
  | _, _, .erased _, _, _, _, h1, h2 => by cases h1; cases h2; rfl
  | _, _, .erasedTy _, _, _, _, h1, h2 => by cases h1; cases h2; rfl
  | _, _, .ctor _ _ _ _ _ _ _ hl _, _, _, _, h1, h2 => by
    cases h1 with
    | const hl1 hc1 =>
      cases h2 with
      | const hl2 hc2 =>
        rw [vconvL_det hN hl hl1 hl2] at hc1
        exact constApp_det hc1 hc2
  | _, _, .mdata hd, _, _, _, h1, h2 => vconv_det hN hd h1 h2
  | _, _, .proj hd _ _, _, _, _, h1, h2 => by
    cases h1 with
    | proj hd1 hc1 ha1 =>
      cases h2 with
      | proj hd2 hc2 ha2 =>
        have := vconv_det hN hd hd1 hd2
        cases this
        rw [hc1] at hc2; cases hc2
        rw [ha1] at ha2; cases ha2; rfl
  | _, _, .call .., _, _, _, h1, h2 => by
    cases h1 with
    | const hl1 hc1 =>
      cases h2 with
      | const hl2 hc2 =>
        cases hl1; cases hl2
        exact constApp_det hc1 hc2
  | _, _, .app _ _ _ _ _ _ _ _ _ _ _ _ hl _, _, _, _, h1, h2 => by
    cases h1 with
    | const hl1 hc1 =>
      cases h2 with
      | const hl2 hc2 =>
        rw [vconvL_det hN hl hl1 hl2] at hc1
        exact constApp_det hc1 hc2
  | _, _, .recCall _ _ _ _ _ _ _ _ _ _ _ _ hl _ _, _, _, _, h1, h2 => by
    cases h1 with
    | const hl1 hc1 =>
      cases h2 with
      | const hl2 hc2 =>
        rw [vconvL_det hN hl hl1 hl2] at hc1
        exact constApp_det hc1 hc2
  | _, _, .recCallC _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hl _ _, _, _, _, h1, h2 => by
    cases h1 with
    | const hl1 hc1 =>
      cases h2 with
      | const hl2 hc2 =>
        rw [vconvL_det hN hl hl1 hl2] at hc1
        exact constApp_det hc1 hc2
  | _, _, .appRec _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hl _, _, _, _, h1, h2 => by
    cases h1 with
    | const hl1 hc1 =>
      cases h2 with
      | const hl2 hc2 =>
        rw [vconvL_det hN hl hl1 hl2] at hc1
        exact constApp_det hc1 hc2
  | _, _, .appF _ _ _ _ _ _ _ _ _ _ _ _ _ hl _, _, _, _, h1, h2 => by
    cases h1 with
    | const hl1 hc1 =>
      cases h2 with
      | const hl2 hc2 =>
        rw [vconvL_det hN hl hl1 hl2] at hc1
        exact constApp_det hc1 hc2
  | _, _, .appRecF _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hl _, _, _, _, h1, h2 => by
    cases h1 with
    | const hl1 hc1 =>
      cases h2 with
      | const hl2 hc2 =>
        rw [vconvL_det hN hl hl1 hl2] at hc1
        exact constApp_det hc1 hc2
  | _, _, .callS _ _ hl, _, _, _, h1, h2 => by
    cases h1 with
    | const hl1 hc1 =>
      cases h2 with
      | const hl2 hc2 =>
        rw [vconvL_det hN hl hl1 hl2] at hc1
        exact constApp_det hc1 hc2
  | _, _, .conv _ hd, _, _, _, h1, h2 => vconv_det hN hd h1 h2
  | _, _, .succV _ hd _, _, _, _, h1, h2 => by
    cases h1 with
    | const hl1 hc1 =>
      cases h2 with
      | const hl2 hc2 =>
        cases hl1 with
        | cons ha1 hn1 =>
          cases hl2 with
          | cons ha2 hn2 =>
            cases hn1; cases hn2
            rw [vconv_det hN hd ha1 ha2] at hc1
            exact constApp_det hc1 hc2
  | _, _, .natAdd _ _ hd1 hd2 _ _, _, _, _, h1, h2 => by
    cases h1 with
    | const hl1 hc1 =>
      cases h2 with
      | const hl2 hc2 =>
        cases hl1 with
        | cons ha1 hn1 =>
          cases hn1 with
          | cons hb1 hm1 =>
            cases hl2 with
            | cons ha2 hn2 =>
              cases hn2 with
              | cons hb2 hm2 =>
                cases hm1; cases hm2
                rw [vconv_det hN hd1 ha1 ha2, vconv_det hN hd2 hb1 hb2] at hc1
                exact constApp_det hc1 hc2
  | _, _, .natOp _ _ hd1 hd2 _ _, _, _, _, h1, h2 => by
    cases h1 with
    | const hl1 hc1 =>
      cases h2 with
      | const hl2 hc2 =>
        cases hl1 with
        | cons ha1 hn1 =>
          cases hn1 with
          | cons hb1 hm1 =>
            cases hl2 with
            | cons ha2 hn2 =>
              cases hn2 with
              | cons hb2 hm2 =>
                cases hm1; cases hm2
                rw [vconv_det hN hd1 ha1 ha2, vconv_det hN hd2 hb1 hb2] at hc1
                exact constApp_det hc1 hc2
  | _, _, .succR _ hd _, _, _, _, h1, h2 => by
    cases h1 with
    | const hl1 hc1 =>
      cases h2 with
      | const hl2 hc2 =>
        cases hl1 with
        | cons ha1 hn1 =>
          cases hl2 with
          | cons ha2 hn2 =>
            cases hn1; cases hn2
            rw [vconv_det hN hd ha1 ha2] at hc1
            exact constApp_det hc1 hc2
  | _, _, .succ _ hd _, _, _, _, h1, h2 => by
    cases h1 with
    | const hl1 hc1 =>
      cases h2 with
      | const hl2 hc2 =>
        cases hl1 with
        | cons ha1 hn1 =>
          cases hl2 with
          | cons ha2 hn2 =>
            cases hn1; cases hn2
            rw [vconv_det hN hd ha1 ha2] at hc1
            exact constApp_det hc1 hc2
theorem vconvL_det {P : Prog} (hN : NatOK σ P) :
    ∀ {ds : List Den} {es : List Expr}, VConvL σ C P N R ds es → ∀ {ρ : Env} {ws ws' : List Val},
      DenValL P ρ ds ws → DenValL P ρ ds ws' → ws = ws'
  | _, _, .nil, _, _, _, h1, h2 => by cases h1; cases h2; rfl
  | _, _, .cons hd hl, _, _, _, h1, h2 => by
    cases h1 with
    | cons ha1 hn1 =>
      cases h2 with
      | cons ha2 hn2 => rw [vconv_det hN hd ha1 ha2, vconvL_det hN hl hn1 hn2]
end

theorem vconv_not_str {P : Prog} {l : LitValue} (hl : ∀ n, l ≠ .nat n) :
    ∀ {d : Den} {e : Expr}, VConv σ C P N R d e → d ≠ .lit l
  | _, _, .nat h => by
    have := natConv_shape h
    intro hd; subst hd; cases this; exact hl _ rfl
  | _, _, .var => by intro h; cases h
  | _, _, .erased _ => by intro h; cases h
  | _, _, .erasedTy _ => by intro h; cases h
  | _, _, .ctor .. => by intro h; cases h
  | _, _, .mdata h => vconv_not_str hl h
  | _, _, .proj .. => by intro h; cases h
  | _, _, .call .. => by intro h; cases h
  | _, _, .app .. => by intro h; cases h
  | _, _, .succ .. => by intro h; cases h
  | _, _, .succV .. => by intro h; cases h
  | _, _, .succR .. => by intro h; cases h
  | _, _, .natAdd .. => by intro h; cases h
  | _, _, .natOp .. => by intro h; cases h
  | _, _, .conv _ h => vconv_not_str hl h
  | _, _, .recCall .. => by intro h; cases h
  | _, _, .recCallC .. => by intro h; cases h
  | _, _, .appRec .. => by intro h; cases h
  | _, _, .appF .. => by intro h; cases h
  | _, _, .appRecF .. => by intro h; cases h
  | _, _, .callS .. => by intro h; cases h

theorem vconv_proj_inv' {P : Prog} : ∀ {d0 : Den} {e : Expr}, VConv σ C P N R d0 e →
    ∀ {S : Name} {i : Nat} {d : Den}, d0 = .proj S i d → ∃ e', VConv σ C P N R d e'
  | _, _, .nat h, _, _, _, rfl => absurd rfl (natConv_ne_proj h)
  | _, _, .mdata h, _, _, _, hd => vconv_proj_inv' h hd
  | _, _, .proj h _ _, _, _, _, hd => by cases hd; exact ⟨_, h⟩
  | _, _, .conv _ h, _, _, _, hd => vconv_proj_inv' h hd
  | _, _, .var, _, _, _, hd | _, _, .erased _, _, _, _, hd | _, _, .ctor .., _, _, _, hd
  | _, _, .call .., _, _, _, hd | _, _, .app .., _, _, _, hd | _, _, .succ .., _, _, _, hd
  | _, _, .succV .., _, _, _, hd | _, _, .succR .., _, _, _, hd | _, _, .natAdd .., _, _, _, hd
  | _, _, .natOp .., _, _, _, hd
  | _, _, .recCall .., _, _, _, hd | _, _, .appRec .., _, _, _, hd | _, _, .recCallC .., _, _, _, hd
  | _, _, .appF .., _, _, _, hd | _, _, .appRecF .., _, _, _, hd
  | _, _, .callS .., _, _, _, hd | _, _, .erasedTy _, _, _, _, hd => by cases hd

theorem vconv_proj_inv {P : Prog} {S : Name} {i : Nat} {d : Den} {e : Expr}
    (h : VConv σ C P N R (.proj S i d) e) : ∃ e', VConv σ C P N R d e' :=
  vconv_proj_inv' h rfl

theorem vconv_const_inv' {P : Prog} : ∀ {d0 : Den} {e : Expr}, VConv σ C P N R d0 e →
    ∀ {c : Name} {ds : List Den}, d0 = .const c ds → ∃ es, VConvL σ C P N R ds es
  | _, _, .nat h, _, _, rfl => by
    rcases natConv_const_inv h with ⟨rfl, rfl⟩ | ⟨rfl, d, a, rfl, hh⟩
    · exact ⟨[], .nil⟩
    · exact ⟨[a], .cons (.nat hh) .nil⟩
  | _, _, .ctor _ _ _ _ _ _ _ hl _, _, _, hd => by cases hd; exact ⟨_, hl⟩
  | _, _, .mdata h, _, _, hd => vconv_const_inv' h hd
  | _, _, .call .., _, _, hd => by cases hd; exact ⟨[], .nil⟩
  | _, _, .app _ _ _ _ _ _ _ _ _ _ _ _ hl _, _, _, hd => by cases hd; exact ⟨_, hl⟩
  | _, _, .succ (a := a) _ h _, _, _, hd => by cases hd; exact ⟨[a], .cons h .nil⟩
  | _, _, .succV (a := a) _ h _, _, _, hd => by cases hd; exact ⟨[a], .cons h .nil⟩
  | _, _, .succR (a := a) _ h _, _, _, hd => by cases hd; exact ⟨[a], .cons h .nil⟩
  | _, _, .natAdd (a := a) (b := b) _ _ h1 h2 _ _, _, _, hd => by
    cases hd; exact ⟨[a, b], .cons h1 (.cons h2 .nil)⟩
  | _, _, .natOp (a := a) (b := b) _ _ h1 h2 _ _, _, _, hd => by
    cases hd; exact ⟨[a, b], .cons h1 (.cons h2 .nil)⟩
  | _, _, .conv _ h, _, _, hd => vconv_const_inv' h hd
  | _, _, .recCall _ _ _ _ _ _ _ _ _ _ _ _ hl _ _, _, _, hd => by cases hd; exact ⟨_, hl⟩
  | _, _, .recCallC _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hl _ _, _, _, hd => by cases hd; exact ⟨_, hl⟩
  | _, _, .appRec _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hl _, _, _, hd => by cases hd; exact ⟨_, hl⟩
  | _, _, .appF _ _ _ _ _ _ _ _ _ _ _ _ _ hl _, _, _, hd => by cases hd; exact ⟨_, hl⟩
  | _, _, .appRecF _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hl _, _, _, hd => by cases hd; exact ⟨_, hl⟩
  | _, _, .callS _ _ hl, _, _, hd => by cases hd; exact ⟨_, hl⟩
  | _, _, .var, _, _, hd | _, _, .erased _, _, _, hd | _, _, .proj .., _, _, hd
  | _, _, .erasedTy _, _, _, hd => by cases hd

theorem vconv_const_inv {P : Prog} {c : Name} {ds : List Den} {e : Expr}
    (h : VConv σ C P N R (.const c ds) e) : ∃ es, VConvL σ C P N R ds es :=
  vconv_const_inv' h rfl

theorem VConvL.getElem? {P : Prog} : ∀ {ds : List Den} {es : List Expr},
    VConvL σ C P N R ds es → ∀ {k : Nat} {d : Den}, ds[k]? = some d →
      ∃ e, es[k]? = some e ∧ VConv σ C P N R d e
  | _, _, .nil, _, _, h => by simp at h
  | _, _, .cons hd _, 0, _, h => by simp at h; subst h; exact ⟨_, rfl, hd⟩
  | _, _, .cons _ hl, k + 1, _, h => by simpa using VConvL.getElem? hl (by simpa using h)

/-- The value of a term that a variable's denotation matches is the variable's value. -/
theorem vconv_var_val' {P : Prog} {θ : List (FVarId × Expr)} {ρ : Env}
    (hsr : SubstRel σ C θ ρ) : ∀ {d : Den} {e : Expr}, VConv σ C P N R d e → ∀ {y : FVarId},
      d = .var y → ∀ {v : Expr}, SrcEval σ C (substF θ 0 e) v → sfind θ y = some v
  | _, _, .nat h, _, rfl, _, _ => by have := natConv_shape h; cases this
  | _, _, .var (p := y), _, hd, v, h => by
    cases hd
    cases hs : sfind θ y with
    | none => rw [substF_fvar_none hs] at h; exact (srcEval_fvar_inv h).elim
    | some a =>
      rw [substF_fvar_some hs] at h
      cases (hsr y a hs).1 with
      | mk _ hfix _ => rw [hfix v h]
  | _, _, .mdata h', _, hd, _, h => vconv_var_val' hsr h' hd (srcEval_mdata_inv h)
  | _, _, .conv hc h', _, hd, _, h => vconv_var_val' hsr h' hd (hc _ hsr.res _ h)
  | _, _, .erased _, _, hd, _, _ | _, _, .ctor .., _, hd, _, _ | _, _, .proj .., _, hd, _, _
  | _, _, .call .., _, hd, _, _ | _, _, .app .., _, hd, _, _ | _, _, .succ .., _, hd, _, _
  | _, _, .succV .., _, hd, _, _ | _, _, .succR .., _, hd, _, _ | _, _, .natAdd .., _, hd, _, _
  | _, _, .natOp .., _, hd, _, _
  | _, _, .recCall .., _, hd, _, _ | _, _, .appRec .., _, hd, _, _ | _, _, .recCallC .., _, hd, _, _
  | _, _, .appF .., _, hd, _, _ | _, _, .appRecF .., _, hd, _, _
  | _, _, .callS .., _, hd, _, _ | _, _, .erasedTy _, _, hd, _, _ => by cases hd

theorem vconv_var_val {P : Prog} {θ : List (FVarId × Expr)} {ρ : Env} (hsr : SubstRel σ C θ ρ)
    {y : FVarId} {e : Expr} (hd : VConv σ C P N R (.var y) e) {v : Expr}
    (h : SrcEval σ C (substF θ 0 e) v) : sfind θ y = some v :=
  vconv_var_val' hsr hd rfl h

theorem find_of_vdata {P : Prog} (hN : NatOK σ P) {δ : DEnv} {ρ : Env} (henv : EnvVal P δ ρ)
    (hbd : Bound δ ρ) {x : FVarId} {e : Expr} {w : Val} (hd : VConv σ C P N R (look δ x) e)
    (hw : DenVal P ρ (look δ x) w) : ρ.find? x = some w := by
  by_cases hx : look δ x = .var x
  · rw [hx] at hw; cases hw with | var h => exact h
  · obtain ⟨w0, h0⟩ := hbd x hx
    rw [h0, vconv_det hN hd (henv.look h0) hw]

theorem argVals_of_vdata {P : Prog} (hN : NatOK σ P) {δ : DEnv} {ρ : Env} (henv : EnvVal P δ ρ)
    (hbd : Bound δ ρ) : ∀ (as : List (Arg .pure)) {es : List Expr} {ws : List Val},
      VConvL σ C P N R (as.map (argDen δ)) es → DenValL P ρ (as.map (argDen δ)) ws →
      as.mapM (argVal ρ) = .ok ws
  | [], _, _, _, hw => by cases hw; rfl
  | a :: as, _, _, hd, hw => by
    cases hd with
    | cons hd1 hdl =>
      cases hw with
      | cons hw1 hwl =>
        rw [List.mapM_cons, argVals_of_vdata hN henv hbd as hdl hwl]
        cases a with
        | fvar y =>
          simp only [argDen] at hd1 hw1
          simp only [argVal, find_of_vdata hN henv hbd hd1 hw1]
          rfl
        | erased => cases hw1; rfl
        | type _ _ => cases hw1; rfl

theorem evalLet_of_vdata {P : Prog} (hN : NatOK σ P) {δ : DEnv} {ρ : Env} (henv : EnvVal P δ ρ)
    (hbd : Bound δ ρ) {v : LetValue .pure} (hnf : ∀ f args, v ≠ .fvar f args) {e : Expr}
    {w : Val} (hd : VConv σ C P N R (letDen δ v) e) (hw : DenVal P ρ (letDen δ v) w) :
    ∃ n, evalLet P n ρ v = .ok w := by
  cases v with
  | lit l =>
    simp only [letDen] at hd hw
    cases l with
    | nat m => cases hw; exact ⟨1, rfl⟩
    | _ => exact absurd rfl (vconv_not_str (by intro n h; cases h) hd)
  | erased => cases hw; exact ⟨1, rfl⟩
  | proj S i x h =>
    simp only [letDen] at hd hw
    cases hw with
    | proj hdx hc ha =>
      obtain ⟨e', hd'⟩ := vconv_proj_inv hd
      refine ⟨1, ?_⟩
      simp only [evalLet, find_of_vdata hN henv hbd hd' hdx, hc, ha]
      rfl
  | const c us args h =>
    simp only [letDen] at hd hw
    cases hw with
    | const hl hc =>
      rename_i m
      obtain ⟨es, hdl⟩ := vconv_const_inv hd
      refine ⟨m + 1, ?_⟩
      rw [evalLet_const, argVals, argVals_of_vdata hN henv hbd _ hdl hl]
      exact hc
  | fvar f args => exact absurd rfl (hnf f args)
  | _ => contradiction

/-! ## Invariants -/

theorem substF_const (θ : List (FVarId × Expr)) (k : Nat) (c : Name) (us : List Level) :
    substF θ k (.const c us) = .const c us := rfl

theorem lamArity_substF (θ : List (FVarId × Expr)) : ∀ (M : Expr) (k : Nat),
    lamArity M ≤ lamArity (substF θ k M)
  | .lam n t b bi, k => by
    simp only [lamArity, substF]; exact Nat.succ_le_succ (lamArity_substF θ b (k + 1))
  | .bvar _, _ | .fvar _, _ | .mvar _, _ | .sort _, _ | .const .., _ | .app .., _ | .forallE .., _
  | .letE .., _ | .lit _, _ | .mdata .., _ | .proj .., _ => by simp [lamArity]

/-- The substitution of fields recorded by `RCtx.rb`: the variables `ps` replaced by their
values `fs`. -/
theorem map_substF_fvar {θ : List (FVarId × Expr)} :
    ∀ {ps : List FVarId} {fs : List Expr}, ps.map (sfind θ) = fs.map some →
      ps.map (fun p => substF θ 0 (.fvar p)) = fs
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | p :: ps, f :: fs, h => by
    simp only [List.map_cons, List.cons.injEq] at h ⊢
    exact ⟨substF_fvar_some h.1, map_substF_fvar h.2⟩

/-- **The kernel value of a rebuilt constructor**: the constructor `k` applied to closed fixed
arguments `pars` and to the variables `ps`, whose values are `fs`, evaluates to `k` applied to
`pars` and `fs`. -/
theorem rebuild_val {θ : List (FVarId × Expr)} {k : Name} {cv : ConstructorVal} {kus : List Level}
    {pars : List Expr} {ps : List FVarId} {fs : List Expr} {v : Expr}
    (hc : findDecl σ.decls k = some (.ctorInfo cv)) (hcs : σ.casesOn? k = none)
    (hlen : pars.length + ps.length = cv.numParams + cv.numFields)
    (hcl : ∀ p ∈ pars, ∀ q, fvOcc q p = false) (hfp : ∀ p ∈ pars, SimIota.Fixed σ C p)
    (hps : ps.map (sfind θ) = fs.map some) (hff : ∀ f ∈ fs, SimIota.Fixed σ C f)
    (h : SrcEval σ C (substF θ 0 (mkAppN (.const k kus) (pars ++ ps.map Expr.fvar).toArray)) v) :
    v = mkAppN (.const k kus) (pars ++ fs).toArray := by
  rw [substF_mkAppN, substF_const] at h
  have hpe : pars.map (substF θ 0) = pars := by
    conv_rhs => rw [← List.map_id pars]
    exact List.map_congr_left fun p hp =>
      (substF_ext p 0 (fun q hq => by rw [hcl p hp q] at hq; cases hq)).trans (substF_nil p 0)
  have hfe : (ps.map Expr.fvar).map (substF θ 0) = fs := by
    rw [List.map_map]; exact map_substF_fvar hps
  have hargs_eq : (pars ++ ps.map Expr.fvar).map (substF θ 0) = pars ++ fs := by
    rw [List.map_append, hpe, hfe]
  rw [hargs_eq] at h
  have hfl : fs.length = ps.length := by
    have := congrArg List.length hps; simp at this; omega
  obtain ⟨vs, hvl, hargs, rfl⟩ := srcEval_ctor_inv hc hcs (by simp; omega) h
  have hfix : ∀ a ∈ pars ++ fs, SimIota.Fixed σ C a := by
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact hfp a ha
    · exact hff a ha
  have hvs : vs = pars ++ fs := by
    refine List.ext_getElem hvl.symm fun i h1 h2 => ?_
    exact hfix _ (List.getElem_mem h2) _
      (hargs i _ _ (List.getElem?_eq_getElem h2) (List.getElem?_eq_getElem h1))
  rw [hvs]

theorem VRelL.drop : ∀ {as bs : List Expr} {ws : List Val}, VRelL σ (as ++ bs) ws →
    VRelL σ bs (ws.drop as.length)
  | [], _, _, h => h
  | _ :: as, _, _, .cons _ h => by simpa using VRelL.drop (as := as) h

theorem Bound.cons {δ : DEnv} {ρ : Env} (h : Bound δ ρ) (x : FVarId) (d : Den) (w : Val) :
    Bound ((x, d) :: δ) ((x, w) :: ρ) := by
  intro y hy
  by_cases hyx : y = x
  · subst hyx; exact ⟨w, Env.find?_cons_eq⟩
  · rw [look_cons_ne hyx] at hy; rw [Env.find?_cons_ne hyx]; exact h y hy

theorem SubstRel.cons {θ : List (FVarId × Expr)} {ρ : Env} (h : SubstRel σ C θ ρ) {x : FVarId}
    (hx : ρ.find? x = none) (w : Val) : SubstRel σ C θ ((x, w) :: ρ) := by
  intro p a hp
  obtain ⟨hr, w', hw', hv⟩ := h p a hp
  have hpx : p ≠ x := by intro e; subst e; rw [hx] at hw'; cases hw'
  exact ⟨hr, w', by rw [Env.find?_cons_ne hpx]; exact hw', hv⟩

theorem RecHyp.fresh {P : Prog} {R : RCtx} {θ : List (FVarId × Expr)} {ρ : Env}
    (hrh : RecHyp σ C P R θ) (hsr : SubstRel σ C θ ρ) {ps : List FVarId}
    (hfresh : ∀ y ∈ ps, Env.find? ρ y = none) :
    ∀ s, R.self = some s → ∀ y, (y ∈ R.le ∨ y ∈ R.lt) → y ∉ ps := by
  intro s hs y hy hyp
  obtain ⟨a, ha⟩ := hrh.bound hs y hy
  obtain ⟨-, w', hw', -⟩ := hsr y a ha
  rw [hfresh y hyp] at hw'; cases hw'

theorem DenValL.of_getElem {P : Prog} {ρ : Env} : ∀ {ds : List Den} {ws : List Val},
    ds.length = ws.length →
    (∀ (i : Nat) d w, ds[i]? = some d → ws[i]? = some w → DenVal P ρ d w) → DenValL P ρ ds ws
  | [], [], _, _ => .nil
  | d :: ds, w :: ws, hl, h =>
    .cons (h 0 d w rfl rfl) (DenValL.of_getElem (by simpa using hl)
      (fun i d' w' hd hw => h (i + 1) d' w' hd hw))
  | [], _ :: _, hl, _ | _ :: _, [], hl, _ => by simp at hl

/-- Replacing the denotation of a bound variable by another one that denotes its value. -/
theorem EnvVal.update {P : Prog} {δ : DEnv} {ρ : Env} (h : EnvVal P δ ρ) {x : FVarId} {d : Den}
    (hd : ∀ w, ρ.find? x = some w → DenVal P ρ d w) : EnvVal P ((x, d) :: δ) ρ := by
  refine .mk fun y w hy => ?_
  by_cases hyx : y = x
  · subst hyx; rw [look_cons_eq]; exact hd w hy
  · rw [look_cons_ne hyx]; exact h.look hy

theorem evalCode_cases_bind (P : Prog) (n : Nat) (ρ : Env) (ps : List FVarId) (vs : List Val)
    (code : Code .pure) :
    (if ps.isEmpty then evalCode P n ρ code else evalCode P n (bindParams ρ ps vs) code) =
      evalCode P n (bindParams ρ ps vs) code := by
  cases ps <;> simp [bindParams]

/-- A number parameter whose argument has numerals as kernel values receives a number. -/
theorem ws_nat_of_numE {N : List FVarId} {θ : List (FVarId × Expr)} {ρ : Env}
    {es vs : List Expr} {ws : List Val} {j : Nat} {e : Expr}
    (hne : NatEnv N ρ) (hsr : SubstRel σ C θ ρ)
    (hvl : (es.map (substF θ 0)).length = vs.length)
    (hargs : ∀ (i : Nat) a v, (es.map (substF θ 0))[i]? = some a → vs[i]? = some v →
      SrcEval σ C a v)
    (hvw : VRelL σ vs ws) (he : es[j]? = some e) (hsem : NumE σ C N e) :
    ∃ n, ws[j]? = some (.nat n) := by
  have hj : j < es.length := (List.getElem?_eq_some_iff.mp he).1
  have hvj : j < vs.length := by rw [← hvl, List.length_map]; exact hj
  obtain ⟨wj, hwj, hv⟩ := VRelL.getElem? hvw (k := j) (a := vs[j]) (by simp [hvj])
  have hnum : ∀ q ∈ N, ∀ s, sfind θ q = some s → NatShape s := by
    intro q hq s hs
    obtain ⟨-, w', hw', hv'⟩ := hsr q s hs
    obtain ⟨k, hk⟩ := hne q hq
    rw [hk] at hw'; cases hw'
    exact natShape_of_vrel s hv'
  have hev := hargs j _ vs[j] (by rw [List.getElem?_map, he]; rfl) (by simp [hvj])
  obtain ⟨n, rfl⟩ := vrel_natShape (hsem θ hsr.res hnum vs[j] hev) hv
  exact ⟨n, hwj⟩

/-- `SrcEval` on a kernel `let`: the value evaluates, and the body at its value. -/
theorem srcEval_letE_inv {n : Name} {T v b w : Expr} {nd : Bool}
    (h : SrcEval σ C (.letE n T v b nd) w) :
    ∃ v', SrcEval σ C v v' ∧ SrcEval σ C (b.instantiate1' v') w := by
  generalize hE : Expr.letE n T v b nd = E at h
  cases h with
  | zeta h1 h2 => cases hE; exact ⟨_, h1, h2⟩
  | atom ha => subst hE; exact ha.elim
  | _ =>
    first
    | (cases hE; done)
    | exact absurd hE (mkAppN_const_ne (fun _ _ h => by cases h))

/-- A fresh variable that `δ` does not bind. -/
theorem EnvVal.cons_var {P : Prog} {δ : DEnv} {ρ : Env} (h : EnvVal P δ ρ) {x : FVarId} {w : Val}
    (hx : Env.find? ρ x = none) (hxd : Keq.look δ x = Den.var x) : EnvVal P δ ((x, w) :: ρ) := by
  refine .mk fun y v hy => ?_
  by_cases hyx : y = x
  · subst hyx
    rw [Env.find?_cons_eq] at hy
    cases hy
    rw [hxd]
    exact .var Env.find?_cons_eq
  · rw [Env.find?_cons_ne hyx] at hy
    exact (h.look hy).weaken hx

theorem Bound.cons_var {δ : DEnv} {ρ : Env} (h : Bound δ ρ) (x : FVarId) (w : Val) :
    Bound δ ((x, w) :: ρ) := by
  intro y hy
  by_cases hyx : y = x
  · subst hyx; exact ⟨w, Env.find?_cons_eq⟩
  · rw [Env.find?_cons_ne hyx]; exact h y hy

/-- **A saturated `casesOn` applied to one more argument** (the matcher's generalized hypothesis):
its value is that of the alternative of the major's constructor applied to the fields and to the
argument, when the alternatives are λs with more leading λs than fields. -/
theorem srcEval_casesX_inv {c : Name} {dv : DefinitionVal} {us : List Level} {iv : InductiveVal}
    {as : List Expr} {x v : Expr} (hdef : findDecl σ.decls c = some (.defnInfo dv))
    (hcs : σ.casesOn? c = some iv) (hlen : as.length = casesArity iv) (hnat : iv.name ≠ ``Nat)
    (hsort : ∀ l, casesSortLevel iv us = some l → EvidentZero l = false)
    (hlam : ∀ k cv alt, findDecl σ.decls k = some (.ctorInfo cv) → cv.induct = iv.name →
      as[casesMajor iv + 1 + cv.cidx]? = some alt → alt.isLambda = true ∧
        cv.numFields + 1 ≤ lamArity alt)
    (h : SrcEval σ C (.app (mkAppN (.const c us) as.toArray) x) v) :
    ∃ m mv i fs alt xv, as[casesMajor iv]? = some m ∧ SrcEval σ C m mv ∧
      CtorValue σ iv.name mv i fs ∧ as[casesMajor iv + 1 + i]? = some alt ∧
      SrcEval σ C x xv ∧ SrcEval σ C (.app (mkAppN alt fs.toArray) x) v := by
  have hsnoc : Expr.app (mkAppN (.const c us) as.toArray) x =
      mkAppN (.const c us) (as ++ [x]).toArray := by
    rw [mkAppN_eq_foldl, mkAppN_eq_foldl, List.foldl_append]; rfl
  -- the value of the spine is a λ
  have hval : ∀ w, SrcEval σ C (mkAppN (.const c us) as.toArray) w →
      ∃ m mv i fs alt, as[casesMajor iv]? = some m ∧ SrcEval σ C m mv ∧
        CtorValue σ iv.name mv i fs ∧ as[casesMajor iv + 1 + i]? = some alt ∧
        SrcEval σ C (mkAppN alt fs.toArray) w ∧ alt.isLambda = true ∧ w.isLambda = true := by
    intro w hw
    obtain ⟨m, mv, i, fs, alt, hm, hmv, hcv, halt, hv⟩ := srcEval_cases_inv hdef hcs hlen hnat hsort hw
    obtain ⟨k, us', cv, ps0, hk, hind, hidx, hpl, hfl, hmvE⟩ := hcv
    subst hidx
    obtain ⟨hl1, hl2⟩ := hlam k cv alt hk hind halt
    have hres : ∀ a ∈ ps0 ++ fs, SimIota.Res σ C a := by
      have := SimIota.res_of_eval hmv
      cases this with
      | mk _ _ hargs => exact hargs k us' cv (ps0 ++ fs) hk hmvE
    have hfix : ∀ f ∈ fs, SimIota.Fixed σ C f := by
      intro f hf
      cases hres f (by simp [hf]) with
      | mk _ hfx _ => exact hfx
    have hb := srcEval_betaN fs (by rw [hfl]; omega) hfix w hv
    obtain ⟨n, A, b, bi, hbe, -⟩ := betaN_snoc fs alt x (by rw [hfl]; omega)
    rw [hbe] at hb
    have := srcEval_lam_inv hb
    subst this
    exact ⟨m, mv, cv.cidx, fs, alt, hm, hmv, ⟨k, us', cv, ps0, hk, hind, rfl, hpl, hfl, hmvE⟩, halt,
      hv, hl1, rfl⟩
  have hlong : ¬ ShortSpine σ (.app (mkAppN (.const c us) as.toArray) x) := by
    rintro ⟨c', us', ar, h1, h2, h3⟩
    rw [hsnoc, SrcDefeq.getAppFn_mkAppN_const] at h1; cases h1
    simp only [specialArity, hdef, hcs, Option.map_some] at h2
    cases h2
    rw [hsnoc, SrcDefeq.getAppNumArgs_mkAppN_const] at h3; simp at h3; omega
  generalize hE : Expr.app (mkAppN (.const c us) as.toArray) x = E at h hlong
  cases h with
  | beta _ hf hx hb =>
    cases hE
    obtain ⟨m, mv, i, fs, alt, hm, hmv, hcv, halt, hav, hal, -⟩ := hval _ hf
    refine ⟨m, mv, i, fs, alt, _, hm, hmv, hcv, halt, hx, .beta ?_ hav hx hb⟩
    rintro ⟨c', us', ar, h1, -, -⟩
    rw [show (Expr.app (mkAppN alt fs.toArray) x).getAppFn = (mkAppN alt fs.toArray).getAppFn
      from rfl, mkAppN_eq_foldl, getAppFn_foldl_app] at h1
    cases alt <;> simp_all [Expr.isLambda, Expr.getAppFn]
  | appCong _ hf hnb _ =>
    cases hE
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hwl⟩ := hval _ hf
    have key : ∀ F : Expr, ¬ BlocksCong σ F → F.isLambda = true → False := by
      intro F h1 h2
      cases F with
      | lam => exact h1 trivial
      | _ => simp [Expr.isLambda] at h2
    exact (key _ hnb hwl).elim
  | atom ha => rw [← hE] at ha; exact ha.elim
  | zeta => cases hE
  | mdata => cases hE
  | proj => cases hE
  | projProp => cases hE
  | lit => cases hE
  | delta => cases hE
  | constAtom => cases hE
  | deltaRec _ _ hcs' =>
    rw [hsnoc] at hE
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hE
    rw [hcs] at hcs'; cases hcs'
  | eta he =>
    rw [hsnoc] at hE
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hE
    simp [EvalEnv.etaSpine?, hdef, specialArity, hcs, hlen] at he <;> exact absurd he.1 (by omega)
  | ctor hf =>
    rw [hsnoc] at hE
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hE
    rw [hdef] at hf; cases hf
  | casesIota hcs' hl =>
    rw [hsnoc] at hE
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hE
    rw [hcs] at hcs'; cases hcs'
    simp at hl; omega
  | casesLitZero hcs' _ hl =>
    rw [hsnoc] at hE
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hE
    rw [hcs] at hcs'; cases hcs'
    simp at hl; omega
  | casesLitSucc hcs' _ hl =>
    rw [hsnoc] at hE
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hE
    rw [hcs] at hcs'; cases hcs'
    simp at hl; omega
  | casesProof hcs' hl =>
    rw [hsnoc] at hE
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hE
    rw [hcs] at hcs'; cases hcs'
    simp at hl; omega
  | quotMk hf =>
    rw [hsnoc] at hE
    obtain ⟨rfl, rfl, -⟩ := SimIota.mkAppN_inj hE
    rw [hdef] at hf; cases hf
  | quotLift hf =>
    rw [hsnoc] at hE
    obtain ⟨rfl, rfl, -⟩ := SimIota.mkAppN_inj hE
    rw [hdef] at hf; cases hf
  | recIota hf =>
    rw [hsnoc] at hE
    obtain ⟨rfl, rfl, -⟩ := SimIota.mkAppN_inj hE
    rw [hdef] at hf; cases hf
  | recIotaMut hf =>
    rw [hsnoc] at hE
    obtain ⟨rfl, rfl, -⟩ := SimIota.mkAppN_inj hE
    rw [hdef] at hf; cases hf
  | recIotaNested hf =>
    rw [hsnoc] at hE
    obtain ⟨rfl, rfl, -⟩ := SimIota.mkAppN_inj hE
    rw [hdef] at hf; cases hf

mutual
/-- **Simulation on data with variables.** -/
theorem vconv_sim {P : Prog} (hwf : CtorsWF σ) (hN : NatOK σ P) :
    ∀ {N : List FVarId} {R : RCtx} {d : Den} {e : Expr}, VConv σ C P N R d e →
      ∀ (θ : List (FVarId × Expr)) (ρ : Env) {v : Expr}, NatEnv N ρ → Total.TyEnv R.ty ρ → SubstRel σ C θ ρ →
      RecHyp σ C P R θ → SrcEval σ C (substF θ 0 e) v → ∃ w, DenVal P ρ d w ∧ VRel σ v w
  | _, _, _, _, .nat hd, θ, ρ, v, hne, _, _, _, h => by
    rw [natConv_substF θ 0 hd] at h
    obtain ⟨n, h1, h2⟩ := natConv_sim hN ρ hd h
    exact ⟨_, h1, h2⟩
  | _, _, _, _, .var (p := p), θ, ρ, v, hne, hty, hsr, hrh, h => by
    cases hs : sfind θ p with
    | none => rw [substF_fvar_none hs] at h; exact (srcEval_fvar_inv h).elim
    | some a =>
      rw [substF_fvar_some hs] at h
      obtain ⟨hres, w, hw, hv⟩ := hsr p a hs
      cases hres with
      | mk _ hfix _ =>
        rw [hfix v h]; exact ⟨w, .var hw, hv⟩
  | _, _, _, _, .erased hb, θ, ρ, v, hne, _, _, _, h => ⟨_, .erased, .erased (hb θ v h)⟩
  | _, _, _, _, .erasedTy (p := p) hp, θ, ρ, v, hne, hty, hsr, hrh, h => by
    cases hs : sfind θ p with
    | none => rw [substF_fvar_none hs] at h; exact (srcEval_fvar_inv h).elim
    | some a =>
      rw [substF_fvar_some hs] at h
      obtain ⟨hres, w, hw, hv⟩ := hsr p a hs
      obtain ⟨w', hw', ht⟩ := hty p _ hp
      rw [hw] at hw'
      cases hw'
      cases ht
      cases hres with
      | mk _ hfix _ => rw [hfix v h]; exact ⟨_, .erased, hv⟩
  | _, _, _, _, .ctor (c := c) (cv := cv) (us := us) (es := es) hc h0 h1 hp hcs hpc hlen hl hpe, θ, ρ, v,
      hne, hty, hsr, hrh, h => by
    rw [substF_mkAppN, substF_const] at h
    obtain ⟨vs, hvl, hargs, rfl⟩ :=
      srcEval_ctor_inv hc hcs (by rw [List.length_map]; exact hlen) h
    obtain ⟨ws, hdw, hvw⟩ := vconvL_sim hwf hN hl θ ρ vs hne hty hsr hrh (by simpa using hvl) hargs
    refine ⟨.ctor c ws, .const (n := 0) hdw ?_, ?_⟩
    · have hwl : ws.length = cv.numParams + cv.numFields := by
        rw [← DenValL.length_eq hdw, VConvL.length_eq hl, hlen]
      simp [constApp, hpc, hwl, mkCtor, h0, h1]
    · rw [mkAppN_eq_foldl]
      exact .ctor hc h0 h1 hp hvw (hpe.imp id (DenValL.take_erased _ hdw))
  | _, _, _, _, .mdata hd, θ, ρ, v, hne, hty, hsr, hrh, h => vconv_sim hwf hN hd θ ρ hne hty hsr hrh (srcEval_mdata_inv h)
  | _, _, _, _, .proj (i := i) hd hS hctors, θ, ρ, v, hne, hty, hsr, hrh, h => by
    obtain ⟨m, fs, hm, ⟨c, us, cv, ps, hc, hind, -, hpl, hfl, rfl⟩, hfi⟩ := srcEval_proj_inv hS h
    obtain ⟨w, hdw, hvw⟩ := vconv_sim hwf hN hd θ ρ hne hty hsr hrh hm
    obtain ⟨h0, h1, hpc⟩ := hctors c cv hc hind
    obtain ⟨ws, rfl, hl⟩ := vrel_ctor_inv hwf hc h0 h1 (hind ▸ hS) hvw
    obtain ⟨wi, hwi, hvi⟩ := VRelL.getElem? hl (k := ps.length + i)
      (by rw [List.getElem?_append_right (by omega)]; simpa using hfi)
    exact ⟨wi, .proj hdw hpc (by rw [← hpl]; exact hwi), hvi⟩
  | _, _, _, _, .call hpc hd hp hb hu hfr hc, θ, ρ, v, hne, _, _, _, h => by
    have henv : EnvVal P [] [] := .mk fun x w h => by simp [Env.find?] at h
    obtain ⟨n, w, hrun, hv⟩ := dataCodeT_sim hwf hN hc henv .nil hfr (srcEval_delta_inv hu h)
    refine ⟨w, .const (n := n + 1) .nil ?_, hv⟩
    have hrun' := evalCode_mono hrun (Nat.le_succ n)
    simp only [constApp, hpc, hd, hb, hp, ite_true, hrun']
    rfl
  | _, _, _, _, .app (Ng := Ng) (Tg := Tg) (g := g) (us := us) (dg := dg) (body := body) (ci := ci) (eg := eg) (ds := ds)
      (es := es) hpc hd hb hu hlen hpos hlam hnd hocc hfr hNg hc hl hTg, θ, ρ, v, hne, hty, hsr, hrh, h => by
    rw [substF_mkAppN, substF_const] at h
    have hdl := VConvL.length_eq hl
    obtain ⟨vs, hvl, hargs, hv⟩ := srcEval_app_delta hu _
      (by rw [List.length_map, ← hdl]; exact hlam) v h
    obtain ⟨ws, hdw, hvw⟩ := vconvL_sim hwf hN hl θ ρ vs hne hty hsr hrh (by simpa using hvl) hargs
    have hwl : ws.length = ds.length := (DenValL.length_eq hdw).symm
    have hvsl : vs.length = ds.length := by rw [← hvl, List.length_map, ← hdl]
    let ps := declParams dg
    have hpsl : ps.length = ds.length := by simp [ps, declParams, hlen]
    let E := Pure.instLevels ci.levelParams us eg
    let θ' : List (FVarId × Expr) := (ps.zip vs).reverse ++ []
    let ρ' : Env := bindParams [] ps ws
    have hθp : ∀ (j : Nat) q f, ps[j]? = some q → vs[j]? = some f → sfind θ' q = some f :=
      fun j q f hq hf => lk_bind_mem ps vs [] hnd j q f hq hf
    have hres : ∀ (j : Nat) a, vs[j]? = some a → SimIota.Res σ C a := by
      intro j a ha
      obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp ha
      have hj' : j < (es.map (substF θ 0)).length := by rw [hvl]; exact hj
      exact SimIota.res_of_eval (hargs j _ _ (List.getElem?_eq_getElem hj') ha)
    have hsr' : SubstRel σ C θ' ρ' := by
      intro q a hq
      by_cases hqp : q ∈ ps
      · obtain ⟨j, hj, hjq⟩ := List.getElem_of_mem hqp
        have hvj : j < vs.length := by rw [hvsl, ← hpsl]; exact hj
        have ha : a = vs[j] := by
          rw [hθp j q vs[j] (by rw [← hjq]; simp [hj]) (by simp [hvj])] at hq
          cases hq; rfl
        subst ha
        obtain ⟨wj, hwj, hvj'⟩ := VRelL.getElem? hvw (k := j) (a := vs[j]) (by simp [hvj])
        exact ⟨hres j _ (by simp [hvj]), wj,
          lk_bind_mem ps _ [] hnd j q wj (by rw [← hjq]; simp [hj]) hwj, hvj'⟩
      · have : sfind θ' q = none := by
          unfold sfind; rw [lk_bind_notin ps vs [] hqp]; rfl
        rw [this] at hq; cases hq
    have henv0 : EnvVal P [] [] := .mk fun x w h => by simp [Env.find?] at h
    have henv' : EnvVal P [] ρ' :=
      henv0.bindParams (fun y _ => by simp [Env.find?]) (fun y _ => rfl)
    have hbd' : Bound [] ρ' := fun x hx => absurd rfl hx
    have hsubE : substF θ' 0 E = E :=
      (substF_ext E 0 (fun q hq => by rw [hocc q] at hq; cases hq)).trans (substF_nil E 0)
    have hv' : SrcEval σ C (substF θ' 0 (betaN E (ps.map .fvar))) v := by
      rw [substF_betaN E ps vs (by rw [hpsl, hvsl]) (by rw [hpsl]; exact hlam) hθp, hsubE]
      exact hv
    have hne' : NatEnv Ng ρ' := by
      intro q hq
      obtain ⟨j, d, hjq, hjd, hnd'⟩ := hNg q hq
      obtain ⟨wj, hwj, hdj⟩ := DenValL.getElem? hdw hjd
      obtain ⟨k, rfl⟩ := natDen_val hN hne hnd' hdj
      exact ⟨k, lk_bind_mem ps ws [] hnd j q _ hjq hwj⟩
    have hty' : Total.TyEnv Tg ρ' := by
      intro q t hq
      obtain ⟨j, d, hjq, hjd, hrt⟩ := hTg (q, t) hq
      obtain ⟨wj, hwj, hdj⟩ := DenValL.getElem? hdw hjd
      exact ⟨wj, lk_bind_mem ps ws [] hnd j q _ hjq hwj, hrt ρ wj hne hty hdj⟩
    obtain ⟨n, w, hrun, hvr⟩ := vcode_sim hwf hN hc θ' ρ' henv' hbd' hne' hty' hsr' trivial trivial (hfr ws) hv' rfl
    refine ⟨w, .const (n := n + 2) hdw ?_, hvr⟩
    have hne : dg.params.isEmpty = false := by
      have h0 : dg.params.size ≠ 0 := by omega
      first
      | simpa [Array.isEmpty] using h0
      | (cases h' : dg.params.isEmpty <;> simp_all [Array.isEmpty_iff])
    have hrun' := evalCode_mono hrun (Nat.le_succ n)
    obtain ⟨w0, ws0, rfl⟩ : ∃ w0 ws0, ws = w0 :: ws0 := by
      cases ws with
      | nil => simp at hwl; omega
      | cons w0 ws0 => exact ⟨w0, ws0, rfl⟩
    have htake : (w0 :: ws0).take dg.params.size = w0 :: ws0 := by
      rw [List.take_of_length_le]; rw [hwl, hlen]
    have hdrop : (w0 :: ws0).drop dg.params.size = [] := by
      rw [List.drop_eq_nil_of_le]; rw [hwl, hlen]
    have hnlt : ¬ (w0 :: ws0).length < dg.params.size := by rw [hwl, hlen]; omega
    simp only [constApp, hpc, hd, hb, hne, Bool.false_eq_true, ite_false, applyVal, List.nil_append,
      hnlt, htake, hdrop]
    show (evalCode P (n + 1) ρ' body >>= fun r => applyVal P (n + 1) r []) = .ok w
    rw [hrun']; rfl
  | _, _, _, _, .succ (a := a) (us := us) hS hd hnd, θ, ρ, v, hne, hty, hsr, hrh, h => by
    obtain ⟨cv, hc, hp, hf⟩ := hN.succ
    have h' : SrcEval σ C (mkAppN (.const ``Nat.succ us) [substF θ 0 a].toArray) v := h
    obtain ⟨vs, hl, hargs, rfl⟩ :=
      srcEval_ctor_inv (as := [substF θ 0 a]) hc hN.succCases (by simp [hp, hf]) h'
    match vs, hl with
    | [a'], _ =>
      obtain ⟨w, hdw, hvw⟩ := vconv_sim hwf hN hd θ ρ hne hty hsr hrh (hargs 0 _ a' rfl rfl)
      obtain ⟨n, rfl⟩ := natDen_val hN hne hnd hdw
      obtain ⟨k, hk⟩ := hS n
      exact ⟨.nat (n + 1), .const (.cons hdw .nil) hk, .succ hvw⟩
  | _, _, _, _, .succV (N := N) (a := a) (us := us) hS hd hsh, θ, ρ, v, hne, hty, hsr, hrh, h => by
    obtain ⟨cv, hc, hp, hf⟩ := hN.succ
    have h' : SrcEval σ C (mkAppN (.const ``Nat.succ us) [substF θ 0 a].toArray) v := h
    obtain ⟨vs, hl, hargs, rfl⟩ :=
      srcEval_ctor_inv (as := [substF θ 0 a]) hc hN.succCases (by simp [hp, hf]) h'
    match vs, hl with
    | [a'], _ =>
      have ha' := hargs 0 _ a' rfl rfl
      obtain ⟨w, hdw, hvw⟩ := vconv_sim hwf hN hd θ ρ hne hty hsr hrh ha'
      have hnum : ∀ q ∈ N, ∀ s, sfind θ q = some s → NatShape s := by
        intro q hq s hs
        obtain ⟨-, w', hw', hv'⟩ := hsr q s hs
        obtain ⟨k, hk⟩ := hne q hq
        rw [hk] at hw'; cases hw'
        exact natShape_of_vrel s hv'
      obtain ⟨n, rfl⟩ := vrel_natShape (hsh θ hsr.res hnum a' ha') hvw
      obtain ⟨k, hk⟩ := hS n
      exact ⟨.nat (n + 1), .const (.cons hdw .nil) hk, .succ hvw⟩
  | _, _, _, _, .natAdd (N := N) (a := a) (b := b) hA hO hd1 hd2 hsa hsb, θ, ρ, v, hne, hty, hsr,
      hrh, h => by
    rw [substF_mkAppN, substF_const] at h
    obtain ⟨va, vb, ha, hb, hv⟩ := hA _ _ v h
    obtain ⟨w1, hdw1, hvw1⟩ := vconv_sim hwf hN hd1 θ ρ hne hty hsr hrh ha
    obtain ⟨w2, hdw2, hvw2⟩ := vconv_sim hwf hN hd2 θ ρ hne hty hsr hrh hb
    have hnum : ∀ q ∈ N, ∀ s, sfind θ q = some s → NatShape s := by
      intro q hq s hs
      obtain ⟨-, w', hw', hv'⟩ := hsr q s hs
      obtain ⟨k, hk⟩ := hne q hq
      rw [hk] at hw'; cases hw'
      exact natShape_of_vrel s hv'
    obtain ⟨m, rfl⟩ := vrel_natShape (hsa θ hsr.res hnum va ha) hvw1
    obtain ⟨n, rfl⟩ := vrel_natShape (hsb θ hsr.res hnum vb hb) hvw2
    obtain ⟨k, hk⟩ := hO m n
    exact ⟨.nat (m + n), .const (.cons hdw1 (.cons hdw2 .nil)) hk, hv m n hvw1 hvw2⟩
  | _, _, _, _, .natOp (N := N) (a := a) (b := b) (f := f) hA hO hd1 hd2 hsa hsb, θ, ρ, v, hne, hty, hsr,
      hrh, h => by
    rw [substF_mkAppN, substF_const] at h
    obtain ⟨va, vb, ha, hb, hv⟩ := hA _ _ v h
    obtain ⟨w1, hdw1, hvw1⟩ := vconv_sim hwf hN hd1 θ ρ hne hty hsr hrh ha
    obtain ⟨w2, hdw2, hvw2⟩ := vconv_sim hwf hN hd2 θ ρ hne hty hsr hrh hb
    have hnum : ∀ q ∈ N, ∀ s, sfind θ q = some s → NatShape s := by
      intro q hq s hs
      obtain ⟨-, w', hw', hv'⟩ := hsr q s hs
      obtain ⟨k, hk⟩ := hne q hq
      rw [hk] at hw'; cases hw'
      exact natShape_of_vrel s hv'
    obtain ⟨m, rfl⟩ := vrel_natShape (hsa θ hsr.res hnum va ha) hvw1
    obtain ⟨n, rfl⟩ := vrel_natShape (hsb θ hsr.res hnum vb hb) hvw2
    obtain ⟨k, hk⟩ := hO m n
    exact ⟨.nat (f m n), .const (.cons hdw1 (.cons hdw2 .nil)) hk, hv m n hvw1 hvw2⟩
  | _, _, _, _, .succR (N := N) (a := a) (us := us) hS hd hrt, θ, ρ, v, hne, hty, hsr, hrh, h => by
    obtain ⟨cv, hc, hp, hf⟩ := hN.succ
    have h' : SrcEval σ C (mkAppN (.const ``Nat.succ us) [substF θ 0 a].toArray) v := h
    obtain ⟨vs, hl, hargs, rfl⟩ :=
      srcEval_ctor_inv (as := [substF θ 0 a]) hc hN.succCases (by simp [hp, hf]) h'
    match vs, hl with
    | [a'], _ =>
      have ha' := hargs 0 _ a' rfl rfl
      obtain ⟨w, hdw, hvw⟩ := vconv_sim hwf hN hd θ ρ hne hty hsr hrh ha'
      obtain ⟨n, rfl⟩ := hrt ρ w hne hty hdw
      obtain ⟨k, hk⟩ := hS n
      exact ⟨.nat (n + 1), .const (.cons hdw .nil) hk, .succ hvw⟩
  | _, _, _, _, .recCall (s := s) (ds := ds) (es := es) (y := y) hs hlen hi hy hng hf hdef hcs hat
      hpre hE hlenp hl hfx hTg, θ, ρ, v, hne, hty, hsr, hrh, h => by
    rw [substF_mkAppN, substF_const] at h
    have hdl := VConvL.length_eq hl
    obtain ⟨vs, hvl, hargs, hv⟩ := srcEval_app_deltaRec_inv hf hdef hcs hat hpre
      (by rw [List.length_map, ← hdl]; exact hlenp) h
    obtain ⟨ws, hdw, hvw⟩ := vconvL_sim hwf hN hl θ ρ vs hne hty hsr hrh (by simpa using hvl) hargs
    have hvsl : vs.length = ds.length := by rw [← hvl, List.length_map, ← hdl]
    have hres : ∀ a ∈ vs, SimIota.Res σ C a := by
      intro a ha
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
      have hj' : j < (es.map (substF θ 0)).length := by rw [hvl]; exact hj
      exact SimIota.res_of_eval (hargs j _ _ (List.getElem?_eq_getElem hj') (by simp [hj]))
    unfold RecHyp at hrh; rw [hs] at hrh
    obtain ⟨B, -, hlt, -, hcall⟩ := hrh
    obtain ⟨ei, hei, hdi⟩ := VConvL.getElem? hl hi
    have hidx : s.i < vs.length := by
      have := (List.getElem?_eq_some_iff.mp hi).1; omega
    have hvi := hargs s.i _ vs[s.i] (by rw [List.getElem?_map, hei]; rfl) (by simp [hidx])
    have hθy := vconv_var_val hsr hdi hvi
    obtain ⟨a, ha, hsz⟩ := hlt y hy
    rw [hθy] at ha; cases ha
    have hngw : ∀ q ∈ s.Ng, ∃ (j : Nat), s.ps[j]? = some q ∧ ∃ n, ws[j]? = some (.nat n) := by
      intro q hq
      obtain ⟨j, d, hjq, hjd, hnd'⟩ := hng q hq
      rcases hnd' with hnd' | ⟨e, he, hsem⟩ | hrt
      · obtain ⟨wj, hwj, hdj⟩ := DenValL.getElem? hdw hjd
        obtain ⟨k, rfl⟩ := natDen_val hN hne hnd' hdj
        exact ⟨j, hjq, k, hwj⟩
      · obtain ⟨k, hk⟩ := ws_nat_of_numE hne hsr hvl hargs hvw he hsem
        exact ⟨j, hjq, k, hk⟩
      · obtain ⟨wj, hwj, hdj⟩ := DenValL.getElem? hdw hjd
        obtain ⟨k, rfl⟩ := hrt ρ wj hne hty hdj
        exact ⟨j, hjq, k, hwj⟩
    have hfxv : ∀ jt ∈ s.fx, vs[jt.1]? = some jt.2 := by
      intro jt hjt
      obtain ⟨hej, hcl, hfixj⟩ := hfx jt hjt
      have hjl : jt.1 < es.length := (List.getElem?_eq_some_iff.mp hej).1
      have hjv : jt.1 < vs.length := by rw [← hvl, List.length_map]; exact hjl
      have hev := hargs jt.1 _ vs[jt.1] (by rw [List.getElem?_map, hej]; rfl) (by simp [hjv])
      rw [substF_ext (θ' := []) jt.2 0 (fun q hq => by rw [hcl q] at hq; cases hq), substF_nil]
        at hev
      rw [List.getElem?_eq_getElem hjv, hfixj _ hev]
    have htgw : ∀ qt ∈ s.Tg, ∃ (j : Nat), s.ps[j]? = some qt.1 ∧ ∃ w, ws[j]? = some w ∧
        Total.HasTy qt.2 w := by
      intro qt hqt
      obtain ⟨j, d, hjq, hjd, hrt⟩ := hTg qt hqt
      obtain ⟨wj, hwj, hdj⟩ := DenValL.getElem? hdw hjd
      exact ⟨j, hjq, wj, hwj, hrt ρ wj hne hty hdj⟩
    obtain ⟨n, w, hrun, hvr⟩ := hcall ws vs v hvw hres (by rw [hvsl, hlen])
      ⟨_, by simp [hidx], hsz⟩ hngw htgw hfxv (by rw [hE]; exact hv)
    exact ⟨w, .const hdw hrun, hvr⟩
  | _, _, _, _, .recCallC (s := s) (ds := ds) (es := es) (y := y) (np := np) (ps := ps) (k := k)
      (kus := kus) (pars := pars) hs hlen hmem hes hkc hkcs hklen hpl hpars hng hf hdef hcs hat
      hpre hE hlenp hl hfx hTg, θ, ρ, v, hne, hty, hsr, hrh, h => by
    rw [substF_mkAppN, substF_const] at h
    have hdl := VConvL.length_eq hl
    obtain ⟨vs, hvl, hargs, hv⟩ := srcEval_app_deltaRec_inv hf hdef hcs hat hpre
      (by rw [List.length_map, ← hdl]; exact hlenp) h
    obtain ⟨ws, hdw, hvw⟩ := vconvL_sim hwf hN hl θ ρ vs hne hty hsr hrh (by simpa using hvl) hargs
    have hvsl : vs.length = ds.length := by rw [← hvl, List.length_map, ← hdl]
    have hres : ∀ a ∈ vs, SimIota.Res σ C a := by
      intro a ha
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
      have hj' : j < (es.map (substF θ 0)).length := by rw [hvl]; exact hj
      exact SimIota.res_of_eval (hargs j _ _ (List.getElem?_eq_getElem hj') (by simp [hj]))
    unfold RecHyp at hrh; rw [hs] at hrh
    obtain ⟨B, -, hlt, hrb, hcall⟩ := hrh
    obtain ⟨hy, -, k', us', pars', fs, hθy, hpl', hfs⟩ := hrb _ hmem
    have hidx : s.i < vs.length := by
      have := (List.getElem?_eq_some_iff.mp hes).1; rw [hvsl, hdl]; exact this
    have hvi := hargs s.i _ vs[s.i] (by rw [List.getElem?_map, hes]; rfl) (by simp [hidx])
    have hff : ∀ f ∈ fs, SimIota.Fixed σ C f := by
      intro f hf
      have hf' : some f ∈ ps.map (sfind θ) := by rw [hfs]; exact List.mem_map_of_mem hf
      obtain ⟨p, -, hp⟩ := List.mem_map.mp hf'
      cases (hsr p f hp).1 with
      | mk _ hfix _ => exact hfix
    have hval := rebuild_val hkc hkcs hklen (fun p hp => (hpars p hp).1)
      (fun p hp => (hpars p hp).2.1) hfs hff hvi
    obtain ⟨a, ha, hsz0⟩ := hlt y hy
    rw [hθy] at ha; cases ha
    have hsz : Total.vsz vs[s.i] < B := by
      rw [hval]
      exact Total.vsz_rebuild_lt k k' kus us' fs (fun p hp => (hpars p hp).2.2)
        (by simp only at hpl'; omega) hsz0
    have hngw : ∀ q ∈ s.Ng, ∃ (j : Nat), s.ps[j]? = some q ∧ ∃ n, ws[j]? = some (.nat n) := by
      intro q hq
      obtain ⟨j, d, hjq, hjd, hnd'⟩ := hng q hq
      rcases hnd' with hnd' | ⟨e, he, hsem⟩ | hrt
      · obtain ⟨wj, hwj, hdj⟩ := DenValL.getElem? hdw hjd
        obtain ⟨k, rfl⟩ := natDen_val hN hne hnd' hdj
        exact ⟨j, hjq, k, hwj⟩
      · obtain ⟨k, hk⟩ := ws_nat_of_numE hne hsr hvl hargs hvw he hsem
        exact ⟨j, hjq, k, hk⟩
      · obtain ⟨wj, hwj, hdj⟩ := DenValL.getElem? hdw hjd
        obtain ⟨k, rfl⟩ := hrt ρ wj hne hty hdj
        exact ⟨j, hjq, k, hwj⟩
    have hfxv : ∀ jt ∈ s.fx, vs[jt.1]? = some jt.2 := by
      intro jt hjt
      obtain ⟨hej, hcl, hfixj⟩ := hfx jt hjt
      have hjl : jt.1 < es.length := (List.getElem?_eq_some_iff.mp hej).1
      have hjv : jt.1 < vs.length := by rw [← hvl, List.length_map]; exact hjl
      have hev := hargs jt.1 _ vs[jt.1] (by rw [List.getElem?_map, hej]; rfl) (by simp [hjv])
      rw [substF_ext (θ' := []) jt.2 0 (fun q hq => by rw [hcl q] at hq; cases hq), substF_nil]
        at hev
      rw [List.getElem?_eq_getElem hjv, hfixj _ hev]
    have htgw : ∀ qt ∈ s.Tg, ∃ (j : Nat), s.ps[j]? = some qt.1 ∧ ∃ w, ws[j]? = some w ∧
        Total.HasTy qt.2 w := by
      intro qt hqt
      obtain ⟨j, d, hjq, hjd, hrt⟩ := hTg qt hqt
      obtain ⟨wj, hwj, hdj⟩ := DenValL.getElem? hdw hjd
      exact ⟨j, hjq, wj, hwj, hrt ρ wj hne hty hdj⟩
    obtain ⟨n, w, hrun, hvr⟩ := hcall ws vs v hvw hres (by rw [hvsl, hlen])
      ⟨_, by simp [hidx], hsz⟩ hngw htgw hfxv (by rw [hE]; exact hv)
    exact ⟨w, .const hdw hrun, hvr⟩
  | _, _, _, _, .appRec (Ng := Ng) (Tg := Tg) (g := g) (us := us) (dg := dg) (body := body) (ci := ci)
      (pre := pre) (ds := ds) (es := es) (p := p) (i := i) hpc hd hb hf hdef hcs hat hpre hlen hpos
      hlamp hlam hnd hocc hfr hNg hpi hc hl hTg, θ, ρ, v, hne, hty, hsr, hrh, h => by
    rw [substF_mkAppN, substF_const] at h
    have hdl := VConvL.length_eq hl
    obtain ⟨vs, hvl, hargs, hv⟩ := srcEval_app_deltaRec_inv hf hdef hcs hat hpre
      (by rw [List.length_map, ← hdl]; exact hlamp) h
    obtain ⟨ws, hdw, hvw⟩ := vconvL_sim hwf hN hl θ ρ vs hne hty hsr hrh (by simpa using hvl) hargs
    have hpsl : (declParams dg).length = ds.length := by simp [declParams, hlen]
    have henv0 : EnvVal P [] [] := .mk fun x w h => by simp [Env.find?] at h
    -- the run of the declaration, by induction on a bound of the decreasing argument's size
    have key : ∀ (B : Nat) (ws : List Val) (vs : List Expr) (v : Expr), VRelL σ vs ws →
        (∀ a ∈ vs, SimIota.Res σ C a) → vs.length = (declParams dg).length →
        (∃ a, vs[i]? = some a ∧ Total.vsz a < B) →
        (∀ q ∈ Ng, ∃ (j : Nat), (declParams dg)[j]? = some q ∧ ∃ n, ws[j]? = some (.nat n)) →
        (∀ qt ∈ Tg, ∃ (j : Nat), (declParams dg)[j]? = some qt.1 ∧ ∃ w, ws[j]? = some w ∧
          Total.HasTy qt.2 w) →
        SrcEval σ C (mkAppN (Pure.instLevels ci.levelParams us pre) vs.toArray) v →
        ∃ n w, constApp P n g ws = .ok w ∧ VRel σ v w := by
      intro B
      induction B with
      | zero => intro _ _ _ _ _ _ ⟨a, _, h0⟩; omega
      | succ B ih =>
        intro ws vs v hvw hres hvsl ⟨a, ha, hsz⟩ hng htg hev
        let ps := declParams dg
        let E := Pure.instLevels ci.levelParams us pre
        have hwl : ws.length = ps.length := by rw [← VRelL.length_eq hvw, hvsl]
        let θ' : List (FVarId × Expr) := (ps.zip vs).reverse ++ []
        let ρ' : Env := bindParams [] ps ws
        have hθp : ∀ (j : Nat) q f, ps[j]? = some q → vs[j]? = some f → sfind θ' q = some f :=
          fun j q f hq hf => lk_bind_mem ps vs [] hnd j q f hq hf
        have hsr' : SubstRel σ C θ' ρ' := by
          intro q a' hq
          by_cases hqp : q ∈ ps
          · obtain ⟨j, hj, hjq⟩ := List.getElem_of_mem hqp
            have hvj : j < vs.length := by rw [hvsl]; exact hj
            have ha' : a' = vs[j] := by
              rw [hθp j q vs[j] (by rw [← hjq]; simp [hj]) (by simp [hvj])] at hq
              cases hq; rfl
            subst ha'
            obtain ⟨wj, hwj, hvj'⟩ := VRelL.getElem? hvw (k := j) (a := vs[j]) (by simp [hvj])
            exact ⟨hres _ (List.getElem_mem hvj), wj,
              lk_bind_mem ps _ [] hnd j q wj (by rw [← hjq]; simp [hj]) hwj, hvj'⟩
          · have : sfind θ' q = none := by
              unfold sfind; rw [lk_bind_notin ps vs [] hqp]; rfl
            rw [this] at hq; cases hq
        have henv' : EnvVal P [] ρ' :=
          henv0.bindParams (fun y _ => by simp [Env.find?]) (fun y _ => rfl)
        have hbd' : Bound [] ρ' := fun x hx => absurd rfl hx
        have hne' : NatEnv Ng ρ' := by
          intro q hq
          obtain ⟨j, hjq, k, hwj⟩ := hng q hq
          exact ⟨k, lk_bind_mem ps ws [] hnd j q _ hjq hwj⟩
        have hty' : Total.TyEnv Tg ρ' := by
          intro q t hq
          obtain ⟨j, hjq, wj, hwj, hwt⟩ := htg (q, t) hq
          exact ⟨wj, lk_bind_mem ps ws [] hnd j q _ hjq hwj, hwt⟩
        have hrh' : RecHyp σ C P ⟨some ⟨g, us, E, ps, Ng, i, [], Tg⟩, [p], [], [], Tg⟩ θ' := by
          simp only [RecHyp]
          refine ⟨Total.vsz a, ?_, ?_, ?_, ?_⟩
          · intro y hy
            simp only [List.mem_singleton] at hy; subst hy
            exact ⟨a, hθp i _ a hpi ha, Nat.le_refl _⟩
          · intro y hy; cases hy
          · intro e he; cases he
          · intro ws2 vs2 v2 hvw2 hres2 hl2 hsz2 hng2 htg2 _ hev2
            obtain ⟨a2, ha2, hsz2⟩ := hsz2
            exact ih ws2 vs2 v2 hvw2 hres2 hl2 ⟨a2, ha2, by omega⟩ hng2 htg2 hev2
        have hfix : ∀ f ∈ vs, SimIota.Fixed σ C f := fun f hf => by
          cases hres f hf with | mk _ hfx _ => exact hfx
        have hv1 := srcEval_betaN vs (by rw [hvsl, hpsl]; exact hlam) hfix v hev
        have hsubE : substF θ' 0 E = E :=
          (substF_ext E 0 (fun q hq => by rw [hocc q] at hq; cases hq)).trans (substF_nil E 0)
        have hv' : SrcEval σ C (substF θ' 0 (betaN E (ps.map .fvar))) v := by
          rw [substF_betaN E ps vs (by rw [hvsl]) (by rw [hpsl]; exact hlam) hθp, hsubE]
          exact hv1
        obtain ⟨n, w, hrun, hvr⟩ :=
          vcode_sim hwf hN hc θ' ρ' henv' hbd' hne' hty' hsr' hrh' trivial (hfr ws) hv' rfl
        exact ⟨n + 2, w, constApp_of_body hpc hd hb (by rw [← hlen]; exact hpos)
          (by rw [hwl]; simp [ps, declParams]) hrun, hvr⟩
    have hvsl : vs.length = (declParams dg).length := by
      rw [← hvl, List.length_map, ← hdl, hpsl]
    have hres : ∀ a ∈ vs, SimIota.Res σ C a := by
      intro a ha
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
      have hj' : j < (es.map (substF θ 0)).length := by rw [hvl]; exact hj
      exact SimIota.res_of_eval (hargs j _ _ (List.getElem?_eq_getElem hj') (by simp [hj]))
    have hidx : i < vs.length := by
      have := (List.getElem?_eq_some_iff.mp hpi).1; omega
    have hngw : ∀ q ∈ Ng, ∃ (j : Nat), (declParams dg)[j]? = some q ∧
        ∃ n, ws[j]? = some (.nat n) := by
      intro q hq
      obtain ⟨j, d, hjq, hjd, hnd'⟩ := hNg q hq
      rcases hnd' with hnd' | ⟨e, he, hsem⟩ | hrt
      · obtain ⟨wj, hwj, hdj⟩ := DenValL.getElem? hdw hjd
        obtain ⟨k, rfl⟩ := natDen_val hN hne hnd' hdj
        exact ⟨j, hjq, k, hwj⟩
      · obtain ⟨k, hk⟩ := ws_nat_of_numE hne hsr hvl hargs hvw he hsem
        exact ⟨j, hjq, k, hk⟩
      · obtain ⟨wj, hwj, hdj⟩ := DenValL.getElem? hdw hjd
        obtain ⟨k, rfl⟩ := hrt ρ wj hne hty hdj
        exact ⟨j, hjq, k, hwj⟩
    have htgw : ∀ qt ∈ Tg, ∃ (j : Nat), (declParams dg)[j]? = some qt.1 ∧ ∃ w, ws[j]? = some w ∧
        Total.HasTy qt.2 w := by
      intro qt hqt
      obtain ⟨j, d, hjq, hjd, hrt⟩ := hTg qt hqt
      obtain ⟨wj, hwj, hdj⟩ := DenValL.getElem? hdw hjd
      exact ⟨j, hjq, wj, hwj, hrt ρ wj hne hty hdj⟩
    obtain ⟨n, w, hrun, hvr⟩ := key (Total.vsz vs[i] + 1) ws vs v hvw hres hvsl
      ⟨vs[i], by simp [hidx], by omega⟩ hngw htgw hv
    exact ⟨w, .const hdw hrun, hvr⟩
  | _, _, _, _, .callS (es := es) hsem hstr hl, θ, ρ, v, hne, hty, hsr, hrh, h => by
    obtain ⟨vs, hvl, hargs, hv⟩ := hstr θ v hsr.res h
    obtain ⟨ws, hdw, hvw⟩ := vconvL_sim hwf hN hl θ ρ vs hne hty hsr hrh hvl hargs
    have hres : ∀ a ∈ vs, SimIota.Res σ C a := by
      intro a ha
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
      have hj' : j < (es.map (substF θ 0)).length := by rw [List.length_map, hvl]; exact hj
      exact SimIota.res_of_eval (hargs j _ _ (List.getElem?_eq_getElem hj') (by simp [hj]))
    obtain ⟨n, w, hrun, hvr⟩ := hsem vs ws v hvl.symm hvw hres hv
    exact ⟨w, .const hdw hrun, hvr⟩
  | _, _, _, _, .appF (Ng := Ng) (Tg := Tg) (g := g) (us := us) (dg := dg) (body := body) (ci := ci) (eg := eg) (ds := ds)
      (es := es) (fx := fx) hpc hd hb hu hlen hpos hlam hnd hocc hfr hNg hfxe hc hl hTg, θ, ρ, v, hne, hty, hsr, hrh, h => by
    rw [substF_mkAppN, substF_const] at h
    have hdl := VConvL.length_eq hl
    obtain ⟨vs, hvl, hargs, hv⟩ := srcEval_app_delta hu _
      (by rw [List.length_map, ← hdl]; exact hlam) v h
    obtain ⟨ws, hdw, hvw⟩ := vconvL_sim hwf hN hl θ ρ vs hne hty hsr hrh (by simpa using hvl) hargs
    have hwl : ws.length = ds.length := (DenValL.length_eq hdw).symm
    have hvsl : vs.length = ds.length := by rw [← hvl, List.length_map, ← hdl]
    let ps := declParams dg
    have hpsl : ps.length = ds.length := by simp [ps, declParams, hlen]
    let E := Pure.instLevels ci.levelParams us eg
    let θ' : List (FVarId × Expr) := (ps.zip vs).reverse ++ []
    let ρ' : Env := bindParams [] ps ws
    have hθp : ∀ (j : Nat) q f, ps[j]? = some q → vs[j]? = some f → sfind θ' q = some f :=
      fun j q f hq hf => lk_bind_mem ps vs [] hnd j q f hq hf
    have hres : ∀ (j : Nat) a, vs[j]? = some a → SimIota.Res σ C a := by
      intro j a ha
      obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp ha
      have hj' : j < (es.map (substF θ 0)).length := by rw [hvl]; exact hj
      exact SimIota.res_of_eval (hargs j _ _ (List.getElem?_eq_getElem hj') ha)
    have hsr' : SubstRel σ C θ' ρ' := by
      intro q a hq
      by_cases hqp : q ∈ ps
      · obtain ⟨j, hj, hjq⟩ := List.getElem_of_mem hqp
        have hvj : j < vs.length := by rw [hvsl, ← hpsl]; exact hj
        have ha : a = vs[j] := by
          rw [hθp j q vs[j] (by rw [← hjq]; simp [hj]) (by simp [hvj])] at hq
          cases hq; rfl
        subst ha
        obtain ⟨wj, hwj, hvj'⟩ := VRelL.getElem? hvw (k := j) (a := vs[j]) (by simp [hvj])
        exact ⟨hres j _ (by simp [hvj]), wj,
          lk_bind_mem ps _ [] hnd j q wj (by rw [← hjq]; simp [hj]) hwj, hvj'⟩
      · have : sfind θ' q = none := by
          unfold sfind; rw [lk_bind_notin ps vs [] hqp]; rfl
        rw [this] at hq; cases hq
    have henv0 : EnvVal P [] [] := .mk fun x w h => by simp [Env.find?] at h
    have henv' : EnvVal P [] ρ' :=
      henv0.bindParams (fun y _ => by simp [Env.find?]) (fun y _ => rfl)
    have hbd' : Bound [] ρ' := fun x hx => absurd rfl hx
    have hsubE : substF θ' 0 E = E :=
      (substF_ext E 0 (fun q hq => by rw [hocc q] at hq; cases hq)).trans (substF_nil E 0)
    have hfxv : ∀ jt ∈ fx, vs[jt.1]? = some jt.2 ∧ ∀ q, fvOcc q jt.2 = false := by
      intro jt hjt
      obtain ⟨hej, hcl, hfixj⟩ := hfxe jt hjt
      have hjl : jt.1 < es.length := (List.getElem?_eq_some_iff.mp hej).1
      have hjv : jt.1 < vs.length := by rw [← hvl, List.length_map]; exact hjl
      have hev := hargs jt.1 _ vs[jt.1] (by rw [List.getElem?_map, hej]; rfl) (by simp [hjv])
      rw [substF_closed hcl] at hev
      rw [List.getElem?_eq_getElem hjv, hfixj _ hev]
      exact ⟨rfl, hcl⟩
    have hv' : SrcEval σ C (substF θ' 0 (betaN E (mixArgs ps fx))) v := by
      rw [substF_betaN_gen θ' E _ (by rw [mixArgs_length, hpsl]; exact hlam), hsubE,
        mixArgs_subst (by rw [hpsl, hvsl]) hθp hfxv]
      exact hv
    have hne' : NatEnv Ng ρ' := by
      intro q hq
      obtain ⟨j, d, hjq, hjd, hnd'⟩ := hNg q hq
      obtain ⟨wj, hwj, hdj⟩ := DenValL.getElem? hdw hjd
      obtain ⟨k, rfl⟩ := natDen_val hN hne hnd' hdj
      exact ⟨k, lk_bind_mem ps ws [] hnd j q _ hjq hwj⟩
    have hty' : Total.TyEnv Tg ρ' := by
      intro q t hq
      obtain ⟨j, d, hjq, hjd, hrt⟩ := hTg (q, t) hq
      obtain ⟨wj, hwj, hdj⟩ := DenValL.getElem? hdw hjd
      exact ⟨wj, lk_bind_mem ps ws [] hnd j q _ hjq hwj, hrt ρ wj hne hty hdj⟩
    obtain ⟨n, w, hrun, hvr⟩ := vcode_sim hwf hN hc θ' ρ' henv' hbd' hne' hty' hsr' trivial trivial (hfr ws) hv' rfl
    refine ⟨w, .const (n := n + 2) hdw ?_, hvr⟩
    have hne : dg.params.isEmpty = false := by
      have h0 : dg.params.size ≠ 0 := by omega
      first
      | simpa [Array.isEmpty] using h0
      | (cases h' : dg.params.isEmpty <;> simp_all [Array.isEmpty_iff])
    have hrun' := evalCode_mono hrun (Nat.le_succ n)
    obtain ⟨w0, ws0, rfl⟩ : ∃ w0 ws0, ws = w0 :: ws0 := by
      cases ws with
      | nil => simp at hwl; omega
      | cons w0 ws0 => exact ⟨w0, ws0, rfl⟩
    have htake : (w0 :: ws0).take dg.params.size = w0 :: ws0 := by
      rw [List.take_of_length_le]; rw [hwl, hlen]
    have hdrop : (w0 :: ws0).drop dg.params.size = [] := by
      rw [List.drop_eq_nil_of_le]; rw [hwl, hlen]
    have hnlt : ¬ (w0 :: ws0).length < dg.params.size := by rw [hwl, hlen]; omega
    simp only [constApp, hpc, hd, hb, hne, Bool.false_eq_true, ite_false, applyVal, List.nil_append,
      hnlt, htake, hdrop]
    show (evalCode P (n + 1) ρ' body >>= fun r => applyVal P (n + 1) r []) = .ok w
    rw [hrun']; rfl
  | _, _, _, _, .appRecF (Ng := Ng) (Tg := Tg) (g := g) (us := us) (dg := dg) (body := body) (ci := ci)
      (pre := pre) (ds := ds) (es := es) (p := p) (i := i) (fx := fx) hpc hd hb hf hdef hcs hat hpre
      hlen hpos hlamp hlam hnd hocc hfr hNg hpi hfxe hc hl hTg, θ, ρ, v, hne, hty, hsr, hrh, h => by
    rw [substF_mkAppN, substF_const] at h
    have hdl := VConvL.length_eq hl
    obtain ⟨vs, hvl, hargs, hv⟩ := srcEval_app_deltaRec_inv hf hdef hcs hat hpre
      (by rw [List.length_map, ← hdl]; exact hlamp) h
    obtain ⟨ws, hdw, hvw⟩ := vconvL_sim hwf hN hl θ ρ vs hne hty hsr hrh (by simpa using hvl) hargs
    have hpsl : (declParams dg).length = ds.length := by simp [declParams, hlen]
    have henv0 : EnvVal P [] [] := .mk fun x w h => by simp [Env.find?] at h
    -- the run of the declaration, by induction on a bound of the decreasing argument's size
    have key : ∀ (B : Nat) (ws : List Val) (vs : List Expr) (v : Expr), VRelL σ vs ws →
        (∀ a ∈ vs, SimIota.Res σ C a) → vs.length = (declParams dg).length →
        (∃ a, vs[i]? = some a ∧ Total.vsz a < B) →
        (∀ q ∈ Ng, ∃ (j : Nat), (declParams dg)[j]? = some q ∧ ∃ n, ws[j]? = some (.nat n)) →
        (∀ qt ∈ Tg, ∃ (j : Nat), (declParams dg)[j]? = some qt.1 ∧ ∃ w, ws[j]? = some w ∧
          Total.HasTy qt.2 w) →
        (∀ jt ∈ fx, vs[jt.1]? = some jt.2) →
        SrcEval σ C (mkAppN (Pure.instLevels ci.levelParams us pre) vs.toArray) v →
        ∃ n w, constApp P n g ws = .ok w ∧ VRel σ v w := by
      intro B
      induction B with
      | zero => intro _ _ _ _ _ _ ⟨a, _, h0⟩; omega
      | succ B ih =>
        intro ws vs v hvw hres hvsl ⟨a, ha, hsz⟩ hng htg hfx2 hev
        let ps := declParams dg
        let E := Pure.instLevels ci.levelParams us pre
        have hwl : ws.length = ps.length := by rw [← VRelL.length_eq hvw, hvsl]
        let θ' : List (FVarId × Expr) := (ps.zip vs).reverse ++ []
        let ρ' : Env := bindParams [] ps ws
        have hθp : ∀ (j : Nat) q f, ps[j]? = some q → vs[j]? = some f → sfind θ' q = some f :=
          fun j q f hq hf => lk_bind_mem ps vs [] hnd j q f hq hf
        have hsr' : SubstRel σ C θ' ρ' := by
          intro q a' hq
          by_cases hqp : q ∈ ps
          · obtain ⟨j, hj, hjq⟩ := List.getElem_of_mem hqp
            have hvj : j < vs.length := by rw [hvsl]; exact hj
            have ha' : a' = vs[j] := by
              rw [hθp j q vs[j] (by rw [← hjq]; simp [hj]) (by simp [hvj])] at hq
              cases hq; rfl
            subst ha'
            obtain ⟨wj, hwj, hvj'⟩ := VRelL.getElem? hvw (k := j) (a := vs[j]) (by simp [hvj])
            exact ⟨hres _ (List.getElem_mem hvj), wj,
              lk_bind_mem ps _ [] hnd j q wj (by rw [← hjq]; simp [hj]) hwj, hvj'⟩
          · have : sfind θ' q = none := by
              unfold sfind; rw [lk_bind_notin ps vs [] hqp]; rfl
            rw [this] at hq; cases hq
        have henv' : EnvVal P [] ρ' :=
          henv0.bindParams (fun y _ => by simp [Env.find?]) (fun y _ => rfl)
        have hbd' : Bound [] ρ' := fun x hx => absurd rfl hx
        have hne' : NatEnv Ng ρ' := by
          intro q hq
          obtain ⟨j, hjq, k, hwj⟩ := hng q hq
          exact ⟨k, lk_bind_mem ps ws [] hnd j q _ hjq hwj⟩
        have hty' : Total.TyEnv Tg ρ' := by
          intro q t hq
          obtain ⟨j, hjq, wj, hwj, hwt⟩ := htg (q, t) hq
          exact ⟨wj, lk_bind_mem ps ws [] hnd j q _ hjq hwj, hwt⟩
        have hrh' : RecHyp σ C P ⟨some ⟨g, us, E, ps, Ng, i, fx, Tg⟩, [p], [], [], Tg⟩ θ' := by
          simp only [RecHyp]
          refine ⟨Total.vsz a, ?_, ?_, ?_, ?_⟩
          · intro y hy
            simp only [List.mem_singleton] at hy; subst hy
            exact ⟨a, hθp i _ a hpi ha, Nat.le_refl _⟩
          · intro y hy; cases hy
          · intro e he; cases he
          · intro ws2 vs2 v2 hvw2 hres2 hl2 hsz2 hng2 htg2 hfx3 hev2
            obtain ⟨a2, ha2, hsz2⟩ := hsz2
            exact ih ws2 vs2 v2 hvw2 hres2 hl2 ⟨a2, ha2, by omega⟩ hng2 htg2 hfx3 hev2
        have hfix : ∀ f ∈ vs, SimIota.Fixed σ C f := fun f hf => by
          cases hres f hf with | mk _ hfx _ => exact hfx
        have hv1 := srcEval_betaN vs (by rw [hvsl, hpsl]; exact hlam) hfix v hev
        have hsubE : substF θ' 0 E = E :=
          (substF_ext E 0 (fun q hq => by rw [hocc q] at hq; cases hq)).trans (substF_nil E 0)
        have hv' : SrcEval σ C (substF θ' 0 (betaN E (mixArgs ps fx))) v := by
          rw [substF_betaN_gen θ' E _ (by rw [mixArgs_length, hpsl]; exact hlam), hsubE,
            mixArgs_subst (by rw [hvsl]) hθp
              (fun jt hjt => ⟨hfx2 jt hjt, (hfxe jt hjt).2.1⟩)]
          exact hv1
        obtain ⟨n, w, hrun, hvr⟩ :=
          vcode_sim hwf hN hc θ' ρ' henv' hbd' hne' hty' hsr' hrh' trivial (hfr ws) hv' rfl
        exact ⟨n + 2, w, constApp_of_body hpc hd hb (by rw [← hlen]; exact hpos)
          (by rw [hwl]; simp [ps, declParams]) hrun, hvr⟩
    have hvsl : vs.length = (declParams dg).length := by
      rw [← hvl, List.length_map, ← hdl, hpsl]
    have hres : ∀ a ∈ vs, SimIota.Res σ C a := by
      intro a ha
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
      have hj' : j < (es.map (substF θ 0)).length := by rw [hvl]; exact hj
      exact SimIota.res_of_eval (hargs j _ _ (List.getElem?_eq_getElem hj') (by simp [hj]))
    have hidx : i < vs.length := by
      have := (List.getElem?_eq_some_iff.mp hpi).1; omega
    have hngw : ∀ q ∈ Ng, ∃ (j : Nat), (declParams dg)[j]? = some q ∧
        ∃ n, ws[j]? = some (.nat n) := by
      intro q hq
      obtain ⟨j, d, hjq, hjd, hnd'⟩ := hNg q hq
      rcases hnd' with hnd' | ⟨e, he, hsem⟩ | hrt
      · obtain ⟨wj, hwj, hdj⟩ := DenValL.getElem? hdw hjd
        obtain ⟨k, rfl⟩ := natDen_val hN hne hnd' hdj
        exact ⟨j, hjq, k, hwj⟩
      · obtain ⟨k, hk⟩ := ws_nat_of_numE hne hsr hvl hargs hvw he hsem
        exact ⟨j, hjq, k, hk⟩
      · obtain ⟨wj, hwj, hdj⟩ := DenValL.getElem? hdw hjd
        obtain ⟨k, rfl⟩ := hrt ρ wj hne hty hdj
        exact ⟨j, hjq, k, hwj⟩
    have hfxv : ∀ jt ∈ fx, vs[jt.1]? = some jt.2 ∧ ∀ q, fvOcc q jt.2 = false := by
      intro jt hjt
      obtain ⟨hej, hcl, hfixj⟩ := hfxe jt hjt
      have hjl : jt.1 < es.length := (List.getElem?_eq_some_iff.mp hej).1
      have hjv : jt.1 < vs.length := by rw [← hvl, List.length_map]; exact hjl
      have hev := hargs jt.1 _ vs[jt.1] (by rw [List.getElem?_map, hej]; rfl) (by simp [hjv])
      rw [substF_closed hcl] at hev
      rw [List.getElem?_eq_getElem hjv, hfixj _ hev]
      exact ⟨rfl, hcl⟩
    have htgw : ∀ qt ∈ Tg, ∃ (j : Nat), (declParams dg)[j]? = some qt.1 ∧ ∃ w, ws[j]? = some w ∧
        Total.HasTy qt.2 w := by
      intro qt hqt
      obtain ⟨j, d, hjq, hjd, hrt⟩ := hTg qt hqt
      obtain ⟨wj, hwj, hdj⟩ := DenValL.getElem? hdw hjd
      exact ⟨j, hjq, wj, hwj, hrt ρ wj hne hty hdj⟩
    obtain ⟨n, w, hrun, hvr⟩ := key (Total.vsz vs[i] + 1) ws vs v hvw hres hvsl
      ⟨vs[i], by simp [hidx], by omega⟩ hngw htgw (fun jt hjt => (hfxv jt hjt).1) hv
    exact ⟨w, .const hdw hrun, hvr⟩
  | _, _, _, _, .conv hc hd, θ, ρ, v, hne, hty, hsr, hrh, h =>
    vconv_sim hwf hN hd θ ρ hne hty hsr hrh (hc θ hsr.res v h)
theorem vconvL_sim {P : Prog} (hwf : CtorsWF σ) (hN : NatOK σ P) :
    ∀ {N : List FVarId} {R : RCtx} {ds : List Den} {es : List Expr}, VConvL σ C P N R ds es →
      ∀ (θ : List (FVarId × Expr)) (ρ : Env) (vs : List Expr), NatEnv N ρ → Total.TyEnv R.ty ρ → SubstRel σ C θ ρ →
      RecHyp σ C P R θ → es.length = vs.length →
      (∀ (i : Nat) a v, (es.map (substF θ 0))[i]? = some a → vs[i]? = some v → SrcEval σ C a v) →
      ∃ ws, DenValL P ρ ds ws ∧ VRelL σ vs ws
  | _, _, _, _, .nil, _, _, [], _, _, _, _, _, _ => ⟨[], .nil, .nil⟩
  | _, _, _, _, .nil, _, _, _ :: _, _, _, _, _, hl, _ => by cases hl
  | _, _, _, _, .cons _ _, _, _, [], _, _, _, _, hl, _ => by cases hl
  | _, _, _, _, .cons (e := e) hd hl, θ, ρ, v :: vs, hne, hty, hsr, hrh, hlen, hargs => by
    obtain ⟨w, h1, h2⟩ := vconv_sim hwf hN hd θ ρ hne hty hsr hrh (hargs 0 _ v rfl rfl)
    obtain ⟨ws, h3, h4⟩ := vconvL_sim hwf hN hl θ ρ vs hne hty hsr hrh (by simpa using hlen)
      (fun i a v ha hv => hargs (i + 1) a v (by simpa using ha) hv)
    exact ⟨w :: ws, .cons h1 h3, .cons h2 h4⟩
/-- **Simulation of code with variables.** -/
theorem vcode_sim {P : Prog} (hwf : CtorsWF σ) (hN : NatOK σ P) :
    ∀ {N : List FVarId} {R : RCtx} {κ : KStack} {δ : DEnv} {e : Expr} {c : Code .pure},
      VCode σ C P N R κ δ e c →
      ∀ (θ : List (FVarId × Expr)) (ρ : Env) {v vf : Expr}, EnvVal P δ ρ → Bound δ ρ →
        NatEnv N ρ → Total.TyEnv R.ty ρ → SubstRel σ C θ ρ → RecHyp σ C P R θ → KOK σ C P θ ρ κ → LetFresh ρ c →
        SrcEval σ C (substF θ 0 e) v → Kont σ C θ κ v vf →
        ∃ n w, evalCode P n ρ c = .ok w ∧ VRel σ vf w
  | _, _, _, _, _, _, .ret hd, θ, ρ, v, vf, henv, hbd, hne, hty, hsr, hrh, _, _, hev, hK => by
    obtain rfl : vf = v := hK
    obtain ⟨w, hw, hv⟩ := vconv_sim hwf hN hd θ ρ hne hty hsr hrh hev
    refine ⟨1, w, ?_, hv⟩
    simp only [evalCode, find_of_vdata hN henv hbd hd hw]
    rfl
  | _, _, _, _, _, _, .retR (x := x) (δ := δ) hd, θ, ρ, v, vf, henv, hbd, hne, hty, hsr, hrh, _, _, hev,
      hK => by
    obtain rfl : vf = v := hK
    obtain ⟨w, hw, hv⟩ := vconv_sim hwf hN hd θ ρ hne hty hsr hrh hev
    refine ⟨1, w, ?_, hv⟩
    have hx : ρ.find? x = some w := by
      by_cases hxv : look δ x = .var x
      · have hw' := hw
        rw [hxv] at hw'
        simp only [resolveD] at hw'
        rw [hxv] at hw'
        cases hw' with | var h => exact h
      · obtain ⟨w0, h0⟩ := hbd x hxv
        rw [h0, vconv_det hN hd (denVal_resolveD henv (henv.look h0)) hw]
    simp only [evalCode, hx]
    rfl
  | _, _, _, _, _, _, .let_ (d := d) hnf hd' hex hkc, θ, ρ, v, vf, henv, hbd, hne, hty, hsr, hrh, hkok, hfr, hev,
      hK => by
    obtain ⟨v', hev'⟩ := hex θ ρ v hsr hev
    obtain ⟨w1, hw1, -⟩ := vconv_sim hwf hN hd' θ ρ hne hty hsr hrh hev'
    cases hfr with
    | let_ hx hfr' =>
      obtain ⟨n, w, hrun, hv⟩ := vcode_sim hwf hN hkc θ _ (henv.cons hx hw1)
        (hbd.cons _ _ _) (hne.cons hx w1) (hty.cons hx w1) (hsr.cons hx w1) hrh (hkok.cons hx w1) (hfr' w1) hev hK
      obtain ⟨m, hlet⟩ := evalLet_of_vdata hN henv hbd hnf hd' hw1
      refine ⟨max n m + 1, w, ?_, hv⟩
      simp only [evalCode]
      rw [evalLet_mono hlet (Nat.le_max_right n m)]
      exact evalCode_mono hrun (Nat.le_max_left n m)
  | _, _, κ, δ, _, _, .zeta (R := R) (n := nm) (T := T) (v := ev) (b := b) (nd := nd) (d := d) hnf hd' hoT
      hob hxd hkf hkc, θ, ρ, v, vf, henv, hbd, hne, hty, hsr, hrh, hkok, hfr, hev, hK => by
    simp only [substF] at hev
    obtain ⟨v', hev', hbody⟩ := srcEval_letE_inv hev
    obtain ⟨w1, hw1, hvw1⟩ := vconv_sim hwf hN hd' θ ρ hne hty hsr hrh hev'
    cases hfr with
    | let_ hx hfr' =>
      let θ' : List (FVarId × Expr) := ([d.fvarId].zip [v']).reverse ++ θ
      have hθp : ∀ (j : Nat) q f', [d.fvarId][j]? = some q → [v'][j]? = some f' →
          sfind θ' q = some f' :=
        fun j q f' hq hf => lk_bind_mem [d.fvarId] [v'] θ (by simp) j q f' hq hf
      have hθn : ∀ q, q ∉ [d.fvarId] → sfind θ' q = sfind θ q :=
        fun q hq => lk_bind_notin [d.fvarId] [v'] θ hq
      have hres : SimIota.Res σ C v' := SimIota.res_of_eval hev'
      have hsr' : SubstRel σ C θ' ((d.fvarId, w1) :: ρ) := by
        intro q a hq
        by_cases hqx : q = d.fvarId
        · subst hqx
          rw [hθp 0 _ v' rfl rfl] at hq; cases hq
          exact ⟨hres, w1, Env.find?_cons_eq, hvw1⟩
        · have hqp : q ∉ [d.fvarId] := by simpa using hqx
          rw [hθn q hqp] at hq
          obtain ⟨hr, w', hw', hv'⟩ := hsr q a hq
          exact ⟨hr, w', by rw [Env.find?_cons_ne hqx]; exact hw', hv'⟩
      have hfx : ∀ s, R.self = some s → ∀ y, (y ∈ R.le ∨ y ∈ R.lt) → sfind θ' y = sfind θ y := by
        intro s hs y hy
        exact hθn y (hrh.fresh hsr (fun y hy => by simp at hy; subst hy; exact hx) s hs y hy)
      have hrh' : RecHyp σ C P R θ' := RecHyp.ext (fun s hs y hy => hfx s hs y hy) hrh
      have hfixv : SimIota.Fixed σ C v' := by cases hres with | mk _ hfx' _ => exact hfx'
      have hv2 : SrcEval σ C (betaN (substF θ 0 (.lam nm T b .default)) [v']) v := by
        simp only [substF, betaN, betaN_nil]
        exact hbody
      have hext : substF θ 0 (.lam nm T b .default) = substF θ' 0 (.lam nm T b .default) :=
        substF_ext _ 0 fun q hq => by
          have hqp : q ∉ [d.fvarId] := by
            simp only [List.mem_singleton]; rintro rfl
            simp [fvOcc, hoT, hob] at hq
          exact (hθn q hqp).symm
      rw [hext, ← substF_betaN (.lam nm T b .default) [d.fvarId] [v'] rfl (by simp [lamArity]) hθp]
        at hv2
      have hv3 : SrcEval σ C (substF θ' 0 (b.instantiate1' (.fvar d.fvarId))) v := by
        simpa [betaN, betaN_nil] using hv2
      obtain ⟨n, w, hrun, hv⟩ := vcode_sim hwf hN hkc θ' _ (henv.cons_var hx hxd)
        (hbd.cons_var _ _) (hne.cons hx w1) (hty.cons hx w1) hsr' hrh'
        (KOK.ext (kfresh_ext hkf [v']) (hkok.cons hx w1)) (hfr' w1) hv3
        (Kont.ext (kfresh_ext hkf [v']) hK)
      obtain ⟨m, hlet⟩ := evalLet_of_vdata hN henv hbd hnf hd' hw1
      refine ⟨max n m + 1, w, ?_, hv⟩
      simp only [evalCode]
      rw [evalLet_mono hlet (Nat.le_max_right n m)]
      exact evalCode_mono hrun (Nat.le_max_left n m)
  | _, _, κ, δ, _, _, .zetaN (N := N) (R := R) (n := nm) (T := T) (v := ev) (b := b) (nd := nd) (d := d) hnf hd'
      hrt hoT hob hxd hkf hkc, θ, ρ, v, vf, henv, hbd, hne, hty, hsr, hrh, hkok, hfr, hev, hK => by
    simp only [substF] at hev
    obtain ⟨v', hev', hbody⟩ := srcEval_letE_inv hev
    obtain ⟨w1, hw1, hvw1⟩ := vconv_sim hwf hN hd' θ ρ hne hty hsr hrh hev'
    cases hfr with
    | let_ hx hfr' =>
      let θ' : List (FVarId × Expr) := ([d.fvarId].zip [v']).reverse ++ θ
      have hθp : ∀ (j : Nat) q f', [d.fvarId][j]? = some q → [v'][j]? = some f' →
          sfind θ' q = some f' :=
        fun j q f' hq hf => lk_bind_mem [d.fvarId] [v'] θ (by simp) j q f' hq hf
      have hθn : ∀ q, q ∉ [d.fvarId] → sfind θ' q = sfind θ q :=
        fun q hq => lk_bind_notin [d.fvarId] [v'] θ hq
      have hres : SimIota.Res σ C v' := SimIota.res_of_eval hev'
      have hsr' : SubstRel σ C θ' ((d.fvarId, w1) :: ρ) := by
        intro q a hq
        by_cases hqx : q = d.fvarId
        · subst hqx
          rw [hθp 0 _ v' rfl rfl] at hq; cases hq
          exact ⟨hres, w1, Env.find?_cons_eq, hvw1⟩
        · have hqp : q ∉ [d.fvarId] := by simpa using hqx
          rw [hθn q hqp] at hq
          obtain ⟨hr, w', hw', hv'⟩ := hsr q a hq
          exact ⟨hr, w', by rw [Env.find?_cons_ne hqx]; exact hw', hv'⟩
      have hfx : ∀ s, R.self = some s → ∀ y, (y ∈ R.le ∨ y ∈ R.lt) → sfind θ' y = sfind θ y := by
        intro s hs y hy
        exact hθn y (hrh.fresh hsr (fun y hy => by simp at hy; subst hy; exact hx) s hs y hy)
      have hrh' : RecHyp σ C P R θ' := RecHyp.ext (fun s hs y hy => hfx s hs y hy) hrh
      have hfixv : SimIota.Fixed σ C v' := by cases hres with | mk _ hfx' _ => exact hfx'
      have hv2 : SrcEval σ C (betaN (substF θ 0 (.lam nm T b .default)) [v']) v := by
        simp only [substF, betaN, betaN_nil]
        exact hbody
      have hext : substF θ 0 (.lam nm T b .default) = substF θ' 0 (.lam nm T b .default) :=
        substF_ext _ 0 fun q hq => by
          have hqp : q ∉ [d.fvarId] := by
            simp only [List.mem_singleton]; rintro rfl
            simp [fvOcc, hoT, hob] at hq
          exact (hθn q hqp).symm
      rw [hext, ← substF_betaN (.lam nm T b .default) [d.fvarId] [v'] rfl (by simp [lamArity]) hθp]
        at hv2
      have hv3 : SrcEval σ C (substF θ' 0 (b.instantiate1' (.fvar d.fvarId))) v := by
        simpa [betaN, betaN_nil] using hv2
      have hne' : NatEnv (d.fvarId :: N) ((d.fvarId, w1) :: ρ) := by
        obtain ⟨k0, hk0⟩ := hrt ρ w1 hne hty hw1
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact ⟨k0, by rw [hk0]; exact Env.find?_cons_eq⟩
        · exact (hne.cons hx w1) p hp
      obtain ⟨n, w, hrun, hv⟩ := vcode_sim hwf hN hkc θ' _ (henv.cons_var hx hxd)
        (hbd.cons_var _ _) hne' (hty.cons hx w1) hsr' hrh'
        (KOK.ext (kfresh_ext hkf [v']) (hkok.cons hx w1)) (hfr' w1) hv3
        (Kont.ext (kfresh_ext hkf [v']) hK)
      obtain ⟨m, hlet⟩ := evalLet_of_vdata hN henv hbd hnf hd' hw1
      refine ⟨max n m + 1, w, ?_, hv⟩
      simp only [evalCode]
      rw [evalLet_mono hlet (Nat.le_max_right n m)]
      exact evalCode_mono hrun (Nat.le_max_left n m)
  | _, _, _, _, _, _, .cases (R := R) (δ := δ) (as := as) (m := m) (cs := cs) hdef hcs hlen hnat hprop hsort hm
      hd halts hcode, θ, ρ, v, vf, henv, hbd, hne, hty, hsr, hrh, hkok, hfr, hev, hK => by
    rw [substF_mkAppN, substF_const] at hev
    obtain ⟨m', mv, i, fs, alt, hm', hmv, ⟨k, us', cv, ps0, hk, hind, hidx, hpl, hfl, hmvE⟩,
      halt, hv⟩ := srcEval_cases_inv hdef hcs (by rw [List.length_map]; exact hlen) hnat hsort hev
    rw [List.getElem?_map, hm] at hm'; cases hm'
    obtain ⟨w, hw, hvw⟩ := vconv_sim hwf hN hd θ ρ hne hty hsr hrh hmv
    obtain ⟨h0, h1, hpc, minor, ps, code, hminor, haltf, hpsl, hnd, hlam, hunb, hocc, hkf⟩ :=
      halts k cv hk hind
    subst hidx hmvE
    rw [List.getElem?_map, hminor] at halt; cases halt
    obtain ⟨ws, rfl, hvl⟩ := vrel_ctor_inv hwf hk h0 h1 (hind ▸ hprop) hvw
    have hfind := find_of_vdata hN henv hbd hd hw
    -- the fields: results, related to the run-time fields
    have hres : ∀ a ∈ ps0 ++ fs, SimIota.Res σ C a := by
      have := SimIota.res_of_eval hmv
      cases this with
      | mk _ _ hargs => exact hargs k us' cv (ps0 ++ fs) hk rfl
    have hvf : VRelL σ fs (ws.drop cv.numParams) := by
      have := VRelL.drop (as := ps0) hvl; rwa [hpl] at this
    -- the substitution and the environment of the alternative
    let θ' : List (FVarId × Expr) := (ps.zip fs).reverse ++ θ
    let ρ' : Env := bindParams ρ ps (ws.drop cv.numParams)
    have hθp : ∀ (j : Nat) q f, ps[j]? = some q → fs[j]? = some f → sfind θ' q = some f :=
      fun j q f hq hf => lk_bind_mem ps fs θ hnd j q f hq hf
    have hθn : ∀ q, q ∉ ps → sfind θ' q = sfind θ q := fun q hq => lk_bind_notin ps fs θ hq
    have hρn : ∀ q, q ∉ ps → ρ'.find? q = ρ.find? q := fun q hq => lk_bind_notin ps _ ρ hq
    cases hfr with
    | cases hfresh hfa =>
      have henv' : EnvVal P δ ρ' := henv.bindParams (hfresh k ps code haltf) hunb
      have hbd' : Bound δ ρ' := by
        intro x hx
        have hxp : x ∉ ps := fun hm => hx (hunb x hm)
        rw [hρn x hxp]; exact hbd x hx
      have hsr' : SubstRel σ C θ' ρ' := by
        intro q a hq
        by_cases hqp : q ∈ ps
        · obtain ⟨j, hj, hjq⟩ := List.getElem_of_mem hqp
          have hfj : j < fs.length := by rw [hfl, ← hpsl]; exact hj
          have ha : a = fs[j] := by
            rw [hθp j q fs[j] (by rw [← hjq]; simp [hj]) (by simp [hfj])] at hq
            cases hq; rfl
          subst ha
          obtain ⟨wj, hwj, hvj⟩ := VRelL.getElem? hvf (k := j) (a := fs[j]) (by simp [hfj])
          refine ⟨hres _ (by simp [List.getElem_mem]), wj, ?_, hvj⟩
          exact lk_bind_mem ps _ ρ hnd j q wj (by rw [← hjq]; simp [hj]) hwj
        · rw [hθn q hqp] at hq
          obtain ⟨hr, w', hw', hv'⟩ := hsr q a hq
          exact ⟨hr, w', by rw [hρn q hqp]; exact hw', hv'⟩
      have hrh' : RecHyp σ C P (R.ext m ps) θ' := by
        refine RecHyp.ext_fields hrh m ps hθn (hrh.fresh hsr (hfresh k ps code haltf))
          (fun y hy => ?_)
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
        have hfj : j < fs.length := by rw [hfl, ← hpsl]; exact hj
        refine ⟨fs[j], hθp j _ fs[j] (by simp [hj]) (by simp [hfj]), fun q b hmq hb => ?_⟩
        subst hmq
        rw [substF_fvar_some hb] at hmv
        cases (hsr q b hb).1 with
        | mk _ hfix _ =>
          rw [← hfix _ hmv]
          exact Total.vsz_lt_mkAppN _ (List.mem_append_right _ (List.getElem_mem hfj))
      -- the kernel side of the alternative
      have hfix : ∀ f ∈ fs, SimIota.Fixed σ C f := by
        intro f hf
        cases hres f (by simp [hf]) with
        | mk _ hfx _ => exact hfx
      have hv1 := srcEval_betaN fs
        (by rw [hfl]; exact Nat.le_trans hlam (lamArity_substF θ minor 0)) hfix v hv
      have hext : substF θ 0 minor = substF θ' 0 minor :=
        substF_ext minor 0 fun q hq => by
          have hqp : q ∉ ps := fun hm => by rw [hocc q hm] at hq; cases hq
          exact (hθn q hqp).symm
      rw [hext, ← substF_betaN minor ps fs (by rw [hpsl, hfl]) (by rw [hpsl]; exact hlam) hθp]
        at hv1
      obtain ⟨n, w', hrun, hv'⟩ := vcode_sim hwf hN (hcode k cv minor ps code hk hind hminor haltf)
        θ' ρ' henv' hbd' (hne.bindParams (hfresh k ps code haltf) _)
        (by simp only [RCtx.ext_ty, RCtx.extR_ty]; exact hty.bindParams (hfresh k ps code haltf) _) hsr' hrh'
        (KOK.ext (kfresh_ext hkf fs) (hkok.bindParams (hfresh k ps code haltf) _))
        (hfa k ps code haltf _) hv1 (Kont.ext (kfresh_ext hkf fs) hK)
      refine ⟨n + 1, w', ?_, hv'⟩
      simp only [evalCode, hfind, haltf, hpc]
      rw [evalCode_cases_bind]
      exact hrun
  | _, _, _, _, _, _, .casesX (R := R) (δ := δ) (iv := iv) (as := as) (m := m) (cs := cs) (x := x) hdef hcs hlen
      hnat hprop hsort hm hd halts hcode, θ, ρ, v, vf, henv, hbd, hne, hty, hsr, hrh, hkok, hfr, hev, hK => by
    rw [show substF θ 0 (.app (mkAppN (.const _ _) as.toArray) (.fvar x)) =
      .app (substF θ 0 (mkAppN (.const _ _) as.toArray)) (substF θ 0 (.fvar x)) from rfl,
      substF_mkAppN, substF_const] at hev
    have hlamS : ∀ k cv alt, findDecl σ.decls k = some (.ctorInfo cv) → cv.induct = iv.name →
        (as.map (substF θ 0))[casesMajor iv + 1 + cv.cidx]? = some alt → alt.isLambda = true ∧
          cv.numFields + 1 ≤ lamArity alt := by
      intro k cv alt hk hind ha
      obtain ⟨-, -, -, minor, ps, code, hminor, -, -, -, hlam, -, -, -, -, hml⟩ :=
        halts k cv hk hind
      rw [List.getElem?_map, hminor] at ha
      simp only [Option.map_some, Option.some.injEq] at ha
      subst ha
      refine ⟨?_, Nat.le_trans hlam (lamArity_substF θ minor 0)⟩
      cases minor with
      | lam => rfl
      | _ => simp [Expr.isLambda] at hml
    obtain ⟨m', mv, i, fs, alt, xv, hm', hmv, ⟨k, us', cv, ps0, hk, hind, hidx, hpl, hfl, hmvE⟩,
      halt, hxv, hv⟩ := srcEval_casesX_inv hdef hcs (by rw [List.length_map]; exact hlen) hnat hsort
        hlamS hev
    rw [List.getElem?_map, hm] at hm'; cases hm'
    obtain ⟨w, hw, hvw⟩ := vconv_sim hwf hN hd θ ρ hne hty hsr hrh hmv
    obtain ⟨h0, h1, hpc, minor, ps, code, hminor, haltf, hpsl, hnd, hlam, hunb, hocc, hkf, hxps,
      -⟩ := halts k cv hk hind
    subst hidx hmvE
    rw [List.getElem?_map, hminor] at halt; cases halt
    obtain ⟨ws, rfl, hvl⟩ := vrel_ctor_inv hwf hk h0 h1 (hind ▸ hprop) hvw
    have hfind := find_of_vdata hN henv hbd hd hw
    -- the fields: results, related to the run-time fields
    have hres : ∀ a ∈ ps0 ++ fs, SimIota.Res σ C a := by
      have := SimIota.res_of_eval hmv
      cases this with
      | mk _ _ hargs => exact hargs k us' cv (ps0 ++ fs) hk rfl
    have hvf : VRelL σ fs (ws.drop cv.numParams) := by
      have := VRelL.drop (as := ps0) hvl; rwa [hpl] at this
    -- the substitution and the environment of the alternative
    let θ' : List (FVarId × Expr) := (ps.zip fs).reverse ++ θ
    let ρ' : Env := bindParams ρ ps (ws.drop cv.numParams)
    have hθp : ∀ (j : Nat) q f, ps[j]? = some q → fs[j]? = some f → sfind θ' q = some f :=
      fun j q f hq hf => lk_bind_mem ps fs θ hnd j q f hq hf
    have hθn : ∀ q, q ∉ ps → sfind θ' q = sfind θ q := fun q hq => lk_bind_notin ps fs θ hq
    have hρn : ∀ q, q ∉ ps → ρ'.find? q = ρ.find? q := fun q hq => lk_bind_notin ps _ ρ hq
    cases hfr with
    | cases hfresh hfa =>
      have henv' : EnvVal P δ ρ' := henv.bindParams (hfresh k ps code haltf) hunb
      have hbd' : Bound δ ρ' := by
        intro x hx
        have hxp : x ∉ ps := fun hm => hx (hunb x hm)
        rw [hρn x hxp]; exact hbd x hx
      have hsr' : SubstRel σ C θ' ρ' := by
        intro q a hq
        by_cases hqp : q ∈ ps
        · obtain ⟨j, hj, hjq⟩ := List.getElem_of_mem hqp
          have hfj : j < fs.length := by rw [hfl, ← hpsl]; exact hj
          have ha : a = fs[j] := by
            rw [hθp j q fs[j] (by rw [← hjq]; simp [hj]) (by simp [hfj])] at hq
            cases hq; rfl
          subst ha
          obtain ⟨wj, hwj, hvj⟩ := VRelL.getElem? hvf (k := j) (a := fs[j]) (by simp [hfj])
          refine ⟨hres _ (by simp [List.getElem_mem]), wj, ?_, hvj⟩
          exact lk_bind_mem ps _ ρ hnd j q wj (by rw [← hjq]; simp [hj]) hwj
        · rw [hθn q hqp] at hq
          obtain ⟨hr, w', hw', hv'⟩ := hsr q a hq
          exact ⟨hr, w', by rw [hρn q hqp]; exact hw', hv'⟩
      have hrh' : RecHyp σ C P (R.ext m ps) θ' := by
        refine RecHyp.ext_fields hrh m ps hθn (hrh.fresh hsr (hfresh k ps code haltf))
          (fun y hy => ?_)
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
        have hfj : j < fs.length := by rw [hfl, ← hpsl]; exact hj
        refine ⟨fs[j], hθp j _ fs[j] (by simp [hj]) (by simp [hfj]), fun q b hmq hb => ?_⟩
        subst hmq
        rw [substF_fvar_some hb] at hmv
        cases (hsr q b hb).1 with
        | mk _ hfix _ =>
          rw [← hfix _ hmv]
          exact Total.vsz_lt_mkAppN _ (List.mem_append_right _ (List.getElem_mem hfj))
      -- the kernel side of the alternative
      have hfix : ∀ f ∈ fs, SimIota.Fixed σ C f := by
        intro f hf
        cases hres f (by simp [hf]) with
        | mk _ hfx _ => exact hfx
      -- the argument: a variable of the substitution
      obtain ⟨xa, hxa⟩ : ∃ xa, sfind θ x = some xa := by
        cases hs : sfind θ x with
        | none => rw [substF_fvar_none hs] at hxv; exact (srcEval_fvar_inv hxv).elim
        | some xa => exact ⟨xa, rfl⟩
      have hxe : substF θ 0 (.fvar x) = xa := by
        rw [substF_fvar_some hxa]; try rw [liftLooseBVars'_zero]
      have hxfix : SimIota.Fixed σ C xa := by
        cases (hsr x xa hxa).1 with
        | mk _ hfx _ => exact hfx
      rw [hxe] at hv
      have hv0 : SrcEval σ C (mkAppN (substF θ 0 minor) (fs ++ [xa]).toArray) v := by
        rw [mkAppN_eq_foldl, List.foldl_append, ← mkAppN_eq_foldl]
        rw [mkAppN_eq_foldl] at hv ⊢
        exact hv
      have hv1 := srcEval_betaN (fs ++ [xa])
        (by simp only [List.length_append, List.length_singleton]; rw [hfl]
            exact Nat.le_trans hlam (lamArity_substF θ minor 0))
        (fun f hf => by
          rcases List.mem_append.mp hf with hf | hf
          · exact hfix f hf
          · simp at hf; subst hf; exact hxfix) v hv0
      have hext : substF θ 0 minor = substF θ' 0 minor :=
        substF_ext minor 0 fun q hq => by
          have hqp : q ∉ ps := fun hm => by rw [hocc q hm] at hq; cases hq
          exact (hθn q hqp).symm
      have hθp' : ∀ (j : Nat) q f, (ps ++ [x])[j]? = some q → (fs ++ [xa])[j]? = some f →
          sfind θ' q = some f := by
        intro j q f hq hf
        by_cases hj : j < ps.length
        · rw [List.getElem?_append_left hj] at hq
          rw [List.getElem?_append_left (by rw [hfl, ← hpsl]; exact hj)] at hf
          exact hθp j q f hq hf
        · rw [List.getElem?_append_right (by omega)] at hq
          rw [List.getElem?_append_right (by rw [hfl, ← hpsl]; omega)] at hf
          have hq' : j - ps.length = 0 := by
            cases h0 : j - ps.length with
            | zero => rfl
            | succ n => rw [h0] at hq; simp at hq
          rw [hq'] at hq
          rw [show j - fs.length = 0 by rw [hfl, ← hpsl]; exact hq'] at hf
          simp at hq hf; subst hq hf
          rw [hθn x hxps]; exact hxa
      rw [hext, ← substF_betaN minor (ps ++ [x]) (fs ++ [xa]) (by simp [hpsl, hfl])
        (by simp only [List.length_append, List.length_singleton]; rw [hpsl]; exact hlam) hθp']
        at hv1
      rw [List.map_append, List.map_singleton] at hv1
      obtain ⟨n, w', hrun, hv'⟩ := vcode_sim hwf hN (hcode k cv minor ps code hk hind hminor haltf)
        θ' ρ' henv' hbd' (hne.bindParams (hfresh k ps code haltf) _)
        (by simp only [RCtx.ext_ty, RCtx.extR_ty]; exact hty.bindParams (hfresh k ps code haltf) _) hsr' hrh'
        (KOK.ext (kfresh_ext hkf fs) (hkok.bindParams (hfresh k ps code haltf) _))
        (hfa k ps code haltf _) hv1 (Kont.ext (kfresh_ext hkf fs) hK)
      refine ⟨n + 1, w', ?_, hv'⟩
      simp only [evalCode, hfind, haltf, hpc]
      rw [evalCode_cases_bind]
      exact hrun
  | _, _, _, _, _, _, .casesD (R := R) (δ := δ) (as := as) (m := m) (cs := cs) hdef hcs hlen hnat hprop hsort hm
      hd halts hcode, θ, ρ, v, vf, henv, hbd, hne, hty, hsr, hrh, hkok, hfr, hev, hK => by
    rw [substF_mkAppN, substF_const] at hev
    obtain ⟨m', mv, i, fs, alt, hm', hmv, ⟨k, us', cv, ps0, hk, hind, hidx, hpl, hfl, hmvE⟩,
      halt, hv⟩ := srcEval_cases_inv hdef hcs (by rw [List.length_map]; exact hlen) hnat hsort hev
    rw [List.getElem?_map, hm] at hm'; cases hm'
    obtain ⟨w, hw, hvw⟩ := vconv_sim hwf hN hd θ ρ hne hty hsr hrh hmv
    obtain ⟨h0, h1, hpc, minor, ps, code, hminor, haltf, hpsl, hnd, hlam, hunb, hocc, hkf, hnp⟩ :=
      halts k cv hk hind
    subst hidx hmvE
    rw [List.getElem?_map, hminor] at halt; cases halt
    obtain ⟨ws, rfl, hvl⟩ := vrel_ctor_inv hwf hk h0 h1 (hind ▸ hprop) hvw
    have hfind := find_of_vdata hN henv hbd hd hw
    -- the fields: results, related to the run-time fields
    have hres : ∀ a ∈ ps0 ++ fs, SimIota.Res σ C a := by
      have := SimIota.res_of_eval hmv
      cases this with
      | mk _ _ hargs => exact hargs k us' cv (ps0 ++ fs) hk rfl
    have hvf : VRelL σ fs (ws.drop cv.numParams) := by
      have := VRelL.drop (as := ps0) hvl; rwa [hpl] at this
    -- the substitution and the environment of the alternative
    let θ' : List (FVarId × Expr) := (ps.zip fs).reverse ++ θ
    let ρ' : Env := bindParams ρ ps (ws.drop cv.numParams)
    have hθp : ∀ (j : Nat) q f, ps[j]? = some q → fs[j]? = some f → sfind θ' q = some f :=
      fun j q f hq hf => lk_bind_mem ps fs θ hnd j q f hq hf
    have hθn : ∀ q, q ∉ ps → sfind θ' q = sfind θ q := fun q hq => lk_bind_notin ps fs θ hq
    have hρn : ∀ q, q ∉ ps → ρ'.find? q = ρ.find? q := fun q hq => lk_bind_notin ps _ ρ hq
    cases hfr with
    | cases hfresh hfa =>
      have hdn : cs.discr ∉ ps := fun hm => by
        have := hfresh k ps code haltf _ hm
        rw [hfind] at this; cases this
      have hwsl : ws.length = cv.numFields := by
        have := VRelL.length_eq hvl
        simp only [List.length_append, hpl, hnp, hfl, Nat.zero_add] at this
        exact this.symm
      have hden : ∀ w', ρ'.find? cs.discr = some w' →
          DenVal P ρ' (.const k (ps.map .var)) w' := by
        intro w' hw'
        rw [hρn _ hdn, hfind] at hw'
        cases hw'
        refine DenVal.const (n := 0) (ws := ws) (DenValL.of_getElem (by simp [hpsl, hwsl]) ?_) ?_
        · intro i d w2 hd hw2
          rw [List.getElem?_map] at hd
          cases hq : ps[i]? with
          | none => rw [hq] at hd; cases hd
          | some q =>
            rw [hq] at hd
            cases hd
            exact .var (lk_bind_mem ps _ ρ hnd i q w2 hq (by rw [hnp, List.drop_zero]; exact hw2))
        · simp [constApp, hpc, hnp, mkCtor, h0, h1, hwsl]
      have henv' : EnvVal P ((cs.discr, .const k (ps.map .var)) :: δ) ρ' :=
        (henv.bindParams (hfresh k ps code haltf) hunb).update hden
      have hbd' : Bound ((cs.discr, .const k (ps.map .var)) :: δ) ρ' := by
        intro x hx
        by_cases hxd : x = cs.discr
        · subst hxd; exact ⟨_, by rw [hρn _ hdn]; exact hfind⟩
        · rw [look_cons_ne hxd] at hx
          have hxp : x ∉ ps := fun hm => hx (hunb x hm)
          rw [hρn x hxp]; exact hbd x hx
      have hsr' : SubstRel σ C θ' ρ' := by
        intro q a hq
        by_cases hqp : q ∈ ps
        · obtain ⟨j, hj, hjq⟩ := List.getElem_of_mem hqp
          have hfj : j < fs.length := by rw [hfl, ← hpsl]; exact hj
          have ha : a = fs[j] := by
            rw [hθp j q fs[j] (by rw [← hjq]; simp [hj]) (by simp [hfj])] at hq
            cases hq; rfl
          subst ha
          obtain ⟨wj, hwj, hvj⟩ := VRelL.getElem? hvf (k := j) (a := fs[j]) (by simp [hfj])
          refine ⟨hres _ (by simp [List.getElem_mem]), wj, ?_, hvj⟩
          exact lk_bind_mem ps _ ρ hnd j q wj (by rw [← hjq]; simp [hj]) hwj
        · rw [hθn q hqp] at hq
          obtain ⟨hr, w', hw', hv'⟩ := hsr q a hq
          exact ⟨hr, w', by rw [hρn q hqp]; exact hw', hv'⟩
      have hrh' : RecHyp σ C P (R.ext m ps) θ' := by
        refine RecHyp.ext_fields hrh m ps hθn (hrh.fresh hsr (hfresh k ps code haltf))
          (fun y hy => ?_)
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
        have hfj : j < fs.length := by rw [hfl, ← hpsl]; exact hj
        refine ⟨fs[j], hθp j _ fs[j] (by simp [hj]) (by simp [hfj]), fun q b hmq hb => ?_⟩
        subst hmq
        rw [substF_fvar_some hb] at hmv
        cases (hsr q b hb).1 with
        | mk _ hfix _ =>
          rw [← hfix _ hmv]
          exact Total.vsz_lt_mkAppN _ (List.mem_append_right _ (List.getElem_mem hfj))
      -- the kernel side of the alternative
      have hfix : ∀ f ∈ fs, SimIota.Fixed σ C f := by
        intro f hf
        cases hres f (by simp [hf]) with
        | mk _ hfx _ => exact hfx
      have hv1 := srcEval_betaN fs
        (by rw [hfl]; exact Nat.le_trans hlam (lamArity_substF θ minor 0)) hfix v hv
      have hext : substF θ 0 minor = substF θ' 0 minor :=
        substF_ext minor 0 fun q hq => by
          have hqp : q ∉ ps := fun hm => by rw [hocc q hm] at hq; cases hq
          exact (hθn q hqp).symm
      rw [hext, ← substF_betaN minor ps fs (by rw [hpsl, hfl]) (by rw [hpsl]; exact hlam) hθp]
        at hv1
      obtain ⟨n, w', hrun, hv'⟩ := vcode_sim hwf hN (hcode k cv minor ps code hk hind hminor haltf)
        θ' ρ' henv' hbd' (hne.bindParams (hfresh k ps code haltf) _)
        (by simp only [RCtx.ext_ty, RCtx.extR_ty]; exact hty.bindParams (hfresh k ps code haltf) _) hsr' hrh'
        (KOK.ext (kfresh_ext hkf fs) (hkok.bindParams (hfresh k ps code haltf) _))
        (hfa k ps code haltf _) hv1 (Kont.ext (kfresh_ext hkf fs) hK)
      refine ⟨n + 1, w', ?_, hv'⟩
      simp only [evalCode, hfind, haltf, hpc]
      rw [evalCode_cases_bind]
      exact hrun
  | _, _, _, _, _, _, .casesDP (R := R) (δ := δ) (as := as) (m := m) (cs := cs) hdef hcs hlen hnat hprop hsort hm
      hd halts hcode hvp, θ, ρ, v, vf, henv, hbd, hne, hty, hsr, hrh, hkok, hfr, hev, hK => by
    rw [substF_mkAppN, substF_const] at hev
    obtain ⟨m', mv, i, fs, alt, hm', hmv, ⟨k, us', cv, ps0, hk, hind, hidx, hpl, hfl, hmvE⟩,
      halt, hv⟩ := srcEval_cases_inv hdef hcs (by rw [List.length_map]; exact hlen) hnat hsort hev
    rw [List.getElem?_map, hm] at hm'; cases hm'
    obtain ⟨w, hw, hvw⟩ := vconv_sim hwf hN hd θ ρ hne hty hsr hrh hmv
    obtain ⟨h0, h1, hpc, minor, ps, code, hminor, haltf, hpsl, hnd, hlam, hunb, hocc, hkf⟩ :=
      halts k cv hk hind
    subst hidx hmvE
    rw [List.getElem?_map, hminor] at halt; cases halt
    obtain ⟨ws, rfl, hvl, hpe⟩ := vrel_ctor_inv' hwf hk h0 h1 (hind ▸ hprop) hvw
    have hfind := find_of_vdata hN henv hbd hd hw
    -- the fields: results, related to the run-time fields
    have hres : ∀ a ∈ ps0 ++ fs, SimIota.Res σ C a := by
      have := SimIota.res_of_eval hmv
      cases this with
      | mk _ _ hargs => exact hargs k us' cv (ps0 ++ fs) hk rfl
    have hvf : VRelL σ fs (ws.drop cv.numParams) := by
      have := VRelL.drop (as := ps0) hvl; rwa [hpl] at this
    -- the substitution and the environment of the alternative
    let θ' : List (FVarId × Expr) := (ps.zip fs).reverse ++ θ
    let ρ' : Env := bindParams ρ ps (ws.drop cv.numParams)
    have hθp : ∀ (j : Nat) q f, ps[j]? = some q → fs[j]? = some f → sfind θ' q = some f :=
      fun j q f hq hf => lk_bind_mem ps fs θ hnd j q f hq hf
    have hθn : ∀ q, q ∉ ps → sfind θ' q = sfind θ q := fun q hq => lk_bind_notin ps fs θ hq
    have hρn : ∀ q, q ∉ ps → ρ'.find? q = ρ.find? q := fun q hq => lk_bind_notin ps _ ρ hq
    cases hfr with
    | cases hfresh hfa =>
      have hdn : cs.discr ∉ ps := fun hm => by
        have := hfresh k ps code haltf _ hm
        rw [hfind] at this; cases this
      have hwsl : ws.length = cv.numParams + cv.numFields := by
        have := VRelL.length_eq hvl
        simp only [List.length_append, hpl, hfl] at this
        exact this.symm
      have hwse : ws = List.replicate cv.numParams .erased ++ ws.drop cv.numParams := by
        have ht : ws.take cv.numParams = List.replicate cv.numParams .erased :=
          List.eq_replicate_iff.mpr ⟨by simp [hwsl],
            hpe.resolve_left (by rw [hind]; exact Bool.eq_false_iff.mp hvp)⟩
        rw [← ht, List.take_append_drop]
      have hden : ∀ w', ρ'.find? cs.discr = some w' →
          DenVal P ρ' (.const k (List.replicate cv.numParams .erased ++ ps.map .var)) w' := by
        intro w' hw'
        rw [hρn _ hdn, hfind] at hw'
        cases hw'
        have hfl' : (ws.drop cv.numParams).length = ps.length := by simp [hwsl, hpsl]
        have hdf : DenValL P ρ' (ps.map .var) (ws.drop cv.numParams) := by
          refine DenValL.of_getElem (by simp [hwsl, hpsl]) ?_
          intro i d w2 hd hw2
          rw [List.getElem?_map] at hd
          cases hq : ps[i]? with
          | none => rw [hq] at hd; cases hd
          | some q =>
            rw [hq] at hd
            cases hd
            exact .var (lk_bind_mem ps _ ρ hnd i q w2 hq hw2)
        refine DenVal.const (n := 0) (ws := ws) ?_ ?_
        · rw [hwse]
          exact DenValL.append (DenValL.replicate_erased _) hdf
        · simp [constApp, hpc, mkCtor, h0, h1, hwsl]
      have henv' : EnvVal P ((cs.discr, .const k (List.replicate cv.numParams .erased ++ ps.map .var)) :: δ) ρ' :=
        (henv.bindParams (hfresh k ps code haltf) hunb).update hden
      have hbd' : Bound ((cs.discr, .const k (List.replicate cv.numParams .erased ++ ps.map .var)) :: δ) ρ' := by
        intro x hx
        by_cases hxd : x = cs.discr
        · subst hxd; exact ⟨_, by rw [hρn _ hdn]; exact hfind⟩
        · rw [look_cons_ne hxd] at hx
          have hxp : x ∉ ps := fun hm => hx (hunb x hm)
          rw [hρn x hxp]; exact hbd x hx
      have hsr' : SubstRel σ C θ' ρ' := by
        intro q a hq
        by_cases hqp : q ∈ ps
        · obtain ⟨j, hj, hjq⟩ := List.getElem_of_mem hqp
          have hfj : j < fs.length := by rw [hfl, ← hpsl]; exact hj
          have ha : a = fs[j] := by
            rw [hθp j q fs[j] (by rw [← hjq]; simp [hj]) (by simp [hfj])] at hq
            cases hq; rfl
          subst ha
          obtain ⟨wj, hwj, hvj⟩ := VRelL.getElem? hvf (k := j) (a := fs[j]) (by simp [hfj])
          refine ⟨hres _ (by simp [List.getElem_mem]), wj, ?_, hvj⟩
          exact lk_bind_mem ps _ ρ hnd j q wj (by rw [← hjq]; simp [hj]) hwj
        · rw [hθn q hqp] at hq
          obtain ⟨hr, w', hw', hv'⟩ := hsr q a hq
          exact ⟨hr, w', by rw [hρn q hqp]; exact hw', hv'⟩
      have hrh' : RecHyp σ C P (R.ext m ps) θ' := by
        refine RecHyp.ext_fields hrh m ps hθn (hrh.fresh hsr (hfresh k ps code haltf))
          (fun y hy => ?_)
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
        have hfj : j < fs.length := by rw [hfl, ← hpsl]; exact hj
        refine ⟨fs[j], hθp j _ fs[j] (by simp [hj]) (by simp [hfj]), fun q b hmq hb => ?_⟩
        subst hmq
        rw [substF_fvar_some hb] at hmv
        cases (hsr q b hb).1 with
        | mk _ hfix _ =>
          rw [← hfix _ hmv]
          exact Total.vsz_lt_mkAppN _ (List.mem_append_right _ (List.getElem_mem hfj))
      -- the kernel side of the alternative
      have hfix : ∀ f ∈ fs, SimIota.Fixed σ C f := by
        intro f hf
        cases hres f (by simp [hf]) with
        | mk _ hfx _ => exact hfx
      have hv1 := srcEval_betaN fs
        (by rw [hfl]; exact Nat.le_trans hlam (lamArity_substF θ minor 0)) hfix v hv
      have hext : substF θ 0 minor = substF θ' 0 minor :=
        substF_ext minor 0 fun q hq => by
          have hqp : q ∉ ps := fun hm => by rw [hocc q hm] at hq; cases hq
          exact (hθn q hqp).symm
      rw [hext, ← substF_betaN minor ps fs (by rw [hpsl, hfl]) (by rw [hpsl]; exact hlam) hθp]
        at hv1
      obtain ⟨n, w', hrun, hv'⟩ := vcode_sim hwf hN (hcode k cv minor ps code hk hind hminor haltf)
        θ' ρ' henv' hbd' (hne.bindParams (hfresh k ps code haltf) _)
        (by simp only [RCtx.ext_ty, RCtx.extR_ty]; exact hty.bindParams (hfresh k ps code haltf) _) hsr' hrh'
        (KOK.ext (kfresh_ext hkf fs) (hkok.bindParams (hfresh k ps code haltf) _))
        (hfa k ps code haltf _) hv1 (Kont.ext (kfresh_ext hkf fs) hK)
      refine ⟨n + 1, w', ?_, hv'⟩
      simp only [evalCode, hfind, haltf, hpc]
      rw [evalCode_cases_bind]
      exact hrun
  | _, _, _, _, _, _, .casesDPR (R := R) (δ := δ) (as := as) (m := m) (cs := cs) hdef hcs hlen hnat hprop hsort hm
      hd halts hcode hvp, θ, ρ, v, vf, henv, hbd, hne, hty, hsr, hrh, hkok, hfr, hev, hK => by
    rw [substF_mkAppN, substF_const] at hev
    obtain ⟨m', mv, i, fs, alt, hm', hmv, ⟨k, us', cv, ps0, hk, hind, hidx, hpl, hfl, hmvE⟩,
      halt, hv⟩ := srcEval_cases_inv hdef hcs (by rw [List.length_map]; exact hlen) hnat hsort hev
    rw [List.getElem?_map, hm] at hm'; cases hm'
    obtain ⟨w, hw, hvw⟩ := vconv_sim hwf hN hd θ ρ hne hty hsr hrh hmv
    obtain ⟨h0, h1, hpc, minor, ps, code, hminor, haltf, hpsl, hnd, hlam, hunb, hocc, hkf⟩ :=
      halts k cv hk hind
    subst hidx hmvE
    rw [List.getElem?_map, hminor] at halt; cases halt
    obtain ⟨ws, rfl, hvl, hpe⟩ := vrel_ctor_inv' hwf hk h0 h1 (hind ▸ hprop) hvw
    have hfind := find_of_vdata hN henv hbd hd hw
    -- the fields: results, related to the run-time fields
    have hres : ∀ a ∈ ps0 ++ fs, SimIota.Res σ C a := by
      have := SimIota.res_of_eval hmv
      cases this with
      | mk _ _ hargs => exact hargs k us' cv (ps0 ++ fs) hk rfl
    have hvf : VRelL σ fs (ws.drop cv.numParams) := by
      have := VRelL.drop (as := ps0) hvl; rwa [hpl] at this
    -- the substitution and the environment of the alternative
    let θ' : List (FVarId × Expr) := (ps.zip fs).reverse ++ θ
    let ρ' : Env := bindParams ρ ps (ws.drop cv.numParams)
    have hθp : ∀ (j : Nat) q f, ps[j]? = some q → fs[j]? = some f → sfind θ' q = some f :=
      fun j q f hq hf => lk_bind_mem ps fs θ hnd j q f hq hf
    have hθn : ∀ q, q ∉ ps → sfind θ' q = sfind θ q := fun q hq => lk_bind_notin ps fs θ hq
    have hρn : ∀ q, q ∉ ps → ρ'.find? q = ρ.find? q := fun q hq => lk_bind_notin ps _ ρ hq
    cases hfr with
    | cases hfresh hfa =>
      have hdn : cs.discr ∉ ps := fun hm => by
        have := hfresh k ps code haltf _ hm
        rw [hfind] at this; cases this
      have hwsl : ws.length = cv.numParams + cv.numFields := by
        have := VRelL.length_eq hvl
        simp only [List.length_append, hpl, hfl] at this
        exact this.symm
      have hwse : ws = List.replicate cv.numParams .erased ++ ws.drop cv.numParams := by
        have ht : ws.take cv.numParams = List.replicate cv.numParams .erased :=
          List.eq_replicate_iff.mpr ⟨by simp [hwsl],
            hpe.resolve_left (by rw [hind]; exact Bool.eq_false_iff.mp hvp)⟩
        rw [← ht, List.take_append_drop]
      have hden : ∀ w', ρ'.find? cs.discr = some w' →
          DenVal P ρ' (.const k (List.replicate cv.numParams .erased ++ ps.map .var)) w' := by
        intro w' hw'
        rw [hρn _ hdn, hfind] at hw'
        cases hw'
        have hfl' : (ws.drop cv.numParams).length = ps.length := by simp [hwsl, hpsl]
        have hdf : DenValL P ρ' (ps.map .var) (ws.drop cv.numParams) := by
          refine DenValL.of_getElem (by simp [hwsl, hpsl]) ?_
          intro i d w2 hd hw2
          rw [List.getElem?_map] at hd
          cases hq : ps[i]? with
          | none => rw [hq] at hd; cases hd
          | some q =>
            rw [hq] at hd
            cases hd
            exact .var (lk_bind_mem ps _ ρ hnd i q w2 hq hw2)
        refine DenVal.const (n := 0) (ws := ws) ?_ ?_
        · rw [hwse]
          exact DenValL.append (DenValL.replicate_erased _) hdf
        · simp [constApp, hpc, mkCtor, h0, h1, hwsl]
      have henv' : EnvVal P ((cs.discr, .const k (List.replicate cv.numParams .erased ++ ps.map .var)) :: δ) ρ' :=
        (henv.bindParams (hfresh k ps code haltf) hunb).update hden
      have hbd' : Bound ((cs.discr, .const k (List.replicate cv.numParams .erased ++ ps.map .var)) :: δ) ρ' := by
        intro x hx
        by_cases hxd : x = cs.discr
        · subst hxd; exact ⟨_, by rw [hρn _ hdn]; exact hfind⟩
        · rw [look_cons_ne hxd] at hx
          have hxp : x ∉ ps := fun hm => hx (hunb x hm)
          rw [hρn x hxp]; exact hbd x hx
      have hsr' : SubstRel σ C θ' ρ' := by
        intro q a hq
        by_cases hqp : q ∈ ps
        · obtain ⟨j, hj, hjq⟩ := List.getElem_of_mem hqp
          have hfj : j < fs.length := by rw [hfl, ← hpsl]; exact hj
          have ha : a = fs[j] := by
            rw [hθp j q fs[j] (by rw [← hjq]; simp [hj]) (by simp [hfj])] at hq
            cases hq; rfl
          subst ha
          obtain ⟨wj, hwj, hvj⟩ := VRelL.getElem? hvf (k := j) (a := fs[j]) (by simp [hfj])
          refine ⟨hres _ (by simp [List.getElem_mem]), wj, ?_, hvj⟩
          exact lk_bind_mem ps _ ρ hnd j q wj (by rw [← hjq]; simp [hj]) hwj
        · rw [hθn q hqp] at hq
          obtain ⟨hr, w', hw', hv'⟩ := hsr q a hq
          exact ⟨hr, w', by rw [hρn q hqp]; exact hw', hv'⟩
      have hrh' : RecHyp σ C P (R.extR m cv.numParams ps) θ' := by
        refine RecHyp.ext_fieldsR hrh m cv.numParams ps hθn (hrh.fresh hsr (hfresh k ps code haltf))
          (fun y hy => ?_) (fun q b hmq _ hb => ?_)
        · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
          have hfj : j < fs.length := by rw [hfl, ← hpsl]; exact hj
          refine ⟨fs[j], hθp j _ fs[j] (by simp [hj]) (by simp [hfj]), fun q b hmq hb => ?_⟩
          subst hmq
          rw [substF_fvar_some hb] at hmv
          cases (hsr q b hb).1 with
          | mk _ hfix _ =>
            rw [← hfix _ hmv]
            exact Total.vsz_lt_mkAppN _ (List.mem_append_right _ (List.getElem_mem hfj))
        · subst hmq
          rw [substF_fvar_some hb] at hmv
          cases (hsr q b hb).1 with
          | mk _ hfix _ =>
            refine ⟨k, us', ps0, fs, (hfix _ hmv).symm, hpl, ?_⟩
            refine List.ext_getElem (by simp [hpsl, hfl]) fun j h1 h2 => ?_
            simp only [List.getElem_map]
            exact hθp j _ _ (List.getElem?_eq_getElem (by simpa using h1))
              (List.getElem?_eq_getElem (by simpa using h2))
      -- the kernel side of the alternative
      have hfix : ∀ f ∈ fs, SimIota.Fixed σ C f := by
        intro f hf
        cases hres f (by simp [hf]) with
        | mk _ hfx _ => exact hfx
      have hv1 := srcEval_betaN fs
        (by rw [hfl]; exact Nat.le_trans hlam (lamArity_substF θ minor 0)) hfix v hv
      have hext : substF θ 0 minor = substF θ' 0 minor :=
        substF_ext minor 0 fun q hq => by
          have hqp : q ∉ ps := fun hm => by rw [hocc q hm] at hq; cases hq
          exact (hθn q hqp).symm
      rw [hext, ← substF_betaN minor ps fs (by rw [hpsl, hfl]) (by rw [hpsl]; exact hlam) hθp]
        at hv1
      obtain ⟨n, w', hrun, hv'⟩ := vcode_sim hwf hN (hcode k cv minor ps code hk hind hminor haltf)
        θ' ρ' henv' hbd' (hne.bindParams (hfresh k ps code haltf) _)
        (by simp only [RCtx.ext_ty, RCtx.extR_ty]; exact hty.bindParams (hfresh k ps code haltf) _) hsr' hrh'
        (KOK.ext (kfresh_ext hkf fs) (hkok.bindParams (hfresh k ps code haltf) _))
        (hfa k ps code haltf _) hv1 (Kont.ext (kfresh_ext hkf fs) hK)
      refine ⟨n + 1, w', ?_, hv'⟩
      simp only [evalCode, hfind, haltf, hpc]
      rw [evalCode_cases_bind]
      exact hrun
  | _, _, _, _, _, _, .casesT (R := R) (δ := δ) (as := as) (m := m) (cs := cs) (t := t) hdef hcs hlen hnat hprop hsort
      hm hd hrt halts hcode hvp, θ, ρ, v, vf, henv, hbd, hne, hty, hsr, hrh, hkok, hfr, hev, hK => by
    rw [substF_mkAppN, substF_const] at hev
    obtain ⟨m', mv, i, fs, alt, hm', hmv, ⟨k, us', cv, ps0, hk, hind, hidx, hpl, hfl, hmvE⟩,
      halt, hv⟩ := srcEval_cases_inv hdef hcs (by rw [List.length_map]; exact hlen) hnat hsort hev
    rw [List.getElem?_map, hm] at hm'; cases hm'
    obtain ⟨w, hw, hvw⟩ := vconv_sim hwf hN hd θ ρ hne hty hsr hrh hmv
    obtain ⟨h0, h1, hpc, minor, ps, code, hminor, haltf, hpsl, hnd, hlam, hunb, hocc, hkf, hft,
      hftl⟩ := halts k cv hk hind
    subst hidx hmvE
    rw [List.getElem?_map, hminor] at halt; cases halt
    obtain ⟨ws, rfl, hvl, hpe⟩ := vrel_ctor_inv' hwf hk h0 h1 (hind ▸ hprop) hvw
    have hwt : Total.HasTy t (.ctor k ws) := hrt ρ _ hne hty hw
    have hfind := find_of_vdata hN henv hbd hd hw
    -- the fields: results, related to the run-time fields
    have hres : ∀ a ∈ ps0 ++ fs, SimIota.Res σ C a := by
      have := SimIota.res_of_eval hmv
      cases this with
      | mk _ _ hargs => exact hargs k us' cv (ps0 ++ fs) hk rfl
    have hvf : VRelL σ fs (ws.drop cv.numParams) := by
      have := VRelL.drop (as := ps0) hvl; rwa [hpl] at this
    -- the substitution and the environment of the alternative
    let θ' : List (FVarId × Expr) := (ps.zip fs).reverse ++ θ
    let ρ' : Env := bindParams ρ ps (ws.drop cv.numParams)
    have hθp : ∀ (j : Nat) q f, ps[j]? = some q → fs[j]? = some f → sfind θ' q = some f :=
      fun j q f hq hf => lk_bind_mem ps fs θ hnd j q f hq hf
    have hθn : ∀ q, q ∉ ps → sfind θ' q = sfind θ q := fun q hq => lk_bind_notin ps fs θ hq
    have hρn : ∀ q, q ∉ ps → ρ'.find? q = ρ.find? q := fun q hq => lk_bind_notin ps _ ρ hq
    cases hfr with
    | cases hfresh hfa =>
      have hdn : cs.discr ∉ ps := fun hm => by
        have := hfresh k ps code haltf _ hm
        rw [hfind] at this; cases this
      have hwsl : ws.length = cv.numParams + cv.numFields := by
        have := VRelL.length_eq hvl
        simp only [List.length_append, hpl, hfl] at this
        exact this.symm
      have hwse : ws = List.replicate cv.numParams .erased ++ ws.drop cv.numParams := by
        have ht : ws.take cv.numParams = List.replicate cv.numParams .erased :=
          List.eq_replicate_iff.mpr ⟨by simp [hwsl],
            hpe.resolve_left (by rw [hind]; exact Bool.eq_false_iff.mp hvp)⟩
        rw [← ht, List.take_append_drop]
      have hden : ∀ w', ρ'.find? cs.discr = some w' →
          DenVal P ρ' (.const k (List.replicate cv.numParams .erased ++ ps.map .var)) w' := by
        intro w' hw'
        rw [hρn _ hdn, hfind] at hw'
        cases hw'
        have hfl' : (ws.drop cv.numParams).length = ps.length := by simp [hwsl, hpsl]
        have hdf : DenValL P ρ' (ps.map .var) (ws.drop cv.numParams) := by
          refine DenValL.of_getElem (by simp [hwsl, hpsl]) ?_
          intro i d w2 hd hw2
          rw [List.getElem?_map] at hd
          cases hq : ps[i]? with
          | none => rw [hq] at hd; cases hd
          | some q =>
            rw [hq] at hd
            cases hd
            exact .var (lk_bind_mem ps _ ρ hnd i q w2 hq hw2)
        refine DenVal.const (n := 0) (ws := ws) ?_ ?_
        · rw [hwse]
          exact DenValL.append (DenValL.replicate_erased _) hdf
        · simp [constApp, hpc, mkCtor, h0, h1, hwsl]
      have henv' : EnvVal P ((cs.discr, .const k (List.replicate cv.numParams .erased ++ ps.map .var)) :: δ) ρ' :=
        (henv.bindParams (hfresh k ps code haltf) hunb).update hden
      have hbd' : Bound ((cs.discr, .const k (List.replicate cv.numParams .erased ++ ps.map .var)) :: δ) ρ' := by
        intro x hx
        by_cases hxd : x = cs.discr
        · subst hxd; exact ⟨_, by rw [hρn _ hdn]; exact hfind⟩
        · rw [look_cons_ne hxd] at hx
          have hxp : x ∉ ps := fun hm => hx (hunb x hm)
          rw [hρn x hxp]; exact hbd x hx
      have hsr' : SubstRel σ C θ' ρ' := by
        intro q a hq
        by_cases hqp : q ∈ ps
        · obtain ⟨j, hj, hjq⟩ := List.getElem_of_mem hqp
          have hfj : j < fs.length := by rw [hfl, ← hpsl]; exact hj
          have ha : a = fs[j] := by
            rw [hθp j q fs[j] (by rw [← hjq]; simp [hj]) (by simp [hfj])] at hq
            cases hq; rfl
          subst ha
          obtain ⟨wj, hwj, hvj⟩ := VRelL.getElem? hvf (k := j) (a := fs[j]) (by simp [hfj])
          refine ⟨hres _ (by simp [List.getElem_mem]), wj, ?_, hvj⟩
          exact lk_bind_mem ps _ ρ hnd j q wj (by rw [← hjq]; simp [hj]) hwj
        · rw [hθn q hqp] at hq
          obtain ⟨hr, w', hw', hv'⟩ := hsr q a hq
          exact ⟨hr, w', by rw [hρn q hqp]; exact hw', hv'⟩
      have hrh0 : RecHyp σ C P (R.extR m cv.numParams ps) θ' := by
        refine RecHyp.ext_fieldsR hrh m cv.numParams ps hθn (hrh.fresh hsr (hfresh k ps code haltf))
          (fun y hy => ?_) (fun q b hmq _ hb => ?_)
        · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
          have hfj : j < fs.length := by rw [hfl, ← hpsl]; exact hj
          refine ⟨fs[j], hθp j _ fs[j] (by simp [hj]) (by simp [hfj]), fun q b hmq hb => ?_⟩
          subst hmq
          rw [substF_fvar_some hb] at hmv
          cases (hsr q b hb).1 with
          | mk _ hfix _ =>
            rw [← hfix _ hmv]
            exact Total.vsz_lt_mkAppN _ (List.mem_append_right _ (List.getElem_mem hfj))
        · subst hmq
          rw [substF_fvar_some hb] at hmv
          cases (hsr q b hb).1 with
          | mk _ hfix _ =>
            refine ⟨k, us', ps0, fs, (hfix _ hmv).symm, hpl, ?_⟩
            refine List.ext_getElem (by simp [hpsl, hfl]) fun j h1 h2 => ?_
            simp only [List.getElem_map]
            exact hθp j _ _ (List.getElem?_eq_getElem (by simpa using h1))
              (List.getElem?_eq_getElem (by simpa using h2))
      have hrh' : RecHyp σ C P ((R.extR m cv.numParams ps).withTy (ps.zip (t.fieldTys k))) θ' :=
        hrh0.withTy _
      have htyF : Total.TyEnv (ps.zip (t.fieldTys k)) ρ' := Total.TyEnv.fields hwt hft hnd hftl ρ
      -- the kernel side of the alternative
      have hfix : ∀ f ∈ fs, SimIota.Fixed σ C f := by
        intro f hf
        cases hres f (by simp [hf]) with
        | mk _ hfx _ => exact hfx
      have hv1 := srcEval_betaN fs
        (by rw [hfl]; exact Nat.le_trans hlam (lamArity_substF θ minor 0)) hfix v hv
      have hext : substF θ 0 minor = substF θ' 0 minor :=
        substF_ext minor 0 fun q hq => by
          have hqp : q ∉ ps := fun hm => by rw [hocc q hm] at hq; cases hq
          exact (hθn q hqp).symm
      rw [hext, ← substF_betaN minor ps fs (by rw [hpsl, hfl]) (by rw [hpsl]; exact hlam) hθp]
        at hv1
      obtain ⟨n, w', hrun, hv'⟩ := vcode_sim hwf hN (hcode k cv minor ps code hk hind hminor haltf)
        θ' ρ' henv' hbd'
        (Total.natEnv_append (Total.natEnv_natOfTy htyF) (hne.bindParams (hfresh k ps code haltf) _))
        (Total.TyEnv.append htyF (by
          simp only [RCtx.extR_ty]; exact hty.bindParams (hfresh k ps code haltf) _)) hsr' hrh'
        (KOK.ext (kfresh_ext hkf fs) (hkok.bindParams (hfresh k ps code haltf) _))
        (hfa k ps code haltf _) hv1 (Kont.ext (kfresh_ext hkf fs) hK)
      refine ⟨n + 1, w', ?_, hv'⟩
      simp only [evalCode, hfind, haltf, hpc]
      rw [evalCode_cases_bind]
      exact hrun
  | _, _, _, _, _, _, .casesTV (R := R) (δ := δ) (as := as) (m := m) (cs := cs) (t := t) rb hdef hcs hlen hnat hprop hsort
      hm hd hrt halts hcode hvp, θ, ρ, v, vf, henv, hbd, hne, hty, hsr, hrh, hkok, hfr, hev, hK => by
    rw [substF_mkAppN, substF_const] at hev
    obtain ⟨m', mv, i, fs, alt, hm', hmv, ⟨k, us', cv, ps0, hk, hind, hidx, hpl, hfl, hmvE⟩,
      halt, hv⟩ := srcEval_cases_inv hdef hcs (by rw [List.length_map]; exact hlen) hnat hsort hev
    rw [List.getElem?_map, hm] at hm'; cases hm'
    obtain ⟨w, hw, hvw⟩ := vconv_sim hwf hN hd θ ρ hne hty hsr hrh hmv
    obtain ⟨h0, h1, hpc, minor, ps, code, hminor, haltf, hpsl, hnd, hlam, hunb, hocc, hkf, hft,
      hftl⟩ := halts k cv hk hind
    subst hidx hmvE
    rw [List.getElem?_map, hminor] at halt; cases halt
    obtain ⟨ws, rfl, hvl, hpe⟩ := vrel_ctor_inv' hwf hk h0 h1 (hind ▸ hprop) hvw
    have hwt : Total.HasTy t (.ctor k ws) := hrt ρ _ hne hty hw
    have hfind := find_of_vdata hN henv hbd hd hw
    -- the fields: results, related to the run-time fields
    have hres : ∀ a ∈ ps0 ++ fs, SimIota.Res σ C a := by
      have := SimIota.res_of_eval hmv
      cases this with
      | mk _ _ hargs => exact hargs k us' cv (ps0 ++ fs) hk rfl
    have hvf : VRelL σ fs (ws.drop cv.numParams) := by
      have := VRelL.drop (as := ps0) hvl; rwa [hpl] at this
    -- the substitution and the environment of the alternative
    let θ' : List (FVarId × Expr) := (ps.zip fs).reverse ++ θ
    let ρ' : Env := bindParams ρ ps (ws.drop cv.numParams)
    have hθp : ∀ (j : Nat) q f, ps[j]? = some q → fs[j]? = some f → sfind θ' q = some f :=
      fun j q f hq hf => lk_bind_mem ps fs θ hnd j q f hq hf
    have hθn : ∀ q, q ∉ ps → sfind θ' q = sfind θ q := fun q hq => lk_bind_notin ps fs θ hq
    have hρn : ∀ q, q ∉ ps → ρ'.find? q = ρ.find? q := fun q hq => lk_bind_notin ps _ ρ hq
    cases hfr with
    | cases hfresh hfa =>
      have hdn : cs.discr ∉ ps := fun hm => by
        have := hfresh k ps code haltf _ hm
        rw [hfind] at this; cases this
      have hwsl : ws.length = cv.numParams + cv.numFields := by
        have := VRelL.length_eq hvl
        simp only [List.length_append, hpl, hfl] at this
        exact this.symm
      have hwse : ws = List.replicate cv.numParams .erased ++ ws.drop cv.numParams := by
        have ht : ws.take cv.numParams = List.replicate cv.numParams .erased :=
          List.eq_replicate_iff.mpr ⟨by simp [hwsl],
            hpe.resolve_left (by rw [hind]; exact Bool.eq_false_iff.mp hvp)⟩
        rw [← ht, List.take_append_drop]
      have hden : ∀ w', ρ'.find? cs.discr = some w' →
          DenVal P ρ' (.const k (List.replicate cv.numParams .erased ++ ps.map .var)) w' := by
        intro w' hw'
        rw [hρn _ hdn, hfind] at hw'
        cases hw'
        have hfl' : (ws.drop cv.numParams).length = ps.length := by simp [hwsl, hpsl]
        have hdf : DenValL P ρ' (ps.map .var) (ws.drop cv.numParams) := by
          refine DenValL.of_getElem (by simp [hwsl, hpsl]) ?_
          intro i d w2 hd hw2
          rw [List.getElem?_map] at hd
          cases hq : ps[i]? with
          | none => rw [hq] at hd; cases hd
          | some q =>
            rw [hq] at hd
            cases hd
            exact .var (lk_bind_mem ps _ ρ hnd i q w2 hq hw2)
        refine DenVal.const (n := 0) (ws := ws) ?_ ?_
        · rw [hwse]
          exact DenValL.append (DenValL.replicate_erased _) hdf
        · simp [constApp, hpc, mkCtor, h0, h1, hwsl]
      have henv' : EnvVal P (altDen (rb k) cs.discr
          (.const k (List.replicate cv.numParams .erased ++ ps.map .var)) δ) ρ' := by
        unfold altDen
        split
        · exact (henv.bindParams (hfresh k ps code haltf) hunb).update hden
        · exact henv.bindParams (hfresh k ps code haltf) hunb
      have hbd' : Bound (altDen (rb k) cs.discr
          (.const k (List.replicate cv.numParams .erased ++ ps.map .var)) δ) ρ' := by
        unfold altDen
        split
        swap
        · intro x hx
          have hxp : x ∉ ps := fun hm => hx (hunb x hm)
          rw [hρn x hxp]; exact hbd x hx
        intro x hx
        by_cases hxd : x = cs.discr
        · subst hxd; exact ⟨_, by rw [hρn _ hdn]; exact hfind⟩
        · rw [look_cons_ne hxd] at hx
          have hxp : x ∉ ps := fun hm => hx (hunb x hm)
          rw [hρn x hxp]; exact hbd x hx
      have hsr' : SubstRel σ C θ' ρ' := by
        intro q a hq
        by_cases hqp : q ∈ ps
        · obtain ⟨j, hj, hjq⟩ := List.getElem_of_mem hqp
          have hfj : j < fs.length := by rw [hfl, ← hpsl]; exact hj
          have ha : a = fs[j] := by
            rw [hθp j q fs[j] (by rw [← hjq]; simp [hj]) (by simp [hfj])] at hq
            cases hq; rfl
          subst ha
          obtain ⟨wj, hwj, hvj⟩ := VRelL.getElem? hvf (k := j) (a := fs[j]) (by simp [hfj])
          refine ⟨hres _ (by simp [List.getElem_mem]), wj, ?_, hvj⟩
          exact lk_bind_mem ps _ ρ hnd j q wj (by rw [← hjq]; simp [hj]) hwj
        · rw [hθn q hqp] at hq
          obtain ⟨hr, w', hw', hv'⟩ := hsr q a hq
          exact ⟨hr, w', by rw [hρn q hqp]; exact hw', hv'⟩
      have hrh0 : RecHyp σ C P (R.extR m cv.numParams ps) θ' := by
        refine RecHyp.ext_fieldsR hrh m cv.numParams ps hθn (hrh.fresh hsr (hfresh k ps code haltf))
          (fun y hy => ?_) (fun q b hmq _ hb => ?_)
        · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
          have hfj : j < fs.length := by rw [hfl, ← hpsl]; exact hj
          refine ⟨fs[j], hθp j _ fs[j] (by simp [hj]) (by simp [hfj]), fun q b hmq hb => ?_⟩
          subst hmq
          rw [substF_fvar_some hb] at hmv
          cases (hsr q b hb).1 with
          | mk _ hfix _ =>
            rw [← hfix _ hmv]
            exact Total.vsz_lt_mkAppN _ (List.mem_append_right _ (List.getElem_mem hfj))
        · subst hmq
          rw [substF_fvar_some hb] at hmv
          cases (hsr q b hb).1 with
          | mk _ hfix _ =>
            refine ⟨k, us', ps0, fs, (hfix _ hmv).symm, hpl, ?_⟩
            refine List.ext_getElem (by simp [hpsl, hfl]) fun j h1 h2 => ?_
            simp only [List.getElem_map]
            exact hθp j _ _ (List.getElem?_eq_getElem (by simpa using h1))
              (List.getElem?_eq_getElem (by simpa using h2))
      have hrh' : RecHyp σ C P ((R.extR m cv.numParams ps).withTy (ps.zip (t.fieldTys k))) θ' :=
        hrh0.withTy _
      have htyF : Total.TyEnv (ps.zip (t.fieldTys k)) ρ' := Total.TyEnv.fields hwt hft hnd hftl ρ
      -- the kernel side of the alternative
      have hfix : ∀ f ∈ fs, SimIota.Fixed σ C f := by
        intro f hf
        cases hres f (by simp [hf]) with
        | mk _ hfx _ => exact hfx
      have hv1 := srcEval_betaN fs
        (by rw [hfl]; exact Nat.le_trans hlam (lamArity_substF θ minor 0)) hfix v hv
      have hext : substF θ 0 minor = substF θ' 0 minor :=
        substF_ext minor 0 fun q hq => by
          have hqp : q ∉ ps := fun hm => by rw [hocc q hm] at hq; cases hq
          exact (hθn q hqp).symm
      rw [hext, ← substF_betaN minor ps fs (by rw [hpsl, hfl]) (by rw [hpsl]; exact hlam) hθp]
        at hv1
      obtain ⟨n, w', hrun, hv'⟩ := vcode_sim hwf hN (hcode k cv minor ps code hk hind hminor haltf)
        θ' ρ' henv' hbd'
        (Total.natEnv_append (Total.natEnv_natOfTy htyF) (hne.bindParams (hfresh k ps code haltf) _))
        (Total.TyEnv.append htyF (by
          simp only [RCtx.extR_ty]; exact hty.bindParams (hfresh k ps code haltf) _)) hsr' hrh'
        (KOK.ext (kfresh_ext hkf fs) (hkok.bindParams (hfresh k ps code haltf) _))
        (hfa k ps code haltf _) hv1 (Kont.ext (kfresh_ext hkf fs) hK)
      refine ⟨n + 1, w', ?_, hv'⟩
      simp only [evalCode, hfind, haltf, hpc]
      rw [evalCode_cases_bind]
      exact hrun
  | _, _, _, _, _, _, .natCases (N := N) (R := R) (m := m) (δ := δ) (as := as) (minor1 := minor1) (cs := cs) (code0 := code0)
      (code1 := code1) (y := y) hdef hcs hlen hnat hsort hm hd hnd h0 h1 hz hs hlam hunb hocc
      hky hc0 hc1, θ, ρ, v, vf, henv, hbd, hne, hty, hsr, hrh, hkok, hfr, hev, hK => by
    rw [substF_mkAppN, substF_const] at hev
    obtain ⟨mv, hmv, hk⟩ := natCases_kernel hN hdef hcs (by rw [List.length_map]; exact hlen)
      hnat hsort (by rw [List.getElem?_map, hm]; rfl) (by rw [List.getElem?_map, h0]; rfl)
      (by rw [List.getElem?_map, h1]; rfl) hev
    obtain ⟨w, hw, hvw⟩ := vconv_sim hwf hN hd θ ρ hne hty hsr hrh hmv
    obtain ⟨n, rfl⟩ := natDen_val hN hne hnd hw
    have hfind := find_of_vdata hN henv hbd hd hw
    cases hfr with
    | cases hfresh hfa =>
      rcases hk n hvw with ⟨rfl, hv0⟩ | ⟨k, f, rfl, hres, hvf, hsz, hv1⟩
      · have hfr0 : LetFresh ρ code0 := by
          have := hfa ``Nat.zero _ code0 hz []
          cases ‹List FVarId› <;> simpa [bindParams] using this
        have hz0 : DenVal P ρ (.const ``Nat.zero []) (.nat 0) :=
          DenVal.const (n := 0) .nil (by simp [constApp, hN.pzero, mkCtor])
        have henv0 : EnvVal P ((cs.discr, .const ``Nat.zero []) :: δ) ρ :=
          henv.update fun w hw => by rw [hfind] at hw; cases hw; exact hz0
        have hbd0 : Bound ((cs.discr, .const ``Nat.zero []) :: δ) ρ := by
          intro x hx
          by_cases hxd : x = cs.discr
          · subst hxd; exact ⟨_, hfind⟩
          · rw [look_cons_ne hxd] at hx; exact hbd x hx
        obtain ⟨n', w', hrun, hv'⟩ := vcode_sim hwf hN hc0 θ ρ henv0 hbd0 hne hty hsr hrh hkok hfr0 hv0 hK
        refine ⟨n' + 1, w', ?_, hv'⟩
        simp only [evalCode, hfind, hz]
        exact hrun
      · let θ' : List (FVarId × Expr) := ([y].zip [f]).reverse ++ θ
        let ρ' : Env := bindParams ρ [y] [.nat k]
        have hfy := hfresh ``Nat.succ [y] code1 hs
        have hθp : ∀ (j : Nat) q f', [y][j]? = some q → [f][j]? = some f' →
            sfind θ' q = some f' :=
          fun j q f' hq hf => lk_bind_mem [y] [f] θ (by simp) j q f' hq hf
        have hθn : ∀ q, q ∉ [y] → sfind θ' q = sfind θ q := fun q hq => lk_bind_notin [y] [f] θ hq
        have hρn : ∀ q, q ∉ [y] → ρ'.find? q = ρ.find? q :=
          fun q hq => lk_bind_notin [y] [Val.nat k] ρ hq
        have hρy : ρ'.find? y = some (.nat k) :=
          lk_bind_mem [y] [Val.nat k] ρ (by simp) 0 y _ rfl rfl
        have henv' : EnvVal P δ ρ' := henv.bindParams hfy (by simpa using hunb)
        have hbd' : Bound δ ρ' := by
          intro x hx
          have hxp : x ∉ [y] := by simp only [List.mem_singleton]; rintro rfl; exact hx hunb
          rw [hρn x hxp]; exact hbd x hx
        have hne' : NatEnv (y :: N) ρ' := by
          intro p hp
          rcases List.mem_cons.mp hp with rfl | hp
          · exact ⟨k, hρy⟩
          · exact (hne.bindParams hfy [.nat k]) p hp
        have hsr' : SubstRel σ C θ' ρ' := by
          intro q a hq
          by_cases hqy : q = y
          · subst hqy
            rw [hθp 0 q f rfl rfl] at hq; cases hq
            exact ⟨hres, _, hρy, hvf⟩
          · have hqp : q ∉ [y] := by simpa using hqy
            rw [hθn q hqp] at hq
            obtain ⟨hr, w', hw', hv'⟩ := hsr q a hq
            exact ⟨hr, w', by rw [hρn q hqp]; exact hw', hv'⟩
        have hrh' : RecHyp σ C P (R.ext m [y]) θ' := by
          refine RecHyp.ext_fields hrh m [y] hθn (hrh.fresh hsr hfy) (fun y' hy' => ?_)
          simp only [List.mem_singleton] at hy'; subst hy'
          refine ⟨f, hθp 0 _ f rfl rfl, fun q b hmq hb => ?_⟩
          subst hmq
          rw [substF_fvar_some hb] at hmv
          cases (hsr q b hb).1 with
          | mk _ hfix _ => rw [← hfix _ hmv]; exact hsz
        have hfixf : SimIota.Fixed σ C f := by cases hres with | mk _ hfx _ => exact hfx
        have hv2 := srcEval_betaN (M := substF θ 0 minor1) [f]
          (by simpa using Nat.le_trans hlam (lamArity_substF θ minor1 0))
          (by simpa using hfixf) v hv1
        have hext : substF θ 0 minor1 = substF θ' 0 minor1 :=
          substF_ext minor1 0 fun q hq => by
            have hqp : q ∉ [y] := by
              simp only [List.mem_singleton]; rintro rfl; rw [hocc] at hq; cases hq
            exact (hθn q hqp).symm
        rw [hext, ← substF_betaN minor1 [y] [f] rfl (by simpa using hlam) hθp] at hv2
        obtain ⟨n', w', hrun, hv'⟩ :=
          vcode_sim hwf hN hc1 θ' ρ' henv' hbd' hne' (by simp only [RCtx.ext_ty]; exact hty.bindParams hfy _) hsr' hrh'
            (KOK.ext (kfresh_ext hky [f]) (hkok.bindParams hfy [.nat k])) (hfa _ _ _ hs _) hv2
            (Kont.ext (kfresh_ext hky [f]) hK)
        refine ⟨n' + 1, w', ?_, hv'⟩
        simp only [evalCode, hfind, hs]
        exact hrun
  | _, _, _, _, _, _, .natCasesD (N := N) (R := R) (m := m) (δ := δ) (as := as) (minor1 := minor1) (cs := cs) (code0 := code0)
      (code1 := code1) (y := y) hSc hdef hcs hlen hnat hsort hm hd hnd h0 h1 hz hs hlam hunb hocc
      hky hc0 hc1, θ, ρ, v, vf, henv, hbd, hne, hty, hsr, hrh, hkok, hfr, hev, hK => by
    rw [substF_mkAppN, substF_const] at hev
    obtain ⟨mv, hmv, hk⟩ := natCases_kernel hN hdef hcs (by rw [List.length_map]; exact hlen)
      hnat hsort (by rw [List.getElem?_map, hm]; rfl) (by rw [List.getElem?_map, h0]; rfl)
      (by rw [List.getElem?_map, h1]; rfl) hev
    obtain ⟨w, hw, hvw⟩ := vconv_sim hwf hN hd θ ρ hne hty hsr hrh hmv
    obtain ⟨n, rfl⟩ := natDen_val hN hne hnd hw
    have hfind := find_of_vdata hN henv hbd hd hw
    cases hfr with
    | cases hfresh hfa =>
      rcases hk n hvw with ⟨rfl, hv0⟩ | ⟨k, f, rfl, hres, hvf, hsz, hv1⟩
      · have hfr0 : LetFresh ρ code0 := by
          have := hfa ``Nat.zero _ code0 hz []
          cases ‹List FVarId› <;> simpa [bindParams] using this
        have hz0 : DenVal P ρ (.const ``Nat.zero []) (.nat 0) :=
          DenVal.const (n := 0) .nil (by simp [constApp, hN.pzero, mkCtor])
        have henv0 : EnvVal P ((cs.discr, .const ``Nat.zero []) :: δ) ρ :=
          henv.update fun w hw => by rw [hfind] at hw; cases hw; exact hz0
        have hbd0 : Bound ((cs.discr, .const ``Nat.zero []) :: δ) ρ := by
          intro x hx
          by_cases hxd : x = cs.discr
          · subst hxd; exact ⟨_, hfind⟩
          · rw [look_cons_ne hxd] at hx; exact hbd x hx
        obtain ⟨n', w', hrun, hv'⟩ := vcode_sim hwf hN hc0 θ ρ henv0 hbd0 hne hty hsr hrh hkok hfr0 hv0 hK
        refine ⟨n' + 1, w', ?_, hv'⟩
        simp only [evalCode, hfind, hz]
        exact hrun
      · let θ' : List (FVarId × Expr) := ([y].zip [f]).reverse ++ θ
        let ρ' : Env := bindParams ρ [y] [.nat k]
        have hfy := hfresh ``Nat.succ [y] code1 hs
        have hθp : ∀ (j : Nat) q f', [y][j]? = some q → [f][j]? = some f' →
            sfind θ' q = some f' :=
          fun j q f' hq hf => lk_bind_mem [y] [f] θ (by simp) j q f' hq hf
        have hθn : ∀ q, q ∉ [y] → sfind θ' q = sfind θ q := fun q hq => lk_bind_notin [y] [f] θ hq
        have hρn : ∀ q, q ∉ [y] → ρ'.find? q = ρ.find? q :=
          fun q hq => lk_bind_notin [y] [Val.nat k] ρ hq
        have hρy : ρ'.find? y = some (.nat k) :=
          lk_bind_mem [y] [Val.nat k] ρ (by simp) 0 y _ rfl rfl
        have henv' : EnvVal P δ ρ' := henv.bindParams hfy (by simpa using hunb)
        have hbd' : Bound δ ρ' := by
          intro x hx
          have hxp : x ∉ [y] := by simp only [List.mem_singleton]; rintro rfl; exact hx hunb
          rw [hρn x hxp]; exact hbd x hx
        have hne' : NatEnv (y :: N) ρ' := by
          intro p hp
          rcases List.mem_cons.mp hp with rfl | hp
          · exact ⟨k, hρy⟩
          · exact (hne.bindParams hfy [.nat k]) p hp
        have hsr' : SubstRel σ C θ' ρ' := by
          intro q a hq
          by_cases hqy : q = y
          · subst hqy
            rw [hθp 0 q f rfl rfl] at hq; cases hq
            exact ⟨hres, _, hρy, hvf⟩
          · have hqp : q ∉ [y] := by simpa using hqy
            rw [hθn q hqp] at hq
            obtain ⟨hr, w', hw', hv'⟩ := hsr q a hq
            exact ⟨hr, w', by rw [hρn q hqp]; exact hw', hv'⟩
        have hrh' : RecHyp σ C P (R.ext m [y]) θ' := by
          refine RecHyp.ext_fields hrh m [y] hθn (hrh.fresh hsr hfy) (fun y' hy' => ?_)
          simp only [List.mem_singleton] at hy'; subst hy'
          refine ⟨f, hθp 0 _ f rfl rfl, fun q b hmq hb => ?_⟩
          subst hmq
          rw [substF_fvar_some hb] at hmv
          cases (hsr q b hb).1 with
          | mk _ hfix _ => rw [← hfix _ hmv]; exact hsz
        have hfixf : SimIota.Fixed σ C f := by cases hres with | mk _ hfx _ => exact hfx
        have hv2 := srcEval_betaN (M := substF θ 0 minor1) [f]
          (by simpa using Nat.le_trans hlam (lamArity_substF θ minor1 0))
          (by simpa using hfixf) v hv1
        have hext : substF θ 0 minor1 = substF θ' 0 minor1 :=
          substF_ext minor1 0 fun q hq => by
            have hqp : q ∉ [y] := by
              simp only [List.mem_singleton]; rintro rfl; rw [hocc] at hq; cases hq
            exact (hθn q hqp).symm
        rw [hext, ← substF_betaN minor1 [y] [f] rfl (by simpa using hlam) hθp] at hv2
        have hdne : cs.discr ∉ [y] := by
          simp only [List.mem_singleton]
          intro h; rw [h] at hfind; rw [hfy y (by simp)] at hfind; cases hfind
        have hρd : ρ'.find? cs.discr = some (.nat (k + 1)) := by rw [hρn _ hdne]; exact hfind
        obtain ⟨kk, hkk⟩ := hSc k
        have hsd : DenVal P ρ' (.const ``Nat.succ [.var y]) (.nat (k + 1)) :=
          DenVal.const (.cons (.var hρy) .nil) hkk
        have henv1 : EnvVal P ((cs.discr, .const ``Nat.succ [.var y]) :: δ) ρ' :=
          henv'.update fun w hw => by rw [hρd] at hw; cases hw; exact hsd
        have hbd1 : Bound ((cs.discr, .const ``Nat.succ [.var y]) :: δ) ρ' := by
          intro x hx
          by_cases hxd : x = cs.discr
          · subst hxd; exact ⟨_, hρd⟩
          · rw [look_cons_ne hxd] at hx; exact hbd' x hx
        obtain ⟨n', w', hrun, hv'⟩ :=
          vcode_sim hwf hN hc1 θ' ρ' henv1 hbd1 hne' (by simp only [RCtx.ext_ty]; exact hty.bindParams hfy _) hsr' hrh'
            (KOK.ext (kfresh_ext hky [f]) (hkok.bindParams hfy [.nat k])) (hfa _ _ _ hs _) hv2
            (Kont.ext (kfresh_ext hky [f]) hK)
        refine ⟨n' + 1, w', ?_, hv'⟩
        simp only [evalCode, hfind, hs]
        exact hrun
  | _, _, _, _, _, _, .natCasesK (N := N) (R := R) (m := m) (δ := δ) (as := as) (minor1 := minor1) (cs := cs) (code0 := code0)
      (code1 := code1) (y := y) hdef hcs hlen hnat hsort hm hd hNc h0 h1 hz hs hlam hunb hocc
      hky hc0 hc1, θ, ρ, v, vf, henv, hbd, hne, hty, hsr, hrh, hkok, hfr, hev, hK => by
    rw [substF_mkAppN, substF_const] at hev
    obtain ⟨mv, hmv, hnat', hk⟩ := natCases_kernel_nat hN hNc hdef hcs (by rw [List.length_map]; exact hlen)
      hnat hsort (by rw [List.getElem?_map, hm]; rfl) (by rw [List.getElem?_map, h0]; rfl)
      (by rw [List.getElem?_map, h1]; rfl) hev
    obtain ⟨w, hw, hvw⟩ := vconv_sim hwf hN hd θ ρ hne hty hsr hrh hmv
    obtain ⟨n, rfl⟩ := hnat' hvw
    have hfind := find_of_vdata hN henv hbd hd hw
    cases hfr with
    | cases hfresh hfa =>
      rcases hk n hvw with ⟨rfl, hv0⟩ | ⟨k, f, rfl, hres, hvf, hsz, hv1⟩
      · have hfr0 : LetFresh ρ code0 := by
          have := hfa ``Nat.zero _ code0 hz []
          cases ‹List FVarId› <;> simpa [bindParams] using this
        have hz0 : DenVal P ρ (.const ``Nat.zero []) (.nat 0) :=
          DenVal.const (n := 0) .nil (by simp [constApp, hN.pzero, mkCtor])
        have henv0 : EnvVal P ((cs.discr, .const ``Nat.zero []) :: δ) ρ :=
          henv.update fun w hw => by rw [hfind] at hw; cases hw; exact hz0
        have hbd0 : Bound ((cs.discr, .const ``Nat.zero []) :: δ) ρ := by
          intro x hx
          by_cases hxd : x = cs.discr
          · subst hxd; exact ⟨_, hfind⟩
          · rw [look_cons_ne hxd] at hx; exact hbd x hx
        obtain ⟨n', w', hrun, hv'⟩ := vcode_sim hwf hN hc0 θ ρ henv0 hbd0 hne hty hsr hrh hkok hfr0 hv0 hK
        refine ⟨n' + 1, w', ?_, hv'⟩
        simp only [evalCode, hfind, hz]
        exact hrun
      · let θ' : List (FVarId × Expr) := ([y].zip [f]).reverse ++ θ
        let ρ' : Env := bindParams ρ [y] [.nat k]
        have hfy := hfresh ``Nat.succ [y] code1 hs
        have hθp : ∀ (j : Nat) q f', [y][j]? = some q → [f][j]? = some f' →
            sfind θ' q = some f' :=
          fun j q f' hq hf => lk_bind_mem [y] [f] θ (by simp) j q f' hq hf
        have hθn : ∀ q, q ∉ [y] → sfind θ' q = sfind θ q := fun q hq => lk_bind_notin [y] [f] θ hq
        have hρn : ∀ q, q ∉ [y] → ρ'.find? q = ρ.find? q :=
          fun q hq => lk_bind_notin [y] [Val.nat k] ρ hq
        have hρy : ρ'.find? y = some (.nat k) :=
          lk_bind_mem [y] [Val.nat k] ρ (by simp) 0 y _ rfl rfl
        have henv' : EnvVal P δ ρ' := henv.bindParams hfy (by simpa using hunb)
        have hbd' : Bound δ ρ' := by
          intro x hx
          have hxp : x ∉ [y] := by simp only [List.mem_singleton]; rintro rfl; exact hx hunb
          rw [hρn x hxp]; exact hbd x hx
        have hne' : NatEnv (y :: N) ρ' := by
          intro p hp
          rcases List.mem_cons.mp hp with rfl | hp
          · exact ⟨k, hρy⟩
          · exact (hne.bindParams hfy [.nat k]) p hp
        have hsr' : SubstRel σ C θ' ρ' := by
          intro q a hq
          by_cases hqy : q = y
          · subst hqy
            rw [hθp 0 q f rfl rfl] at hq; cases hq
            exact ⟨hres, _, hρy, hvf⟩
          · have hqp : q ∉ [y] := by simpa using hqy
            rw [hθn q hqp] at hq
            obtain ⟨hr, w', hw', hv'⟩ := hsr q a hq
            exact ⟨hr, w', by rw [hρn q hqp]; exact hw', hv'⟩
        have hrh' : RecHyp σ C P (R.ext m [y]) θ' := by
          refine RecHyp.ext_fields hrh m [y] hθn (hrh.fresh hsr hfy) (fun y' hy' => ?_)
          simp only [List.mem_singleton] at hy'; subst hy'
          refine ⟨f, hθp 0 _ f rfl rfl, fun q b hmq hb => ?_⟩
          subst hmq
          rw [substF_fvar_some hb] at hmv
          cases (hsr q b hb).1 with
          | mk _ hfix _ => rw [← hfix _ hmv]; exact hsz
        have hfixf : SimIota.Fixed σ C f := by cases hres with | mk _ hfx _ => exact hfx
        have hv2 := srcEval_betaN (M := substF θ 0 minor1) [f]
          (by simpa using Nat.le_trans hlam (lamArity_substF θ minor1 0))
          (by simpa using hfixf) v hv1
        have hext : substF θ 0 minor1 = substF θ' 0 minor1 :=
          substF_ext minor1 0 fun q hq => by
            have hqp : q ∉ [y] := by
              simp only [List.mem_singleton]; rintro rfl; rw [hocc] at hq; cases hq
            exact (hθn q hqp).symm
        rw [hext, ← substF_betaN minor1 [y] [f] rfl (by simpa using hlam) hθp] at hv2
        obtain ⟨n', w', hrun, hv'⟩ :=
          vcode_sim hwf hN hc1 θ' ρ' henv' hbd' hne' (by simp only [RCtx.ext_ty]; exact hty.bindParams hfy _) hsr' hrh'
            (KOK.ext (kfresh_ext hky [f]) (hkok.bindParams hfy [.nat k])) (hfa _ _ _ hs _) hv2
            (Kont.ext (kfresh_ext hky [f]) hK)
        refine ⟨n' + 1, w', ?_, hv'⟩
        simp only [evalCode, hfind, hs]
        exact hrun
  | _, _, _, _, _, _, .natCasesDK (N := N) (R := R) (m := m) (δ := δ) (as := as) (minor1 := minor1) (cs := cs) (code0 := code0)
      (code1 := code1) (y := y) hSc hdef hcs hlen hnat hsort hm hd hNc h0 h1 hz hs hlam hunb hocc
      hky hc0 hc1, θ, ρ, v, vf, henv, hbd, hne, hty, hsr, hrh, hkok, hfr, hev, hK => by
    rw [substF_mkAppN, substF_const] at hev
    obtain ⟨mv, hmv, hnat', hk⟩ := natCases_kernel_nat hN hNc hdef hcs (by rw [List.length_map]; exact hlen)
      hnat hsort (by rw [List.getElem?_map, hm]; rfl) (by rw [List.getElem?_map, h0]; rfl)
      (by rw [List.getElem?_map, h1]; rfl) hev
    obtain ⟨w, hw, hvw⟩ := vconv_sim hwf hN hd θ ρ hne hty hsr hrh hmv
    obtain ⟨n, rfl⟩ := hnat' hvw
    have hfind := find_of_vdata hN henv hbd hd hw
    cases hfr with
    | cases hfresh hfa =>
      rcases hk n hvw with ⟨rfl, hv0⟩ | ⟨k, f, rfl, hres, hvf, hsz, hv1⟩
      · have hfr0 : LetFresh ρ code0 := by
          have := hfa ``Nat.zero _ code0 hz []
          cases ‹List FVarId› <;> simpa [bindParams] using this
        have hz0 : DenVal P ρ (.const ``Nat.zero []) (.nat 0) :=
          DenVal.const (n := 0) .nil (by simp [constApp, hN.pzero, mkCtor])
        have henv0 : EnvVal P ((cs.discr, .const ``Nat.zero []) :: δ) ρ :=
          henv.update fun w hw => by rw [hfind] at hw; cases hw; exact hz0
        have hbd0 : Bound ((cs.discr, .const ``Nat.zero []) :: δ) ρ := by
          intro x hx
          by_cases hxd : x = cs.discr
          · subst hxd; exact ⟨_, hfind⟩
          · rw [look_cons_ne hxd] at hx; exact hbd x hx
        obtain ⟨n', w', hrun, hv'⟩ := vcode_sim hwf hN hc0 θ ρ henv0 hbd0 hne hty hsr hrh hkok hfr0 hv0 hK
        refine ⟨n' + 1, w', ?_, hv'⟩
        simp only [evalCode, hfind, hz]
        exact hrun
      · let θ' : List (FVarId × Expr) := ([y].zip [f]).reverse ++ θ
        let ρ' : Env := bindParams ρ [y] [.nat k]
        have hfy := hfresh ``Nat.succ [y] code1 hs
        have hθp : ∀ (j : Nat) q f', [y][j]? = some q → [f][j]? = some f' →
            sfind θ' q = some f' :=
          fun j q f' hq hf => lk_bind_mem [y] [f] θ (by simp) j q f' hq hf
        have hθn : ∀ q, q ∉ [y] → sfind θ' q = sfind θ q := fun q hq => lk_bind_notin [y] [f] θ hq
        have hρn : ∀ q, q ∉ [y] → ρ'.find? q = ρ.find? q :=
          fun q hq => lk_bind_notin [y] [Val.nat k] ρ hq
        have hρy : ρ'.find? y = some (.nat k) :=
          lk_bind_mem [y] [Val.nat k] ρ (by simp) 0 y _ rfl rfl
        have henv' : EnvVal P δ ρ' := henv.bindParams hfy (by simpa using hunb)
        have hbd' : Bound δ ρ' := by
          intro x hx
          have hxp : x ∉ [y] := by simp only [List.mem_singleton]; rintro rfl; exact hx hunb
          rw [hρn x hxp]; exact hbd x hx
        have hne' : NatEnv (y :: N) ρ' := by
          intro p hp
          rcases List.mem_cons.mp hp with rfl | hp
          · exact ⟨k, hρy⟩
          · exact (hne.bindParams hfy [.nat k]) p hp
        have hsr' : SubstRel σ C θ' ρ' := by
          intro q a hq
          by_cases hqy : q = y
          · subst hqy
            rw [hθp 0 q f rfl rfl] at hq; cases hq
            exact ⟨hres, _, hρy, hvf⟩
          · have hqp : q ∉ [y] := by simpa using hqy
            rw [hθn q hqp] at hq
            obtain ⟨hr, w', hw', hv'⟩ := hsr q a hq
            exact ⟨hr, w', by rw [hρn q hqp]; exact hw', hv'⟩
        have hrh' : RecHyp σ C P (R.ext m [y]) θ' := by
          refine RecHyp.ext_fields hrh m [y] hθn (hrh.fresh hsr hfy) (fun y' hy' => ?_)
          simp only [List.mem_singleton] at hy'; subst hy'
          refine ⟨f, hθp 0 _ f rfl rfl, fun q b hmq hb => ?_⟩
          subst hmq
          rw [substF_fvar_some hb] at hmv
          cases (hsr q b hb).1 with
          | mk _ hfix _ => rw [← hfix _ hmv]; exact hsz
        have hfixf : SimIota.Fixed σ C f := by cases hres with | mk _ hfx _ => exact hfx
        have hv2 := srcEval_betaN (M := substF θ 0 minor1) [f]
          (by simpa using Nat.le_trans hlam (lamArity_substF θ minor1 0))
          (by simpa using hfixf) v hv1
        have hext : substF θ 0 minor1 = substF θ' 0 minor1 :=
          substF_ext minor1 0 fun q hq => by
            have hqp : q ∉ [y] := by
              simp only [List.mem_singleton]; rintro rfl; rw [hocc] at hq; cases hq
            exact (hθn q hqp).symm
        rw [hext, ← substF_betaN minor1 [y] [f] rfl (by simpa using hlam) hθp] at hv2
        have hdne : cs.discr ∉ [y] := by
          simp only [List.mem_singleton]
          intro h; rw [h] at hfind; rw [hfy y (by simp)] at hfind; cases hfind
        have hρd : ρ'.find? cs.discr = some (.nat (k + 1)) := by rw [hρn _ hdne]; exact hfind
        obtain ⟨kk, hkk⟩ := hSc k
        have hsd : DenVal P ρ' (.const ``Nat.succ [.var y]) (.nat (k + 1)) :=
          DenVal.const (.cons (.var hρy) .nil) hkk
        have henv1 : EnvVal P ((cs.discr, .const ``Nat.succ [.var y]) :: δ) ρ' :=
          henv'.update fun w hw => by rw [hρd] at hw; cases hw; exact hsd
        have hbd1 : Bound ((cs.discr, .const ``Nat.succ [.var y]) :: δ) ρ' := by
          intro x hx
          by_cases hxd : x = cs.discr
          · subst hxd; exact ⟨_, hρd⟩
          · rw [look_cons_ne hxd] at hx; exact hbd' x hx
        obtain ⟨n', w', hrun, hv'⟩ :=
          vcode_sim hwf hN hc1 θ' ρ' henv1 hbd1 hne' (by simp only [RCtx.ext_ty]; exact hty.bindParams hfy _) hsr' hrh'
            (KOK.ext (kfresh_ext hky [f]) (hkok.bindParams hfy [.nat k])) (hfa _ _ _ hs _) hv2
            (Kont.ext (kfresh_ext hky [f]) hK)
        refine ⟨n' + 1, w', ?_, hv'⟩
        simp only [evalCode, hfind, hs]
        exact hrun
  | _, _, κ, δ, _, _, .jp (d := d) (b := b) (s := s) (y := y) hps hunb hocc hky hbody hkc,
      θ, ρ, v, vf, henv, hbd, hne, hty, hsr, hrh, hkok, hfr, hev, hK => by
    obtain ⟨s', hs', hb'⟩ := srcEval_app_lam_inv hev
    cases hfr with
    | jp hj hfp hfb hfk =>
      rw [hps] at hfp hfb
      have hyρ : ∀ q ∈ [y], ρ.find? q = none := hfp
      -- the closure of the join point computes the continuation
      have hjok : ∀ s0 w ve v0, SimIota.Res σ C s0 → VRel σ s0 w →
          SrcEval σ C ((substF θ 1 b).instantiate1' s0) ve → Kont σ C θ κ ve v0 →
          ∃ n w', evalCode P n (bindParams ρ [y] [w]) d.value = .ok w' ∧ VRel σ v0 w' := by
        intro s0 w ve v0 hres hvw hbe hK0
        let θ' : List (FVarId × Expr) := ([y].zip [s0]).reverse ++ θ
        let ρ' : Env := bindParams ρ [y] [w]
        have hθy : sfind θ' y = some s0 := lk_bind_mem [y] [s0] θ (by simp) 0 y s0 rfl rfl
        have hθn : ∀ q, q ∉ [y] → sfind θ' q = sfind θ q :=
          fun q hq => lk_bind_notin [y] [s0] θ hq
        have hρn : ∀ q, q ∉ [y] → ρ'.find? q = ρ.find? q :=
          fun q hq => lk_bind_notin [y] [w] ρ hq
        have hρy : ρ'.find? y = some w := lk_bind_mem [y] [w] ρ (by simp) 0 y w rfl rfl
        have henv' : EnvVal P δ ρ' := henv.bindParams hyρ (by simpa using hunb)
        have hbd' : Bound δ ρ' := by
          intro x hx
          have hxp : x ∉ [y] := by simp only [List.mem_singleton]; rintro rfl; exact hx hunb
          rw [hρn x hxp]; exact hbd x hx
        have hsr' : SubstRel σ C θ' ρ' := by
          intro q a hq
          by_cases hqy : q = y
          · subst hqy; rw [hθy] at hq; cases hq; exact ⟨hres, _, hρy, hvw⟩
          · have hqp : q ∉ [y] := by simpa using hqy
            rw [hθn q hqp] at hq
            obtain ⟨hr, w', hw', hv'⟩ := hsr q a hq
            exact ⟨hr, w', by rw [hρn q hqp]; exact hw', hv'⟩
        have hext : substF θ 1 b = substF θ' 1 b :=
          substF_ext b 1 fun q hq => by
            have hqp : q ∉ [y] := by
              simp only [List.mem_singleton]; rintro rfl; rw [hocc] at hq; cases hq
            exact (hθn q hqp).symm
        have hbe' : SrcEval σ C (substF θ' 0 (b.instantiate1' (.fvar y))) ve := by
          rw [substF_inst_fvar hθy b 0, Nat.zero_add, ← hext]; exact hbe
        exact vcode_sim hwf hN hbody θ' ρ' henv' hbd' (hne.bindParams hyρ [w]) (hty.bindParams hyρ [w]) hsr'
          (RecHyp.ext (fun s hs q hq => hθn q (hrh.fresh hsr hyρ s hs q hq)) hrh)
          (KOK.ext (kfresh_ext hky [s0]) (hkok.bindParams hyρ [w])) (hfb [w]) hbe'
          (Kont.ext (kfresh_ext hky [s0]) hK0)
      let ρ1 : Env := (d.fvarId, .clo ρ (funParams d) d.value) :: ρ
      have hkok1 : KOK σ C P θ ρ1 ((d.fvarId, b) :: κ) := by
        refine ⟨⟨ρ, y, d.value, ?_, hjok⟩, hkok.cons hj _⟩
        simp only [ρ1, Env.find?_cons_eq, hps]
      have hdv : DenVal P ρ (.clo [y] d.value δ) (.clo ρ (funParams d) d.value) := by
        rw [hps]; exact .clo henv
      obtain ⟨n, w, hrun, hvr⟩ := vcode_sim hwf hN hkc θ ρ1 (henv.cons hj hdv) (hbd.cons _ _ _)
        (hne.cons hj _) (hty.cons hj _) (hsr.cons hj _) hrh hkok1 (hfk _) hs' ⟨v, hb', hK⟩
      refine ⟨n + 1, w, ?_, hvr⟩
      simp only [evalCode]
      exact hrun
  | _, _, _, _, _, _, .jmp (x := x) hd, θ, ρ, v, vf, henv, hbd, hne, hty, hsr, hrh, hkok, _, hev, hK => by
    obtain ⟨w, hw, hvw⟩ := vconv_sim hwf hN hd θ ρ hne hty hsr hrh hev
    have hfx := find_of_vdata hN henv hbd hd hw
    obtain ⟨⟨ρd, y, body, hj, hrun⟩, -⟩ := hkok
    obtain ⟨ve', hb, hK'⟩ := hK
    obtain ⟨n, w', hr, hv'⟩ := hrun v w ve' vf (SimIota.res_of_eval hev) hvw hb hK'
    refine ⟨n + 1, w', ?_, hv'⟩
    simp [evalCode, argVals, argVal, hfx, hj]
    exact hr
  | _, _, _, _, _, _, .conv hc hcode, θ, ρ, v, vf, henv, hbd, hne, hty, hsr, hrh, hkok, hfr, hev, hK =>
    vcode_sim hwf hN hcode θ ρ henv hbd hne hty hsr hrh hkok hfr (hc θ hsr.res v hev) hK
  | _, _, _, _, _, _, .noVal hn, θ, _, v, _, _, _, _, _, hsr, _, _, _, hev, _ =>
    (hn θ hsr.res v hev).elim
  | _, _, _, _, _, _, .alias (d := d) (a := a) hva hd' hex hkc, θ, ρ, v, vf, henv, hbd, hne, hty,
      hsr, hrh, hkok, hfr, hev, hK => by
    obtain ⟨v', hev'⟩ := hex θ ρ v hsr hev
    obtain ⟨w1, hw1, -⟩ := vconv_sim hwf hN hd' θ ρ hne hty hsr hrh hev'
    have hfa : ρ.find? a = some w1 := find_of_vdata hN henv hbd hd' hw1
    cases hfr with
    | let_ hx hfr' =>
      obtain ⟨n, w, hrun, hv⟩ := vcode_sim hwf hN hkc θ _ (henv.cons hx hw1)
        (hbd.cons _ _ _) (hne.cons hx w1) (hty.cons hx w1) (hsr.cons hx w1) hrh (hkok.cons hx w1)
        (hfr' w1) hev hK
      have hlet : evalLet P (n + 2) ρ d.value = .ok w1 := by
        rw [hva]
        simp only [evalLet]
        show Res.bind (argVals ρ #[]) (fun vs => match ρ.find? a with
          | some v => applyVal P (n + 1) v vs
          | none => .stuck) = .ok w1
        have : argVals ρ #[] = .ok [] := rfl
        rw [this]
        show (match ρ.find? a with
          | some v => applyVal P (n + 1) v []
          | none => .stuck) = .ok w1
        rw [hfa]
        rfl
      refine ⟨n + 3, w, ?_, hv⟩
      simp only [evalCode]
      rw [hlet]
      exact evalCode_mono hrun (by omega)
  | _, _, _, _, _, _, .inl hfr' hrun' hc', θ, ρ, v, vf, henv, hbd, hne, hty, hsr, hrh, hkok, hfr,
      hev, hK => by
    obtain ⟨n, w, hrun, hv⟩ := vcode_sim hwf hN hc' θ ρ henv hbd hne hty hsr hrh hkok (hfr' ρ hfr)
      hev hK
    obtain ⟨n', hn'⟩ := hrun' ρ n w hrun
    exact ⟨n', w, hn', hv⟩
  | _, _, _, _, _, _, .sem hs, θ, ρ, v, vf, henv, hbd, hne, hty, hsr, hrh, hkok, hfr, hev, hK =>
    hs θ ρ v vf henv hbd hne hty hsr hrh hkok hfr hev hK
end

/-- **The declaration level with variables.** A parameterless declaration of `P` whose code is
`VCode` for the δ-unfolding of the constant runs to a value related to the kernel's value. -/
theorem vdecl_sim {P : Prog} (hwf : CtorsWF σ) (hN : NatOK σ P) {f : Name} {d : Decl .pure}
    {body : Code .pure} {ci : ConstantInfo} {e : Expr} (hd : P.decl? f = some d)
    (hp : d.params.isEmpty = true) (hb : d.value = .code body) (hu : σ.unfold? f = some (ci, e))
    (hc : VCode σ C P [] RCtx.none [] [] (Pure.instLevels ci.levelParams [] e) body)
    (hfr : LetFresh [] body)
    {v : Expr} (hev : SrcEval σ C (.const f []) v) :
    ∃ fuel w, evalDecl P fuel f = .ok w ∧ VRel σ v w := by
  have henv : EnvVal P [] [] := .mk fun x w h => by simp [Env.find?] at h
  have hbd : Bound [] [] := fun x hx => absurd rfl hx
  have hsr : SubstRel σ C [] [] := fun p a h => by simp [sfind] at h
  have hev' := srcEval_delta_inv hu hev
  rw [← substF_nil (Pure.instLevels ci.levelParams [] e) 0] at hev'
  obtain ⟨n, w, hrun, hv⟩ := vcode_sim hwf hN hc [] [] henv hbd (NatEnv.nil []) (Total.TyEnv.nil []) hsr trivial trivial hfr hev' rfl
  refine ⟨n, w, ?_, hv⟩
  simp only [evalDecl, hd, hb, hp, ite_true]; exact hrun

/-! ## `@[csimp]` -/

/-- Every value of an application of `c` is a value of the same application of its `@[csimp]`
replacement `c'`. That this follows from the `@[csimp]` theorem `@c = @c'` needs Metalean's
soundness of `SrcEval` and is not proved here; it is a hypothesis. -/
def CsimpEval (σ : EvalEnv) (C : Expr → Expr → Prop) (c c' : Name) : Prop :=
  ∀ (us : List Level) (as : List Expr) (v : Expr),
    SrcEval σ C (mkAppN (.const c us) as.toArray) v →
      SrcEval σ C (mkAppN (.const c' us) as.toArray) v

theorem csimp_conv {c c' : Name} (h : CsimpEval σ C c c') (us : List Level) (es : List Expr) :
    ∀ θ, ResSubst σ C θ → ∀ v, SrcEval σ C (substF θ 0 (mkAppN (.const c us) es.toArray)) v →
      SrcEval σ C (substF θ 0 (mkAppN (.const c' us) es.toArray)) v := by
  intro θ _ v hv
  rw [substF_mkAppN, substF_const] at hv ⊢
  exact h us _ v hv

/-- The `@[csimp]` rule: the code's call of the replacement `c'` implements the kernel's
application of `c`. -/
theorem VConv.csimp {P : Prog} {c c' : Name} (h : CsimpEval σ C c c') {d : Den}
    {us : List Level} {es : List Expr} (hd : VConv σ C P N R d (mkAppN (.const c' us) es.toArray)) :
    VConv σ C P N R d (mkAppN (.const c us) es.toArray) :=
  .conv (csimp_conv h us es) hd

end LcnfProof.Keq
