import LcnfProof.Keq.Impl
import LcnfProof.Clock
import LcnfProof.Sim.Simulation

/-!
# Denotations at run time

`Impl` reads LCNF code through denotations (`Den`): what a variable stands for, in LCNF's
vocabulary. For the simulation, a denotation must be related to the value the variable has at run
time. `DenVal P ρ d w`: under the run-time environment `ρ`, the denotation `d` evaluates to `w` in
the semantics of `P` (`LcnfProof/Semantics.lean`); `EnvVal P δ ρ`: every variable of `ρ` has a
value denoted by its denotation in `δ`.

Proved here: the ANF steps of the simulation. A `let` value that the semantics evaluates is
denoted by `letDen` (`evalLet_denVal`), the arguments of a call by `argDen` (`argVals_denVal`), and
the result of `return x` by `look δ x` (`return_denVal`). The rest of the comparison relates `DenVal` to the
source evaluation through `KConv` (see the report).
-/

open Lean Lean.Compiler.LCNF

namespace LcnfProof.Keq

open LcnfProof (Res.bind_ok Res.ofOption_ok)

/-- The `const` case of `evalLet` on the values of the arguments. -/
def constApp (P : Prog) (n : Nat) (c : Name) (vs : List Val) : Res Val :=
  match P.ctor? c with
  | some (np, nf) => if vs.length == np + nf then mkCtor c vs else .stuck
  | none =>
    match P.decl? c with
    | some d =>
      match d.value with
      | .code body =>
        if d.params.isEmpty then (evalCode P n [] body).bind fun v => applyVal P n v vs
        else applyVal P n (.fn c []) vs
      | .extern _ => .stuck
    | none => applyVal P n (.fn c []) vs

theorem evalLet_const (P : Prog) (n : Nat) (ρ : Env) (c : Name) (us : List Level)
    (args : Array (Arg .pure)) (h : Purity.pure = .pure) :
    evalLet P (n + 1) ρ (.const c us args h) = (argVals ρ args).bind (constApp P n c) := by
  simp only [evalLet, constApp]
  rfl

mutual
/-- Under `ρ`, the denotation evaluates to the value. -/
inductive DenVal (P : Prog) : Env → Den → Val → Prop
  | erased {ρ} : DenVal P ρ .erased .erased
  | var {ρ x w} : ρ.find? x = some w → DenVal P ρ (.var x) w
  | nat {ρ} (n : Nat) : DenVal P ρ (.lit (.nat n)) (.nat n)
  | str {ρ} (s : String) : DenVal P ρ (.lit (.str s)) (.str s)
  | const {ρ c ds ws w n} : DenValL P ρ ds ws → constApp P n c ws = .ok w →
      DenVal P ρ (.const c ds) w
  | proj {ρ S i d c args np nf w} : DenVal P ρ d (.ctor c args) → P.ctor? c = some (np, nf) →
      args[np + i]? = some w → DenVal P ρ (.proj S i d) w
  | app {ρ f ds fv ws w n} : DenVal P ρ f fv → DenValL P ρ ds ws → applyVal P n fv ws = .ok w →
      DenVal P ρ (.app f ds) w
  | clo {ρ ps body δ ρ'} : EnvVal P δ ρ' → DenVal P ρ (.clo ps body δ) (.clo ρ' ps body)
  | eitherL {ρ d d' w} : DenVal P ρ d w → DenVal P ρ (.either d d') w
  | eitherR {ρ d d' w} : DenVal P ρ d' w → DenVal P ρ (.either d d') w
/-- Argument by argument. -/
inductive DenValL (P : Prog) : Env → List Den → List Val → Prop
  | nil {ρ} : DenValL P ρ [] []
  | cons {ρ d w ds ws} : DenVal P ρ d w → DenValL P ρ ds ws → DenValL P ρ (d :: ds) (w :: ws)
/-- Every variable of `ρ` has a value that its denotation in `δ` denotes. -/
inductive EnvVal (P : Prog) : DEnv → Env → Prop
  | mk {δ ρ} : (∀ x w, ρ.find? x = some w → DenVal P ρ (look δ x) w) → EnvVal P δ ρ
end

theorem EnvVal.look {P : Prog} {δ : DEnv} {ρ : Env} (h : EnvVal P δ ρ) {x : FVarId} {w : Val}
    (hx : ρ.find? x = some w) : DenVal P ρ (Keq.look δ x) w := by
  cases h with
  | mk h => exact h x w hx

/-- The result of `return x`. -/
theorem return_denVal {P : Prog} {δ : DEnv} {ρ : Env} (h : EnvVal P δ ρ) {n : Nat} {x : FVarId}
    {w : Val} (he : evalCode P (n + 1) ρ (.return x) = .ok w) : DenVal P ρ (look δ x) w := by
  simp only [evalCode] at he
  cases hx : ρ.find? x with
  | none => rw [hx] at he; cases he
  | some v => rw [hx] at he; cases he; exact h.look hx

theorem argVal_denVal {P : Prog} {δ : DEnv} {ρ : Env} (h : EnvVal P δ ρ) :
    ∀ {a : Arg .pure} {w : Val}, argVal ρ a = .ok w → DenVal P ρ (argDen δ a) w
  | .fvar x, w, ha => by
    simp only [argVal] at ha
    cases hx : ρ.find? x with
    | none => rw [hx] at ha; cases ha
    | some v => rw [hx] at ha; cases ha; exact h.look hx
  | .erased, w, ha => by simp only [argVal] at ha; cases ha; exact .erased
  | .type _ _, w, ha => by simp only [argVal] at ha; cases ha; exact .erased

theorem mapM_argVal_denVal {P : Prog} {δ : DEnv} {ρ : Env} (h : EnvVal P δ ρ) :
    ∀ {as : List (Arg .pure)} {ws : List Val}, as.mapM (argVal ρ) = .ok ws →
      DenValL P ρ (as.map (argDen δ)) ws
  | [], ws, ha => by
    simp only [List.mapM_nil] at ha
    cases ha
    exact .nil
  | a :: as, ws, ha => by
    rw [List.mapM_cons] at ha
    obtain ⟨w, hw, ha⟩ := Res.bind_ok ha
    obtain ⟨ws', hws, ha⟩ := Res.bind_ok ha
    cases ha
    exact .cons (argVal_denVal h hw) (mapM_argVal_denVal h hws)

/-- The arguments of a call. -/
theorem argVals_denVal {P : Prog} {δ : DEnv} {ρ : Env} (h : EnvVal P δ ρ)
    {args : Array (Arg .pure)} {ws : List Val} (ha : argVals ρ args = .ok ws) :
    DenValL P ρ (args.toList.map (argDen δ)) ws :=
  mapM_argVal_denVal h ha

theorem applyVal_nil {P : Prog} {n : Nat} {v w : Val} (h : applyVal P n v [] = .ok w) : w = v := by
  cases n with
  | zero => simp [applyVal] at h
  | succ n => simp only [applyVal] at h; cases h; rfl

/-- **The `let` step.** A `let` value that the semantics evaluates is denoted by `letDen`. -/
theorem evalLet_denVal {P : Prog} {δ : DEnv} {ρ : Env} (h : EnvVal P δ ρ) :
    ∀ {n : Nat} {v : LetValue .pure} {w : Val}, evalLet P n ρ v = .ok w →
      DenVal P ρ (letDen δ v) w
  | 0, v, w, he => by simp [evalLet] at he
  | n + 1, .lit (.nat k), w, he => by simp only [evalLet] at he; cases he; exact .nat k
  | n + 1, .lit (.str s), w, he => by simp only [evalLet] at he; cases he; exact .str s
  | n + 1, .erased, w, he => by simp only [evalLet] at he; cases he; exact .erased
  | n + 1, .proj S i x _, w, he => by
    simp only [evalLet] at he
    cases hx : ρ.find? x with
    | none => rw [hx] at he; cases he
    | some v =>
      rw [hx] at he
      cases v with
      | ctor c args =>
        simp only at he
        cases hc : P.ctor? c with
        | none => rw [hc] at he; cases he
        | some t =>
          obtain ⟨np, nf⟩ := t
          simp only [hc] at he
          exact .proj (h.look hx) hc (Res.ofOption_ok he)
      | _ => cases he
  | n + 1, .const c us args hp, w, he => by
    rw [evalLet_const] at he
    obtain ⟨ws, hv, he⟩ := Res.bind_ok he
    exact .const (argVals_denVal h hv) he
  | n + 1, .fvar f args, w, he => by
    simp only [evalLet] at he
    obtain ⟨ws, hv, he⟩ := Res.bind_ok he
    · cases hf : ρ.find? f with
      | none => simp only [hf] at he; cases he
      | some fv =>
        simp only [hf] at he
        have hd := argVals_denVal h hv
        simp only [letDen]
        cases hws : args.toList.map (argDen δ) with
        | nil =>
          rw [hws] at hd
          cases hd
          rw [applyVal_nil he]
          exact h.look hf
        | cons d ds =>
          rw [hws] at hd
          exact .app (h.look hf) hd he
  | n + 1, .ctor .., _, he | n + 1, .oproj .., _, he | n + 1, .uproj .., _, he
  | n + 1, .sproj .., _, he | n + 1, .fap .., _, he | n + 1, .pap .., _, he
  | n + 1, .reset .., _, he | n + 1, .reuse .., _, he | n + 1, .box .., _, he
  | n + 1, .unbox .., _, he | n + 1, .lit (.uint8 _), _, he | n + 1, .lit (.uint16 _), _, he
  | n + 1, .lit (.uint32 _), _, he | n + 1, .lit (.uint64 _), _, he
  | n + 1, .lit (.usize _), _, he => by simp [evalLet] at he

/-! ## The environment invariant under `let` -/

theorem Env.find?_cons_ne {ρ : Env} {x y : FVarId} {w : Val} (h : y ≠ x) :
    Env.find? ((x, w) :: ρ) y = Env.find? ρ y := by
  have : (x == y) = false := by
    cases hb : x == y
    · rfl
    · exact absurd (eq_of_beq hb).symm h
  simp only [Env.find?, List.find?_cons, this]

theorem Env.find?_cons_eq {ρ : Env} {x : FVarId} {w : Val} :
    Env.find? ((x, w) :: ρ) x = some w := by
  simp [Env.find?]

theorem look_cons_ne {δ : DEnv} {x y : FVarId} {d : Den} (h : y ≠ x) :
    look ((x, d) :: δ) y = look δ y := by
  have : (x == y) = false := by
    cases hb : x == y
    · rfl
    · exact absurd (eq_of_beq hb).symm h
  simp only [look, List.find?_cons, this]

theorem look_cons_eq {δ : DEnv} {x : FVarId} {d : Den} : look ((x, d) :: δ) x = d := by
  simp [look]

mutual
/-- Weakening: a denotation keeps its value when a fresh variable is bound. -/
theorem DenVal.weaken {P : Prog} {ρ : Env} {x : FVarId} {w' : Val} (hx : Env.find? ρ x = none) :
    ∀ {d : Den} {w : Val}, DenVal P ρ d w → DenVal P ((x, w') :: ρ) d w
  | _, _, .erased => .erased
  | _, _, @DenVal.var _ _ y w hy => by
    refine .var ?_
    have hne : y ≠ x := by
      intro e; subst e; rw [hx] at hy; cases hy
    rw [Env.find?_cons_ne hne, hy]
  | _, _, .nat n => .nat n
  | _, _, .str s => .str s
  | _, _, .const hl hc => .const (DenValL.weaken hx hl) hc
  | _, _, .proj hd hc ha => .proj (DenVal.weaken hx hd) hc ha
  | _, _, .app hf hl ha => .app (DenVal.weaken hx hf) (DenValL.weaken hx hl) ha
  | _, _, .clo he => .clo he
  | _, _, .eitherL h => .eitherL (DenVal.weaken hx h)
  | _, _, .eitherR h => .eitherR (DenVal.weaken hx h)
theorem DenValL.weaken {P : Prog} {ρ : Env} {x : FVarId} {w' : Val} (hx : Env.find? ρ x = none) :
    ∀ {ds : List Den} {ws : List Val}, DenValL P ρ ds ws → DenValL P ((x, w') :: ρ) ds ws
  | _, _, .nil => .nil
  | _, _, .cons h hs => .cons (DenVal.weaken hx h) (DenValL.weaken hx hs)
end

/-- **The `let` step of the invariant.** Binding a fresh variable to a value that its
denotation denotes preserves `EnvVal`. -/
theorem EnvVal.cons {P : Prog} {δ : DEnv} {ρ : Env} (h : EnvVal P δ ρ) {x : FVarId} {d : Den}
    {w : Val} (hx : Env.find? ρ x = none) (hd : DenVal P ρ d w) :
    EnvVal P ((x, d) :: δ) ((x, w) :: ρ) := by
  refine .mk fun y v hy => ?_
  by_cases hyx : y = x
  · subst hyx
    rw [Env.find?_cons_eq] at hy
    cases hy
    rw [look_cons_eq]
    exact hd.weaken hx
  · rw [Env.find?_cons_ne hyx] at hy
    rw [look_cons_ne hyx]
    exact (h.look hy).weaken hx

/-- The `let` step of the simulation, on the side of the code: evaluating `let x := v; k` binds
`x` to a value that `letDen δ v` denotes, and the invariant holds for `k`. -/
theorem let_step {P : Prog} {δ : DEnv} {ρ : Env} (h : EnvVal P δ ρ) {n : Nat}
    {d : LetDecl .pure} {k : Code .pure} {w : Val}
    (hx : Env.find? ρ d.fvarId = none)
    (he : evalCode P (n + 1) ρ (.let d k) = .ok w) :
    ∃ v, evalLet P n ρ d.value = .ok v ∧
      EnvVal P ((d.fvarId, letDen δ d.value) :: δ) ((d.fvarId, v) :: ρ) ∧
      evalCode P n ((d.fvarId, v) :: ρ) k = .ok w := by
  simp only [evalCode] at he
  obtain ⟨v, hv, hk⟩ := Res.bind_ok he
  exact ⟨v, hv, h.cons hx (evalLet_denVal h hv), hk⟩

/-- The `fun` step: a local function is bound to a closure that its denotation denotes. -/
theorem fun_step {P : Prog} {δ : DEnv} {ρ : Env} (h : EnvVal P δ ρ) {n : Nat}
    {d : FunDecl .pure} {k : Code .pure} {hp : Purity.pure = .pure} {w : Val}
    (hx : Env.find? ρ d.fvarId = none)
    (he : evalCode P (n + 1) ρ (.fun d k hp) = .ok w) :
    EnvVal P ((d.fvarId, .clo (altVars d.params) d.value δ) :: δ)
        ((d.fvarId, .clo ρ (funParams d) d.value) :: ρ) ∧
      evalCode P n ((d.fvarId, .clo ρ (funParams d) d.value) :: ρ) k = .ok w := by
  simp only [evalCode] at he
  refine ⟨h.cons hx ?_, he⟩
  have : funParams d = altVars d.params := rfl
  rw [this]
  exact .clo h

/-- The `jp` step: a join point is bound to a closure that its denotation denotes. -/
theorem jp_step {P : Prog} {δ : DEnv} {ρ : Env} (h : EnvVal P δ ρ) {n : Nat}
    {d : FunDecl .pure} {k : Code .pure} {w : Val}
    (hx : Env.find? ρ d.fvarId = none)
    (he : evalCode P (n + 1) ρ (.jp d k) = .ok w) :
    EnvVal P ((d.fvarId, .clo (altVars d.params) d.value δ) :: δ)
        ((d.fvarId, .clo ρ (funParams d) d.value) :: ρ) ∧
      evalCode P n ((d.fvarId, .clo ρ (funParams d) d.value) :: ρ) k = .ok w := by
  simp only [evalCode] at he
  refine ⟨h.cons hx ?_, he⟩
  have : funParams d = altVars d.params := rfl
  rw [this]
  exact .clo h

/-! ## The `cases` step -/

theorem Env.find?_append_none {pre ρ : Env} {y : FVarId} (h : y ∉ pre.map (·.1)) :
    Env.find? (pre ++ ρ) y = Env.find? ρ y := by
  have hpre : List.find? (fun p => p.1 == y) pre = none := by
    rw [List.find?_eq_none]
    intro p hp hb
    exact h (List.mem_map.2 ⟨p, hp, (eq_of_beq hb)⟩)
  simp only [Env.find?, List.find?_append, hpre, Option.none_or]

mutual
/-- Weakening by a prefix of fresh variables. -/
theorem DenVal.weakenApp {P : Prog} {ρ pre : Env}
    (hf : ∀ y ∈ pre.map (·.1), Env.find? ρ y = none) :
    ∀ {d : Den} {w : Val}, DenVal P ρ d w → DenVal P (pre ++ ρ) d w
  | _, _, .erased => .erased
  | _, _, @DenVal.var _ _ y w hy => by
    refine .var ?_
    have hne : y ∉ pre.map (·.1) := by
      intro hm; rw [hf y hm] at hy; cases hy
    rw [Env.find?_append_none hne, hy]
  | _, _, .nat n => .nat n
  | _, _, .str s => .str s
  | _, _, .const hl hc => .const (DenValL.weakenApp hf hl) hc
  | _, _, .proj hd hc ha => .proj (DenVal.weakenApp hf hd) hc ha
  | _, _, .app hf' hl ha => .app (DenVal.weakenApp hf hf') (DenValL.weakenApp hf hl) ha
  | _, _, .clo he => .clo he
  | _, _, .eitherL h => .eitherL (DenVal.weakenApp hf h)
  | _, _, .eitherR h => .eitherR (DenVal.weakenApp hf h)
theorem DenValL.weakenApp {P : Prog} {ρ pre : Env}
    (hf : ∀ y ∈ pre.map (·.1), Env.find? ρ y = none) :
    ∀ {ds : List Den} {ws : List Val}, DenValL P ρ ds ws → DenValL P (pre ++ ρ) ds ws
  | _, _, .nil => .nil
  | _, _, .cons h hs => .cons (DenVal.weakenApp hf h) (DenValL.weakenApp hf hs)
end

/-- Inside an alternative, the discriminant also stands for the constructor applied to the
fields: the invariant holds when its denotation is extended by `either`. -/
theorem EnvVal.either {P : Prog} {δ : DEnv} {ρ : Env} (h : EnvVal P δ ρ) (x : FVarId) (d' : Den) :
    EnvVal P ((x, .either (Keq.look δ x) d') :: δ) ρ := by
  refine .mk fun y v hy => ?_
  by_cases hyx : y = x
  · subst hyx
    rw [look_cons_eq]
    exact .eitherL (h.look hy)
  · rw [look_cons_ne hyx]
    exact h.look hy

/-- Binding the parameters of an alternative (or of a closure) to values: if they are fresh for
`ρ` and unbound in `δ`, the invariant holds (a parameter stands for itself). -/
theorem EnvVal.bindParams {P : Prog} {δ : DEnv} {ρ : Env} (h : EnvVal P δ ρ)
    {ps : List FVarId} {vs : List Val}
    (hfresh : ∀ y ∈ ps, Env.find? ρ y = none) (hunb : ∀ y ∈ ps, Keq.look δ y = .var y) :
    EnvVal P δ (LcnfProof.bindParams ρ ps vs) := by
  unfold LcnfProof.bindParams
  have hkeys : ∀ y ∈ ((ps.zip vs).reverse).map (·.1), y ∈ ps := by
    intro y hy
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hy
    exact (List.of_mem_zip (List.mem_reverse.1 hp)).1
  refine .mk fun y v hy => ?_
  by_cases hm : y ∈ ((ps.zip vs).reverse).map (·.1)
  · rw [hunb y (hkeys y hm)]
    exact .var hy
  · rw [Env.find?_append_none hm] at hy
    exact (h.look hy).weakenApp fun z hz => hfresh z (hkeys z hz)

/-- **The `cases` step** on a constructor value, for an alternative with fields: the semantics
continues in the alternative's code with the fields bound, and the invariant holds for the
alternative's denotations (the discriminant extended by `either`). -/
theorem cases_ctor_step {P : Prog} {δ : DEnv} {ρ : Env} (h : EnvVal P δ ρ) {n : Nat}
    {cs : Cases .pure} {w : Val} {ctor : Name} {args : List Val} {ps : List FVarId}
    {code : Code .pure} {np nf : Nat} {d' : Den}
    (hd : Env.find? ρ cs.discr = some (.ctor ctor args))
    (ha : altFor cs.alts.toList ctor = some (ps, code)) (hc : P.ctor? ctor = some (np, nf))
    (hfresh : ∀ y ∈ ps, Env.find? ρ y = none) (hunb : ∀ y ∈ ps, look δ y = .var y)
    (hx : cs.discr ∉ ps)
    (he : evalCode P (n + 1) ρ (.cases cs) = .ok w) :
    ∃ ρ', EnvVal P ((cs.discr, .either (look δ cs.discr) d') :: δ) ρ' ∧
      evalCode P n ρ' code = .ok w := by
  simp only [evalCode, hd, ha, hc] at he
  have hunb' : ∀ y ∈ ps, look ((cs.discr, .either (look δ cs.discr) d') :: δ) y = .var y := by
    intro y hy
    have hne : y ≠ cs.discr := fun e => hx (e ▸ hy)
    rw [look_cons_ne hne, hunb y hy]
  split at he
  · exact ⟨ρ, h.either _ _, he⟩
  · exact ⟨_, (h.either _ _).bindParams hfresh hunb', he⟩

end LcnfProof.Keq
