import LcnfProof.PassBN.SimLam

/-!
# Simulation of the realised `Nat` axioms

The rule `EvalEnv.natOp` against the code that `compileTerm` emits for a saturated application
`c a₁ … aₙ`: the arguments from left to right (`compileArgs`, `ArgsSim`), then the direct call
`let s := fap op.name xs` (`natCall`). The builtin (`CodeHyp.nat`, `gI op`) returns λpure's value `builtinRes (op.f xs)`;
for a `Bool` result `boolConv` turns the scalar into pass B's object (`eval_boolConv`), for a
`Decidable` result the object is wrapped in `Decidable.intro □ b □`. The value of the result
variable is `natResI (op.f xs)` (`eval_natCall`), which represents the value `resV (op.f xs)` of
the rule (`W_resV`).
-/

open Lean Lean.Compiler.LCNF EraseProof

namespace LcnfProof.PassB.N

open LcnfProof.LBEnv LcnfProof.Impure AsmNat

variable {lenv : GlobalDeclarations} {P : IProg} {O : Name → Option Origin}

/-! ## Values -/

theorem limbs_ne_nil {n : Nat} (h : n ≠ 0) : limbs n ≠ [] := by
  rw [limbs_eq_digits]
  exact Nat.digits_ne_nil_iff_ne_zero.mpr h

/-- `decV` inverts `encV`. -/
theorem decV_encV (n : Nat) : decV (encV n) = some n := by
  unfold encV
  split
  · rename_i h
    have : n < 2 ^ 63 := by
      have := smallMax_eq; omega
    simp only [decV, BitVec.toNat_ofNat]
    exact congrArg some (Nat.mod_eq_of_lt this)
  · rename_i h
    have hne : limbs n ≠ [] := limbs_ne_nil (by have := smallMax_eq; omega)
    have hs : spine (mkApps (.bvar 0) ((limbs n).map primN)) = some (limbs n) := by
      rw [spine_mkApps _ _ (fun d hd => limbs_lt hd)]
      simp [spine]
    obtain ⟨d, ds, hds⟩ := List.exists_cons_of_ne_nil hne
    simp only [decV, limbBinder, encLit?, ↓reduceIte]
    rw [hs, hds]
    simp only
    rw [← hds, toNat_limbs]

/-- A value that encodes a number is represented only by that number. -/
theorem W_decV {v : EVal} {w : IVal} {x : Nat} (hW : W lenv O v w) (hd : decV v = some x) :
    w = .num x := by
  cases hW with
  | num h => rw [hd] at h; cases h; rfl
  | clos h _ _ => rw [h] at hd; cases hd
  | box => simp [decV] at hd
  | con => simp [decV] at hd
  | conPart => simp [decV] at hd
  | cfix => simp [decV] at hd

/-- The λpure result of a `Nat` operation represents its λ□env result. -/
theorem W_resV {r : NatRes} (h : ResOK lenv r) : W lenv O (resV r) (natResI r) := by
  cases r with
  | nat n => exact .num (decV_encV n)
  | bool b =>
    obtain ⟨mib, oib, cb, hl, h0⟩ := h
    have := W.con (O := O) (vs := []) (ws := []) hl (by simp [h0]) .nil
    simpa [resV, natResI] using this
  | dec b =>
    obtain ⟨⟨mib, oib, cb, hl, h3⟩, ⟨mib', oib', cb', hl', h0⟩⟩ := h
    have hb := W.con (O := O) (vs := []) (ws := []) hl' (by simp [h0]) .nil
    have := W.con (O := O) (vs := [.box, .con boolInd (if b then 1 else 0) [], .box])
      (ws := [boxI, .ctor (ctorInfo boolInd (if b then 1 else 0) 0) [] [], boxI]) hl (by simp [h3])
      (.cons .box (.cons hb (.cons .box .nil)))
    simpa [resV, natResI] using this

theorem natOpOf_mem {c : Kername} {op : NatOp} (h : natOpOf c = some op) : op ∈ natOps :=
  List.mem_of_find?_eq_some h

theorem CodeHyp.nat_arity (H : CodeHyp lenv P) {op : NatOp} (hop : op ∈ natOps) :
    P.arity? op.name = some op.ar := by
  obtain ⟨h1, h2⟩ := H.nat op hop
  simp [IProg.arity?, h1, h2]

/-! ## The direct call -/

/-- The kind of an operation's result, as `natCall` reads it from the entry. -/
theorem natOp_kind (op : NatOp) {ns : List Nat} (hl : ns.length = op.ar) :
    (op.k.isBool = true → ∃ b, op.f ns = .bool b) ∧
    (op.k.isBool = false → op.k.isDec = true → ∃ b, op.f ns = .dec b) ∧
    (op.k.isBool = false → op.k.isDec = false → ∃ n, op.f ns = .nat n) := by
  rcases op.kind_cases hl with ⟨hk, h⟩ | ⟨hk, h⟩ | ⟨hk, h⟩ <;> rw [hk] <;>
    simp [ResKind.isBool, ResKind.isDec, h]

/-- The builtin of an operation, called on numbers. -/
theorem CodeHyp.callDecl_nat (H : CodeHyp lenv P) {op : NatOp} (hop : op ∈ natOps)
    {ns : List Nat} (hl : ns.length = op.ar) (n : Nat) :
    Impure.callDecl P (n + 1) op.name (ns.map .num) = .ok (builtinRes (op.f ns)) := by
  obtain ⟨h1, h2⟩ := H.nat op hop
  simp [Impure.callDecl, h1, h2, gI_num op ns hl, hl, Res.ofOption]

theorem pbVar_ne {a b : Nat} (h : a ≠ b) : pbVar a ≠ pbVar b := fun e => h (pbVar_inj.mp e)

/-- The pass B object of a `Bool`. -/
def boolObj (b : Bool) : IVal := .ctor (ctorInfo boolInd (if b then 1 else 0) 0) [] []

theorem evalCode_jp' {n : Nat} {ρ : IEnv} {j r : FVarId} {k k' : Code .impure} :
    Impure.evalCode P (n + 1) ρ (.jp (.mk j `jp #[mkParam r] tobjTy k) k') =
      Impure.evalCode P n ((j, .jp ρ [r] k) :: ρ) k' := by
  simp only [Impure.evalCode]
  rfl

theorem evalCode_let' {n : Nat} {ρ : IEnv} {x : FVarId} {e : LetValue .impure} {w : IVal}
    {k : Code .impure} (h : Impure.evalLet P n ρ e = .ok w) :
    Impure.evalCode P (n + 1) ρ (letV x e k) = Impure.evalCode P n ((x, w) :: ρ) k := by
  simp only [letV, Impure.evalCode, h, bind, Res.bind]

theorem evalCode_cases' {n : Nat} {ρ : IEnv} {c : Cases .impure} {t : Nat} {code : Code .impure}
    (ht : (ρ.find? c.discr).bind tagOf = some t)
    (hc : Impure.altForTag c.alts.toList t = some code) :
    Impure.evalCode P (n + 1) ρ (.cases c) = Impure.evalCode P n ρ code := by
  simp only [Impure.evalCode, ht, hc]

theorem evalCode_jmp' {n : Nat} {ρ ρ' : IEnv} {j : FVarId} {as : Array (Arg .impure)}
    {vs : List IVal} {ps : List FVarId} {body : Code .impure} (ha : Impure.argVals ρ as = .ok vs)
    (hj : ρ.find? j = some (.jp ρ' ps body)) (hl : ps.length = vs.length) :
    Impure.evalCode P (n + 1) ρ (.jmp j as) = Impure.evalCode P n (Impure.bindParams ρ' ps vs) body := by
  simp [Impure.evalCode, ha, hj, hl, bind, Res.bind]

/-- **The code of `boolConv`**: from an environment in which `s` holds the scalar of `b`, the
continuation runs with `r` bound to the object of `b`. -/
theorem eval_boolConv {s r : FVarId} {σ : IEnv} {st st' : St} {c : Ctx} {b : Bool} {m0 : Nat}
    (hs : s = pbVar m0) (hm0 : m0 < st.nextVar)
    (hsv : IEnv.find? σ s = some (.num (if b then 1 else 0)))
    (h : runM (boolConv s) lenv st = .ok ((c, r), st')) :
    r = pbVar (st.nextVar + 1) ∧ st'.nextVar = st.nextVar + 4 ∧
      ∀ k m R, Impure.evalCode P m ((r, boolObj b) :: σ) k = .ok R →
        Impure.evalCode P (m + 4) σ (c k) = .ok R := by
  simp only [boolConv] at h
  obtain ⟨j, st1, h1, h2⟩ := runM_bind_ok.mp h
  obtain ⟨rfl, rfl⟩ := runM_freshVar'.mp h1
  obtain ⟨r', st2, h3, h4⟩ := runM_bind_ok.mp h2
  obtain ⟨rfl, rfl⟩ := runM_freshVar'.mp h3
  obtain ⟨y0, st3, h5, h6⟩ := runM_bind_ok.mp h4
  obtain ⟨rfl, rfl⟩ := runM_freshVar'.mp h5
  obtain ⟨y1, st4, h7, h8⟩ := runM_bind_ok.mp h6
  obtain ⟨rfl, rfl⟩ := runM_freshVar'.mp h7
  simp only [runM_pure_ok, Prod.mk.injEq] at h8
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h8
  refine ⟨rfl, rfl, fun k m R hk => ?_⟩
  clear h h1 h2 h3 h4 h5 h6 h7
  subst hs
  generalize st.nextVar = n at hm0 hk ⊢
  let jpv := IVal.jp σ [pbVar (n + 1)] k
  have hfs : IEnv.find? ((pbVar n, jpv) :: σ) (pbVar m0) = some (.num (if b then 1 else 0)) := by
    rw [IEnv.find?_cons_ne (pbVar_ne (by omega))]; exact hsv
  let y := if b then pbVar (n + 1 + 1 + 1) else pbVar (n + 1 + 1)
  have hyn : y ≠ pbVar n := by
    simp only [y]; split <;> exact pbVar_ne (by omega)
  let ob := boolObj b
  have hlet : Impure.evalLet P (m + 1) ((pbVar n, jpv) :: σ)
      (.ctor (ctorInfo boolInd (if b then 1 else 0) 0) #[]) = .ok ob := by
    simp [Impure.evalLet, Impure.argVals, ctorInfo, bind, Res.bind, pure, ob, boolObj]
  have halt : Impure.altForTag
      [Alt.ctorAlt (ctorInfo boolInd (if false = true then 1 else 0) 0)
        (letV (pbVar (n + 1 + 1)) (.ctor (ctorInfo boolInd (if false = true then 1 else 0) 0) #[])
          (.jmp (pbVar n) #[.fvar (pbVar (n + 1 + 1))])),
       Alt.ctorAlt (ctorInfo boolInd (if true = true then 1 else 0) 0)
        (letV (pbVar (n + 1 + 1 + 1)) (.ctor (ctorInfo boolInd (if true = true then 1 else 0) 0) #[])
          (.jmp (pbVar n) #[.fvar (pbVar (n + 1 + 1 + 1))]))] (if b then 1 else 0) =
      some (letV y (.ctor (ctorInfo boolInd (if b then 1 else 0) 0) #[]) (.jmp (pbVar n) #[.fvar y])) := by
    cases b <;> simp [Impure.altForTag, ctorInfo, y]
  rw [evalCode_jp']
  rw [evalCode_cases' (t := if b then 1 else 0) ?ht ?hc]
  case ht =>
    show (IEnv.find? ((pbVar n, jpv) :: σ) (pbVar m0)).bind tagOf = _
    rw [hfs]; rfl
  case hc => exact halt
  rw [evalCode_let' hlet]
  rw [evalCode_jmp' (vs := [ob]) (ps := [pbVar (n + 1)]) (body := k) (ρ' := σ)
    (by simp [Impure.argVals, Impure.argVal, IEnv.find?_cons_self, Res.ofOption, pure, bind,
      Res.bind])
    (by rw [IEnv.find?_cons_ne hyn, IEnv.find?_cons_self]) rfl]
  simpa [Impure.bindParams] using hk

/-- A `let` of a `UInt8` runs its continuation in the environment extended by the value. -/
theorem evalCode_letU8 {σ : IEnv} {x : FVarId} {e : LetValue .impure}
    {k : Code .impure} {n1 n2 : Nat} {w R : IVal} (h1 : Impure.evalLet P n1 σ e = .ok w)
    (h2 : Impure.evalCode P n2 ((x, w) :: σ) k = .ok R) :
    ∃ m, Impure.evalCode P m σ (letU8 x e k) = .ok R := by
  refine ⟨max n1 n2 + 1, ?_⟩
  simp only [letU8, Impure.evalCode]
  rw [evalLet_mono h1 (Nat.le_max_left _ _)]
  exact evalCode_mono h2 (Nat.le_max_right _ _)

/-- **The code of `natCall`**: from an environment in which `xs` hold the numbers `ns`, the
continuation runs with the result variable bound to `natResI (op.f ns)`. -/
theorem eval_natCall (H : CodeHyp lenv P) {op : NatOp} (hop : op ∈ natOps) {xs : List FVarId}
    {ns : List Nat} {σ : IEnv} {st st' : St} {c : Ctx} {r : FVarId} (hl : ns.length = op.ar)
    (hxs : xs.mapM (IEnv.find? σ) = some (ns.map .num))
    (h : runM (natCall op xs) lenv st = .ok ((c, r), st')) :
    ∃ δ, DomIn st.nextVar st'.nextVar δ ∧ IEnv.find? (δ ++ σ) r = some (natResI (op.f ns)) ∧
      ∀ k m R, Impure.evalCode P m (δ ++ σ) k = .ok R →
        ∃ m', Impure.evalCode P m' σ (c k) = .ok R := by
  obtain ⟨hkb, hkd, hkn⟩ := natOp_kind op hl
  -- the call
  have hlet : Impure.evalLet P 2 σ (.fap op.name (args xs)) = .ok (builtinRes (op.f ns)) := by
    simp only [Impure.evalLet, argVals_args hxs, bind, Res.bind]
    exact H.callDecl_nat hop hl 0
  let σ1 : IEnv := (pbVar st.nextVar, builtinRes (op.f ns)) :: σ
  by_cases hb : op.k.isBool = true
  · obtain ⟨b, hbv⟩ := hkb hb
    simp only [natCall, hb, ite_true] at h
    obtain ⟨s, st1, h1, h2⟩ := runM_bind_ok.mp h
    obtain ⟨rfl, rfl⟩ := runM_freshVar'.mp h1
    obtain ⟨⟨c2, r2⟩, st2, h5, h6⟩ := runM_bind_ok.mp h2
    simp only [runM_pure_ok, Prod.mk.injEq] at h6
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h6
    obtain ⟨rfl, hn2, hev⟩ := eval_boolConv (P := P) (σ := σ1) (b := b) rfl (by simp) (by
      show IEnv.find? ((pbVar st.nextVar, builtinRes (op.f ns)) :: σ) (pbVar st.nextVar) = _
      rw [IEnv.find?_cons_self, hbv]; rfl) h5
    refine ⟨[(pbVar (st.nextVar + 1 + 1), boolObj b), (pbVar st.nextVar, builtinRes (op.f ns))],
      ?_, ?_, ?_⟩
    · rw [hn2]
      exact DomIn.cons (by omega) (by simp) (DomIn.cons (by omega) (by simp; omega) DomIn.nil)
    · rw [hbv]; exact IEnv.find?_cons_self
    · intro k m R hk
      exact evalCode_letU8 hlet (hev k m R hk)
  · have hb' : op.k.isBool = false := by simpa using hb
    by_cases hdc : op.k.isDec = true
    · obtain ⟨b, hbv⟩ := hkd hb' hdc
      simp only [natCall, hb', hdc, ite_true, Bool.false_eq_true, ite_false, boxV, bindV] at h
      obtain ⟨s, st1, h1, h2⟩ := runM_bind_ok.mp h
      obtain ⟨rfl, rfl⟩ := runM_freshVar'.mp h1
      obtain ⟨⟨c2, r2⟩, st2, h5, h6⟩ := runM_bind_ok.mp h2
      obtain ⟨⟨c3, bx⟩, st3, h7, h8⟩ := runM_bind_ok.mp h6
      obtain ⟨bx', st3', h9, h10⟩ := runM_bind_ok.mp h7
      obtain ⟨rfl, rfl⟩ := runM_freshVar'.mp h9
      simp only [runM_pure_ok, Prod.mk.injEq] at h10
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h10
      obtain ⟨⟨c4, y⟩, st4, h11, h12⟩ := runM_bind_ok.mp h8
      obtain ⟨y', st4', h13, h14⟩ := runM_bind_ok.mp h11
      obtain ⟨rfl, rfl⟩ := runM_freshVar'.mp h13
      simp only [runM_pure_ok, Prod.mk.injEq] at h14 h12
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h14
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h12
      obtain ⟨rfl, hn2, hev⟩ := eval_boolConv (P := P) (σ := σ1) (b := b) rfl (by simp) (by
        show IEnv.find? ((pbVar st.nextVar, builtinRes (op.f ns)) :: σ) (pbVar st.nextVar) = _
        rw [IEnv.find?_cons_self, hbv]; rfl) h5
      let bxv := pbVar st2.nextVar
      let r2 := pbVar (st.nextVar + 1 + 1)
      let σ2 : IEnv := (r2, boolObj b) :: σ1
      have hne : bxv ≠ r2 := pbVar_ne (by simp only [hn2]; omega)
      have hbx : Impure.evalLet P 1 σ2 (.pap boxName #[]) = .ok boxI := by
        simp [Impure.evalLet, Impure.argVals, H.box_arity, bind, Res.bind, pure, boxI]
      have hargs : [bxv, r2, bxv].mapM (IEnv.find? ((bxv, boxI) :: σ2)) =
          some [boxI, boolObj b, boxI] := by
        simp only [List.mapM_cons, List.mapM_nil, IEnv.find?_cons_self,
          IEnv.find?_cons_ne hne, σ2]
        rfl
      have hctor : Impure.evalLet P 1 ((bxv, boxI) :: σ2)
          (.ctor (ctorInfo decInd 0 3) (args [bxv, r2, bxv])) = .ok (natResI (.dec b)) := by
        simp only [Impure.evalLet, argVals_args hargs, bind, Res.bind]
        simp [ctorInfo, natResI, boolObj]
      refine ⟨[(pbVar (st2.nextVar + 1), natResI (.dec b)), (bxv, boxI), (r2, boolObj b),
        (pbVar st.nextVar, builtinRes (op.f ns))], ?_, ?_, ?_⟩
      · simp only at hn2
        refine DomIn.cons (m := st2.nextVar + 1) ?_ ?_ (DomIn.cons (m := st2.nextVar) ?_ ?_
          (DomIn.cons ?_ ?_ (DomIn.cons ?_ ?_ DomIn.nil))) <;> (try simp) <;> omega
      · rw [hbv]; exact IEnv.find?_cons_self
      · intro k m R hk
        obtain ⟨m1, hm1⟩ := evalCode_letV hctor hk
        obtain ⟨m2, hm2⟩ := evalCode_letV hbx hm1
        exact evalCode_letU8 hlet (hev _ _ _ hm2)
    · have hdc' : op.k.isDec = false := by simpa using hdc
      obtain ⟨n', hnv⟩ := hkn hb' hdc'
      simp only [natCall, hb', hdc', Bool.false_eq_true, ite_false, bindV] at h
      obtain ⟨s, st1, h1, h2⟩ := runM_bind_ok.mp h
      obtain ⟨rfl, rfl⟩ := runM_freshVar'.mp h1
      simp only [runM_pure_ok, Prod.mk.injEq] at h2
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h2
      refine ⟨[(pbVar st.nextVar, builtinRes (op.f ns))], DomIn.cons (by omega) (by simp) DomIn.nil,
        ?_, ?_⟩
      · simp [IEnv.find?_cons_self, hnv, builtinRes, natResI]
      · intro k m R hk
        exact evalCode_letV hlet hk

/-! ## The rules -/

theorem natDirect?_of {c : Kername} {op : NatOp} {n : Nat}
    (hl : lookupConst lenv c = some ⟨none⟩) (hop : natOpOf c = some op) (har : op.ar = n) :
    natDirect? lenv c n = some op := by
  simp [natDirect?, hl, hop, har]

/-- The context `ctx` and the variables `xs` of a compiled spine simulate the numbers `ns` from `σ`:
`TermOut` for a list of variables that hold numbers. -/
def ArgsOut (P : IProg) (ns : List Nat) (σ : IEnv) (n n' : Nat) (ctx : Ctx) (xs : List FVarId) :
    Prop :=
  ∀ (k : Code .impure) (Q : IVal → Prop),
    (∀ δ, DomIn n n' δ → xs.mapM (IEnv.find? (δ ++ σ)) = some (ns.map .num) →
      ∃ m R, Impure.evalCode P m (δ ++ σ) k = .ok R ∧ Q R) →
    ∃ m R, Impure.evalCode P m σ (ctx k) = .ok R ∧ Q R

/-- The simulation statement for the derivation `NatArgs lenv ρ t op ns`: `TermSim` for the
arguments of the spine `t`. -/
def ArgsSim (lenv : GlobalDeclarations) (P : IProg) (O : Name → Option Origin)
    (R : List Kername) (ρ : List EVal) (t : LBTerm) (ns : List Nat) : Prop :=
  ∀ (Γ : List FVarId) (σ : IEnv) (st st' : St) (ctx : Ctx) (xs : List FVarId),
    (∀ kn ∈ constsOf t, kn ∈ R) → ScopedIn Γ t → EnvRel lenv O ρ Γ σ →
    FreshFrom st.nextVar σ → IEnv.find? σ deadVar = none →
    runM (compileArgs Γ t) lenv st = .ok ((ctx, xs), st') → StIn P O st' →
    ArgsOut P ns σ st.nextVar st'.nextVar ctx xs

/-- The spine without arguments. -/
theorem sim_argsHead {R : List Kername} {ρ : List EVal} {c : Kername} :
    ArgsSim lenv P O R ρ (.const c) [] := by
  intro Γ σ st st' ctx xs _ _ _ _ _ hc _
  rw [compileArgs_nil Γ (by simp)] at hc
  simp only [runM_pure_ok, Prod.mk.injEq] at hc
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hc
  intro k Q hk
  exact hk [] DomIn.nil rfl

/-- The spine with one more argument. -/
theorem sim_argsArg (H : CodeHyp lenv P) {R : List Kername} {ρ : List EVal} {f a : LBTerm}
    {va : EVal} {ns : List Nat} {x : Nat} (ihs : ArgsSim lenv P O R ρ f ns)
    (iha : TermSim lenv P O R ρ a va) (hx : decV va = some x) :
    ArgsSim lenv P O R ρ (.app f a) (ns ++ [x]) := by
  intro Γ σ st st' ctx ys hR hsc hρ hfr hdead hc hst
  rw [compileArgs_app, N.argSnoc] at hc
  obtain ⟨⟨c0, xs⟩, st1, h1, h2⟩ := runM_bind_ok.mp hc
  obtain ⟨⟨ca0, aa⟩, st2, h3, h4⟩ := runM_bind_ok.mp h2
  obtain ⟨⟨ca, xa⟩, st3, h5, h6⟩ := runM_bind_ok.mp h4
  simp only [runM_pure_ok, Prod.mk.injEq] at h6
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h6
  have le1 := (compileArgs_mono Γ f).le _ _ _ _ h1
  have le2 := (compileTerm_mono Γ a).le _ _ _ _ h3
  have le3 := (Mono.mat _).le _ _ _ _ h5
  have outs := ihs Γ σ st st1 c0 xs
    (fun kn hk => hR kn (by simp [constsOf, hk])) (fun i hi => hsc i (by simp [occ, hi])) hρ hfr
    hdead h1 ((hst.mono le3).mono le2)
  intro k Q hk
  refine outs _ Q fun δs hds hxs => ?_
  have hfr1 : FreshFrom st1.nextVar (δs ++ σ) := hfr.append hds le1.nextVar
  have outa := sim_mat H le2.nextVar (iha Γ (δs ++ σ) st1 st2 ca0 aa
    (fun kn hk => hR kn (by simp [constsOf, hk])) (fun i hi => hsc i (by simp [occ, hi]))
    (hρ.append hds hfr) hfr1 (find?_deadVar_append hds hdead) h3 (hst.mono le3)) h5
  refine outa _ Q fun δa hda ⟨wa, hwa, hWa⟩ => ?_
  rw [W_decV hWa hx] at hwa
  have hall : (xs ++ [xa]).mapM (IEnv.find? (δa ++ (δs ++ σ))) = some ((ns ++ [x]).map .num) := by
    rw [List.map_append]
    exact mapM_find?_append_list (mapM_find?_append hda hfr1 hxs) (by simp [hwa])
  have := hk (δa ++ δs) ((hda.mono le1.nextVar (Nat.le_refl _)).append
    (hds.mono (Nat.le_refl _) (le2.trans le3).nextVar)) (by rwa [List.append_assoc])
  rwa [List.append_assoc] at this

/-- **Simulation of `natOp`**: the arguments, then the direct call `let y := fap op.name xs`. -/
theorem sim_natOp (H : CodeHyp lenv P) {R : List Kername} {ρ : List EVal} {f a : LBTerm}
    {op : NatOp} {va : EVal} {ns : List Nat} {x : Nat} (hs : NatArgs lenv ρ f op ns)
    (ihs : ArgsSim lenv P O R ρ f ns) (iha : TermSim lenv P O R ρ a va) (hx : decV va = some x)
    (har : op.ar = ns.length + 1) (hok : ResOK lenv (op.f (ns ++ [x]))) :
    TermSim lenv P O R ρ (.app f a) (resV (op.f (ns ++ [x]))) := by
  intro Γ σ st st' ctx at' hR hsc hρ hfr hdead hc hst
  rw [runM_compileTerm_app_nat (natHead_of_natArgs hs har)] at hc
  obtain ⟨⟨c0, xs⟩, st1, h1, h2⟩ := runM_bind_ok.mp hc
  obtain ⟨⟨cr, r⟩, st2, h3, h4⟩ := runM_bind_ok.mp h2
  simp only [runM_pure_ok, Prod.mk.injEq] at h4
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h4
  have le1 := (compileArgs_mono Γ (.app f a)).le _ _ _ _ h1
  have le2 := (Mono.natCall _ _).le _ _ _ _ h3
  have outs := sim_argsArg H ihs iha hx Γ σ st st1 c0 xs hR hsc hρ hfr hdead h1 (hst.mono le2)
  intro k Q hk
  refine outs _ Q fun δs hds hxs => ?_
  obtain ⟨c, hop⟩ := hs.natOpOf
  obtain ⟨δc, hdc, hr, hev⟩ := eval_natCall H (natOpOf_mem hop) (by simp [har]) hxs h3
  obtain ⟨m, R0, hm, hQ⟩ := hk (δc ++ δs)
    ((hdc.mono le1.nextVar (Nat.le_refl _)).append (hds.mono (Nat.le_refl _) le2.nextVar))
    ⟨_, by rw [List.append_assoc]; exact hr, W_resV hok⟩
  rw [List.append_assoc] at hm
  obtain ⟨m', hm'⟩ := hev k m R0 hm
  exact ⟨m', R0, hm', hQ⟩
