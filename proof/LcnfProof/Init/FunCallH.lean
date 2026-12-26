import LcnfProof.Init.FunH
import LcnfProof.Init.FunRec

/-!
# The semantics of a callee on arguments related under `FRelH`

`CallSem` (`Init/FunParam.lean`) asks of a function-typed argument `KVal` (a λ with the arity of
its type) besides `LRel`; a parameter of a local function under `FRelH` (`Init/FunH.lean`) has
only a result related by `LRel` (the arguments of `FRelH` may be constants or partial
applications of constructors, which need not be λs). `CallSemH` is
`CallSem` with the relation of the arguments of `FRelH` (`ArgOKH`):

* `callSem_of_callSemH`: the embedding (`ArgOK` implies `ArgOKH`), so a callee with `CallSemH`
  has `CallSem`; the converse is not proved;
* `callSemH_delta`: `callSem_delta` (`Init/FunRec.lean`) under `FRelH`: a callee unfolded by δ
  whose body satisfies `FSemH` with its function-typed parameters in `Φ` has `CallSemH`;
* `callSemH_rec`: `callSem_rec` under `FRelH`: a recursive callee evaluated through its
  pre-definition, its body under `FRelH` with the calls to itself on a smaller decreasing
  argument by `CallSemH`.

Counterpart: CertiRocq's `cc_approx_val` at `Vfun` (`LambdaANF/logical_relations_cc.v:64`)
relates the arguments of a call whatever their shape, as `ArgOKH` does.
-/

open Lean Lean.Compiler.LCNF EraseProof Erasure Erasure.FromLCNF

namespace LcnfProof.Init.FunCallH

open LcnfProof LcnfProof.Keq LcnfProof.Init.CloRel LcnfProof.Init.CloVar LcnfProof.Init.FunParam
  LcnfProof.Init.FunRec LcnfProof.Init.FunH

variable {σ : EvalEnv} {C : Expr → Expr → Prop}

/-- The relation of an argument under `FRelH`: data by `VRel`, a function by `LRel` at its type,
in both cases a result (no `KVal`). -/
def ArgOKH (σ : EvalEnv) (C : Expr → Expr → Prop) (P : Prog) : Option FTy → Expr → Val → Prop
  | none, a, w => SimIota.Res σ C a ∧ VRel σ a w
  | some t, a, w => SimIota.Res σ C a ∧ LRel σ C P t a w

/-- **`CallSem` on arguments related under `FRelH`** (`ArgOKH` in place of `ArgOK`). -/
def CallSemH (σ : EvalEnv) (C : Expr → Expr → Prop) (P : Prog) (g : Name) (us : List Level)
    (Ts : List (Option FTy)) (Q : List Expr → Prop) : Prop :=
  ∀ (as : List Expr) (ws : List Val) (va : Expr), as.length = Ts.length → ws.length = Ts.length →
    (∀ (i : Nat) t a w, Ts[i]? = some t → as[i]? = some a → ws[i]? = some w → ArgOKH σ C P t a w) →
    Q as → SrcEval σ C (mkAppN (.const g us) as.toArray) va →
    ∃ n w, constApp P n g ws = .ok w ∧ VRel σ va w

theorem argOKH_of_argOK {P : Prog} {t : Option FTy} {a : Expr} {w : Val}
    (h : ArgOK σ C P t a w) : ArgOKH σ C P t a w := by
  cases t with
  | none => exact h
  | some t => exact ⟨KVal.res h.1, h.2⟩

/-- **The embedding**: a callee with `CallSemH` has `CallSem`. -/
theorem callSem_of_callSemH {P : Prog} {g : Name} {us : List Level} {Ts : List (Option FTy)}
    {Q : List Expr → Prop} (h : CallSemH σ C P g us Ts Q) : CallSem σ C P g us Ts Q :=
  fun as ws va hal hwl hrel hq hev =>
    h as ws va hal hwl (fun i t a w ht ha hw => argOKH_of_argOK (hrel i t a w ht ha hw)) hq hev

/-- **A callee unfolded by δ, its body under `FRelH`** (`callSem_delta` with `FSemH`): the
function-typed parameters in `Φ` (`funPhi`), the data parameters in the substitution
(`dataSubst`). -/
theorem callSemH_delta {P : Prog} {g : Name} {us : List Level} {dg : Decl .pure}
    {body : Code .pure} {ci : ConstantInfo} {eg : Expr} {Ts : List (Option FTy)} {H : Nat → Prop}
    (hpc : P.ctor? g = none) (hd : P.decl? g = some dg) (hb : dg.value = .code body)
    (hu : σ.unfold? g = some (ci, eg)) (hlen : Ts.length = dg.params.size)
    (hpos : 0 < dg.params.size)
    (hlam : Ts.length ≤ lamArity (Pure.instLevels ci.levelParams us eg))
    (hnd : (declParams dg).Nodup)
    (hocc : ∀ q, fvOcc q (Pure.instLevels ci.levelParams us eg) = false)
    (hfr : ∀ ws, Fresh (bindParams [] (declParams dg) ws) body) (hH : H 0)
    (hbody : ∀ as : List Expr, as.length = Ts.length →
      FSemH σ C P H (funPhi (declParams dg) Ts as) [] ⟨none, [], [], [], []⟩
        (betaN (Pure.instLevels ci.levelParams us eg) ((declParams dg).map .fvar)) body) :
    CallSemH σ C P g us Ts (fun _ => True) := by
  let ps := declParams dg
  let E := Pure.instLevels ci.levelParams us eg
  have hpsl : ps.length = Ts.length := by simp [ps, declParams, hlen]
  intro as ws va hal hwl hrel _ hev
  have hfixA : ∀ (j : Nat) b, as[j]? = some b → SimIota.Fixed σ C b := by
    intro j b hb
    obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hb
    have hjT : j < Ts.length := by rw [← hal]; exact hj
    have hjw : j < ws.length := by rw [hwl]; exact hjT
    have hok := hrel j Ts[j] as[j] ws[j] (by simp [hjT]) (by simp [hj]) (by simp [hjw])
    cases ht : Ts[j] with
    | none =>
      rw [ht] at hok
      cases hok.1 with | mk _ hfx _ => exact hfx
    | some t =>
      rw [ht] at hok
      cases hok.1 with | mk _ hfx _ => exact hfx
  obtain ⟨vs, hvl, hargs, hv⟩ := srcEval_app_delta hu as (by rw [hal]; exact hlam) va hev
  have hvs : vs = as := by
    apply List.ext_getElem?
    intro j
    cases hj : as[j]? with
    | none =>
      have : as.length ≤ j := List.getElem?_eq_none_iff.mp hj
      exact List.getElem?_eq_none_iff.mpr (by omega)
    | some b =>
      obtain ⟨hjl, -⟩ := List.getElem?_eq_some_iff.mp hj
      have hjv : j < vs.length := by omega
      have h1 := hargs j b vs[j] hj (by simp [hjv])
      have he := hfixA j b hj _ h1
      simp [hjv, he]
  subst hvs
  let Φ := funPhi ps Ts vs
  let θ := dataSubst ps Ts vs
  let ρ' : Env := bindParams [] ps ws
  have hdnd : (dom Φ).Nodup := dom_funPhi_nodup hnd
  have hρj : ∀ (j : Nat) q w, ps[j]? = some q → ws[j]? = some w → ρ'.find? q = some w :=
    fun j q w hq hw => lk_bind_mem ps ws [] hnd j q w hq hw
  have hsr : SubstRel σ C θ ρ' := by
    intro q b hq
    obtain ⟨j, h1, h2, h3⟩ := mem_dataSubst (sfind_dataSubst_mem hq)
    obtain ⟨hjT, -⟩ := List.getElem?_eq_some_iff.mp h2
    have hjw : j < ws.length := by rw [hwl]; exact hjT
    have hok := hrel j none b ws[j] h2 h3 (by simp [hjw])
    exact ⟨hok.1, ws[j], hρj j q _ h1 (by simp [hjw]), hok.2⟩
  have hΦ : FRelH σ C P Φ ρ' := by
    intro q t b hm
    obtain ⟨j, h1, h2, h3⟩ := mem_funPhi hm
    obtain ⟨hjT, -⟩ := List.getElem?_eq_some_iff.mp h2
    have hjw : j < ws.length := by rw [hwl]; exact hjT
    have hok := hrel j (some t) b ws[j] h2 h3 (by simp [hjw])
    exact ⟨hok.1, ws[j], hρj j q _ h1 (by simp [hjw]), hok.2⟩
  have hθp : ∀ (j : Nat) q f, ps[j]? = some q → vs[j]? = some f →
      sfind (phiSubst Φ ++ θ) q = some f := by
    intro j q f hq hfj
    obtain ⟨hjp, -⟩ := List.getElem?_eq_some_iff.mp hq
    have hjT : j < Ts.length := by rw [← hpsl]; exact hjp
    cases ht : Ts[j] with
    | none =>
      have ht' : Ts[j]? = some none := by simp [hjT, ht]
      rw [sfind_phi_data (not_dom_funPhi hnd hq ht')]
      exact sfind_dataSubst hnd j hq ht' hfj
    | some t =>
      have ht' : Ts[j]? = some (some t) := by simp [hjT, ht]
      exact sfind_phi_fun hdnd (funPhi_of j hq ht' hfj)
  have hsubE : substF (phiSubst Φ ++ θ) 0 E = E :=
    (substF_ext E 0 (fun q hq => by rw [hocc q] at hq; cases hq)).trans (substF_nil E 0)
  have hv' : SrcEval σ C (substF (phiSubst Φ ++ θ) 0 (betaN E (ps.map .fvar))) va := by
    rw [substF_betaN E ps vs (by rw [hpsl, hal]) (by rw [hpsl]; exact hlam) hθp, hsubE]
    exact hv
  obtain ⟨n, w, hrun, hvr⟩ := hbody vs hal θ ρ' 0 va (fun _ hq => by cases hq)
    (fun _ _ hq => by cases hq) hsr (show SzOK ⟨none, [], [], [], []⟩ θ 0 from
      ⟨fun _ hy => (by cases hy), fun _ hy => (by cases hy)⟩) hH hΦ
    (hfr ws) hv'
  exact ⟨n + 2, w, constApp_of_body hpc hd hb hpos (by rw [hwl, hlen]) hrun, hvr⟩

/-- **A recursive callee, evaluated through its pre-definition, its body under `FRelH`**
(`callSem_rec` with `FSemH`; the calls to itself on a smaller decreasing argument by
`CallSemH`). -/
theorem callSemH_rec {P : Prog} {g : Name} {us : List Level} {dg : Decl .pure} {body : Code .pure}
    {ci : ConstantInfo} {pre : Expr} {Ts : List (Option FTy)} {i : Nat} {p : FVarId}
    (hpc : P.ctor? g = none) (hd : P.decl? g = some dg) (hb : dg.value = .code body)
    (hf : findDecl σ.decls g = some ci) (hdef : ci.isDefinition = true)
    (hcs : σ.casesOn? g = none) (hat : σ.isAtom g = false) (hpre : σ.recPre? ci = some pre)
    (hlen : Ts.length = dg.params.size) (hpos : 0 < dg.params.size)
    (hlamp : Ts.length = lamArity pre)
    (hlam : Ts.length ≤ lamArity (Pure.instLevels ci.levelParams us pre))
    (hnd : (declParams dg).Nodup)
    (hocc : ∀ q, fvOcc q (Pure.instLevels ci.levelParams us pre) = false)
    (hfr : ∀ ws, LetFresh (bindParams [] (declParams dg) ws) body)
    (hpi : (declParams dg)[i]? = some p) (hTi : Ts[i]? = some none)
    (hbody : ∀ as : List Expr, as.length = Ts.length →
      FSemH σ C P
        (fun B => CallSemH σ C P g us Ts (fun as => ∃ a, as[i]? = some a ∧ Total.vsz a < B))
        (funPhi (declParams dg) Ts as) [] ⟨none, [p], [], [], []⟩
        (betaN (Pure.instLevels ci.levelParams us pre) ((declParams dg).map .fvar)) body) :
    CallSemH σ C P g us Ts (fun _ => True) := by
  let ps := declParams dg
  let E := Pure.instLevels ci.levelParams us pre
  have hpsl : ps.length = Ts.length := by simp [ps, declParams, hlen]
  have key : ∀ (B : Nat) (as : List Expr) (ws : List Val) (va : Expr), as.length = Ts.length →
      ws.length = Ts.length →
      (∀ (j : Nat) t a w, Ts[j]? = some t → as[j]? = some a → ws[j]? = some w →
        ArgOKH σ C P t a w) →
      (∃ a, as[i]? = some a ∧ Total.vsz a < B) →
      SrcEval σ C (mkAppN (.const g us) as.toArray) va →
      ∃ n w, constApp P n g ws = .ok w ∧ VRel σ va w := by
    intro B
    induction B with
    | zero => intro _ _ _ _ _ _ ⟨a, _, h0⟩; omega
    | succ B ih =>
      intro as ws va hal hwl hrel ⟨a, ha, hsz⟩ hev
      -- the arguments are values
      have hfixA : ∀ (j : Nat) b, as[j]? = some b → SimIota.Fixed σ C b := by
        intro j b hb
        obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hb
        have hjT : j < Ts.length := by rw [← hal]; exact hj
        have hjw : j < ws.length := by rw [hwl]; exact hjT
        have hok := hrel j Ts[j] as[j] ws[j] (by simp [hjT]) (by simp [hj]) (by simp [hjw])
        cases ht : Ts[j] with
        | none =>
          rw [ht] at hok
          cases hok.1 with | mk _ hfx _ => exact hfx
        | some t =>
          rw [ht] at hok
          cases hok.1 with | mk _ hfx _ => exact hfx
      obtain ⟨vs, hvl, hargs, hv⟩ := srcEval_app_deltaRec_inv hf hdef hcs hat hpre
        (by rw [hal, hlamp]) hev
      have hvs : vs = as := by
        apply List.ext_getElem?
        intro j
        cases hj : as[j]? with
        | none =>
          have : as.length ≤ j := List.getElem?_eq_none_iff.mp hj
          exact List.getElem?_eq_none_iff.mpr (by omega)
        | some b =>
          obtain ⟨hjl, -⟩ := List.getElem?_eq_some_iff.mp hj
          have hjv : j < vs.length := by omega
          have h1 := hargs j b vs[j] hj (by simp [hjv])
          have he := hfixA j b hj _ h1
          simp [hjv, he]
      subst hvs
      have hfixL : ∀ f ∈ vs, SimIota.Fixed σ C f := by
        intro f hfm
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hfm
        exact hfixA j _ (by simp [hj])
      have hv1 := srcEval_betaN vs (by rw [hal]; exact hlam) hfixL va hv
      -- the substitutions of the data and the function-typed parameters
      let Φ := funPhi ps Ts vs
      let θ := dataSubst ps Ts vs
      let ρ' : Env := bindParams [] ps ws
      have hdnd : (dom Φ).Nodup := dom_funPhi_nodup hnd
      have hρj : ∀ (j : Nat) q w, ps[j]? = some q → ws[j]? = some w → ρ'.find? q = some w :=
        fun j q w hq hw => lk_bind_mem ps ws [] hnd j q w hq hw
      have hsr : SubstRel σ C θ ρ' := by
        intro q b hq
        obtain ⟨j, h1, h2, h3⟩ := mem_dataSubst (sfind_dataSubst_mem hq)
        obtain ⟨hjT, -⟩ := List.getElem?_eq_some_iff.mp h2
        have hjw : j < ws.length := by rw [hwl]; exact hjT
        have hok := hrel j none b ws[j] h2 h3 (by simp [hjw])
        exact ⟨hok.1, ws[j], hρj j q _ h1 (by simp [hjw]), hok.2⟩
      have hΦ : FRelH σ C P Φ ρ' := by
        intro q t b hm
        obtain ⟨j, h1, h2, h3⟩ := mem_funPhi hm
        obtain ⟨hjT, -⟩ := List.getElem?_eq_some_iff.mp h2
        have hjw : j < ws.length := by rw [hwl]; exact hjT
        have hok := hrel j (some t) b ws[j] h2 h3 (by simp [hjw])
        exact ⟨hok.1, ws[j], hρj j q _ h1 (by simp [hjw]), hok.2⟩
      have hθp : ∀ (j : Nat) q f, ps[j]? = some q → vs[j]? = some f →
          sfind (phiSubst Φ ++ θ) q = some f := by
        intro j q f hq hfj
        obtain ⟨hjp, -⟩ := List.getElem?_eq_some_iff.mp hq
        have hjT : j < Ts.length := by rw [← hpsl]; exact hjp
        cases ht : Ts[j] with
        | none =>
          have ht' : Ts[j]? = some none := by simp [hjT, ht]
          rw [sfind_phi_data (not_dom_funPhi hnd hq ht')]
          exact sfind_dataSubst hnd j hq ht' hfj
        | some t =>
          have ht' : Ts[j]? = some (some t) := by simp [hjT, ht]
          exact sfind_phi_fun hdnd (funPhi_of j hq ht' hfj)
      have hsubE : substF (phiSubst Φ ++ θ) 0 E = E :=
        (substF_ext E 0 (fun q hq => by rw [hocc q] at hq; cases hq)).trans (substF_nil E 0)
      have hv' : SrcEval σ C (substF (phiSubst Φ ++ θ) 0 (betaN E (ps.map .fvar))) va := by
        rw [substF_betaN E ps vs (by rw [hpsl, hal]) (by rw [hpsl]; exact hlam) hθp, hsubE]
        exact hv1
      have hsz' : SzOK ⟨none, [p], [], [], []⟩ θ (Total.vsz a) := by
        refine ⟨fun y hy => ?_, fun y hy => by cases hy⟩
        simp only [List.mem_singleton] at hy; subst hy
        exact ⟨a, sfind_dataSubst hnd i hpi hTi ha, Nat.le_refl _⟩
      have hH : CallSemH σ C P g us Ts
          (fun as => ∃ b, as[i]? = some b ∧ Total.vsz b < Total.vsz a) := by
        intro as2 ws2 va2 hal2 hwl2 hrel2 ⟨b, hb2, hs2⟩ hev2
        exact ih as2 ws2 va2 hal2 hwl2 hrel2 ⟨b, hb2, by omega⟩ hev2
      obtain ⟨n, w, hrun, hvr⟩ := hbody vs hal θ ρ' (Total.vsz a) va
        (fun _ hq => by cases hq) (fun _ _ hq => by cases hq) hsr hsz' hH hΦ
        (Or.inl (hfr ws)) hv'
      exact ⟨n + 2, w, constApp_of_body hpc hd hb hpos (by rw [hwl, hlen]) hrun, hvr⟩
  intro as ws va hal hwl hrel _ hev
  have hidx : i < as.length := by
    have := (List.getElem?_eq_some_iff.mp hTi).1; omega
  exact key (Total.vsz as[i] + 1) as ws va hal hwl hrel ⟨as[i], by simp [hidx], by omega⟩ hev

end LcnfProof.Init.FunCallH
