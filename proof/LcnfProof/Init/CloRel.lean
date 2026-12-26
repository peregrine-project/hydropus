import LcnfProof.Keq.Target
import LcnfProof.Clock
import LcnfProof.Total.RTy
import EraseProof.Simulation.Iota

/-!
# A logical relation for closures

`VRel` (`Keq/Target.lean`) relates a kernel value to an LCNF value of data: numbers, constructor
spines, erased values. A local function or a global function used as a value (an argument, a field,
a variable applied later) has no case in it: a closure is related to a kernel function when it
sends related arguments to related results, and an inductive predicate with that case would have
`VRel` to the left of an arrow in its own premise.

`LRel` defines the relation by recursion on a run-time type with function types (`FTy`), as the
logical relations of Tait and of the closure conversion of CertiRocq (`cc_log_rel`): at a data type
it is `VRel` (with the run-time type `RTy` where one is given), at a function type `a ⇒ b`
a kernel value `f` and an LCNF value `w` are related when, for every argument `x` related to `u` at
`a` that is an evaluation result (`SimIota.Res`), every value of `f x` is related at `b` to the
result of `applyVal P n w [u]` at some clock `n`. `FTy` is not recursive through a function space,
so no step index is needed: the definition is structural in the type.

The fundamental lemma has two halves. Application (`LRel.appN`): a function related at
`a₁ ⇒ … ⇒ aₖ ⇒ b` applied at once to `k` related arguments, as LCNF applies a variable
(`let r := f x₁ … xₖ`), gives a result related at `b`; it rests on `applyVal_append`, the
application to `us ++ vs` as the application to `us` followed by the application of its result to
`vs`. Creation (`Init/CloSim.lean`): a closure whose body the code relation relates to the body of
a kernel λ is related to the λ at the function type.
-/

open Lean Lean.Compiler.LCNF EraseProof Erasure

namespace LcnfProof.Init.CloRel

open LcnfProof LcnfProof.Keq

/-! ## Application to a concatenation -/

theorem res_bind_ok {α β} {x : Res α} {f : α → Res β} {b : β} (h : (x >>= f) = .ok b) :
    ∃ a, x = .ok a ∧ f a = .ok b := by
  match x, h with
  | .ok a, h => exact ⟨a, rfl, h⟩

theorem applyVal_nil_ok {P : Prog} {n : Nat} {v w : Val} (h : applyVal P n v [] = .ok w) :
    w = v := by
  cases n with
  | zero => simp [applyVal] at h
  | succ n => simp only [applyVal] at h; cases h; rfl

/-- `bindParams` on a split of the parameters. -/
theorem bindParams_split (ρ : Env) (ps : List FVarId) (us ws : List Val) (h : us.length ≤ ps.length) :
    bindParams (bindParams ρ (ps.take us.length) us) (ps.drop us.length) ws =
      bindParams ρ ps (us ++ ws) := by
  simp only [bindParams]
  have hz : (ps.take us.length ++ ps.drop us.length).zip (us ++ ws) =
      (ps.take us.length).zip us ++ (ps.drop us.length).zip ws :=
    List.zip_append (by simp; omega)
  rw [List.take_append_drop] at hz
  rw [hz, List.reverse_append, List.append_assoc]

/-- **Application to a concatenation.** Applying `w` to `us` and the result to `vs` is applying `w`
to `us ++ vs`, at a larger clock. -/
theorem applyVal_append {P : Prog} :
    ∀ (n : Nat) {w : Val} {us vs : List Val} {r1 r : Val} {m : Nat},
      applyVal P n w us = .ok r1 → applyVal P m r1 vs = .ok r →
      ∃ k, applyVal P k w (us ++ vs) = .ok r
  | 0, _, _, _, _, _, _, h, _ => by simp [applyVal] at h
  | n + 1, w, [], vs, r1, r, m, h1, h2 => by
    obtain rfl := applyVal_nil_ok h1
    exact ⟨m, h2⟩
  | n + 1, w, u :: us, [], r1, r, m, h1, h2 => by
    obtain rfl := applyVal_nil_ok h2
    exact ⟨n + 1, by simpa using h1⟩
  | n + 1, w, u :: us, v :: vs, r1, r, m, h1, h2 => by
    cases w with
    | erased =>
      simp only [applyVal] at h1
      cases h1
      cases m with
      | zero => simp [applyVal] at h2
      | succ m =>
        simp only [applyVal] at h2
        cases h2
        exact ⟨1, by simp [applyVal]⟩
    | clo ρ ps body =>
      simp only [applyVal] at h1
      split at h1
      · rename_i hlt
        cases h1
        cases m with
        | zero => simp [applyVal] at h2
        | succ m =>
          simp only [applyVal] at h2
          split at h2
          · rename_i hlt2
            cases h2
            refine ⟨1, ?_⟩
            have hl : ((u :: us) ++ (v :: vs)).length < ps.length := by
              simp at hlt hlt2 ⊢; omega
            show applyVal P _ _ (u :: (us ++ v :: vs)) = _
            simp only [applyVal]
            rw [show (u :: (us ++ v :: vs)) = (u :: us) ++ (v :: vs) from rfl]
            rw [if_pos hl]
            have hs := bindParams_split ρ (ps.take ((u :: us) ++ (v :: vs)).length)
              (u :: us) (v :: vs) (by simp at hl ⊢; omega)
            rw [← hs]
            have hlen : ((u :: us) ++ (v :: vs)).length = (u :: us).length + (v :: vs).length := by
              simp; omega
            rw [List.take_take, List.drop_take, List.drop_drop, hlen,
              Nat.min_eq_left (by omega), Nat.add_sub_cancel_left]
          · rename_i hge2
            obtain ⟨r0, hr0, hap⟩ := res_bind_ok h2
            refine ⟨max n m + 1, ?_⟩
            have hl : ¬ ((u :: us) ++ (v :: vs)).length < ps.length := by
              simp at hlt hge2 ⊢; omega
            show applyVal P _ _ (u :: (us ++ v :: vs)) = _
            simp only [applyVal]
            rw [show (u :: (us ++ v :: vs)) = (u :: us) ++ (v :: vs) from rfl]
            rw [if_neg hl]
            have hlu : (u :: us).length ≤ ps.length := by simp at hlt ⊢; omega
            have htk : ((u :: us) ++ (v :: vs)).take ps.length =
                (u :: us) ++ (v :: vs).take (ps.drop (u :: us).length).length := by
              rw [List.take_append, List.take_of_length_le hlu]
              congr 2
              simp
            have hdr : ((u :: us) ++ (v :: vs)).drop ps.length =
                (v :: vs).drop (ps.drop (u :: us).length).length := by
              rw [List.drop_append, List.drop_eq_nil_of_le hlu, List.nil_append]
              congr 1
              simp
            rw [htk, hdr, ← bindParams_split ρ ps (u :: us) _ hlu,
              evalCode_mono hr0 (show m ≤ max n m by omega)]
            exact applyVal_mono hap (by omega)
      · rename_i hge
        obtain ⟨r0, hr0, hap⟩ := res_bind_ok h1
        have hlen : ps.length ≤ (u :: us).length := by simp at hge ⊢; omega
        obtain ⟨k, hk⟩ := applyVal_append n hap h2
        refine ⟨max n k + 1, ?_⟩
        show applyVal P _ _ (u :: (us ++ v :: vs)) = _
        simp only [applyVal]
        rw [show (u :: (us ++ v :: vs)) = (u :: us) ++ (v :: vs) from rfl]
        rw [if_neg (by simp at hge ⊢; omega)]
        rw [List.take_append_of_le_length hlen, evalCode_mono hr0 (show n ≤ max n k by omega),
          List.drop_append_of_le_length hlen]
        exact applyVal_mono hk (by omega)
    | fn c args =>
      simp only [applyVal] at h1
      split at h1
      · rename_i d hd
        split at h1
        · rename_i body hb
          split at h1
          · rename_i hlt
            cases h1
            cases m with
            | zero => simp [applyVal] at h2
            | succ m =>
              simp only [applyVal, hd, hb] at h2
              refine ⟨m + 1, ?_⟩
              show applyVal P _ _ (u :: (us ++ v :: vs)) = _
              simp only [applyVal, hd, hb]
              simpa [List.append_assoc] using h2
          · rename_i hge
            obtain ⟨r0, hr0, hap⟩ := res_bind_ok h1
            have hlen : d.params.size ≤ (args ++ u :: us).length := by simp at hge ⊢; omega
            obtain ⟨k, hk⟩ := applyVal_append n hap h2
            refine ⟨max n k + 1, ?_⟩
            show applyVal P _ _ (u :: (us ++ v :: vs)) = _
            simp only [applyVal, hd, hb]
            rw [show args ++ (u :: (us ++ v :: vs)) = (args ++ u :: us) ++ v :: vs by simp]
            rw [if_neg (by simp at hge ⊢; omega)]
            rw [List.take_append_of_le_length hlen, evalCode_mono hr0 (show n ≤ max n k by omega),
              List.drop_append_of_le_length hlen]
            exact applyVal_mono hk (by omega)
        · cases h1
      · rename_i hd
        split at h1
        · rename_i ar f hp
          split at h1
          · rename_i hlt
            cases h1
            cases m with
            | zero => simp [applyVal] at h2
            | succ m =>
              simp only [applyVal, hd, hp] at h2
              refine ⟨m + 1, ?_⟩
              show applyVal P _ _ (u :: (us ++ v :: vs)) = _
              simp only [applyVal, hd, hp]
              simpa [List.append_assoc] using h2
          · rename_i hge
            obtain ⟨r0, hr0, hap⟩ := res_bind_ok h1
            have hlen : ar ≤ (args ++ u :: us).length := by simp at hge ⊢; omega
            obtain ⟨k, hk⟩ := applyVal_append n hap h2
            refine ⟨max n k + 1, ?_⟩
            show applyVal P _ _ (u :: (us ++ v :: vs)) = _
            simp only [applyVal, hd, hp]
            rw [show args ++ (u :: (us ++ v :: vs)) = (args ++ u :: us) ++ v :: vs by simp]
            rw [if_neg (by simp at hge ⊢; omega)]
            rw [List.take_append_of_le_length hlen, hr0, List.drop_append_of_le_length hlen]
            exact applyVal_mono hk (by omega)
        · cases h1
    | nat _ => simp [applyVal] at h1
    | str _ => simp [applyVal] at h1
    | ctor _ _ => simp [applyVal] at h1

theorem applyVal_cons {P : Prog} {n : Nat} {w u : Val} {vs : List Val} {r1 r : Val} {m : Nat}
    (h1 : applyVal P n w [u] = .ok r1) (h2 : applyVal P m r1 vs = .ok r) :
    ∃ k, applyVal P k w (u :: vs) = .ok r :=
  applyVal_append n h1 h2

/-! ## Run-time types with functions and the relation -/

/-- Run-time types: data (any value of `VRel`, or a value of a run-time type of the total LCNF front),
functions, and the values of a constructor `c` whose fields have run-time types `fs` (a structure
with function-typed fields, such as an instance `HAdd.mk f`). -/
inductive FTy where
  | data (t : Option Total.RTy)
  | arr (a b : FTy)
  | ctor (c : Name) (fs : List FTy)
  deriving Inhabited

/-- `a₁ ⇒ … ⇒ aₖ ⇒ b`. -/
def FTy.arrs : List FTy → FTy → FTy
  | [], b => b
  | a :: as, b => .arr a (FTy.arrs as b)

/-- The number of leading arrows of a run-time type. -/
def arrArity : FTy → Nat
  | .arr _ b => arrArity b + 1
  | _ => 0

/-- A kernel field of function type is a λ with at least as many leading binders as the type has
arrows (the kernel term of a function-typed variable, as for the parameters and closures of
`FSem`), so that a partial application of it evaluates to a λ again. Counterpart: CertiRocq's
`cc_approx_val` at `Vfun` relates a closure whatever its arity; there the arity is in the
closure's code, here in the kernel λ. -/
def LamOK : FTy → Expr → Prop
  | .arr a r, e => (∃ n T b bi, e = .lam n T b bi) ∧ arrArity (.arr a r) ≤ lamArity e
  | _, _ => True

mutual
/-- **The logical relation**, by recursion on the type. At a constructor type `ctor c fs` a kernel
constructor spine `c ps as` (the parameters `ps` results) and an LCNF constructor value with erased
parameters are related when the fields are related field by field (`LRelF`). -/
def LRel (σ : EvalEnv) (C : Expr → Expr → Prop) (P : Prog) : FTy → Expr → Val → Prop
  | .data none, e, w => VRel σ e w
  | .data (some t), e, w => VRel σ e w ∧ Total.HasTy t w
  | .arr a b, f, w => ∀ x u, SimIota.Res σ C x → LRel σ C P a x u →
      ∀ v, SrcEval σ C (.app f x) v → SimIota.Res σ C v → ∃ n r, applyVal P n w [u] = .ok r ∧ LRel σ C P b v r
  | .ctor c fs, e, w => ∃ (cv : ConstructorVal) (us : List Level) (ps as : List Expr) (ws : List Val),
      findDecl σ.decls c = some (.ctorInfo cv) ∧ σ.propInd cv.induct = false ∧
      P.ctor? c = some (cv.numParams, cv.numFields) ∧ c ≠ ``Nat.zero ∧ c ≠ ``Nat.succ ∧
      ps.length = cv.numParams ∧ as.length = cv.numFields ∧ (∀ a ∈ ps, SimIota.Res σ C a) ∧
      e = mkAppN (.const c us) (ps ++ as).toArray ∧
      w = .ctor c (List.replicate cv.numParams .erased ++ ws) ∧ LRelF σ C P fs as ws
/-- Fields related type by type, each kernel field a result, a λ at a function type. -/
def LRelF (σ : EvalEnv) (C : Expr → Expr → Prop) (P : Prog) : List FTy → List Expr → List Val → Prop
  | [], [], [] => True
  | t :: ts, a :: as, w :: ws =>
    SimIota.Res σ C a ∧ LamOK t a ∧ LRel σ C P t a w ∧ LRelF σ C P ts as ws
  | _, _, _ => False
end

/-- Arguments and values related type by type. -/
inductive LRelL (σ : EvalEnv) (C : Expr → Expr → Prop) (P : Prog) : List FTy → List Expr → List Val → Prop
  | nil : LRelL σ C P [] [] []
  | cons {a : FTy} {x : Expr} {u : Val} {as : List FTy} {xs : List Expr} {us : List Val} :
      SimIota.Res σ C x → LRel σ C P a x u → LRelL σ C P as xs us →
      LRelL σ C P (a :: as) (x :: xs) (u :: us)

/-- The kernel application spine `f x₁ … xₖ` evaluates through the values of its prefixes: each
prefix `f x₁ … xᵢ` has a value that is a result, and the value of the next application is computed
from it. This is how `SrcEval` evaluates an application whose head is not a constant spine with a
rule of its own (`beta`, `appCong`); the simulation case of a function application supplies it. -/
inductive SpineEval (σ : EvalEnv) (C : Expr → Expr → Prop) : Expr → List Expr → Expr → Prop
  | nil {f : Expr} : SpineEval σ C f [] f
  | cons {f x g v : Expr} {xs : List Expr} : SrcEval σ C (.app f x) g → SimIota.Res σ C g →
      SpineEval σ C g xs v → SpineEval σ C f (x :: xs) v

/-- **The fundamental lemma, application.** A function related at `a₁ ⇒ … ⇒ aₖ ⇒ b` applied at once
to `k` related arguments (`applyVal P n w us`, as LCNF applies a variable) gives a result related at
`b` to the value of the kernel spine. -/
theorem LRel.appN {σ : EvalEnv} {C : Expr → Expr → Prop} {P : Prog} :
    ∀ {as : List FTy} {b : FTy} {f : Expr} {w : Val} {xs : List Expr} {us : List Val} {v : Expr},
      LRel σ C P (FTy.arrs as b) f w → LRelL σ C P as xs us → SpineEval σ C f xs v →
      ∃ n r, applyVal P n w us = .ok r ∧ LRel σ C P b v r
  | [], _, _, _, [], [], _, hf, .nil, .nil => ⟨1, _, rfl, hf⟩
  | a :: as, b, f, w, x :: xs, u :: us, v, hf, .cons hx hu hl, .cons hg hgr hs => by
    obtain ⟨n1, r1, h1, hr1⟩ := hf x u hx hu _ hg hgr
    obtain ⟨n2, r, h2, hr⟩ := LRel.appN hr1 hl hs
    obtain ⟨k, hk⟩ := applyVal_cons h1 h2
    exact ⟨k, r, hk, hr⟩

end LcnfProof.Init.CloRel
