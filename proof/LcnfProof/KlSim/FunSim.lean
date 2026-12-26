import LcnfProof.KlSim.FunRel
import LcnfProof.KlSim.Sim
import LcnfProof.KlSim.Rec

/-!
# Closures

A local function `fun f p := body; k` of LCNF evaluates to the closure `.clo ρ [p] body`; the
kernel front's λ□ term has the λ in place of `f` (`t = fsub [(f, λ b)] t'`). `lrelE_clo`: when the
body is related by `ECode` to the λ's body opened at `p` (`substl [.fvar p] b`), under the
invariants that hold where the `fun` is evaluated, the λ (with the substitution `θ` applied) and
the closure are related by `LRelE` at `data ⇒ data` (at `Nat ⇒ data` when `p` is a number). This
is the semantic core of the rule `letFun` (A19); its proof is `ecode_sim` on the body under the
substitution extended by the argument, as `fsem_fun` on kernel terms.
-/

open Lean Lean.Compiler.LCNF

namespace LcnfProof.KlSim
open EraseProof
open LcnfProof.Init.CloRel (FTy)
open LcnfProof.Total (RTy HasTy)

variable {T : Tab}

/-- The parameter type of a closure: a number when `nb`, else no assumption. -/
def parTy (nb : Bool) : FTy := if nb then .data (some .nat) else .data none

theorem lrelE_parTy {nb : Bool} {x : LBTerm} {u : Val} (h : LRelE T (parTy nb) x u) :
    VRelE T x u ∧ (nb = true → ∃ m, u = .nat m) := by
  cases nb with
  | false => exact ⟨h, fun e => by cases e⟩
  | true =>
    obtain ⟨h1, h2⟩ := h
    refine ⟨h1, fun _ => ?_⟩
    cases h2
    exact ⟨_, rfl⟩

theorem substl_one (x b : LBTerm) : substl (List.cons x List.nil) b = csubst x 0 b := rfl

/-- **A closure and the λ it compiles.** -/
theorem lrelE_clo (hN : NatOK T) {C : List (LBTerm × Name × Bool × List Bool)} {R nb : Bool}
    {D N : List FVarId} {K : List (FVarId × LBTerm)} {na : BinderName} {b : LBTerm} {p : FVarId}
    {body : Code .pure} {θ : List (FVarId × LBTerm)} {ρ : Env}
    (hb : ECode T C R (p :: D) (bindN N p nb) (dropK K p) (substl (List.cons (.fvar p) List.nil) b)
      body)
    (hpb : hasFVar p b = false) (hpC : FreshC C p) (hpty : T.ty p = none)
    (hI : Inv T D N θ ρ) (hT : TInv T D ρ) (hθ : ClosedS θ) (hK : KInv T K θ)
    (hC : ∀ e ∈ C, CallOK T (fsub θ e.1) e.2.1 e.2.2.1 e.2.2.2)
    (hcl : closedn 0 (fsub θ (.lambda na b)) = true) :
    LRelE T (.arr (parTy nb) (.data none)) (fsub θ (.lambda na b))
      (.clo ρ (List.cons p List.nil) body) := by
  refine ⟨hcl, fun x u hx r hr => ?_⟩
  obtain ⟨hxu, hnb⟩ := lrelE_parTy hx
  rw [fsub_lambda] at hr
  have hr1 := beta_inv (fun a' h => VRelE.eq_of_eval hN hxu h) hr
  have hxc := VRelE.closed hxu
  have e1 : fsub ((p, x) :: θ) (substl (List.cons (.fvar p) List.nil) b) =
      substl (List.cons x List.nil) (fsub θ b) := by
    have := fsub_fields (ps := List.cons p List.nil) (fs := List.cons x List.nil) (b := b) hθ
      (by simp) rfl (by simp [hxc]) (by simpa using hpb)
    simpa using this
  rw [← substl_one, ← e1] at hr1
  have hI' := inv_bind hI p hxu nb hnb
  have hT' : TInv T (p :: D) ((p, u) :: ρ) := by
    intro y hy t ht
    by_cases hyp : y = p
    · subst hyp; rw [hpty] at ht; cases ht
    · have hy' : y ∈ D := by simpa [hyp] using hy
      obtain ⟨w', h1, h2⟩ := hT y hy' t ht
      exact ⟨w', by rw [find?_eq, afind_cons_ne _ _ hyp, ← find?_eq]; exact h1, h2⟩
  have hθ' := closedS_cons hθ p hxc
  have hK' : KInv T (dropK K p) ((p, x) :: θ) := kinv_drop hK p x
  have hC' : ∀ e ∈ C, CallOK T (fsub ((p, x) :: θ) e.1) e.2.1 e.2.2.1 e.2.2.2 := by
    intro e he
    rw [fsub_cons_not (hpC e he)]
    exact hC e he
  obtain ⟨n, w, h1, h2, -, -⟩ := ecode_sim hN hb ((p, x) :: θ) ((p, u) :: ρ) r hI' hT' hθ' hK' hC' hr1
  refine ⟨n + 2, w, ?_, h2⟩
  have h1' := evalCode_mono h1 (Nat.le_succ n)
  simp only [applyVal, List.length_cons, List.length_nil, Nat.lt_irrefl, ite_false,
    bindParams, List.take, List.zip_cons_cons, List.zip_nil_left, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.drop]
  rw [List.singleton_append, h1']; rfl


mutual
theorem hasFVar_fmap {g : FVarId → LBTerm} {y : FVarId} :
    ∀ (t : LBTerm), (∀ x, hasFVar x t = true → hasFVar y (g x) = false) →
      hasFVar y (fmap g t) = false
  | .box, _ | .bvar _, _ | .const _, _ | .prim _, _ => rfl
  | .fvar x, H => by simp only [fmap]; exact H x (by simp [hasFVar])
  | .lambda _ b, H => by
    simp only [fmap, hasFVar]; exact hasFVar_fmap b fun x hx => H x (by simpa [hasFVar] using hx)
  | .letIn _ b b', H => by
    simp only [fmap, hasFVar, Bool.or_eq_false_iff]
    exact ⟨hasFVar_fmap b fun x hx => H x (by simp [hasFVar, hx]),
      hasFVar_fmap b' fun x hx => H x (by simp [hasFVar, hx])⟩
  | .app u v, H => by
    simp only [fmap, hasFVar, Bool.or_eq_false_iff]
    exact ⟨hasFVar_fmap u fun x hx => H x (by simp [hasFVar, hx]),
      hasFVar_fmap v fun x hx => H x (by simp [hasFVar, hx])⟩
  | .construct _ _ args, H => by
    simp only [fmap, hasFVar]; exact hasFVarL_fmap args fun x hx => H x (by simpa [hasFVar] using hx)
  | .case _ c brs, H => by
    simp only [fmap, hasFVar, Bool.or_eq_false_iff]
    exact ⟨hasFVar_fmap c fun x hx => H x (by simp [hasFVar, hx]),
      hasFVarB_fmap brs fun x hx => H x (by simp [hasFVar, hx])⟩
  | .proj _ c, H => by
    simp only [fmap, hasFVar]; exact hasFVar_fmap c fun x hx => H x (by simpa [hasFVar] using hx)
  | .fix defs _, H => by
    simp only [fmap, hasFVar]; exact hasFVarD_fmap defs fun x hx => H x (by simpa [hasFVar] using hx)
theorem hasFVarL_fmap {g : FVarId → LBTerm} {y : FVarId} :
    ∀ (as : List LBTerm), (∀ x, hasFVarL x as = true → hasFVar y (g x) = false) →
      hasFVarL y (fmapL g as) = false
  | [], _ => rfl
  | a :: as, H => by
    simp only [fmapL, hasFVarL, Bool.or_eq_false_iff]
    exact ⟨hasFVar_fmap a fun x hx => H x (by simp [hasFVarL, hx]),
      hasFVarL_fmap as fun x hx => H x (by simp [hasFVarL, hx])⟩
theorem hasFVarB_fmap {g : FVarId → LBTerm} {y : FVarId} :
    ∀ (bs : List (List BinderName × LBTerm)), (∀ x, hasFVarB x bs = true → hasFVar y (g x) = false) →
      hasFVarB y (fmapB g bs) = false
  | [], _ => rfl
  | (_, b) :: bs, H => by
    simp only [fmapB, hasFVarB, Bool.or_eq_false_iff]
    exact ⟨hasFVar_fmap b fun x hx => H x (by simp [hasFVarB, hx]),
      hasFVarB_fmap bs fun x hx => H x (by simp [hasFVarB, hx])⟩
theorem hasFVarD_fmap {g : FVarId → LBTerm} {y : FVarId} :
    ∀ (ds : List (@FixDef LBTerm)), (∀ x, hasFVarD x ds = true → hasFVar y (g x) = false) →
      hasFVarD y (fmapD g ds) = false
  | [], _ => rfl
  | ⟨_, b, _⟩ :: ds, H => by
    simp only [fmapD, hasFVarD, Bool.or_eq_false_iff]
    exact ⟨hasFVar_fmap b fun x hx => H x (by simp [hasFVarD, hx]),
      hasFVarD_fmap ds fun x hx => H x (by simp [hasFVarD, hx])⟩
end

/-- A term whose free variables are data variables has none after the substitution. -/
theorem noFV_fsub {D N : List FVarId} {θ : List (FVarId × LBTerm)} {ρ : Env} (hI : Inv T D N θ ρ)
    {t : LBTerm} (ht : ∀ x, hasFVar x t = true → x ∈ D) : ∀ y, hasFVar y (fsub θ t) = false := by
  intro y
  rw [fsub_eq]
  refine hasFVar_fmap t fun x hx => ?_
  obtain ⟨v, w, h1, -, h3⟩ := hI.1 x (ht x hx)
  simp only [fsubF, h1, Option.getD_some]
  exact VRelE.noFV h3 y

/-! ## Code with function-typed variables -/

/-- The function-typed variables `Φ` stand for closed λ□ values (evaluating to themselves) related
by `LRelE` at their types. -/
def FInv (T : Tab) (Φ : List (FVarId × FTy)) (θ : List (FVarId × LBTerm)) (ρ : Env) : Prop :=
  ∀ f a, (f, a) ∈ Φ → ∃ v w, tfind θ f = some v ∧ ρ.find? f = some w ∧ LRelE T a v w ∧
    (∀ r, LBEval defaultFlags T.lenv v r → r = v) ∧ ∀ x, hasFVar x v = false

/-- `x` is not a variable of `Φ`. -/
def FreshΦ (Φ : List (FVarId × FTy)) (x : FVarId) : Prop := ∀ a, (x, a) ∉ Φ

/-- An argument of a call by its signature entry: data (`none`) or a function at `a`. -/
def ArgRel (T : Tab) : Option FTy → LBTerm → Val → Prop
  | none, v, w => VRelE T v w
  | some a, v, w => LRelE T a v w ∧ closedn 0 v = true ∧
      (∀ r, LBEval defaultFlags T.lenv v r → r = v) ∧ ∀ x, hasFVar x v = false

/-- `ArgRel` argument by argument. -/
inductive ArgsRel (T : Tab) : List (Option FTy) → List LBTerm → List Val → Prop
  | nil : ArgsRel T List.nil List.nil List.nil
  | cons {f : Option FTy} {v : LBTerm} {w : Val} {fs : List (Option FTy)} {vs : List LBTerm}
      {ws : List Val} : ArgRel T f v w → ArgsRel T fs vs ws → ArgsRel T (f :: fs) (v :: vs) (w :: ws)

/-- A call with function-typed arguments is simulated (`CallOK` with the signature `fs`: the
argument `i` is related at the function type `a` when `fs[i]? = some (some a)`). The callee's
code is related without run-time types. -/
def CallOKF (T : Tab) (hd : LBTerm) (g : Name) (b : Bool) (nb : List Bool) (fs : List (Option FTy)) :
    Prop :=
  ∀ (ρ : Env) (us : List Level) (args : Array (Arg .pure)) (as : List LBTerm) (ws : List Val)
    (v : LBTerm), argVals ρ args = .ok ws → ArgsRel T fs as ws → as.length = nb.length →
    (∀ i : Nat, nb[i]? = some true → ∃ m, ws[i]? = some (Val.nat m)) →
    LBEval defaultFlags T.lenv (mkApps hd as) v →
    ∃ n w, evalLet T.P n ρ (.const g us args) = .ok w ∧ VRelE T v w ∧ (b = true → ∃ m, w = .nat m)

/-- The calls with function-typed arguments: head, declaration, result flag, numeric parameters,
signature. -/
abbrev FCalls := List (LBTerm × Name × Bool × List Bool × List (Option FTy))

/-- `x` is not free in the heads of the calls `CF`. -/
def FreshCF (CF : FCalls) (x : FVarId) : Prop := ∀ e ∈ CF, hasFVar x e.1 = false

/-- An argument of a call with a signature: data as `EArg`, or a variable of `Φ` at its type. -/
inductive EArgF (D : List FVarId) (Φ : List (FVarId × FTy)) : Option FTy → LBTerm → Arg .pure → Prop
  | data {a : LBTerm} {arg : Arg .pure} : EArg D a arg → EArgF D Φ none a arg
  | fn {f : FVarId} {a : FTy} : (f, a) ∈ Φ → EArgF D Φ (some a) (.fvar f) (.fvar f)

/-- `EArgF` argument by argument. -/
inductive EArgsF (D : List FVarId) (Φ : List (FVarId × FTy)) :
    List (Option FTy) → List LBTerm → List (Arg .pure) → Prop
  | nil : EArgsF D Φ List.nil List.nil List.nil
  | cons {f : Option FTy} {a : LBTerm} {arg : Arg .pure} {fs : List (Option FTy)}
      {as : List LBTerm} {args : List (Arg .pure)} :
      EArgF D Φ f a arg → EArgsF D Φ fs as args → EArgsF D Φ (f :: fs) (a :: as) (arg :: args)

/-- The relation on code with a context `Φ` of function-typed variables (A19): `lift` (code that
uses no variable of `Φ`, related by `ECode`), `letFun` (a local function against a λ□ `λ`, the
body related by `ECode` with the parameter bound), `letApp` (`let r := f y` with `f` of `Φ`, against
the λ□ application at a strict position), `letCF` (a call with function-typed arguments, `CF`). -/
inductive ECodeF (T : Tab) (C : List (LBTerm × Name × Bool × List Bool)) (CF : FCalls) :
    List (FVarId × FTy) → Bool → List FVarId → List FVarId → List (FVarId × LBTerm) → LBTerm →
      Code .pure → Prop
  | lift {Φ : List (FVarId × FTy)} {R : Bool} {D N : List FVarId} {K : List (FVarId × LBTerm)}
      {t : LBTerm} {c : Code .pure} : ECode T C R D N K t c → ECodeF T C CF Φ R D N K t c
  | letFun {Φ : List (FVarId × FTy)} {R R' nb : Bool} {D N : List FVarId}
      {K : List (FVarId × LBTerm)} {t t' : LBTerm} {fd : FunDecl .pure} {k : Code .pure}
      {na : BinderName} {b : LBTerm} {p : FVarId} {sh : Purity.pure = Purity.pure} :
      funParams fd = List.cons p List.nil →
      ECode T C R' (p :: D) (bindN N p nb) (dropK K p) (substl (List.cons (.fvar p) List.nil) b)
        fd.value →
      hasFVar p b = false → FreshC C p → T.ty p = none → closedn 0 (.lambda na b) = true →
      (∀ x, hasFVar x b = true → x ∈ D) → fd.fvarId ∉ D → fd.fvarId ∉ N → FreshC C fd.fvarId → FreshCF CF fd.fvarId →
      FreshΦ Φ fd.fvarId →
      ECodeF T C CF ((fd.fvarId, .arr (parTy nb) (.data none)) :: Φ) R D N (dropK K fd.fvarId) t' k →
      t = fsub (List.cons (fd.fvarId, .lambda na b) List.nil) t' →
      ECodeF T C CF Φ R D N K t (.fun fd k sh)
  | letApp {Φ : List (FVarId × FTy)} {R nb : Bool} {D N : List FVarId}
      {K : List (FVarId × LBTerm)} {t t' : LBTerm} {d : LetDecl .pure} {k : Code .pure}
      {f y : FVarId} :
      d.value = .fvar f #[.fvar y] → (f, .arr (parTy nb) (.data none)) ∈ Φ → y ∈ D →
      (nb = true → y ∈ N) → FreshC C d.fvarId → FreshCF CF d.fvarId → FreshΦ Φ d.fvarId →
      T.ty d.fvarId = none → StrictAt d.fvarId t' →
      ECodeF T C CF Φ R (d.fvarId :: D) (bindN N d.fvarId false) (dropK K d.fvarId) t' k →
      t = fsub (List.cons (d.fvarId, .app (.fvar f) (.fvar y)) List.nil) t' →
      ECodeF T C CF Φ R D N K t (.let d k)
  | letCF {Φ : List (FVarId × FTy)} {R : Bool} {D N : List FVarId} {K : List (FVarId × LBTerm)}
      {t t' : LBTerm} {d : LetDecl .pure} {k : Code .pure} {h : LBTerm} {g : Name}
      {us : List Level} {as : List LBTerm} {args : Array (Arg .pure)} {b : Bool} {nb : List Bool}
      {fs : List (Option FTy)} :
      d.value = .const g us args → (h, g, b, nb, fs) ∈ CF → EArgsF D Φ fs as args.toList →
      as.length = nb.length →
      (∀ i : Nat, nb[i]? = some true → ∃ y, as[i]? = some (LBTerm.fvar y) ∧ y ∈ N) →
      FreshC C d.fvarId → FreshCF CF d.fvarId → FreshΦ Φ d.fvarId → T.ty d.fvarId = none →
      StrictAt d.fvarId t' →
      ECodeF T C CF Φ R (d.fvarId :: D) (bindN N d.fvarId b) (addK K d.fvarId (mkApps h as)) t' k →
      t = fsub (List.cons (d.fvarId, mkApps h as) List.nil) t' →
      ECodeF T C CF Φ R D N K t (.let d k)
  | unfoldF {Φ : List (FVarId × FTy)} {R : Bool} {D N : List FVarId} {K : List (FVarId × LBTerm)}
      {kn : Kername} {cb : ConstantBody} {B : LBTerm} {as : List LBTerm} {c : Code .pure} :
      lookupConst T.lenv kn = some cb → cb.cst_body = some B → (∀ x, hasFVar x B = false) →
      ECodeF T C CF Φ R D N K (mkApps B as) c → ECodeF T C CF Φ R D N K (mkApps (.const kn) as) c
  | betaF {Φ : List (FVarId × FTy)} {R : Bool} {D N : List FVarId} {K : List (FVarId × LBTerm)}
      {na : BinderName} {b a w : LBTerm} {as : List LBTerm} {c : Code .pure} :
      EArgV T D a w → ECodeF T C CF Φ R D N K (mkApps (csubst w 0 b) as) c →
      ECodeF T C CF Φ R D N K (mkApps (.app (.lambda na b) a) as) c
  | casesF {Φ : List (FVarId × FTy)} {R : Bool} {D N : List FVarId} {K : List (FVarId × LBTerm)}
      {ind : InductiveId} {pars : Nat} {brs : List (List BinderName × LBTerm)} {cs : Cases .pure} :
      cs.discr ∈ D → ind ≠ T.iid → indIsPropAndPars T.lenv ind = some (false, pars) →
      (∀ c br, brs[c]? = some br → ∃ name ps code, T.cn ind c = some name ∧
        altFor cs.alts.toList name = some (ps, code) ∧ ps.length = br.1.length ∧ ps.Nodup ∧
        (∀ p ∈ ps, hasFVar p br.2 = false) ∧ (∀ p ∈ ps, p ∉ N) ∧ (∀ p ∈ ps, FreshC C p) ∧
        (∀ p ∈ ps, FreshCF CF p) ∧ (∀ p ∈ ps, FreshΦ Φ p) ∧ (∀ p ∈ ps, T.ty p = none)) →
      (∀ c br name ps code, brs[c]? = some br → T.cn ind c = some name →
        altFor cs.alts.toList name = some (ps, code) →
        ECodeF T C CF Φ R (ps ++ D) N (altK K cs.discr ind pars c ps)
          (substl (ps.map .fvar).reverse br.2) code) →
      ECodeF T C CF Φ R D N K (.case (ind, pars) (.fvar cs.discr) brs) (.cases cs)

theorem inv_fresh {D N : List FVarId} {θ : List (FVarId × LBTerm)} {ρ : Env} (h : Inv T D N θ ρ)
    {x : FVarId} (hD : x ∉ D) (hN : x ∉ N) (v : LBTerm) (w : Val) :
    Inv T D N ((x, v) :: θ) ((x, w) :: ρ) := by
  refine ⟨fun y hy => ?_, fun y hy => ?_⟩
  · have hyx : y ≠ x := fun e => hD (e ▸ hy)
    obtain ⟨v', w', h1, h2, h3⟩ := h.1 y hy
    exact ⟨v', w', by rw [tfind_eq, afind_cons_ne _ _ hyx]; exact h1,
      by rw [find?_eq, afind_cons_ne _ _ hyx]; exact h2, h3⟩
  · have hyx : y ≠ x := fun e => hN (e ▸ hy)
    obtain ⟨n, v', h1, h2, h3⟩ := h.2 y hy
    exact ⟨n, v', by rw [tfind_eq, afind_cons_ne _ _ hyx]; exact h1,
      by rw [find?_eq, afind_cons_ne _ _ hyx]; exact h2, h3⟩

theorem tinv_fresh {D : List FVarId} {ρ : Env} (h : TInv T D ρ) {x : FVarId} (hD : x ∉ D)
    (w : Val) : TInv T D ((x, w) :: ρ) := by
  intro y hy u hu
  have hyx : y ≠ x := fun e => hD (e ▸ hy)
  obtain ⟨w', h1, h2⟩ := h y hy u hu
  exact ⟨w', by rw [find?_eq, afind_cons_ne _ _ hyx]; exact h1, h2⟩

theorem finv_fresh {Φ : List (FVarId × FTy)} {θ : List (FVarId × LBTerm)} {ρ : Env}
    (h : FInv T Φ θ ρ) {x : FVarId} (hx : FreshΦ Φ x) (v : LBTerm) (w : Val) :
    FInv T Φ ((x, v) :: θ) ((x, w) :: ρ) := by
  intro f a hf
  have hfx : f ≠ x := fun e => hx a (e ▸ hf)
  obtain ⟨v', w', h1, h2, h3⟩ := h f a hf
  exact ⟨v', w', by rw [tfind_eq, afind_cons_ne _ _ hfx]; exact h1,
    by rw [find?_eq, afind_cons_ne _ _ hfx]; exact h2, h3⟩

theorem eargsF_sound {D : List FVarId} {Φ : List (FVarId × FTy)} {θ : List (FVarId × LBTerm)}
    {ρ : Env} (hD : ∀ x ∈ D, ∃ v w, tfind θ x = some v ∧ ρ.find? x = some w ∧ VRelE T v w)
    (hF : FInv T Φ θ ρ) (hθ : ClosedS θ) :
    ∀ {fs : List (Option FTy)} {as : List LBTerm} {l : List (Arg .pure)}, EArgsF D Φ fs as l →
      ∃ ws, l.mapM (argVal ρ) = .ok ws ∧ ArgsRel T fs (as.map (fsub θ)) ws ∧
        ∀ (i : Nat) (y : FVarId), as[i]? = some (LBTerm.fvar y) → ws[i]? = ρ.find? y
  | _, _, _, .nil => ⟨[], rfl, .nil, by simp⟩
  | _, _, _, .cons (f := fo) (a := a) (arg := arg) ha hs => by
    obtain ⟨ws, hws, hrel, hix⟩ := eargsF_sound hD hF hθ hs
    have : ∃ w, argVal ρ arg = .ok w ∧ ArgRel T fo (fsub θ a) w ∧
        ∀ y, a = .fvar y → w = ρ.find? y := by
      cases ha with
      | data ha =>
        cases ha with
        | fvar hy =>
          obtain ⟨v, w, hv, hw, hr⟩ := hD _ hy
          exact ⟨w, by simp [argVal, hw, Res.ofOption], by rw [fsub_fvar_of hv]; exact hr,
            fun y e => by cases e; rw [hw]⟩
        | box hne =>
          refine ⟨.erased, ?_, .box, fun y e => by cases e⟩
          cases arg with
          | fvar y => exact absurd rfl (hne y)
          | erased => rfl
          | type _ _ => rfl
      | @fn f a' hf =>
        obtain ⟨v, w, hv, hw, hr, hse, hnf⟩ := hF f a' hf
        refine ⟨w, by simp [argVal, hw, Res.ofOption], ?_, fun y e => by cases e; rw [hw]⟩
        rw [fsub_fvar_of hv]
        exact ⟨hr, hθ f v hv, hse, hnf⟩
    obtain ⟨w, hw, hr, hy⟩ := this
    refine ⟨w :: ws, ?_, .cons hr hrel, ?_⟩
    · rw [List.mapM_cons, hw, hws]; rfl
    · intro i y hi
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hi ⊢
        exact hy y hi
      | succ i => simpa using hix i y (by simpa using hi)

/-- **The simulation with function-typed variables.** -/
theorem ecode_simF (hN : NatOK T) {C : List (LBTerm × Name × Bool × List Bool)} {CF : FCalls} :
    ∀ {Φ : List (FVarId × FTy)} {R : Bool} {D N : List FVarId} {K : List (FVarId × LBTerm)}
      {t : LBTerm} {c : Code .pure}, ECodeF T C CF Φ R D N K t c →
      ∀ (θ : List (FVarId × LBTerm)) (ρ : Env) (v : LBTerm), Inv T D N θ ρ → TInv T D ρ →
        FInv T Φ θ ρ → ClosedS θ → KInv T K θ →
        (∀ e ∈ C, CallOK T (fsub θ e.1) e.2.1 e.2.2.1 e.2.2.2) →
        (∀ e ∈ CF, CallOKF T (fsub θ e.1) e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2) →
        LBEval defaultFlags T.lenv (fsub θ t) v →
        ∃ n w, evalCode T.P n ρ c = .ok w ∧ VRelE T v w ∧ (R = true → ∃ m, w = .nat m) := by
  intro Φ R D N K t c0 hc
  induction hc with
  | lift h =>
    intro θ ρ v hI hT _ hθ hK hC _ hev
    obtain ⟨n, w, h1, h2, h3, -⟩ := ecode_sim hN h θ ρ v hI hT hθ hK hC hev
    exact ⟨n, w, h1, h2, h3⟩
  | @letFun Φ R R' nb D N K t t' fd k na b p sh hps hb hpb hpC hpty hcl hfv hfD hfN hfC hfCF hfΦ _ ht ih =>
    intro θ ρ v hI hT hF hθ hK hC hCF hev
    subst ht
    rw [fsub_fsub1] at hev
    have hcl' := closedn_fsub hθ hcl
    have hL := lrelE_clo hN hb hpb hpC hpty hI hT hθ hK hC hcl'
    rw [← hps] at hL
    have hF' : FInv T ((fd.fvarId, .arr (parTy nb) (.data none)) :: Φ)
        ((fd.fvarId, fsub θ (.lambda na b)) :: θ)
        ((fd.fvarId, .clo ρ (funParams fd) fd.value) :: ρ) := by
      intro f a hf
      rcases List.mem_cons.mp hf with e | hf
      · cases e
        refine ⟨_, _, by rw [tfind_eq, afind_cons_self], by rw [find?_eq, afind_cons_self], hL,
          fun r hr => ?_, ?_⟩
        · rw [fsub_lambda] at hr ⊢
          exact lambda_eval hr
        · exact noFV_fsub hI (t := .lambda na b) (fun x hx => hfv x (by simpa [hasFVar] using hx))
      · exact finv_fresh hF hfΦ _ _ f a hf
    obtain ⟨n, w, h1, h2, h3⟩ := ih _ _ v (inv_fresh hI hfD hfN _ _) (tinv_fresh hT hfD _) hF'
      (closedS_cons hθ _ hcl') (kinv_drop hK _ _)
      (fun e he => by rw [fsub_cons_not (hfC e he)]; exact hC e he)
      (fun e he => by rw [fsub_cons_not (hfCF e he)]; exact hCF e he) hev
    exact ⟨n + 1, w, by simp only [evalCode]; exact h1, h2, h3⟩
  | @letApp Φ R nb D N K t t' d k f y hd hf hy hyN hrC hrCF hrΦ hrty hs _ ht ih =>
    intro θ ρ v hI hT hF hθ hK hC hCF hev
    subst ht
    rw [fsub_fsub1] at hev
    obtain ⟨sv, hsv, hev'⟩ := strict_eval hs θ hev
    obtain ⟨vf, wf, f1, f2, f3, -⟩ := hF f _ hf
    obtain ⟨vy, wy, y1, y2, y3⟩ := hI.1 y hy
    rw [fsub_app, fsub_fvar_of f1, fsub_fvar_of y1] at hsv
    have hya : LRelE T (parTy nb) vy wy := by
      cases nb with
      | false => exact y3
      | true =>
        obtain ⟨m, v', g1, g2, g3⟩ := hI.2 y (hyN rfl)
        rw [y2] at g2; cases g2
        exact ⟨y3, .nat m⟩
    obtain ⟨n1, r', a1, a2⟩ := f3.2 vy wy hya sv hsv
    have hlet : evalLet T.P (n1 + 1) ρ d.value = .ok r' := by
      rw [hd]; simp only [evalLet, argVals_one y2, f2]; exact a1
    have hT' := tinv_bind hT d.fvarId (w := r') (fun u hu => by rw [hrty] at hu; cases hu)
    obtain ⟨n, w, h1, h2, h3⟩ := ih _ _ v (inv_bind hI _ a2 false (fun e => by cases e)) hT'
      (finv_fresh hF hrΦ _ _) (closedS_cons hθ _ a2.closed) (kinv_drop hK _ _)
      (fun e he => by rw [fsub_cons_not (hrC e he)]; exact hC e he)
      (fun e he => by rw [fsub_cons_not (hrCF e he)]; exact hCF e he) hev'
    exact ⟨_, w, evalCode_let hlet h1, h2, h3⟩
  | @letCF Φ R D N K t t' d k h g us as args b nb fs hd hcall hargs hal hnb hrC hrCF hrΦ hrty hs _ ht ih =>
    intro θ ρ v hI hT hF hθ hK hC hCF hev
    subst ht
    rw [fsub_fsub1] at hev
    obtain ⟨sv, hsv, hev'⟩ := strict_eval hs θ hev
    obtain ⟨ws, hws, hrel, hix⟩ := eargsF_sound hI.1 hF hθ hargs
    rw [fsub_mkApps] at hsv
    have hnat : ∀ i : Nat, _ → ∃ m, ws[i]? = some (Val.nat m) := fun i hi => by
      obtain ⟨y, hy, hyN⟩ := hnb i hi
      obtain ⟨m, _, _, hm, _⟩ := hI.2 y hyN
      exact ⟨m, by rw [hix i y hy, hm]⟩
    obtain ⟨n1, w, hw, hr, hb⟩ :=
      hCF _ hcall ρ _ _ _ ws sv hws hrel (by simpa using hal) hnat hsv
    have hT' := tinv_bind hT d.fvarId (w := w) (fun u hu => by rw [hrty] at hu; cases hu)
    obtain ⟨n, w', h1, h2, h3⟩ := ih _ _ v (inv_bind hI _ hr _ hb) hT' (finv_fresh hF hrΦ _ _)
      (closedS_cons hθ _ hr.closed)
      (kinv_add hK _ _ _ (by rw [fsub_mkApps]; exact hsv))
      (fun e he => by rw [fsub_cons_not (hrC e he)]; exact hC e he)
      (fun e he => by rw [fsub_cons_not (hrCF e he)]; exact hCF e he) hev'
    rw [← hd] at hw
    exact ⟨_, w', evalCode_let hw h1, h2, h3⟩
  | unfoldF hl hb hnf _ ih =>
    intro θ ρ v hI hT hF hθ hK hC hCF hev
    rw [fsub_mkApps] at hev
    refine ih θ ρ v hI hT hF hθ hK hC hCF ?_
    rw [fsub_mkApps, fsub_noFV hnf]
    exact mkApps_congr (fun r hr => const_inv hl hb hr) _ _ hev
  | betaF ha _ ih =>
    intro θ ρ v hI hT hF hθ hK hC hCF hev
    rw [fsub_mkApps] at hev
    refine ih θ ρ v hI hT hF hθ hK hC hCF ?_
    rw [fsub_mkApps, fsub_eq, fmap_csubst (closedS_fsubF hθ), ← fsub_eq]
    exact mkApps_congr (fun r hr => beta_inv' (earg_eval hN hI ha) hr) _ _ hev
  | @casesF Φ R D N K ind pars brs cs hx hi hpr hex _ ih =>
    intro θ ρ v hI hT hF hθ hK hC hCF hev
    obtain ⟨v0, w0, h1, h2, h3⟩ := hI.1 _ hx
    rw [fsub_case, fsub_fvar_of h1] at hev
    cases hev with
    | @iota _ _ ci args _ _ _ _ _ e hd hcp hbr hlen hlen2 hred =>
      have e0 := VRelE.eq_of_eval hN h3 hd
      rw [← e0] at h3
      obtain ⟨name, np, nf, ws, mdecl, idecl, cdecl', rfl, hcn, _, _, hc, hl, hm, hcd, hlen', hrel⟩ :=
        h3.inv_ctor hi
      rw [fmapB_eq, List.getElem?_map] at hbr
      cases hb0 : brs[ci]? with
      | none => rw [hb0] at hbr; cases hbr
      | some br =>
        rw [hb0] at hbr
        cases hbr
        obtain ⟨name', ps, code, hcn', halt, hpl, hnd, hfr, hnN, hpC, hpCF, hpΦ, hpty⟩ := hex _ br hb0
        rw [hcn] at hcn'; cases hcn'
        have hpars : pars = np := by
          simp only [ctorIsPropParsDecl, hl, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hcp
          omega
        subst hpars
        have hfl : ps.length = (args.drop pars).length := by rw [hlen2, hpl]
        have hwl : ps.length = (ws.drop pars).length := by
          rw [hfl, List.length_drop, List.length_drop, hrel.length]
        have hfc : (args.drop pars).all (closedn 0) = true := by
          have := VRelEL.closed hrel
          simp only [List.all_eq_true] at this ⊢
          exact fun a ha => this a (List.mem_of_mem_drop ha)
        have hI' : Inv T (ps ++ D) N ((ps.zip (args.drop pars)).reverse ++ θ)
            ((ps.zip (ws.drop pars)).reverse ++ ρ) := by
          refine ⟨fun y hy => ?_, fun y hy => ?_⟩
          · by_cases hyp : y ∈ ps
            · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hyp
              refine ⟨_, _, by rw [tfind_eq, afind_zip_rev θ hnd hfl i hi],
                by rw [find?_eq, afind_zip_rev ρ hnd hwl i hi], ?_⟩
              exact (hrel.drop pars).get i _ _ (by simp) (by simp)
            · have hyD : y ∈ D := by simpa [hyp] using hy
              obtain ⟨v1, w1, g1, g2, g3⟩ := hI.1 y hyD
              exact ⟨v1, w1, by rw [tfind_eq, afind_zip_rev_not θ hfl hyp]; exact g1,
                by rw [find?_eq, afind_zip_rev_not ρ hwl hyp]; exact g2, g3⟩
          · have hyp : y ∉ ps := fun hm => hnN y hm hy
            obtain ⟨m, v1, g1, g2, g3⟩ := hI.2 y hy
            exact ⟨m, v1, by rw [tfind_eq, afind_zip_rev_not θ hfl hyp]; exact g1,
              by rw [find?_eq, afind_zip_rev_not ρ hwl hyp]; exact g2, g3⟩
        have hT' : TInv T (ps ++ D) ((ps.zip (ws.drop pars)).reverse ++ ρ) := by
          intro y hy u hu
          by_cases hyp : y ∈ ps
          · rw [hpty y hyp] at hu; cases hu
          · have hyD : y ∈ D := by simpa [hyp] using hy
            obtain ⟨w1, g1, g2⟩ := hT y hyD u hu
            exact ⟨w1, by rw [find?_eq, afind_zip_rev_not ρ hwl hyp]; exact g1, g2⟩
        have hF' : FInv T Φ ((ps.zip (args.drop pars)).reverse ++ θ)
            ((ps.zip (ws.drop pars)).reverse ++ ρ) := by
          intro f a hf
          have hfp : f ∉ ps := fun hm => hpΦ f hm a hf
          obtain ⟨v1, w1, g1, g2, g3⟩ := hF f a hf
          exact ⟨v1, w1, by rw [tfind_eq, afind_zip_rev_not θ hfl hfp]; exact g1,
            by rw [find?_eq, afind_zip_rev_not ρ hwl hfp]; exact g2, g3⟩
        have hθ' : ClosedS ((ps.zip (args.drop pars)).reverse ++ θ) := by
          intro y u hy
          rw [tfind_eq] at hy
          by_cases hyp : y ∈ ps
          · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hyp
            rw [afind_zip_rev θ hnd hfl i hi] at hy
            cases hy
            simp only [List.all_eq_true] at hfc
            exact hfc _ (List.getElem_mem _)
          · rw [afind_zip_rev_not θ hfl hyp] at hy; exact hθ y u hy
        have hred' : LBEval defaultFlags T.lenv
            (fsub ((ps.zip (args.drop pars)).reverse ++ θ) (substl (ps.map .fvar).reverse br.2)) v := by
          rw [fsub_fields hθ hnd hfl hfc hfr]
          exact hred
        have hfree : ∀ (e : LBTerm), (∀ p ∈ ps, hasFVar p e = false) →
            fsub ((ps.zip (args.drop pars)).reverse ++ θ) e = fsub θ e := by
          intro e he
          rw [fsub_eq, fsub_eq]
          refine fmap_congr _ fun y hy => ?_
          have hyp : y ∉ ps := fun hm => by rw [he y hm] at hy; cases hy
          unfold fsubF
          rw [tfind_eq, tfind_eq, afind_zip_rev_not θ hfl hyp]
        have hC' : ∀ e ∈ C, CallOK T (fsub ((ps.zip (args.drop pars)).reverse ++ θ) e.1) e.2.1
            e.2.2.1 e.2.2.2 := by
          intro e he
          rw [hfree e.1 (fun p hp => hpC p hp e he)]; exact hC e he
        have hCF' : ∀ e ∈ CF, CallOKF T (fsub ((ps.zip (args.drop pars)).reverse ++ θ) e.1) e.2.1
            e.2.2.1 e.2.2.2.1 e.2.2.2.2 := by
          intro e he
          rw [hfree e.1 (fun p hp => hpCF p hp e he)]; exact hCF e he
        have hK0 : KInv T (dropKs K ps) ((ps.zip (args.drop pars)).reverse ++ θ) := by
          intro y u hy
          obtain ⟨g1, g2, g3⟩ := mem_dropKs hy
          obtain ⟨u0, hu0, hue⟩ := hK y u g1
          refine ⟨u0, by rw [tfind_eq, afind_zip_rev_not θ hfl g2, ← tfind_eq, hu0], ?_⟩
          rw [hfree u g3]; exact hue
        have hK' : KInv T (altK K cs.discr ind pars ci ps) ((ps.zip (args.drop pars)).reverse ++ θ) := by
          unfold altK
          split
          · rename_i hpp
            simp only [List.isEmpty_iff] at hpp
            subst hpp
            have hlen0 : args.length = pars := by
              have := hlen2; simp only [List.length_drop] at this
              simp only [List.length_nil] at hpl; omega
            have hbx := VRelE.inv_ctor_box h3 hi hl
            rw [hm] at hbx
            have hargs : args = List.replicate pars .box := by
              apply List.eq_replicate_iff.mpr
              refine ⟨hlen0, fun a ha => hbx a ?_⟩
              rwa [List.take_of_length_le (by omega)]
            intro y u hy
            rcases List.mem_cons.mp hy with e | hy
            · cases e
              refine ⟨_, by simpa using h1, ?_⟩
              rw [fsub_noFV (fun x => hasFVar_mkApps_box x _ _ rfl), ← e0, ← hargs]
              exact LBEval.idem hd
            · simpa using hK0 y u (by simpa [dropKs] using hy)
          · exact hK0
        obtain ⟨n, w, g1, g2, g2'⟩ :=
          ih _ br name ps code hb0 hcn halt _ _ v hI' hT' hF' hθ' hK' hC' hCF' hred'
        refine ⟨n + 1, w, ?_, g2, g2'⟩
        simp only [evalCode, h2, halt, hc]
        cases ps with
        | nil => simpa [bindParams] using g1
        | cons _ _ => simpa [bindParams] using g1
    | iotaBlock e => cases e
    | iotaSing _ _ hpr' => rw [hpr] at hpr'; cases hpr'
    | atom h => simp [lbAtom] at h

/-! ## The callee side -/

/-- `LRelE` does not read the type map of the code. -/
theorem lrelE_ty_iff {X : FVarId → Option RTy} :
    ∀ (a : FTy) (v : LBTerm) (w : Val), LRelE { T with ty := X } a v w ↔ LRelE T a v w
  | .data none, v, w => ⟨fun h => VRelE.ofTy h, fun h => VRelE.toTy h⟩
  | .data (some t), v, w => ⟨fun h => ⟨VRelE.ofTy h.1, h.2⟩, fun h => ⟨VRelE.toTy h.1, h.2⟩⟩
  | .arr a b, f, w => by
    simp only [LRelE]
    constructor
    · rintro ⟨hc, h⟩
      refine ⟨hc, fun x u hx r hr => ?_⟩
      obtain ⟨n, r', h1, h2⟩ := h x u ((lrelE_ty_iff a x u).mpr hx) r hr
      exact ⟨n, r', h1, (lrelE_ty_iff b r r').mp h2⟩
    · rintro ⟨hc, h⟩
      refine ⟨hc, fun x u hx r hr => ?_⟩
      obtain ⟨n, r', h1, h2⟩ := h x u ((lrelE_ty_iff a x u).mp hx) r hr
      exact ⟨n, r', h1, (lrelE_ty_iff b r r').mpr h2⟩
  | .ctor _ _, _, _ => Iff.rfl

theorem ArgsRel.ofTy {X : FVarId → Option RTy} :
    ∀ {fs : List (Option FTy)} {vs : List LBTerm} {ws : List Val},
      ArgsRel T fs vs ws → ArgsRel { T with ty := X } fs vs ws
  | _, _, _, .nil => .nil
  | _, _, _, .cons (f := none) h hs => .cons (VRelE.toTy h) (ArgsRel.ofTy hs)
  | _, _, _, .cons (f := some a) h hs =>
    .cons ⟨(lrelE_ty_iff a _ _).mpr h.1, h.2.1, h.2.2.1, h.2.2.2⟩ (ArgsRel.ofTy hs)

theorem ArgsRel.toTy {X : FVarId → Option RTy} :
    ∀ {fs : List (Option FTy)} {vs : List LBTerm} {ws : List Val},
      ArgsRel { T with ty := X } fs vs ws → ArgsRel T fs vs ws
  | _, _, _, .nil => .nil
  | _, _, _, .cons (f := none) h hs => .cons (VRelE.ofTy h) (ArgsRel.toTy hs)
  | _, _, _, .cons (f := some a) h hs =>
    .cons ⟨(lrelE_ty_iff a _ _).mp h.1, h.2.1, h.2.2.1, h.2.2.2⟩ (ArgsRel.toTy hs)

theorem CallOKF.toTy {X : FVarId → Option RTy} {hd : LBTerm} {g : Name} {b : Bool}
    {nb : List Bool} {fs : List (Option FTy)} (h : CallOKF T hd g b nb fs) :
    CallOKF { T with ty := X } hd g b nb fs := by
  intro ρ us args as ws v hargs hrel hal hnat hev
  obtain ⟨n, w, h1, h2, h3⟩ := h ρ us args as ws v hargs hrel.toTy hal hnat hev
  exact ⟨n, w, h1, h2.toTy, h3⟩

theorem ArgsRel.length : ∀ {fs : List (Option FTy)} {vs : List LBTerm} {ws : List Val},
    ArgsRel T fs vs ws → vs.length = ws.length ∧ fs.length = vs.length
  | _, _, _, .nil => ⟨rfl, rfl⟩
  | _, _, _, .cons _ hs => by simp [(ArgsRel.length hs).1, (ArgsRel.length hs).2]

theorem ArgsRel.get : ∀ {fs : List (Option FTy)} {vs : List LBTerm} {ws : List Val},
    ArgsRel T fs vs ws → ∀ (i : Nat) (f : Option FTy) (v : LBTerm) (w : Val), fs[i]? = some f →
      vs[i]? = some v → ws[i]? = some w → ArgRel T f v w
  | _, _, _, .nil, _, _, _, _, h, _, _ => by simp at h
  | _, _, _, .cons h hs, 0, _, _, _, e1, e2, e3 => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at e1 e2 e3
    subst e1 e2 e3; exact h
  | _, _, _, .cons _ hs, i + 1, f, v, w, e1, e2, e3 => by
    simp only [List.getElem?_cons_succ] at e1 e2 e3
    exact ArgsRel.get hs i f v w e1 e2 e3

/-- The function-typed parameters, at their types. -/
def fnPs (ps : List FVarId) (fs : List (Option FTy)) : List (FVarId × FTy) :=
  (ps.zip fs).filterMap fun q => q.2.map fun a => (q.1, a)

/-- The data parameters. -/
def dataPs (ps : List FVarId) (fs : List (Option FTy)) : List FVarId :=
  ((ps.zip fs).filter fun q => q.2.isNone).map (·.1)

theorem mem_fnPs {ps : List FVarId} {fs : List (Option FTy)} {p : FVarId} {a : FTy}
    (h : (p, a) ∈ fnPs ps fs) : ∃ i : Nat, ps[i]? = some p ∧ fs[i]? = some (some a) := by
  unfold fnPs at h
  simp only [List.mem_filterMap] at h
  obtain ⟨⟨q, fo⟩, hm, he⟩ := h
  cases fo with
  | none => simp at he
  | some a' =>
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.mp hm
    simp only [List.getElem_zip, Prod.mk.injEq] at e
    exact ⟨i, by rw [List.getElem?_eq_getElem (by simp at hi; omega), e.1],
      by rw [List.getElem?_eq_getElem (by simp at hi; omega), e.2]⟩

theorem mem_dataPs {ps : List FVarId} {fs : List (Option FTy)} {p : FVarId}
    (h : p ∈ dataPs ps fs) : ∃ i : Nat, ps[i]? = some p ∧ fs[i]? = some none := by
  unfold dataPs at h
  simp only [List.mem_map, List.mem_filter] at h
  obtain ⟨⟨q, fo⟩, ⟨hm, hb⟩, rfl⟩ := h
  obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.mp hm
  simp only [List.getElem_zip, Prod.mk.injEq] at e
  simp only [Option.isNone_iff_eq_none] at hb
  subst hb
  exact ⟨i, by rw [List.getElem?_eq_getElem (by simp at hi; omega), e.1],
    by rw [List.getElem?_eq_getElem (by simp at hi; omega), e.2]⟩

/-- **A call with function-typed arguments is simulated by the declaration's body**: the body is
related by `ECodeF` with the data parameters in `D` and the function-typed ones in `Φ`, without
run-time types. -/
theorem callOK_of_bodyF (hN : NatOK T) {C : List (LBTerm × Name × Bool × List Bool)} {CF : FCalls}
    {hd : LBTerm} {g : Name} {b : Bool} {nb : List Bool} {fs : List (Option FTy)}
    {d : Decl .pure} {body : Code .pure} {Bo : LBTerm} {θr : List (FVarId × LBTerm)}
    (hcg : T.P.ctor? g = none) (hdecl : T.P.decl? g = some d) (hv : d.value = .code body)
    (hlen : (declParams d).length = nb.length) (hpos : 0 < nb.length) (hnd : (declParams d).Nodup)
    (hnbf : ∀ i : Nat, nb[i]? = some true → fs[i]? = some none)
    (hθr : ClosedS θr)
    (hunf : ∀ as r, as.length = nb.length → ValArgs T as →
      LBEval defaultFlags T.lenv (mkApps hd as) r →
      LBEval defaultFlags T.lenv (fsub (((declParams d).zip as).reverse ++ θr) Bo) r)
    (hE : ECodeF { T with ty := fun _ => none } C CF (fnPs (declParams d) fs) b
      (dataPs (declParams d) fs) (natPs (declParams d) nb) List.nil Bo body)
    (hfC : ∀ e ∈ C, ∀ x ∈ declParams d, hasFVar x e.1 = false)
    (hfCF : ∀ e ∈ CF, ∀ x ∈ declParams d, hasFVar x e.1 = false)
    (hC : ∀ e ∈ C, CallOK T (fsub θr e.1) e.2.1 e.2.2.1 e.2.2.2)
    (hCF : ∀ e ∈ CF, CallOKF T (fsub θr e.1) e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2) :
    CallOKF T hd g b nb fs := by
  intro ρ us args as ws v hargs hrel hal hnat hev
  set ps := declParams d with hps
  have hwl : ws.length = as.length := hrel.length.1.symm
  have hpa : ps.length = as.length := by rw [hlen, hal]
  have hpw : ps.length = ws.length := by rw [hpa, hwl]
  have hfa : fs.length = as.length := hrel.length.2
  have hval : ∀ (i : Nat) (hi : i < as.length), closedn 0 as[i] = true ∧
      ∀ a', LBEval defaultFlags T.lenv as[i] a' → a' = as[i] := by
    intro i hi
    have hfi : i < fs.length := by omega
    have hr := hrel.get i fs[i] as[i] (ws[i]'(by omega)) (by simp) (by simp) (by simp)
    revert hr
    cases fs[i] with
    | none => intro hr; exact ⟨hr.closed, fun a' h' => VRelE.eq_of_eval hN hr h'⟩
    | some a => intro hr; exact ⟨hr.2.1, hr.2.2.1⟩
  have hva : ValArgs T as := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
    exact hval i hi
  have hev' := hunf as v hal hva hev
  have hcl : ClosedS ((ps.zip as).reverse ++ θr) := by
    intro y u hy
    rw [tfind_eq] at hy
    by_cases hyp : y ∈ ps
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hyp
      rw [afind_zip_rev θr hnd hpa i hi] at hy
      cases hy
      exact (hva _ (List.getElem_mem _)).1
    · rw [afind_zip_rev_not θr hpa hyp] at hy; exact hθr y u hy
  set T' : Tab := { T with ty := fun _ => none } with hT'
  have hidx : ∀ {i : Nat} {y : FVarId}, ps[i]? = some y → ∃ hi : i < ps.length, ps[i] = y := by
    intro i y h
    rcases Nat.lt_or_ge i ps.length with hi | hi
    · exact ⟨hi, by rw [List.getElem?_eq_getElem hi] at h; exact Option.some.inj h⟩
    · rw [List.getElem?_eq_none hi] at h; cases h
  have hI : Inv T' (dataPs ps fs) (natPs ps nb) ((ps.zip as).reverse ++ θr)
      ((ps.zip ws).reverse ++ []) := by
    refine ⟨fun y hy => ?_, fun y hy => ?_⟩
    · obtain ⟨i, hpi, hfi⟩ := mem_dataPs hy
      obtain ⟨hi, rfl⟩ := hidx hpi
      refine ⟨_, _, by rw [tfind_eq, afind_zip_rev θr hnd hpa i hi],
        by rw [find?_eq, afind_zip_rev [] hnd hpw i hi], ?_⟩
      exact VRelE.toTy (hrel.get i none _ _ hfi (by simp [List.getElem?_eq_getElem (show i < as.length by omega)])
        (by simp [List.getElem?_eq_getElem (show i < ws.length by omega)]))
    · obtain ⟨i, hpi, hbi⟩ := mem_natPs hy
      obtain ⟨hi, rfl⟩ := hidx hpi
      obtain ⟨m, hm⟩ := hnat i hbi
      have hwi : ws[i]'(by omega) = .nat m := by
        rw [List.getElem?_eq_getElem (by omega)] at hm; exact Option.some.inj hm
      refine ⟨m, as[i]'(by omega), by rw [tfind_eq, afind_zip_rev θr hnd hpa i hi],
        by rw [find?_eq, afind_zip_rev [] hnd hpw i hi, hwi], ?_⟩
      have := hrel.get i none (as[i]'(by omega)) (ws[i]'(by omega)) (hnbf i hbi) (by simp)
        (by simp)
      rw [hwi] at this
      exact VRelE.toTy this
  have hF : FInv T' (fnPs ps fs) ((ps.zip as).reverse ++ θr) ((ps.zip ws).reverse ++ []) := by
    intro y a hy
    obtain ⟨i, hpi, hfi⟩ := mem_fnPs hy
    obtain ⟨hi, rfl⟩ := hidx hpi
    have hr := hrel.get i (some a) (as[i]'(by omega)) (ws[i]'(by omega)) hfi (by simp) (by simp)
    exact ⟨_, _, by rw [tfind_eq, afind_zip_rev θr hnd hpa i hi],
      by rw [find?_eq, afind_zip_rev [] hnd hpw i hi], (lrelE_ty_iff a _ _).mpr hr.1, hr.2.2.1,
      hr.2.2.2⟩
  have hfree : ∀ (e : LBTerm), (∀ x ∈ ps, hasFVar x e = false) →
      fsub ((ps.zip as).reverse ++ θr) e = fsub θr e := by
    intro e he
    rw [fsub_eq, fsub_eq]
    refine fmap_congr _ fun y hy => ?_
    have hyp : y ∉ ps := fun hm => by rw [he y hm] at hy; cases hy
    unfold fsubF
    rw [tfind_eq, tfind_eq, afind_zip_rev_not θr hpa hyp]
  have hC' : ∀ e ∈ C, CallOK T' (fsub ((ps.zip as).reverse ++ θr) e.1) e.2.1 e.2.2.1 e.2.2.2 := by
    intro e he
    rw [hfree e.1 (hfC e he)]; exact (hC e he).toTy
  have hCF' : ∀ e ∈ CF, CallOKF T' (fsub ((ps.zip as).reverse ++ θr) e.1) e.2.1 e.2.2.1
      e.2.2.2.1 e.2.2.2.2 := by
    intro e he
    rw [hfree e.1 (hfCF e he)]; exact (hCF e he).toTy
  have hT : TInv T' (dataPs ps fs) ((ps.zip ws).reverse ++ []) := fun _ _ _ h => by cases h
  obtain ⟨n, w, g1, g2, g3⟩ :=
    ecode_simF (T := T') hN hE _ _ v hI hT hF hcl (fun _ _ h => by cases h) hC' hCF' hev'
  refine ⟨n + 3, w, ?_, g2.ofTy, g3⟩
  refine evalLet_call hcg hdecl hv (by rw [← hpw, hps]; simp [declParams]) (by omega) hargs ?_
  exact evalCode_mono g1 (Nat.le_succ n)

end LcnfProof.KlSim
