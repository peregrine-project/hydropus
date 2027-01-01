import Middle.LcnfCert.CheckT

/-!
# The checks of steps and of evaluation

* `CEnvOK`: what the fixed data of a check must satisfy
* `kstep_ok`: the term that `kstep` returns is reached by steps (`KStep`)
* `evalsOut_ok`: the term that `evalsOut` returns has a value when the given term has one (`Evals`)
-/

open Lean Lean.Compiler.LCNF EraseProof
open LcnfProof LcnfProof.KlSim LcnfProof.KlSim.UnwindP NaturalModel.Unwind

set_option linter.unusedVariables false
set_option autoImplicit false

namespace LcnfGen

local notation "[]" => List.nil

/-! ## 1. The fixed data -/

/-- The λ□ call of a builtin on terms whose values are numerals has the value that `valTerm` reads from the LCNF builtin (`evalC` and `litVal` rely
on it). -/
def EntRun (E : CEnv) (e : Ent) : Prop :=
  ∀ (ns : List Nat) (as : List LBTerm) (ar : Nat) (f : List Val → Option Val) (v : Val) (m : Nat) (u : LBTerm), ns.length = e.ps.length →
    List.Forall₂ (fun a n => LBEval defaultFlags E.T.lenv a (LM.Init.numL E.T.iid n)) as ns →
    E.T.P.prim? e.g = some (ar, f) → f (ns.map .nat) = some v → valTerm E m 5 v = some u →
    LBEval defaultFlags E.T.lenv (fsub (e.ps.zip as) e.t) u

/-- What the fixed data of a check must satisfy. -/
structure CEnvOK (E : CEnv) : Prop where
  nat : LcnfProof.KlSim.NatOK E.T
  run : ∀ e ∈ E.C0.toList, EntRun E e
  ctors : ∀ n ind c, E.ctorOf n = some (ind, c) → E.T.cn ind c = some n ∧
    ∀ ind' c', E.T.cn ind' c' = some n → ind' = ind ∧ c' = c
  tag : ∀ n i, E.tag n = some i → E.T.P.ctor? `getObjTagNat = none → E.T.P.decl? `getObjTagNat = none → TagOf E.T.P n i

theorem inScope_iff {Γ : Ctx} {x : FVarId} : inScope Γ x = true ↔ x ∈ Γ.vars := by
  have key : ∀ {α : Type} (l : List (FVarId × α)), l.any (·.1 == x) = true ↔ x ∈ l.map (·.1) := by
    intro α l
    rw [List.any_eq_true, List.mem_map]
    constructor
    · rintro ⟨p, hp, h⟩; exact ⟨p, hp, (fv_beq_iff _ _).mp h⟩
    · rintro ⟨p, hp, h⟩; exact ⟨p, hp, (fv_beq_iff _ _).mpr h⟩
  simp only [inScope, Bool.or_eq_true, key, Ctx.vars, Ctx.all, List.map_append, List.mem_append]

theorem inScope_not {Γ : Ctx} {x : FVarId} (h : inScope Γ x = false) : x ∉ Γ.vars := fun hx => by
  rw [inScope_iff.mpr hx] at h; cases h

theorem scopedB_ok {Γ : Ctx} {t : LBTerm} (h : scopedB Γ t = true) : Scoped Γ t := by
  simp only [scopedB, Bool.and_eq_true] at h
  exact ⟨h.1, fun y hy => inScope_iff.mp (allFV_sound h.2 hy)⟩

/-- The terms of the equations are in scope. -/
def KScoped (Γ : Ctx) : Prop := ∀ e ∈ Γ.K, Scoped Γ e.2

theorem KScoped.not {Γ : Ctx} (h : KScoped Γ) {y : FVarId} (hy : y ∉ Γ.vars) : ∀ e ∈ Γ.K, hasFVar y e.2 = false :=
  fun e he => scoped_not (h e he) hy

section
variable {E : CEnv} {Γ : Ctx}

theorem vformN_ok : ∀ {t : LBTerm} {n : Nat} (args : List LBTerm), vformN E Γ n t = true → args.length = n →
    (∀ a ∈ args, VForm E.T Γ a) → VForm E.T Γ (mkApps t args)
  | .fvar x, n, args, h, hl, ha => by
    cases n with
    | zero =>
      obtain rfl := List.length_eq_zero_iff.mp hl
      simp only [vformN] at h; exact .fvar (inScope_iff.mp h)
    | succ n => simp [vformN] at h
  | .box, n, args, h, hl, ha => by
    cases n with
    | zero => obtain rfl := List.length_eq_zero_iff.mp hl; exact .box
    | succ n => simp [vformN] at h
  | .lambda na b, n, args, h, hl, ha => by
    cases n with
    | zero =>
      obtain rfl := List.length_eq_zero_iff.mp hl
      simp only [vformN] at h; exact .lambda (scopedB_ok h)
    | succ n => simp [vformN] at h
  | .fix ds i, n, args, h, hl, ha => by
    cases n with
    | zero =>
      obtain rfl := List.length_eq_zero_iff.mp hl
      simp only [vformN] at h; exact .fix (scopedB_ok h)
    | succ n => simp [vformN] at h
  | .construct ind c [], n, args, h, hl, ha => by
    simp only [vformN] at h
    split at h
    · rename_i m i cd hc
      exact .ctor hc (by rw [hl]; simpa using h) ha
    · cases h
  | .construct ind c (_ :: _), n, args, h, hl, ha => by simp [vformN] at h
  | .app u v, n, args, h, hl, ha => by
    simp only [vformN, Bool.and_eq_true] at h
    have hv : VForm E.T Γ v := vformN_ok (t := v) [] h.1 rfl (by simp)
    refine vformN_ok (t := u) (v :: args) h.2 (by simp [hl]) fun a hm => ?_
    exact (List.mem_cons.mp hm).elim (fun e => e ▸ hv) (ha a)
  | .bvar _, n, _, h, _, _ | .letIn .., n, _, h, _, _ | .const _, n, _, h, _, _ | .case .., n, _, h, _, _
  | .proj .., n, _, h, _, _ | .prim _, n, _, h, _, _ => by simp [vformN] at h

theorem vformB_ok {t : LBTerm} (h : vformB E Γ t = true) : VForm E.T Γ t := vformN_ok [] h rfl (by simp)

/-! ## 2. Values of closed terms -/

theorem numVal_ok {iid : InductiveId} : ∀ {t : LBTerm} {n : Nat}, numVal iid t = some n → t = LM.Init.numL iid n
  | .construct i 0 [], n, h => by
    simp only [numVal, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨h1, rfl⟩ := h
    rw [iidEq_sound h1]; rfl
  | .app (.construct i 1 []) a, n, h => by
    simp only [numVal, Option.ite_none_right_eq_some, Option.map_eq_some_iff] at h
    obtain ⟨h1, m, h2, rfl⟩ := h
    rw [iidEq_sound h1, numVal_ok h2]; rfl
  | .box, _, h | .bvar _, _, h | .fvar _, _, h | .lambda .., _, h | .letIn .., _, h | .const _, _, h | .case .., _, h
  | .proj .., _, h | .fix .., _, h | .prim _, _, h => by simp [numVal] at h
  | .construct _ (_ + 1) _, _, h | .construct _ 0 (_ :: _), _, h => by simp [numVal] at h
  | .app .box _, _, h | .app (.bvar _) _, _, h | .app (.fvar _) _, _, h | .app (.lambda ..) _, _, h | .app (.letIn ..) _, _, h
  | .app (.const _) _, _, h | .app (.case ..) _, _, h | .app (.proj ..) _, _, h | .app (.fix ..) _, _, h
  | .app (.prim _) _, _, h | .app (.app ..) _, _, h => by simp [numVal] at h
  | .app (.construct _ 0 _) _, _, h | .app (.construct _ (_ + 2) _) _, _, h | .app (.construct _ 1 (_ :: _)) _, _, h => by
    simp [numVal] at h

theorem guard_ok {p : Prop} [Decidable p] {u : Unit} (h : (guard p : Option Unit) = some u) : p := by
  by_contra hn
  simp [guard, hn] at h

theorem mapM_forall₂ {α β : Type} {f : α → Option β} {R : α → β → Prop} (h : ∀ a b, f a = some b → R a b) :
    ∀ {l : List α} {l' : List β}, l.mapM f = some l' → List.Forall₂ R l l'
  | [], l', h' => by simp at h'; subst h'; exact .nil
  | a :: l, l', h' => by
    rw [List.mapM_cons] at h'
    simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h'
    obtain ⟨b, h1, bs, h2, rfl⟩ := h'
    exact .cons (h a b h1) (mapM_forall₂ h h2)

/-- **`litVal` is the value of the term.** -/
theorem litVal_ok (hE : CEnvOK E) : ∀ {k : Nat} {t : LBTerm} {n : Nat}, litVal E k t = some n →
    LBEval defaultFlags E.T.lenv t (LM.Init.numL E.T.iid n) := by
  intro k
  induction k with
  | zero => intro t n h; cases h
  | succ k ih =>
    intro t n h
    unfold litVal at h
    split at h
    · rename_i m hm
      cases h
      rw [numVal_ok hm]
      exact (VRelE.numL E.T _).self hE.nat
    split at h
    · split at h
      · rename_i b hb
        split at h
        · rename_i m hm
          simp only [Option.ite_none_right_eq_some, Option.some.injEq] at h
          obtain ⟨h1, rfl⟩ := h
          obtain ⟨m0, i0, c0, m1, i1, c1, h0, h1', a1, a2, a3, a4, a5, a6, -⟩ := hE.nat
          have hv := Lit.binT_eval ⟨⟨m0, i0, c0, h0, a1, a3, a5⟩, ⟨m1, i1, c1, h1', a2, a4, a6⟩⟩ m
          rw [← teq_sound h1] at hv
          exact .delta hb rfl hv
        · cases h
      · cases h
    · obtain ⟨e, he, h⟩ := Array.exists_of_findSome?_eq_some h
      simp only [bind, Option.bind_eq_some_iff] at h
      obtain ⟨_, h1, _, h2, ns, h3, _, -, ⟨ar, f⟩, h4, h5⟩ := h
      replace h1 := guard_ok h1
      replace h2 := guard_ok h2
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h1
      have hF := mapM_forall₂ (R := fun a n => LBEval defaultFlags E.T.lenv a (LM.Init.numL E.T.iid n)) (fun a b h => ih h) h3
      have hl := hF.length_eq
      simp only [List.length_drop] at hl
      split at h5
      · rename_i m hm
        cases h5
        rw [teq_sound h2]
        exact hE.run e (Array.mem_toList_iff.mpr he) ns _ ar f _ n _ (by omega) hF h4 hm (by simp [valTerm])
      · cases h5

theorem evalC_ok (hE : CEnvOK E) {fuel : Nat} {t v : LBTerm} (h : evalC E fuel t = some v) :
    LBEval defaultFlags E.T.lenv t v := by
  unfold evalC at h
  simp only [Option.orElse_eq_or, Option.or_eq_some_iff] at h
  rcases h with h | ⟨-, h⟩
  · obtain ⟨e, he, h⟩ := Array.exists_of_findSome?_eq_some h
    simp only [bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, h1, _, h2, ns, h3, _, -, ⟨ar, f⟩, h4, w, h5, h6⟩ := h
    replace h1 := guard_ok h1
    replace h2 := guard_ok h2
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h1
    have hF := mapM_forall₂ (R := fun a n => LBEval defaultFlags E.T.lenv a (LM.Init.numL E.T.iid n)) (fun a b h => litVal_ok hE h) h3
    have hl := hF.length_eq
    simp only [List.length_drop] at hl
    rw [teq_sound h2]
    exact hE.run e (Array.mem_toList_iff.mpr he) ns _ ar f w _ v (by omega) hF h4 h5 h6
  · exact evalN_sound h

/-! ## 3. Steps -/

theorem numArg_go {t : LBTerm} (h : numArgB.go E t = true) : ∃ n, t = LM.Init.numL E.T.iid n := by
  induction t using numArgB.go.induct with
  | case1 i => simp only [numArgB.go] at h; exact ⟨0, by rw [iidEq_sound h]; rfl⟩
  | case2 i a ih =>
    simp only [numArgB.go, Bool.and_eq_true] at h
    obtain ⟨n, rfl⟩ := ih h.2
    exact ⟨n + 1, by rw [iidEq_sound h.1]; rfl⟩
  | case3 t h1 h2 => unfold numArgB.go at h; split at h <;> simp_all

theorem numArgB_ok {t : LBTerm} (h : numArgB E Γ t = true) : NumArg E.T Γ t := by
  unfold numArgB at h
  split at h
  · rename_i x
    refine .fvar ?_
    have h1 := optRT_sound h
    unfold Ctx.typeOf at h1
    simp only [Option.orElse_eq_or, Option.or_eq_some_iff] at h1
    rcases h1 with h1 | ⟨-, h1⟩
    · exact List.mem_append_left _ (typeIn_mem h1)
    · exact List.mem_append_right _ (typeIn_mem h1)
  · obtain ⟨n, rfl⟩ := numArg_go h; exact .lit

theorem eq?_mem {i : Nat} {p : FVarId × LBTerm} (h : Γ.eq? i = some p) : p ∈ Γ.K := by
  unfold Ctx.eq? at h
  split at h
  · exact List.mem_of_getElem? h
  · cases h

/-- A step at a path. -/
theorem kstep_path {T : Tab} {L : List Lem} {f : LBTerm → Option LBTerm} {p : List Dir} {t t' : LBTerm}
    (h : atPath p f t = some t') (hf : ∀ s s', f s = some s' → KStep T L Γ s s') : KStep T L Γ t t' := by
  obtain ⟨z, hz⟩ := exists_new t
  obtain ⟨s, hs⟩ := atPath_sub h
  obtain ⟨E', h1, h2, h3, -⟩ := subAt_spec hs hz
  rw [h3, Option.map_eq_some_iff] at h
  obtain ⟨u, hu, rfl⟩ := h
  rw [h2]
  exact .strict h1 (hf s u hu)

theorem float_ok {T : Tab} {L : List Lem} {p : List Dir} {t s : LBTerm} {ip : InductiveId × Nat}
    {brs brs' : List (List BinderName × LBTerm)} (hs : subAt p t = some (.case ip s brs)) (hc : closedn 0 t = true)
    (h : (brs.mapM fun br => (atPath p (fun _ => some br.2) t).map (br.1, ·)) = some brs') : KStep T L Γ t (.case ip s brs') := by
  obtain ⟨z, hz⟩ := exists_new t
  obtain ⟨E', h1, h2, h3, -, h5⟩ := subAt_spec hs hz
  have e : ∀ {bs bs' : List (List BinderName × LBTerm)},
      (bs.mapM fun br => (atPath p (fun _ => some br.2) t).map (br.1, ·)) = some bs' →
      bs' = bs.map fun br => (br.1, fsub ((z, br.2) :: []) E') := by
    intro bs
    induction bs with
    | nil => intro bs' h; simp at h; subst h; rfl
    | cons b bs ih =>
      intro bs' h
      rw [List.mapM_cons] at h
      simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq, h3, Option.map_some] at h
      obtain ⟨b', h1, bs'', h2, rfl⟩ := h
      subst h1
      simp only [List.map_cons]
      rw [← ih (by simpa only [h3, Option.map_some] using h2)]
  rw [e h]
  have := KStep.float (T := T) (L := L) (Γ := Γ) (s := s) (ip := ip) (brs := brs) h1 (h5 hc).1
  rw [← h2] at this
  exact this

/-! One lemma for each rule that reads the form of the term. -/

section Rules
variable {L : List Lem} {t t' : LBTerm}

theorem k_beta (h : kstep E Γ .beta t = some t') : KStep E.T L Γ t t' := by
  cases t with
  | app f a =>
    cases f with
    | lambda na b =>
      replace h : (if vformB E Γ a then some (csubst a 0 b) else none) = some t' := h
      simp only [Option.ite_none_right_eq_some, Option.some.injEq] at h
      obtain ⟨h1, rfl⟩ := h
      exact .beta (vformB_ok h1)
    | _ => cases h
  | _ => cases h

theorem k_betaLet (h : kstep E Γ .betaLet t = some t') : KStep E.T L Γ t t' := by
  cases t with
  | app f a =>
    cases f with
    | lambda na b => cases h; exact .betaLet
    | _ => cases h
  | _ => cases h

theorem k_zeta (h : kstep E Γ .zeta t = some t') : KStep E.T L Γ t t' := by
  cases t with
  | letIn na a b =>
    replace h : (if vformB E Γ a then some (csubst a 0 b) else none) = some t' := h
    simp only [Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨h1, rfl⟩ := h
    exact .zeta (vformB_ok h1)
  | _ => cases h

theorem k_delta (h : kstep E Γ .delta t = some t') : KStep E.T L Γ t t' := by
  cases t with
  | const kn =>
    replace h : (lookupConst E.T.lenv kn).bind (·.cst_body) = some t' := h
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨cb, h1, h2⟩ := h
    exact .delta h1 h2
  | _ => cases h

theorem k_iota (h : kstep E Γ .iota t = some t') : KStep E.T L Γ t t' := by
  cases t with
  | case ip d brs =>
    obtain ⟨ind, pars⟩ := ip
    replace h : (match LcnfGen.spine d [] with
      | (.construct ind' c [], args) =>
        if iidEq ind ind' && vformB E Γ d then (brs[c]?).map (iotaRed pars args) else none
      | _ => none) = some t' := h
    split at h
    · rename_i ind' c args hs
      simp only [Option.ite_none_right_eq_some, Bool.and_eq_true, Option.map_eq_some_iff] at h
      obtain ⟨⟨h1, h2⟩, br, h3, rfl⟩ := h
      have h4 := vformB_ok h2
      rw [spine_eq hs] at h4 ⊢
      rw [iidEq_sound h1]
      exact .iota h4 h3
    · cases h
  | _ => cases h

theorem k_iotaBox (h : kstep E Γ .iotaBox t = some t') : KStep E.T L Γ t t' := by
  cases t with
  | case ip d brs =>
    cases d with
    | box =>
      cases brs with
      | nil => cases h
      | cons b bs =>
        cases bs with
        | nil => obtain ⟨ns, b⟩ := b; cases h; exact .iotaBox
        | cons _ _ => cases h
    | _ => cases h
  | _ => cases h

theorem k_proj (h : kstep E Γ .proj t = some t') : KStep E.T L Γ t t' := by
  cases t with
  | proj p d =>
    replace h : (match LcnfGen.spine d [] with
      | (.construct ind 0 [], args) =>
        if iidEq ind p.indType && vformB E Γ d then args[p.paramCount + p.fieldIdx]? else none
      | _ => none) = some t' := h
    split at h
    · rename_i ind args hs
      simp only [Option.ite_none_right_eq_some, Bool.and_eq_true] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      have h4 := vformB_ok h2
      rw [spine_eq hs, iidEq_sound h1] at h4
      rw [spine_eq hs, iidEq_sound h1]
      exact .proj h4 h3
    · cases h
  | _ => cases h

theorem k_projBox (h : kstep E Γ .projBox t = some t') : KStep E.T L Γ t t' := by
  cases t with
  | proj p d =>
    cases d with
    | box => cases h; exact .projBox
    | _ => cases h
  | _ => cases h

theorem k_appBox (h : kstep E Γ .appBox t = some t') : KStep E.T L Γ t t' := by
  cases t with
  | app f a =>
    cases f with
    | box => cases h; exact .appBox
    | _ => cases h
  | _ => cases h

theorem k_eqL {i : Nat} (h : kstep E Γ (.eqL i) t = some t') : KStep E.T L Γ t t' := by
  cases t with
  | fvar x =>
    replace h : (match Γ.eq? i with
      | some (y, s) => if x == y then some s else none
      | none => none) = some t' := h
    split at h
    · rename_i y s hq
      simp only [Option.ite_none_right_eq_some, Option.some.injEq] at h
      obtain ⟨h1, rfl⟩ := h
      rw [(fv_beq_iff _ _).mp h1]
      exact .eqL (eq?_mem hq)
    · cases h
  | _ => cases h

theorem k_letDrop (h : kstep E Γ .letDrop t = some t') : KStep E.T L Γ t t' := by
  cases t with
  | letIn na a b =>
    replace h : (if closedn 0 b then some b else none) = some t' := h
    simp only [Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨h1, rfl⟩ := h
    exact .letDrop h1
  | _ => cases h

theorem k_letId (h : kstep E Γ .letId t = some t') : KStep E.T L Γ t t' := by
  cases t with
  | letIn na a b =>
    cases b with
    | bvar n =>
      cases n with
      | zero => cases h; exact .letId
      | succ n => cases h
    | _ => cases h
  | _ => cases h

theorem k_letBody {y : FVarId} {k : KC} (hΓ : KScoped Γ)
    (ih : ∀ {Γ : Ctx} {t t' : LBTerm}, KScoped Γ → kstep E Γ k t = some t' → KStep E.T L Γ t t')
    (h : kstep E Γ (.letBody y k) t = some t') : KStep E.T L Γ t t' := by
  cases t with
  | letIn na a b =>
    replace h : (if inScope Γ y || !scopedB Γ a || !allFV (· != y) b then none else
      match kstep E { Γ with V := (y, .top) :: Γ.V } k (csubst (.fvar y) 0 b) with
      | some b1 => if closedn 0 b1 then some (.letIn na a (absV y 0 b1)) else none
      | none => none) = some t' := h
    split at h
    · cases h
    · rename_i hc
      simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, Bool.not_eq_eq_eq_not] at hc
      obtain ⟨⟨h1, h2⟩, h3⟩ := hc
      replace h2 : scopedB Γ a = true := by simpa using h2
      replace h3 : allFV (fun x => x != y) b = true := by simpa using h3
      split at h
      · rename_i b1 hb
        simp only [Option.ite_none_right_eq_some, Option.some.injEq] at h
        obtain ⟨h4, rfl⟩ := h
        have hy := inScope_not h1
        have hyb : hasFVar y b = false := by
          cases hb' : hasFVar y b
          · rfl
          · have := allFV_sound h3 hb'
            simp only [bne, (fv_beq_iff y y).mpr rfl, Bool.not_true, Bool.false_eq_true] at this
        obtain ⟨g1, g2, g3⟩ := absV_spec (y := y) b1 0 h4
        refine .letBody (scopedB_ok h2) hy (hΓ.not hy) hyb g2 g1 ?_
        rw [g3]
        refine ih (fun e he => ?_) hb
        obtain ⟨s1, s2⟩ := hΓ e he
        refine ⟨s1, fun x hx => ?_⟩
        have := s2 x hx
        simp only [Ctx.vars, Ctx.all, List.map_append, List.map_cons, List.mem_append, List.mem_cons] at this ⊢
        rcases this with (h | h) | h
        · exact .inl (.inl h)
        · exact .inl (.inr (.inr h))
        · exact .inr h
      · cases h
  | _ => cases h

end Rules

/-- **`kstep` follows the rules.** -/
theorem kstep_ok (hE : CEnvOK E) : ∀ {k : KC} {Γ : Ctx} {t t' : LBTerm}, KScoped Γ → kstep E Γ k t = some t' →
    KStep E.T E.L.toList Γ t t' := by
  intro k
  induction k with
  | refl => intro Γ t t' hΓ h; simp only [kstep, Option.some.injEq] at h; subst h; exact .refl
  | trans a b iha ihb =>
    intro Γ t t' hΓ h
    simp only [kstep, Option.bind_eq_some_iff] at h
    obtain ⟨u, h1, h2⟩ := h
    exact .trans (iha hΓ h1) (ihb hΓ h2)
  | strict p k ih =>
    intro Γ t t' hΓ h
    simp only [kstep] at h
    exact kstep_path h fun s s' hs => ih hΓ hs
  | beta => intro Γ t t' hΓ h; exact k_beta h
  | betaLet => intro Γ t t' hΓ h; exact k_betaLet h
  | zeta => intro Γ t t' hΓ h; exact k_zeta h
  | delta => intro Γ t t' hΓ h; exact k_delta h
  | fix =>
    intro Γ t t' hΓ h
    simp only [kstep] at h
    split at h
    · rename_i ds i as hs
      split at h
      · rename_i narg fn hc
        simp only [Option.ite_none_right_eq_some, Option.some.injEq, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
        obtain ⟨⟨h1, h2⟩, rfl⟩ := h
        rw [spine_eq hs]
        exact .fix hc h1 fun a ha => vformB_ok (h2 a ha)
      · cases h
    · cases h
  | iota => intro Γ t t' hΓ h; exact k_iota h
  | iotaBox => intro Γ t t' hΓ h; exact k_iotaBox h
  | proj => intro Γ t t' hΓ h; exact k_proj h
  | projBox => intro Γ t t' hΓ h; exact k_projBox h
  | appBox => intro Γ t t' hΓ h; exact k_appBox h
  | float p =>
    intro Γ t t' hΓ h
    simp only [kstep] at h
    split at h
    · rename_i ip s brs hs
      simp only [Option.ite_none_right_eq_some, Option.map_eq_some_iff] at h
      obtain ⟨h1, brs', h2, rfl⟩ := h
      exact float_ok hs h1 h2
    · cases h
  | eqL i => intro Γ t t' hΓ h; exact k_eqL h
  | eqR i =>
    intro Γ t t' hΓ h
    simp only [kstep] at h
    split at h
    · rename_i y s hq
      simp only [Option.ite_none_right_eq_some, Option.some.injEq] at h
      obtain ⟨h1, rfl⟩ := h
      rw [teq_sound h1]
      exact .eqR (eq?_mem hq)
    · cases h
  | eqAny i k ih =>
    intro Γ t t' hΓ h
    simp only [kstep] at h
    split at h
    · rename_i x s hq
      split at h
      · rename_i y hk
        simp only [Option.some.injEq] at h
        subst h
        have := KStep.eqAny (z := x) (E := t) (eq?_mem hq) (ih hΓ hk)
        rwa [fsub1_self] at this
      · cases h
    · cases h
  | eqValL i =>
    intro Γ t t' hΓ h
    simp only [kstep] at h
    split at h
    · rename_i x s hq
      simp only [Option.ite_none_right_eq_some, Option.some.injEq] at h
      obtain ⟨h1, rfl⟩ := h
      have := KStep.eqValL (T := E.T) (L := E.L.toList) (z := x) (E := t) (eq?_mem hq) (vformB_ok h1)
      rwa [fsub1_self] at this
    · cases h
  | eqValR i =>
    intro Γ t t' hΓ h
    simp only [kstep] at h
    split at h
    · rename_i x s hq
      simp only [Option.ite_none_right_eq_some, Option.some.injEq] at h
      obtain ⟨h1, rfl⟩ := h
      obtain ⟨z, hz⟩ := exists_new t
      have := KStep.eqValR (T := E.T) (L := E.L.toList) (z := z) (E := replT s z t) (eq?_mem hq) (vformB_ok h1)
      rwa [replT_self hz, replT_new hz] at this
    · cases h
  | run fuel =>
    intro Γ t t' hΓ h
    simp only [kstep, Option.ite_none_right_eq_some, Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    exact .run h1 (noFV_sound h2) (evalC_ok hE h3)
  | back fuel s =>
    intro Γ t t' hΓ h
    simp only [kstep] at h
    split at h
    · rename_i v hv
      simp only [Option.ite_none_right_eq_some, Option.some.injEq, Bool.and_eq_true] at h
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, rfl⟩ := h
      rw [← teq_sound h3]
      exact .back h1 (noFV_sound h2) (evalC_ok hE hv)
    · cases h
  | lem i as =>
    intro Γ t t' hΓ h
    simp only [kstep] at h
    split at h
    · rename_i l hl
      simp only [Option.ite_none_right_eq_some, Option.some.injEq, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, rfl⟩ := h
      rw [teq_sound h3]
      exact .lemma (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hl)) h1 fun a ha => numArgB_ok (h2 a ha)
    · cases h
  | name p =>
    intro Γ t t' hΓ h
    simp only [kstep] at h
    split at h
    · rename_i s hs
      simp only [Option.ite_none_right_eq_some, Option.map_eq_some_iff] at h
      obtain ⟨h1, b, h2, rfl⟩ := h
      obtain ⟨z, hz⟩ := exists_new t
      obtain ⟨E', g1, g2, g3, -, g5⟩ := subAt_spec hs hz
      obtain ⟨g6, g7, g8⟩ := g5 h1
      simp only [g3, Option.map_some, Option.some.injEq] at h2
      subst h2
      have := KStep.name (T := E.T) (L := E.L.toList) (Γ := Γ) (s := s) (na := .anon) g1 g7 (nofv_fsub1 rfl E') g8
      rwa [← g2] at this
    · cases h
  | letBody y k ih =>
    intro Γ t t' hΓ h
    exact k_letBody hΓ (fun hΓ h => ih hΓ h) h
  | letDrop => intro Γ t t' hΓ h; exact k_letDrop h
  | letId => intro Γ t t' hΓ h; exact k_letId h

/-- `noEvalB`. -/
theorem noEvalB_ok {p : List Dir} {t : LBTerm} (h : noEvalB p t = true) : NoEval t := by
  unfold noEvalB at h
  split at h
  · rename_i ip brs hs
    obtain ⟨z, hz⟩ := exists_new t
    obtain ⟨E', h1, h2, -⟩ := subAt_spec hs hz
    rw [h2]
    exact .strict h1 (.boxCase (by simpa using h))
  · cases h

theorem clashB_ok {i j : Nat} (h : clashB Γ i j = true) : ∃ x ind ind' c c' as bs,
    (x, mkApps (.construct ind c []) as) ∈ Γ.K ∧ (x, mkApps (.construct ind' c' []) bs) ∈ Γ.K ∧ c ≠ c' := by
  unfold clashB at h
  split at h
  · rename_i x s y s' h1 h2
    simp only [Bool.and_eq_true] at h
    obtain ⟨hxy, h⟩ := h
    split at h
    · rename_i i1 c as i2 c' bs e1 e2
      have m1 := eq?_mem h1
      have m2 := eq?_mem h2
      rw [spine_eq e1] at m1
      rw [spine_eq e2, ← (fv_beq_iff _ _).mp hxy] at m2
      exact ⟨x, i1, i2, c, c', as, bs, m1, m2, by simpa using h⟩
    · cases h
  · cases h

/-- **`evalsOut` follows the rules.** -/
theorem evalsOut_ok (hE : CEnvOK E) (hΓ : KScoped Γ) {t : LBTerm} : ∀ {c : EC} {s : LBTerm}, evalsOut E Γ t c = some s →
    Evals E.T E.L.toList Γ t s := by
  intro c
  have sub : ∀ {p : List Dir} {u s : LBTerm}, subAt p u = some s → ∃ z E', StrictAt z E' ∧ u = fsub ((z, s) :: []) E' := by
    intro p u s h
    obtain ⟨z, hz⟩ := exists_new u
    obtain ⟨E', h1, h2, -⟩ := subAt_spec h hz
    exact ⟨z, E', h1, h2⟩
  induction c with
  | strict p => intro s h; obtain ⟨z, E', h1, h2⟩ := sub h; exact .strict h1 h2
  | vform u =>
    intro s h
    simp only [evalsOut, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨h1, rfl⟩ := h; exact .vform (vformB_ok h1)
  | known i =>
    intro s h
    simp only [evalsOut, Option.map_eq_some_iff] at h
    obtain ⟨⟨x, s'⟩, h1, rfl⟩ := h; exact .known (eq?_mem h1)
  | run fuel u =>
    intro s h
    simp only [evalsOut, Option.ite_none_right_eq_some, Option.some.injEq, Bool.and_eq_true] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, rfl⟩ := h
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h3
    exact .run h1 (noFV_sound h2) (evalC_ok hE hv)
  | step e k ih =>
    intro s h
    simp only [evalsOut] at h
    split at h
    · rename_i u hu
      simp only [Option.ite_none_right_eq_some] at h
      exact .step (ih hu) (scopedB_ok h.1) (kstep_ok hE hΓ h.2)
    · cases h
  | sub e p ih =>
    intro s h
    simp only [evalsOut, Option.bind_eq_some_iff] at h
    obtain ⟨u, h1, h2⟩ := h
    obtain ⟨z, E', h3, h4⟩ := sub h2
    exact .sub (ih h1) h3 h4

end

end LcnfGen
