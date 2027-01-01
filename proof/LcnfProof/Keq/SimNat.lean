import LcnfProof.Keq.Subst
import LcnfProof.Total.Rebuild

/-!
# Numbers held in variables

`Nat.succ` applied to a variable and `cases` on a variable of type `Nat` need the run-time value of
the variable to be a number (`Val.nat`). The variables known to hold numbers are a list `N`
(`NatEnv N ρ`); `NatDen N d` are the denotations whose value is then a number. On the kernel side,
`srcEval_natCases_inv` inverts `SrcEval` on a saturated `Nat.casesOn`, and `natCases_kernel` reads
the alternative taken from the number the major premise is related to.
-/

open Lean Lean.Compiler.LCNF EraseProof Erasure Erasure.FromLCNF

namespace LcnfProof.Keq

variable {σ : EvalEnv} {C : Expr → Expr → Prop}

/-- Denotations whose run-time value is a number, given the variables `N` that hold numbers. -/
inductive NatDen (N : List FVarId) : Den → Prop
  | var {p : FVarId} : p ∈ N → NatDen N (.var p)
  | lit (n : Nat) : NatDen N (.lit (.nat n))
  | zero : NatDen N (.const ``Nat.zero [])
  | succ {d : Den} : NatDen N d → NatDen N (.const ``Nat.succ [d])

/-- The variables of `N` hold numbers in `ρ`. -/
def NatEnv (N : List FVarId) (ρ : Env) : Prop := ∀ p ∈ N, ∃ n, ρ.find? p = some (.nat n)

theorem NatEnv.nil (ρ : Env) : NatEnv [] ρ := fun _ h => by cases h

theorem NatEnv.cons {N : List FVarId} {ρ : Env} (h : NatEnv N ρ) {x : FVarId}
    (hx : ρ.find? x = none) (w : Val) : NatEnv N ((x, w) :: ρ) := by
  intro p hp
  obtain ⟨n, hn⟩ := h p hp
  have hpx : p ≠ x := by intro e; subst e; rw [hx] at hn; cases hn
  exact ⟨n, by rw [Env.find?_cons_ne hpx]; exact hn⟩

theorem NatEnv.bindParams {N : List FVarId} {ρ : Env} (h : NatEnv N ρ) {ps : List FVarId}
    (hfresh : ∀ y ∈ ps, Env.find? ρ y = none) (vs : List Val) :
    NatEnv N (LcnfProof.bindParams ρ ps vs) := by
  intro p hp
  obtain ⟨n, hn⟩ := h p hp
  have hpx : p ∉ ps := by intro hm; rw [hfresh p hm] at hn; cases hn
  exact ⟨n, by rw [← hn]; exact lk_bind_notin ps vs ρ hpx⟩

theorem DenValL.getElem? {P : Prog} {ρ : Env} : ∀ {ds : List Den} {ws : List Val},
    DenValL P ρ ds ws → ∀ {k : Nat} {d : Den}, ds[k]? = some d → ∃ w, ws[k]? = some w ∧ DenVal P ρ d w
  | _, _, .nil, _, _, h => by simp at h
  | _, _, .cons hw _, 0, _, h => by simp at h; subst h; exact ⟨_, rfl, hw⟩
  | _, _, .cons _ hl, k + 1, _, h => by simpa using DenValL.getElem? hl (by simpa using h)

/-- A number denotation evaluates to a number. -/
theorem natDen_val {P : Prog} (hN : NatOK σ P) {N : List FVarId} {ρ : Env} (hne : NatEnv N ρ) :
    ∀ {d : Den} {w : Val}, NatDen N d → DenVal P ρ d w → ∃ n, w = .nat n
  | _, _, .var hp, .var hw => by
    obtain ⟨n, hn⟩ := hne _ hp
    rw [hn] at hw; cases hw; exact ⟨n, rfl⟩
  | _, _, .lit n, .nat _ => ⟨n, rfl⟩
  | _, _, .zero, .const hl hc => by
    cases hl
    simp [constApp, hN.pzero, mkCtor] at hc
    exact ⟨0, hc.symm⟩
  | _, _, .succ hd, .const hl hc => by
    cases hl with
    | cons h1 hl' =>
      cases hl'
      obtain ⟨m, -, rfl⟩ := hN.psucc _ _ _ hc
      exact ⟨m + 1, rfl⟩

/-- `SrcEval` on a saturated `Nat.casesOn` whose sort is not evidently zero: the major premise
evaluates to a literal or to a constructor spine of `Nat`, and the value is that of the
corresponding alternative. -/
theorem srcEval_natCases_inv {c : Name} {dv : DefinitionVal} {us : List Level}
    {iv : InductiveVal} {as : List Expr} {v : Expr}
    (hdef : findDecl σ.decls c = some (.defnInfo dv))
    (hcs : σ.casesOn? c = some iv) (hlen : as.length = casesArity iv) (hnat : iv.name = ``Nat)
    (hsort : ∀ l, casesSortLevel iv us = some l → EvidentZero l = false)
    (h : SrcEval σ C (mkAppN (.const c us) as.toArray) v) :
    ∃ m mv, as[casesMajor iv]? = some m ∧ SrcEval σ C m mv ∧
      ((mv = .lit (.natVal 0) ∧ ∃ alt, as[casesMajor iv + 1]? = some alt ∧ SrcEval σ C alt v) ∨
       (∃ k, mv = .lit (.natVal (k + 1)) ∧ ∃ alt, as[casesMajor iv + 2]? = some alt ∧
          SrcEval σ C (.app alt (.lit (.natVal k))) v) ∨
       (∃ i fs alt, CtorValue σ ``Nat mv i fs ∧ as[casesMajor iv + 1 + i]? = some alt ∧
          SrcEval σ C (mkAppN alt fs.toArray) v)) := by
  have hpos : 0 < as.length := by rw [hlen, casesArity]; omega
  have hsh : ShortSpine σ (mkAppN (.const c us) as.toArray) :=
    ⟨c, us, casesArity iv, SrcDefeq.getAppFn_mkAppN_const c us as,
      by simp [specialArity, hdef, hcs], by rw [SrcDefeq.getAppNumArgs_mkAppN_const, hlen]⟩
  generalize hE : mkAppN (.const c us) as.toArray = E at h hsh
  cases h with
  | beta hs => exact absurd hsh hs
  | appCong hs => exact absurd hsh hs
  | zeta => exact absurd hE.symm (mkAppN_const_ne (fun _ _ h => by cases h))
  | mdata => exact absurd hE.symm (mkAppN_const_ne (fun _ _ h => by cases h))
  | proj => exact absurd hE.symm (mkAppN_const_ne (fun _ _ h => by cases h))
  | projProp => exact absurd hE.symm (mkAppN_const_ne (fun _ _ h => by cases h))
  | lit => exact absurd hE.symm (mkAppN_const_ne (fun _ _ h => by cases h))
  | atom ha => rw [← hE] at ha; exact absurd ha srcAtom_mkAppN_const
  | delta =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj (as' := []) hE
    simp at hpos
  | constAtom =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj (as' := []) hE
    simp at hpos
  | deltaRec _ _ hcs' =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hE
    rw [hcs] at hcs'; cases hcs'
  | eta he =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hE
    simp [EvalEnv.etaSpine?, hdef, specialArity, hcs, hlen] at he
  | ctor hf =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hE
    rw [hdef] at hf; cases hf
  | casesIota hcs' _ hm hmv hcv halt hv =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hE
    rw [hcs] at hcs'; cases hcs'
    rw [hnat] at hcv
    exact ⟨_, _, hm, hmv, .inr (.inr ⟨_, _, _, hcv, halt, hv⟩)⟩
  | casesLitZero hcs' _ _ hm hmv halt hv =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hE
    rw [hcs] at hcs'; cases hcs'
    exact ⟨_, _, hm, hmv, .inl ⟨rfl, _, halt, hv⟩⟩
  | casesLitSucc hcs' _ _ hm hmv halt hv =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hE
    rw [hcs] at hcs'; cases hcs'
    exact ⟨_, _, hm, hmv, .inr (.inl ⟨_, rfl, _, halt, hv⟩)⟩
  | casesProof hcs' _ _ _ _ hl hz =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hE
    rw [hcs] at hcs'; cases hcs'; rw [hsort _ hl] at hz; cases hz
  | quotMk hf =>
    obtain ⟨rfl, rfl, -⟩ := SimIota.mkAppN_inj hE
    rw [hdef] at hf; cases hf
  | quotLift hf =>
    obtain ⟨rfl, rfl, -⟩ := SimIota.mkAppN_inj hE
    rw [hdef] at hf; cases hf
  | recIota hf =>
    obtain ⟨rfl, rfl, -⟩ := SimIota.mkAppN_inj hE
    rw [hdef] at hf; cases hf
  | recIotaMut hf =>
    obtain ⟨rfl, rfl, -⟩ := SimIota.mkAppN_inj hE
    rw [hdef] at hf; cases hf
  | recIotaNested hf =>
    obtain ⟨rfl, rfl, -⟩ := SimIota.mkAppN_inj hE
    rw [hdef] at hf; cases hf

theorem vrel_lit_nat {k n : Nat} (h : VRel σ (.lit (.natVal k)) (.nat n)) : n = k := by
  generalize hE : Expr.lit (.natVal k) = E at h
  cases h with
  | lit => cases hE; rfl
  | zero => cases hE
  | succ => cases hE

theorem mkAppN_snoc (f : Expr) (as : List Expr) (a : Expr) :
    mkAppN f (as ++ [a]).toArray = .app (mkAppN f as.toArray) a := by
  rw [mkAppN_eq_foldl, mkAppN_eq_foldl, List.foldl_append]; rfl

/-- A value of a constructor spine is larger than each of its arguments. -/
theorem sizeOf_lt_mkAppN (f : Expr) :
    ∀ (as : List Expr) (a : Expr), a ∈ as → sizeOf a < sizeOf (mkAppN f as.toArray) := by
  intro as
  induction as using List.reverseRecOn with
  | nil => intro a h; cases h
  | append_singleton as b ih =>
    intro a ha
    rw [mkAppN_snoc, Expr.app.sizeOf_spec]
    rcases List.mem_append.mp ha with h | h
    · have := ih a h; omega
    · simp only [List.mem_singleton] at h; subst h; omega

/-- The alternative of a `Nat.casesOn` that the kernel takes, read from the number the major
premise's value is related to: the first minor premise for `0`; for `k + 1`, the second minor
premise applied to a result related to `k`. -/
theorem natCases_kernel {P : Prog} (hN : NatOK σ P) {c : Name} {dv : DefinitionVal}
    {us : List Level} {iv : InductiveVal} {as : List Expr} {v m minor0 minor1 : Expr}
    (hdef : findDecl σ.decls c = some (.defnInfo dv))
    (hcs : σ.casesOn? c = some iv) (hlen : as.length = casesArity iv) (hnat : iv.name = ``Nat)
    (hsort : ∀ l, casesSortLevel iv us = some l → EvidentZero l = false)
    (hm : as[casesMajor iv]? = some m) (h0 : as[casesMajor iv + 1]? = some minor0)
    (h1 : as[casesMajor iv + 2]? = some minor1)
    (h : SrcEval σ C (mkAppN (.const c us) as.toArray) v) :
    ∃ mv, SrcEval σ C m mv ∧ ∀ n, VRel σ mv (.nat n) →
      (n = 0 ∧ SrcEval σ C minor0 v) ∨
      (∃ k f, n = k + 1 ∧ SimIota.Res σ C f ∧ VRel σ f (.nat k) ∧ LcnfProof.Total.vsz f < LcnfProof.Total.vsz mv ∧
        SrcEval σ C (.app minor1 f) v) := by
  obtain ⟨m', mv, hm', hmv, hcase⟩ := srcEval_natCases_inv hdef hcs hlen hnat hsort h
  rw [hm] at hm'; cases hm'
  refine ⟨mv, hmv, fun n hvr => ?_⟩
  rcases hcase with ⟨rfl, alt, halt, hv⟩ | ⟨k, rfl, alt, halt, hv⟩ | ⟨i, fs, alt, hcv, halt, hv⟩
  · rw [h0] at halt; cases halt
    exact .inl ⟨vrel_lit_nat hvr, hv⟩
  · rw [h1] at halt; cases halt
    rw [vrel_lit_nat hvr]
    exact .inr ⟨k, _, rfl, SimIota.res_of_eval .lit, .lit k, LcnfProof.Total.vsz_lit_pred_lt k, hv⟩
  · obtain ⟨K, us', cv, ps, hK, hind, hidx, hpl, hfl, hmvE⟩ := hcv
    have hres := SimIota.res_of_eval hmv
    subst hmvE
    generalize hE : mkAppN (.const K us') (ps ++ fs).toArray = E at hvr
    cases hvr with
    | lit => exact absurd hE (mkAppN_const_ne (fun _ _ h => by cases h)).symm
    | zero =>
      obtain ⟨rfl, -, hl⟩ := SimIota.mkAppN_inj (as' := []) hE
      obtain ⟨-, rfl⟩ := List.append_eq_nil_iff.mp hl
      rw [hN.zeroIdx cv hK] at hidx; subst hidx
      rw [h0] at halt; cases halt
      exact .inl ⟨rfl, hv⟩
    | succ ha =>
      rename_i a k
      obtain ⟨rfl, -, hl⟩ := SimIota.mkAppN_inj (as' := [a]) hE
      obtain ⟨cv', hK', hp', -⟩ := hN.succ
      rw [hK'] at hK; cases hK
      have hps : ps = [] := List.eq_nil_of_length_eq_zero (by rw [hpl, hp'])
      subst hps
      simp only [List.nil_append] at hl; subst hl
      rw [hN.succIdx _ hK'] at hidx; subst hidx
      rw [h1] at halt; cases halt
      refine .inr ⟨k, a, rfl, ?_, ha, LcnfProof.Total.vsz_lt_mkAppN _ (as := [a]) (by simp), hv⟩
      cases hres with
      | mk _ _ hargs => exact hargs _ us' _ [a] hK' (by simp) a (by simp)

/-- `Nat`'s constructors in `σ` are `Nat.zero` and `Nat.succ`. -/
def NatCtors (σ : EvalEnv) : Prop :=
  ∀ K cv, findDecl σ.decls K = some (.ctorInfo cv) → cv.induct = ``Nat →
    K = ``Nat.zero ∨ K = ``Nat.succ

theorem foldl_app_const_ne_lit {c : Name} {us : List Level} {as : List Expr} {l : Literal} :
    as.foldl Expr.app (Expr.const c us) ≠ Expr.lit l := by
  rw [← EraseProof.mkAppN_eq_foldl]
  exact (mkAppN_const_ne (e := .lit l) (fun _ _ h => by cases h)).symm

/-- **The major premise of `cases` on `Nat`.** A literal, or a constructor value of `Nat`, is
related only to numbers: `Nat.zero` and literals erase to integers, and `Nat.succ a` erases to an
integer whatever `a` is (`natSuccTerm`), so no such value is related to `.erased`. -/
theorem natMajor_nat {P : Prog} (hN : NatOK σ P) (hNc : NatCtors σ) {mv : Expr}
    (hmv : (∃ k, mv = .lit (.natVal k)) ∨ ∃ i fs, CtorValue σ ``Nat mv i fs) :
    ∀ {w : Val}, VRel σ mv w → ∃ n, w = .nat n := by
  intro w hw
  rcases hmv with ⟨k, rfl⟩ | ⟨i, fs, K, us', cv, ps, hK, hind, -, hpl, hfl, rfl⟩
  · generalize hE : Expr.lit (.natVal k) = E at hw
    cases hw with
    | lit => exact ⟨_, rfl⟩
    | zero => cases hE
    | succ => cases hE
    | ctor => exact absurd hE.symm foldl_app_const_ne_lit
    | erased hb => subst hE; rw [srcErase] at hb; exact absurd hb (natTerm_ne_box _)
  · rcases hNc K cv hK hind with rfl | rfl
    · obtain ⟨cv0, h0, hp0, hf0⟩ := hN.zero
      rw [h0] at hK; cases hK
      have hps : ps = [] := List.eq_nil_of_length_eq_zero (by rw [hpl, hp0])
      have hfs : fs = [] := List.eq_nil_of_length_eq_zero (by rw [hfl, hf0])
      subst hps hfs
      generalize hE : mkAppN (.const ``Nat.zero us') ([] ++ [] : List Expr).toArray = E at hw
      cases hw with
      | lit => exact absurd hE (mkAppN_const_ne (fun _ _ h => by cases h)).symm
      | zero => exact ⟨_, rfl⟩
      | succ =>
        obtain ⟨h, -, -⟩ := SimIota.mkAppN_inj (as' := [_]) hE
        exact absurd h (by decide)
      | ctor _ h0' =>
        rw [← EraseProof.mkAppN_eq_foldl] at hE
        obtain ⟨rfl, -, -⟩ := SimIota.mkAppN_inj hE
        exact absurd rfl h0'
      | erased hb =>
        subst hE
        rw [show mkAppN (.const ``Nat.zero us') ([] ++ [] : List Expr).toArray =
          .const ``Nat.zero us' from rfl, srcErase,
          if_pos rfl, if_pos rfl] at hb
        exact absurd hb (natTerm_ne_box _)
    · obtain ⟨cv0, h0, hp0, hf0⟩ := hN.succ
      rw [h0] at hK; cases hK
      have hps : ps = [] := List.eq_nil_of_length_eq_zero (by rw [hpl, hp0])
      subst hps
      rw [hf0] at hfl
      obtain ⟨f, rfl⟩ : ∃ f, fs = [f] := by
        match fs, hfl with
        | [f], _ => exact ⟨f, rfl⟩
      generalize hE : mkAppN (.const ``Nat.succ us') ([] ++ [f] : List Expr).toArray = E at hw
      cases hw with
      | lit => exact absurd hE (mkAppN_const_ne (fun _ _ h => by cases h)).symm
      | zero =>
        obtain ⟨h, -, -⟩ := SimIota.mkAppN_inj (as' := []) hE
        exact absurd h (by decide)
      | succ => exact ⟨_, rfl⟩
      | ctor _ _ h1' =>
        rw [← EraseProof.mkAppN_eq_foldl] at hE
        obtain ⟨rfl, -, -⟩ := SimIota.mkAppN_inj hE
        exact absurd rfl h1'
      | erased hb =>
        subst hE
        rw [show mkAppN (.const ``Nat.succ us') ([] ++ [f] : List Expr).toArray =
          .app (.const ``Nat.succ us') f from rfl, srcErase, srcErase, if_neg (by decide),
          if_pos rfl] at hb
        unfold natSuccTerm at hb
        split at hb
        · exact absurd hb (natTerm_ne_box _)
        · exact absurd hb (natTerm_ne_box _)
        · exact absurd hb (natTerm_ne_box _)
        · rename_i h; exact (h _ rfl).elim

/-- `natCases_kernel` with, in addition, the major premise's value related only to numbers. -/
theorem natCases_kernel_nat {P : Prog} (hN : NatOK σ P) (hNc : NatCtors σ) {c : Name}
    {dv : DefinitionVal} {us : List Level} {iv : InductiveVal} {as : List Expr}
    {v m minor0 minor1 : Expr}
    (hdef : findDecl σ.decls c = some (.defnInfo dv))
    (hcs : σ.casesOn? c = some iv) (hlen : as.length = casesArity iv) (hnat : iv.name = ``Nat)
    (hsort : ∀ l, casesSortLevel iv us = some l → EvidentZero l = false)
    (hm : as[casesMajor iv]? = some m) (h0 : as[casesMajor iv + 1]? = some minor0)
    (h1 : as[casesMajor iv + 2]? = some minor1)
    (h : SrcEval σ C (mkAppN (.const c us) as.toArray) v) :
    ∃ mv, SrcEval σ C m mv ∧ (∀ {w : Val}, VRel σ mv w → ∃ n, w = .nat n) ∧
      ∀ n, VRel σ mv (.nat n) →
      (n = 0 ∧ SrcEval σ C minor0 v) ∨
      (∃ k f, n = k + 1 ∧ SimIota.Res σ C f ∧ VRel σ f (.nat k) ∧ LcnfProof.Total.vsz f < LcnfProof.Total.vsz mv ∧
        SrcEval σ C (.app minor1 f) v) := by
  obtain ⟨m', mv, hm', hmv, hcase⟩ := srcEval_natCases_inv hdef hcs hlen hnat hsort h
  rw [hm] at hm'; cases hm'
  have hshape : (∃ k, mv = .lit (.natVal k)) ∨ ∃ i fs, CtorValue σ ``Nat mv i fs := by
    rcases hcase with ⟨rfl, -⟩ | ⟨k, rfl, -⟩ | ⟨i, fs, -, hcv, -⟩
    · exact .inl ⟨0, rfl⟩
    · exact .inl ⟨k + 1, rfl⟩
    · exact .inr ⟨i, fs, hcv⟩
  refine ⟨mv, hmv, natMajor_nat hN hNc hshape, fun n hvr => ?_⟩
  rcases hcase with ⟨rfl, alt, halt, hv⟩ | ⟨k, rfl, alt, halt, hv⟩ | ⟨i, fs, alt, hcv, halt, hv⟩
  · rw [h0] at halt; cases halt
    exact .inl ⟨vrel_lit_nat hvr, hv⟩
  · rw [h1] at halt; cases halt
    rw [vrel_lit_nat hvr]
    exact .inr ⟨k, _, rfl, SimIota.res_of_eval .lit, .lit k, LcnfProof.Total.vsz_lit_pred_lt k, hv⟩
  · obtain ⟨K, us', cv, ps, hK, hind, hidx, hpl, hfl, hmvE⟩ := hcv
    have hres := SimIota.res_of_eval hmv
    subst hmvE
    generalize hE : mkAppN (.const K us') (ps ++ fs).toArray = E at hvr
    cases hvr with
    | lit => exact absurd hE (mkAppN_const_ne (fun _ _ h => by cases h)).symm
    | zero =>
      obtain ⟨rfl, -, hl⟩ := SimIota.mkAppN_inj (as' := []) hE
      obtain ⟨-, rfl⟩ := List.append_eq_nil_iff.mp hl
      rw [hN.zeroIdx cv hK] at hidx; subst hidx
      rw [h0] at halt; cases halt
      exact .inl ⟨rfl, hv⟩
    | succ ha =>
      rename_i a k
      obtain ⟨rfl, -, hl⟩ := SimIota.mkAppN_inj (as' := [a]) hE
      obtain ⟨cv', hK', hp', -⟩ := hN.succ
      rw [hK'] at hK; cases hK
      have hps : ps = [] := List.eq_nil_of_length_eq_zero (by rw [hpl, hp'])
      subst hps
      simp only [List.nil_append] at hl; subst hl
      rw [hN.succIdx _ hK'] at hidx; subst hidx
      rw [h1] at halt; cases halt
      refine .inr ⟨k, a, rfl, ?_, ha, LcnfProof.Total.vsz_lt_mkAppN _ (as := [a]) (by simp), hv⟩
      cases hres with
      | mk _ _ hargs => exact hargs _ us' _ [a] hK' (by simp) a (by simp)

end LcnfProof.Keq
