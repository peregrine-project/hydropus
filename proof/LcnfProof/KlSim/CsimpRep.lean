import LcnfProof.KlSim.Csimp

/-!
# The `@[csimp]` rule of `List.replicate`

As `List.length`'s rule (`KlSim/Csimp.lean`): LCNF calls `List.replicateTR` where the kernel front's
λ□ term calls `List.replicate`. In the auxiliary program with the structural replication `repDecl`
(`rep α n a = cases n | zero => [] | succ m => a :: rep α m a`), the check relates the λ□ constant
`List.replicate` to `repDecl`; `repDecl` returns `repV k a` on the number `k` (`rep_run`), and the
compiled `List.replicateTR.loop` and `List.replicateTR`, recognised by their shapes, return the
same list (`repLoop_run`, `repTR_run`); `callOK_replicateTR` is the rule.
-/

open Lean Lean.Compiler.LCNF

namespace LcnfProof.KlSim
open EraseProof
open LcnfProof.Total (RTy HasTy)

/-! ## The structural replication -/

def repName : Name := `_klsim_rep

/-- Variables of `repDecl`. -/
def rpFv (s : String) : FVarId := ⟨Name.mkSimple ("_klsim_rp_" ++ s)⟩

def repParams : Array (Param .pure) :=
  #[{ fvarId := rpFv "a", binderName := `α, type := .sort 1, borrow := false },
    { fvarId := rpFv "n", binderName := `n, type := natTyE, borrow := false },
    { fvarId := rpFv "x", binderName := `x, type := .sort 1, borrow := false }]

/-- The alternative of zero: `let z := List.nil ◾; return z`. -/
def repZero : Code .pure :=
  .let { fvarId := rpFv "z", binderName := `z, type := .sort 1,
         value := .const ``List.nil List.nil #[.erased] }
    (.return (rpFv "z"))

/-- The alternative of `succ m`: `let r := rep ◾ m x; let c := List.cons ◾ x r; return c`. -/
def repSucc : Code .pure :=
  .let { fvarId := rpFv "r", binderName := `r, type := .sort 1,
         value := .const repName List.nil #[.erased, .fvar (rpFv "m"), .fvar (rpFv "x")] }
    (.let { fvarId := rpFv "c", binderName := `c, type := .sort 1,
            value := .const ``List.cons List.nil #[.erased, .fvar (rpFv "x"), .fvar (rpFv "r")] }
      (.return (rpFv "c")))

def repAlts : Array (Alt .pure) :=
  #[.alt ``Nat.zero #[] repZero,
    .alt ``Nat.succ #[{ fvarId := rpFv "m", binderName := `m, type := natTyE, borrow := false }]
      repSucc]

def repBody : Code .pure := .cases (.mk ``Nat natTyE (rpFv "n") repAlts)

/-- The structural replication, as an LCNF declaration. -/
def repDecl : Decl .pure :=
  { name := repName, levelParams := List.nil, type := .sort 1, params := repParams,
    value := .code repBody, inlineAttr? := none }

/-- The auxiliary table of `List.replicate`. -/
abbrev auxTabR (T : Tab) : Tab := auxTabG T repName repDecl

/-- The LCNF list of `k` copies of `a`. -/
def repV : Nat → Val → Val
  | 0, _ => .ctor ``List.nil (List.cons .erased List.nil)
  | k + 1, a => .ctor ``List.cons (List.cons .erased (List.cons a (List.cons (repV k a) List.nil)))

/-- The entry of the structural replication in the auxiliary program. -/
def repEntry (kn : Kername) : Entry :=
  ⟨kn, repName, false, List.cons false (List.cons true (List.cons false List.nil)), true,
    ⟨`_klsim_rec⟩⟩

/-! ## The runs -/

theorem altFor_rep0 : altFor repAlts.toList ``Nat.zero = some (List.nil, repZero) := by
  simp [altFor, repAlts]

theorem altFor_repS :
    altFor repAlts.toList ``Nat.succ = some (List.cons (rpFv "m") List.nil, repSucc) := by
  simp [altFor, repAlts]

/-- The argument values of a call on `◾` and variables. -/
theorem argVals_erased_fv2 {ρ : Env} {x y : FVarId} {vx vy : Val} (hx : ρ.find? x = some vx)
    (hy : ρ.find? y = some vy) :
    argVals ρ #[.erased, .fvar x, .fvar y] =
      .ok (List.cons Val.erased (List.cons vx (List.cons vy List.nil))) := by
  simp [argVals, argVal, hx, hy, Res.ofOption]; rfl

/-- **The structural replication returns `k` copies.** -/
theorem rep_run {P : Prog} (hd : P.decl? repName = some repDecl) (hc : P.ctor? repName = none)
    (hnil : P.ctor? ``List.nil = some (1, 0)) (hcc : P.ctor? ``List.cons = some (1, 2)) :
    ∀ n ρ k wa w, ρ.find? (rpFv "n") = some (.nat k) → ρ.find? (rpFv "x") = some wa →
      evalCode P n ρ repBody = .ok w → w = repV k wa := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro ρ k wa w hn hx h
  cases n with
  | zero => simp [evalCode] at h
  | succ n =>
    simp only [repBody, evalCode, Cases.discr, Cases.alts, hn] at h
    cases k with
    | zero =>
      simp only [altFor_rep0] at h
      cases n with
      | zero => simp [evalCode] at h
      | succ n =>
      obtain ⟨v, hv, hk⟩ := evalCode_let_ok (d := ⟨rpFv "z", `z, .sort 1,
        .const ``List.nil List.nil #[.erased]⟩) h
      obtain ⟨ws, hws, rfl⟩ := evalLet_ctor hnil (by decide) (by decide) hv
      have e0 : argVals ρ #[Arg.erased] = .ok (List.cons Val.erased List.nil) := rfl
      rw [e0] at hws
      cases hws
      cases n with
      | zero => simp [evalCode] at hk
      | succ n =>
      simp only [evalCode] at hk
      rw [find?_eq, afind_cons_self] at hk
      simp only [Res.ofOption, Res.ok.injEq] at hk
      rw [← hk]; rfl
    | succ k =>
      simp only [altFor_repS] at h
      have hb : bindParams ρ (List.cons (rpFv "m") List.nil) (List.cons (Val.nat k) List.nil) =
          (rpFv "m", Val.nat k) :: ρ := rfl
      simp only [Bool.false_eq_true, ite_false, hb] at h
      have hmx : rpFv "x" ≠ rpFv "m" := by decide
      have hm' : Env.find? ((rpFv "m", Val.nat k) :: ρ) (rpFv "m") = some (.nat k) := by
        rw [find?_eq, afind_cons_self]
      have hx' : Env.find? ((rpFv "m", Val.nat k) :: ρ) (rpFv "x") = some wa := by
        rw [find?_eq, afind_cons_ne _ _ hmx, ← find?_eq]; exact hx
      cases n with
      | zero => simp [evalCode] at h
      | succ n1 =>
      obtain ⟨vr, hv1, hk1⟩ := evalCode_let_ok (d := ⟨rpFv "r", `r, .sort 1,
        .const repName List.nil #[.erased, .fvar (rpFv "m"), .fvar (rpFv "x")]⟩) h
      cases n1 with
      | zero => simp [evalLet] at hv1
      | succ n2 =>
      obtain ⟨ws, mm, hargs, hmm, -, hbody⟩ := evalLet_decl_ok hc hd rfl rfl rfl hv1
      rw [argVals_erased_fv2 hm' hx'] at hargs
      cases hargs
      have hvr : vr = repV k wa := by
        refine ih mm (by omega) _ k wa vr ?_ ?_ hbody
        · show Env.find? ((List.zip (List.cons (rpFv "a") (List.cons (rpFv "n") (List.cons (rpFv "x") List.nil)))
            (List.cons Val.erased (List.cons (Val.nat k) (List.cons wa List.nil)))).reverse ++ List.nil)
            (rpFv "n") = some (.nat k)
          simp only [List.zip_cons_cons, List.zip_nil_left, List.reverse_cons, List.reverse_nil,
            List.nil_append, List.cons_append, List.singleton_append, List.append_nil]
          rw [find?_eq, afind_cons_ne _ _ (by decide), afind_cons_self]
        · show Env.find? ((List.zip (List.cons (rpFv "a") (List.cons (rpFv "n") (List.cons (rpFv "x") List.nil)))
            (List.cons Val.erased (List.cons (Val.nat k) (List.cons wa List.nil)))).reverse ++ List.nil)
            (rpFv "x") = some wa
          simp only [List.zip_cons_cons, List.zip_nil_left, List.reverse_cons, List.reverse_nil,
            List.nil_append, List.cons_append, List.singleton_append, List.append_nil]
          rw [find?_eq, afind_cons_self]
      subst hvr
      cases n2 with
      | zero => simp [evalCode, evalLet, rbind_timeout] at hk1
      | succ n3 =>
      obtain ⟨vc, hv2, hk2⟩ := evalCode_let_ok (d := ⟨rpFv "c", `c, .sort 1,
        .const ``List.cons List.nil #[.erased, .fvar (rpFv "x"), .fvar (rpFv "r")]⟩) hk1
      obtain ⟨ws2, hws2, rfl⟩ := evalLet_ctor hcc (by decide) (by decide) hv2
      have hxr : rpFv "x" ≠ rpFv "r" := by decide
      rw [argVals_erased_fv2 (by rw [find?_eq, afind_cons_ne _ _ hxr, ← find?_eq]; exact hx')
        (by rw [find?_eq, afind_cons_self])] at hws2
      cases hws2
      simp only [evalCode] at hk2
      rw [find?_eq, afind_cons_self] at hk2
      simp only [Res.ofOption, Res.ok.injEq] at hk2
      rw [← hk2]; rfl

/-! ## The compiled replacement -/

/-- A constructor application on values that are there evaluates to the constructor value. -/
theorem evalLet_ctor_fwd {P : Prog} {ρ : Env} {c : Name} {us : List Level} {args : Array (Arg .pure)}
    {ws : List Val} {np nf : Nat} (hc : P.ctor? c = some (np, nf)) (hz : c ≠ ``Nat.zero)
    (hs : c ≠ ``Nat.succ) (ha : argVals ρ args = .ok ws) (hl : ws.length = np + nf) :
    evalLet P 1 ρ (.const c us args) = .ok (.ctor c ws) := by
  simp only [evalLet, ha, rbind_ok']
  change (match P.ctor? c with
    | some (np, nf) => if (ws.length == np + nf) = true then mkCtor c ws else Res.stuck
    | none => _) = _
  rw [hc]
  simp [hl, mkCtor, hz, hs]

/-- The shape of `List.replicateTR.loop α a n acc`: `cases n | zero => return acc | succ m =>
let c := List.cons _ a acc; let r := List.replicateTR.loop _ a m c; return r`. -/
def repLoopB (d : Decl .pure) : Bool :=
  match declParams d, d.value with
  | [_, pa, pn, pacc], .code (.cases cs) =>
    cs.discr == pn && nodupB (declParams d) &&
    (match altFor cs.alts.toList ``Nat.zero with
      | some ([], .return x) => x == pacc
      | _ => false) &&
    (match altFor cs.alts.toList ``Nat.succ with
      | some ([m], .let d1 (.let d2 (.return y))) =>
        !(m == pa) && !(m == pacc) && !(m == d1.fvarId) && !(pa == d1.fvarId) && y == d2.fvarId &&
        (match d1.value with
          | .const g _ args _ => g == ``List.cons && match args.toList with
            | [b, .fvar u1, .fvar u2] => nonVarB b && u1 == pa && u2 == pacc
            | _ => false
          | _ => false) &&
        (match d2.value with
          | .const g _ args _ => g == ``List.replicateTR.loop && match args.toList with
            | [b, .fvar u1, .fvar u2, .fvar u3] => nonVarB b && u1 == pa && u2 == m && u3 == d1.fvarId
            | _ => false
          | _ => false)
      | _ => false)
  | _, _ => false

/-- **The compiled `List.replicateTR.loop` puts `k` copies in front of the accumulator.** -/
theorem repLoop_run {P : Prog} {d : Decl .pure} {body : Code .pure}
    (hd : P.decl? ``List.replicateTR.loop = some d) (hc : P.ctor? ``List.replicateTR.loop = none)
    (hv : d.value = .code body) (hs : repLoopB d = true) (hcc : P.ctor? ``List.cons = some (1, 2))
    (wa : Val) : ∀ (k j : Nat) (w0 : Val), ∃ n, evalCode P n (bindParams List.nil (declParams d)
      (List.cons w0 (List.cons wa (List.cons (.nat k) (List.cons (repV j wa) List.nil))))) body =
        .ok (repV (k + j) wa) := by
  unfold repLoopB at hs
  split at hs
  · rename_i p0 pa pn pacc cs hps hvc
    rw [hv] at hvc
    cases hvc
    simp only [Bool.and_eq_true, beq_iff_eq] at hs
    obtain ⟨⟨⟨hdis, hnd⟩, hn⟩, hsucc⟩ := hs
    split at hn
    · rename_i x hzA
      simp only [beq_iff_eq] at hn
      rw [hn] at hzA
      split at hsucc
      · rename_i m d1 d2 y hsA
        simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, beq_iff_eq] at hsucc
        obtain ⟨⟨⟨⟨⟨⟨hma, hmacc⟩, hmd⟩, had1⟩, hy⟩, h1⟩, h2⟩ := hsucc
        have hma : m ≠ pa := by simpa using hma
        have hmacc : m ≠ pacc := by simpa using hmacc
        have hmd : m ≠ d1.fvarId := by simpa using hmd
        have had1 : pa ≠ d1.fvarId := by simpa using had1
        split at h1
        · rename_i g1 us1 args1 _ hd1
          simp only [Bool.and_eq_true, beq_iff_eq] at h1
          obtain ⟨rfl, h1⟩ := h1
          split at h1
          · rename_i b u1 u2 hq1
            simp only [Bool.and_eq_true, beq_iff_eq] at h1
            obtain ⟨⟨hb, e1⟩, e2⟩ := h1
            rw [e1, e2] at hq1
            split at h2
            · rename_i g2 us2 args2 _ hd2
              simp only [Bool.and_eq_true, beq_iff_eq] at h2
              obtain ⟨rfl, h2⟩ := h2
              split at h2
              · rename_i b' v1 v2 v3 hq2
                simp only [Bool.and_eq_true, beq_iff_eq] at h2
                obtain ⟨⟨⟨hb', f1⟩, f2⟩, f3⟩ := h2
                rw [f1, f2, f3] at hq2
                subst hy
                have hnd' := nodupB_sound hnd
                have hl4 : (declParams d).length = 4 := by rw [hps]; rfl
                have hsz : d.params.size = 4 := by simpa [declParams] using hl4
                have hlk : ∀ (w0 : Val) (k j : Nat), Env.find? (bindParams List.nil (declParams d) (List.cons w0 (List.cons wa (List.cons (Val.nat k) (List.cons (repV j wa) List.nil))))) pa = some wa ∧
                    Env.find? (bindParams List.nil (declParams d) (List.cons w0 (List.cons wa (List.cons (Val.nat k) (List.cons (repV j wa) List.nil))))) pn = some (.nat k) ∧
                    Env.find? (bindParams List.nil (declParams d) (List.cons w0 (List.cons wa (List.cons (Val.nat k) (List.cons (repV j wa) List.nil))))) pacc = some (repV j wa) := by
                  intro w0 k j
                  have g := fun i (hi : i < 4) => afind_zip_rev
                    (vs := List.cons w0 (List.cons wa (List.cons (.nat k) (List.cons (repV j wa) List.nil))))
                    List.nil hnd' (by rw [hl4]; rfl) i (by omega)
                  have e1 := g 1 (by omega)
                  have e2 := g 2 (by omega)
                  have e3 := g 3 (by omega)
                  simp only [hps, List.getElem_cons_succ, List.getElem_cons_zero] at e1 e2 e3
                  refine ⟨?_, ?_, ?_⟩ <;> (unfold bindParams; rw [find?_eq, hps]) <;> assumption
                intro k
                induction k with
                | zero =>
                  intro j w0
                  obtain ⟨g1, g2, g3⟩ := hlk w0 0 j
                  refine ⟨2, ?_⟩
                  simp only [evalCode, hdis, g2, hzA]
                  simp [g3, Res.ofOption]
                | succ k ih =>
                  intro j w0
                  obtain ⟨n, hn⟩ := ih (j + 1) .erased
                  obtain ⟨g1, g2, g3⟩ := hlk w0 (k + 1) j
                  set ρ := bindParams List.nil (declParams d)
                    (List.cons w0 (List.cons wa (List.cons (.nat (k + 1)) (List.cons (repV j wa) List.nil))))
                    with hρ
                  have f_a : Env.find? ((m, Val.nat k) :: ρ) pa = some wa := by
                    rw [find?_eq, afind_cons_ne _ _ (Ne.symm hma), ← find?_eq]; exact g1
                  have f_acc : Env.find? ((m, Val.nat k) :: ρ) pacc = some (repV j wa) := by
                    rw [find?_eq, afind_cons_ne _ _ (Ne.symm hmacc), ← find?_eq]; exact g3
                  have hav1 : argVals ((m, Val.nat k) :: ρ) args1 =
                      .ok (List.cons Val.erased (List.cons wa (List.cons (repV j wa) List.nil))) := by
                    unfold argVals; rw [hq1]
                    simp only [List.mapM_cons, List.mapM_nil, argVal_nonVar hb]
                    simp only [argVal, f_a, f_acc, Res.ofOption]
                    rfl
                  have hS := evalLet_ctor_fwd (us := us1) hcc (by decide) (by decide) hav1 rfl
                  have hav2 : argVals ((d1.fvarId, repV (j + 1) wa) :: (m, Val.nat k) :: ρ) args2 =
                      .ok (List.cons Val.erased (List.cons wa (List.cons (.nat k)
                        (List.cons (repV (j + 1) wa) List.nil)))) := by
                    have e1 : Env.find? ((d1.fvarId, repV (j + 1) wa) :: (m, Val.nat k) :: ρ) pa = some wa := by
                      rw [find?_eq, afind_cons_ne _ _ had1, ← find?_eq]; exact f_a
                    have e2 : Env.find? ((d1.fvarId, repV (j + 1) wa) :: (m, Val.nat k) :: ρ) m =
                        some (.nat k) := by
                      rw [find?_eq, afind_cons_ne _ _ hmd, afind_cons_self]
                    have e3 : Env.find? ((d1.fvarId, repV (j + 1) wa) :: (m, Val.nat k) :: ρ) d1.fvarId =
                        some (repV (j + 1) wa) := by
                      rw [find?_eq, afind_cons_self]
                    unfold argVals; rw [hq2]
                    simp only [List.mapM_cons, List.mapM_nil, argVal_nonVar hb']
                    simp only [argVal, e1, e2, e3, Res.ofOption]
                    rfl
                  have hC := evalLet_call (us := us2) hc hd hv (by rw [hsz]; rfl) (by simp) hav2
                    (evalCode_mono hn (Nat.le_succ n))
                  have hR : evalCode P 1 ((d2.fvarId, repV (k + (j + 1)) wa) ::
                      (d1.fvarId, repV (j + 1) wa) :: (m, Val.nat k) :: ρ) (.return d2.fvarId) =
                      .ok (repV (k + (j + 1)) wa) := by
                    simp [evalCode, find?_eq, afind_cons_self, Res.ofOption]
                  have hL2 := evalCode_let (k := .return d2.fvarId) (by rw [hd2]; exact hC) hR
                  have hL1 := evalCode_let (k := .let d2 (.return d2.fvarId))
                    (by rw [hd1]; exact hS) hL2
                  refine ⟨max 1 (max (n + 3) 1 + 1) + 1 + 1, ?_⟩
                  have e : k + (j + 1) = k + 1 + j := by omega
                  rw [← e]
                  simp only [evalCode, hdis, g2, hsA]
                  exact hL1
              · cases h2
            · cases h2
          · cases h1
        · cases h1
      · cases hsucc
    · cases hn
  · cases hs

/-- The shape of `List.replicateTR α n a`: `let z := List.nil _; let r := List.replicateTR.loop _ a n z;
return r`. -/
def repTRB (d : Decl .pure) : Bool :=
  match declParams d, d.value with
  | [_, qn, qa], .code (.let z (.let r (.return y))) =>
    nodupB (declParams d) && y == r.fvarId && !(qn == z.fvarId) && !(qa == z.fvarId) &&
    (match z.value with
      | .const g _ args _ => g == ``List.nil && match args.toList with
        | [b] => nonVarB b
        | _ => false
      | _ => false) &&
    (match r.value with
      | .const g _ args _ => g == ``List.replicateTR.loop && match args.toList with
        | [b, .fvar u1, .fvar u2, .fvar u3] => nonVarB b && u1 == qa && u2 == qn && u3 == z.fvarId
        | _ => false
      | _ => false)
  | _, _ => false

theorem repTRB_size {d : Decl .pure} (hs : repTRB d = true) : d.params.size = 3 := by
  unfold repTRB at hs
  split at hs
  · rename_i hps _
    simpa [declParams] using congrArg List.length hps
  · cases hs

theorem repLoopB_size {d : Decl .pure} (hs : repLoopB d = true) : d.params.size = 4 := by
  unfold repLoopB at hs
  split at hs
  · rename_i hps _
    simpa [declParams] using congrArg List.length hps
  · cases hs

/-- **The compiled `List.replicateTR` returns `k` copies.** -/
theorem repTR_run {P : Prog} {d dl : Decl .pure} {body bodyL : Code .pure}
    (hv : d.value = .code body) (hs : repTRB d = true)
    (hdl : P.decl? ``List.replicateTR.loop = some dl) (hcl : P.ctor? ``List.replicateTR.loop = none)
    (hvl : dl.value = .code bodyL) (hsl : repLoopB dl = true)
    (hnil : P.ctor? ``List.nil = some (1, 0)) (hcc : P.ctor? ``List.cons = some (1, 2))
    (w0 wa : Val) (k : Nat) :
    ∃ n, evalCode P n (bindParams List.nil (declParams d)
      (List.cons w0 (List.cons (.nat k) (List.cons wa List.nil)))) body = .ok (repV k wa) := by
  obtain ⟨n, hn⟩ := repLoop_run hdl hcl hvl hsl hcc wa k 0 .erased
  unfold repTRB at hs
  split at hs
  · rename_i q0 qn qa z r y hps hvc
    rw [hv] at hvc
    cases hvc
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not, Bool.not_true] at hs
    obtain ⟨⟨⟨⟨⟨hnd, hy⟩, hqn⟩, hqa⟩, hz⟩, hr⟩ := hs
    have hqn : qn ≠ z.fvarId := by simpa using hqn
    have hqa : qa ≠ z.fvarId := by simpa using hqa
    split at hz
    · rename_i g0 us0 args0 _ hzv
      simp only [Bool.and_eq_true, beq_iff_eq] at hz
      obtain ⟨rfl, hz⟩ := hz
      split at hz
      · rename_i b hq0
        split at hr
        · rename_i g us args _ hrv
          simp only [Bool.and_eq_true, beq_iff_eq] at hr
          obtain ⟨rfl, hr⟩ := hr
          split at hr
          · rename_i b' u1 u2 u3 hargs
            simp only [Bool.and_eq_true, beq_iff_eq] at hr
            obtain ⟨⟨⟨hb', e1⟩, e2⟩, e3⟩ := hr
            rw [e1, e2, e3] at hargs
            subst hy
            have hnd' := nodupB_sound hnd
            have hl3 : (declParams d).length = 3 := by rw [hps]; rfl
            have g := fun i (hi : i < 3) => afind_zip_rev
              (vs := List.cons w0 (List.cons (Val.nat k) (List.cons wa List.nil))) List.nil hnd'
              (by rw [hl3]; rfl) i (by omega)
            have e1 := g 1 (by omega)
            have e2 := g 2 (by omega)
            simp only [hps, List.getElem_cons_succ, List.getElem_cons_zero] at e1 e2
            set ρ := bindParams List.nil (declParams d)
              (List.cons w0 (List.cons (Val.nat k) (List.cons wa List.nil))) with hρ
            have hqn' : ρ.find? qn = some (.nat k) := by
              rw [hρ]; unfold bindParams; rw [find?_eq, hps]; exact e1
            have hqa' : ρ.find? qa = some wa := by
              rw [hρ]; unfold bindParams; rw [find?_eq, hps]; exact e2
            have hav0 : argVals ρ args0 = .ok (List.cons Val.erased List.nil) := by
              unfold argVals; rw [hq0]
              simp only [List.mapM_cons, List.mapM_nil, argVal_nonVar hz]
              rfl
            have hZ := evalLet_ctor_fwd (us := us0) hnil (by decide) (by decide) hav0 rfl
            have hav : argVals ((z.fvarId, repV 0 wa) :: ρ) args =
                .ok (List.cons Val.erased (List.cons wa (List.cons (.nat k)
                  (List.cons (repV 0 wa) List.nil)))) := by
              have f1 : Env.find? ((z.fvarId, repV 0 wa) :: ρ) qa = some wa := by
                rw [find?_eq, afind_cons_ne _ _ hqa, ← find?_eq]; exact hqa'
              have f2 : Env.find? ((z.fvarId, repV 0 wa) :: ρ) qn = some (.nat k) := by
                rw [find?_eq, afind_cons_ne _ _ hqn, ← find?_eq]; exact hqn'
              have f3 : Env.find? ((z.fvarId, repV 0 wa) :: ρ) z.fvarId = some (repV 0 wa) := by
                rw [find?_eq, afind_cons_self]
              unfold argVals; rw [hargs]
              simp only [List.mapM_cons, List.mapM_nil, argVal_nonVar hb']
              simp only [argVal, f1, f2, f3, Res.ofOption]
              rfl
            have hC := evalLet_call (us := us) hcl hdl hvl (by rw [repLoopB_size hsl]; rfl) (by simp)
              hav (evalCode_mono hn (Nat.le_succ n))
            have hR : evalCode P 1 ((r.fvarId, repV (k + 0) wa) :: (z.fvarId, repV 0 wa) :: ρ)
                (.return r.fvarId) = .ok (repV (k + 0) wa) := by
              simp [evalCode, find?_eq, afind_cons_self, Res.ofOption]
            have hL2 := evalCode_let (k := .return r.fvarId) (by rw [hrv]; exact hC) hR
            have hL1 := evalCode_let (k := .let r (.return r.fvarId)) (by rw [hzv]; exact hZ) hL2
            exact ⟨_, by simpa using hL1⟩
          · cases hr
        · cases hr
      · cases hz
    · cases hz
  · cases hs

/-! ## The rule -/

/-- The return of `List.replicateTR`'s shape has no run-time type, or the type `List t` with the
element parameter of type `t`. -/
def repTRRetB (ty : FVarId → Option RTy) (d : Decl .pure) : Bool :=
  match declParams d, d.value with
  | [_, _, qa], .code (.let _ (.let _ (.return y))) => match ty y with
    | none => true
    | some (.list t) => ty qa == some t
    | some _ => false
  | _, _ => false

theorem repTRRetB_sound {ty : FVarId → Option RTy} {d : Decl .pure} {body : Code .pure}
    (h : repTRRetB ty d = true) (hv : d.value = .code body) :
    ∀ f u, retTyK ty f body u = true → ∃ t qa, u = .list t ∧ (declParams d)[2]? = some qa ∧
      ty qa = some t := by
  intro f u hr
  unfold repTRRetB at h
  split at h
  · rename_i q0 qn qa z r y hps hvc
    rw [hv] at hvc
    cases hvc
    match f, hr with
    | f + 3, hr =>
      simp only [retTyK, beq_iff_eq] at hr
      rw [hr] at h
      cases u with
      | list t =>
        simp only [beq_iff_eq] at h
        exact ⟨t, qa, rfl, by rw [hps]; rfl, h⟩
      | _ => simp at h
    | 0, hr => simp [retTyK] at hr
    | 1, hr => simp [retTyK] at hr
    | 2, hr => simp [retTyK] at hr
  · cases h

/-- `k` copies of a value of type `t` are a list of `t`. -/
theorem hasTy_repV {t : RTy} {wa : Val} (h : HasTy t wa) : ∀ k, HasTy (.list t) (repV k wa)
  | 0 => .nil
  | k + 1 => .cons h (hasTy_repV h k)

variable {T : Tab}

/-- **The rule of `List.replicate`'s `@[csimp]` replacement.** -/
theorem callOK_replicateTR {kn : Kername}
    (hA : CallOK (auxTabR T) (.const kn) repName false
      (List.cons false (List.cons true (List.cons false List.nil))))
    (hcl : T.P.ctor? repName = none) (hcc : T.P.ctor? ``List.cons = some (1, 2))
    (hnil : T.P.ctor? ``List.nil = some (1, 0))
    {d dl : Decl .pure} {body bodyL : Code .pure}
    (hd : T.P.decl? ``List.replicateTR = some d) (hc : T.P.ctor? ``List.replicateTR = none)
    (hv : d.value = .code body) (hs : repTRB d = true)
    (hdl : T.P.decl? ``List.replicateTR.loop = some dl)
    (hcl' : T.P.ctor? ``List.replicateTR.loop = none)
    (hvl : dl.value = .code bodyL) (hsl : repLoopB dl = true)
    (hret : repTRRetB (T.tyd ``List.replicateTR) d = true) :
    CallOK T (.const kn) ``List.replicateTR false
      (List.cons false (List.cons true (List.cons false List.nil))) := by
  intro ρ us args as ws v hargs hrel hal hnat hev hsa'
  obtain ⟨n, w2, h1, h2, -, -⟩ := hA ρ us args as ws v hargs hrel.toAux hal hnat hev
    (fun _ _ _ _ _ _ _ hp _ => by simp [auxTabR, auxTabG] at hp)
  have hwl : ws.length = 3 := by rw [← hrel.length, hal]; rfl
  have hsz : args.size = 3 := by
    have := (argVals_fvar (as := args.toList) hargs).1
    simp only [Array.length_toList] at this; omega
  have hd' : (auxTabR T).P.decl? repName = some repDecl := by
    show (if repName == repName then some repDecl else T.P.decl? repName) = _
    simp
  obtain ⟨w0, wn, wa, rfl⟩ : ∃ w0 wn wa, ws = List.cons w0 (List.cons wn (List.cons wa List.nil)) := by
    match ws, hwl with
    | [w0, wn, wa], _ => exact ⟨w0, wn, wa, rfl⟩
  obtain ⟨k, hk⟩ := hnat 1 rfl
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hk
  subst hk
  cases n with
  | zero => simp [evalLet] at h1
  | succ n =>
  obtain ⟨ws', m, hargs', -, -, hbody⟩ := evalLet_decl_ok (P := (auxTabR T).P) hcl hd' rfl rfl
    (by rw [hsz]; rfl) h1
  rw [hargs] at hargs'
  cases hargs'
  have hw2 : w2 = repV k wa := by
    refine rep_run (P := (auxTabR T).P) hd' hcl hnil hcc m _ k wa w2 ?_ ?_ hbody
    · show Env.find? ((List.zip (List.cons (rpFv "a") (List.cons (rpFv "n") (List.cons (rpFv "x") List.nil)))
        (List.cons w0 (List.cons (Val.nat k) (List.cons wa List.nil)))).reverse ++ List.nil)
        (rpFv "n") = some (.nat k)
      simp only [List.zip_cons_cons, List.zip_nil_left, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.cons_append, List.singleton_append, List.append_nil]
      rw [find?_eq, afind_cons_ne _ _ (by decide), afind_cons_self]
    · show Env.find? ((List.zip (List.cons (rpFv "a") (List.cons (rpFv "n") (List.cons (rpFv "x") List.nil)))
        (List.cons w0 (List.cons (Val.nat k) (List.cons wa List.nil)))).reverse ++ List.nil)
        (rpFv "x") = some wa
      simp only [List.zip_cons_cons, List.zip_nil_left, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.cons_append, List.singleton_append, List.append_nil]
      rw [find?_eq, afind_cons_self]
  subst hw2
  obtain ⟨n', hn'⟩ := repTR_run hv hs hdl hcl' hvl hsl hnil hcc w0 wa k
  refine ⟨n' + 3, repV k wa, ?_, h2.ofAux, fun h => (by cases h), ?_⟩
  · exact evalLet_call hc hd hv (by rw [repTRB_size hs]; rfl) (by simp) hargs
      (evalCode_mono hn' (Nat.le_succ n'))
  · intro d' body' f' u hd2 hv2 hr
    rw [hd] at hd2; cases hd2
    rw [hv] at hv2; cases hv2
    obtain ⟨t, qa, rfl, hqa, hty⟩ := repTRRetB_sound hret hv f' u hr
    exact hasTy_repV (hsa' d hd 2 qa t wa hqa hty rfl) k

/-! ## The check -/

/-- The λ□ call of `List.replicate` (the constant `kn`) and the LCNF call of `List.replicateTR`. -/
def repCall (kn : Kername) : LBTerm × Name × Bool × List Bool :=
  (.const kn, ``List.replicateTR, false, List.cons false (List.cons true (List.cons false List.nil)))

/-- **The check of `List.replicate`'s `@[csimp]` rule** for the λ□ constant `kn`. -/
def repCsB (T : Tab) (pk : Kername → Name → Bool) (bs : List BEntry) (hs : List HEntry)
    (cinv : Name → Option (InductiveId × Nat)) (fuel : Nat) (kn : Kername) : Bool :=
  let C0 := bs.map BEntry.call ++ hs.map HEntry.call
  (T.P.ctor? repName).isNone && decide (T.P.ctor? ``List.cons = some (1, 2)) &&
    decide (T.P.ctor? ``List.nil = some (1, 0)) &&
    primsB (auxTabR T) pk bs && headsB (auxTabR T) bs hs &&
    entryB (auxTabR T) cinv fuel C0 (repEntry kn) &&
    (T.P.ctor? ``List.replicateTR).isNone && (T.P.ctor? ``List.replicateTR.loop).isNone &&
    match T.P.decl? ``List.replicateTR, T.P.decl? ``List.replicateTR.loop with
    | some d, some dl => match d.value, dl.value with
      | .code _, .code _ => repTRB d && repLoopB dl && repTRRetB (T.tyd ``List.replicateTR) d
      | _, _ => false
    | _, _ => false

theorem primsB_soundR {Q : Prog} {lenv : GlobalDeclarations} {iid : InductiveId}
    {cn : InductiveId → Nat → Option Name} {ty : FVarId → Option RTy}
    {tyd : Name → FVarId → Option RTy} {pk : Kername → Name → Bool}
    (hpk : ∀ kn g op, pk kn g = true → binOp g = some op → PrimRun lenv iid kn op)
    (hpkB : ∀ kn g op, pk kn g = true → boolOp g = some op →
      PrimRunV ⟨lenv, Q.withNat, iid, cn, ty, tyd⟩ kn fun a b => boolV (op a b))
    (hpkD : ∀ kn g op, pk kn g = true → decOp g = some op →
      PrimRunV ⟨lenv, Q.withNat, iid, cn, ty, tyd⟩ kn fun a b => decV (op a b))
    {bs : List BEntry} (h : primsB (auxTabR ⟨lenv, Q.withNat, iid, cn, ty, tyd⟩) pk bs = true) :
    ∀ c ∈ bs.map BEntry.call,
      CallOK (auxTabR ⟨lenv, Q.withNat, iid, cn, ty, tyd⟩) c.1 c.2.1 c.2.2.1 c.2.2.2 := by
  intro c hc
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
  have h1 := List.all_eq_true.mp h e he
  simp only [Bool.and_eq_true, Bool.or_eq_true, Option.isSome_iff_exists,
    Option.isNone_iff_eq_none] at h1
  obtain ⟨⟨⟨hop, hd⟩, hc⟩, hk⟩ := h1
  rcases hop with (⟨op, hop⟩ | ⟨op, hop⟩) | ⟨op, hop⟩
  · simp only [BEntry.call, hop, Option.isSome_some]
    exact callOK_prim (withNat_prim (Q := Q) hop) hd hc (hpk _ _ _ hk hop)
  · simp only [BEntry.call, binOp_boolOp hop, Option.isSome_none]
    refine callOK_primV (withNat_primB (Q := Q) hop) hd hc fun x y => ?_
    obtain ⟨r, h1, h2⟩ := hpkB _ _ _ hk hop x y
    exact ⟨r, h1, h2.toAux⟩
  · simp only [BEntry.call, binOp_decOp hop, Option.isSome_none]
    refine callOK_primV (withNat_primD (Q := Q) hop) hd hc fun x y => ?_
    obtain ⟨r, h1, h2⟩ := hpkD _ _ _ hk hop x y
    exact ⟨r, h1, h2.toAux⟩

/-- **Soundness of `repCsB`.** -/
theorem repCsB_sound {Q : Prog} {lenv : GlobalDeclarations} {iid : InductiveId}
    {cn : InductiveId → Nat → Option Name} {ty : FVarId → Option RTy}
    {tyd : Name → FVarId → Option RTy} {pk : Kername → Name → Bool}
    (hpk : ∀ kn g op, pk kn g = true → binOp g = some op → PrimRun lenv iid kn op)
    (hpkB : ∀ kn g op, pk kn g = true → boolOp g = some op →
      PrimRunV ⟨lenv, Q.withNat, iid, cn, ty, tyd⟩ kn fun a b => boolV (op a b))
    (hpkD : ∀ kn g op, pk kn g = true → decOp g = some op →
      PrimRunV ⟨lenv, Q.withNat, iid, cn, ty, tyd⟩ kn fun a b => decV (op a b))
    (hN : NatOK ⟨lenv, Q.withNat, iid, cn, ty, tyd⟩) (hlnf : LenvNoFV lenv)
    {bs : List BEntry} {hs : List HEntry} {cinv : Name → Option (InductiveId × Nat)} {fuel : Nat}
    {kn : Kername} (h : repCsB ⟨lenv, Q.withNat, iid, cn, ty, tyd⟩ pk bs hs cinv fuel kn = true) :
    CallOK ⟨lenv, Q.withNat, iid, cn, ty, tyd⟩ (repCall kn).1 (repCall kn).2.1 (repCall kn).2.2.1
      (repCall kn).2.2.2 := by
  unfold repCsB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hcl, hcc⟩, hnil⟩, hp⟩, hh⟩, he⟩, hct⟩, hca⟩, hd⟩ := h
  have hN' : NatOK (auxTabR ⟨lenv, Q.withNat, iid, cn, ty, tyd⟩) := natOK_auxG hN (by decide)
  have hB := primsB_soundR hpk hpkB hpkD hp
  have hH := headsB_sound hN' hB hh
  have hC : ∀ c ∈ bs.map BEntry.call ++ hs.map HEntry.call,
      CallOK (auxTabR ⟨lenv, Q.withNat, iid, cn, ty, tyd⟩) c.1 c.2.1 c.2.2.1 c.2.2.2 := by
    intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact hB c hc
    · exact hH c hc
  have hA := entryB_sound hN' hlnf hC he
  split at hd
  · rename_i d dl hdd hddl
    split at hd
    · rename_i body bodyL hv hvl
      simp only [Bool.and_eq_true] at hd
      obtain ⟨⟨h1, h2⟩, h3⟩ := hd
      exact callOK_replicateTR hA hcl hcc hnil hdd hct hv h1 hddl hca hvl h2 h3
    · cases hd
  · cases hd

/-- **The check of a program with builtins, the `@[csimp]` rules of `List.length` (λ□ constants
`lks`) and `List.replicate` (`rks`), blocks and specialisations.** -/
def klCheckNBSR (pk : Kername → Name → Bool) (lenv : GlobalDeclarations) (Q : Prog)
    (iid : InductiveId) (cn : InductiveId → Nat → Option Name)
    (cinv : Name → Option (InductiveId × Nat)) (bs : List BEntry) (hs : List HEntry)
    (lks rks : List Kername) (bks : List (List (@FixDef LBTerm) × List BMem)) (sps : List SpecE)
    (es : List Entry) (fuel : Nat) (tb : LBTerm) (f : Name) (tyd : Name → FVarId → Option RTy) :
    Bool :=
  let T : Tab := ⟨lenv, Q.withNat, iid, cn, fun _ => none, tyd⟩
  let C0 := bs.map BEntry.call ++ hs.map HEntry.call ++ lks.map lenCall ++ rks.map repCall
  natOKB T && lenvNoFVB lenv && primsB T pk bs && headsB T bs hs &&
    lks.all (lenCsB T pk bs hs cinv fuel) && rks.all (repCsB T pk bs hs cinv fuel) &&
    blocksB T cinv fuel C0 bks &&
    specsB T cinv fuel (C0 ++ blockCalls bks) sps &&
    entriesB T cinv fuel (C0 ++ blockCalls bks ++ specCalls sps) es &&
    rootB T cinv fuel (C0 ++ blockCalls bks ++ specCalls sps ++ es.map Entry.call) tb f

theorem klCheckNBSR_sound {pk : Kername → Name → Bool} {lenv : GlobalDeclarations} {Q : Prog}
    {iid : InductiveId} {cn : InductiveId → Nat → Option Name}
    {cinv : Name → Option (InductiveId × Nat)} {bs : List BEntry} {hs : List HEntry}
    {lks rks : List Kername} {bks : List (List (@FixDef LBTerm) × List BMem)} {sps : List SpecE}
    {es : List Entry} {fuel : Nat} {tb : LBTerm} {f : Name} {tyd : Name → FVarId → Option RTy}
    (hpk : ∀ kn g op, pk kn g = true → binOp g = some op → PrimRun lenv iid kn op)
    (hpkB : ∀ kn g op, pk kn g = true → boolOp g = some op →
      PrimRunV ⟨lenv, Q.withNat, iid, cn, fun _ => none, tyd⟩ kn fun a b => boolV (op a b))
    (hpkD : ∀ kn g op, pk kn g = true → decOp g = some op →
      PrimRunV ⟨lenv, Q.withNat, iid, cn, fun _ => none, tyd⟩ kn fun a b => decV (op a b))
    (h : klCheckNBSR pk lenv Q iid cn cinv bs hs lks rks bks sps es fuel tb f tyd = true) {n : Nat}
    (hev : LBEval defaultFlags lenv tb (LM.Init.numL iid n)) :
    ∃ k, evalDecl Q.withNat k f = .ok (.nat n) := by
  unfold klCheckNBSR at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h6⟩, h9⟩, h10⟩, h7⟩, h8⟩, h4⟩, h5⟩ := h
  have hN := natOKB_sound (T := ⟨lenv, Q.withNat, iid, cn, fun _ => none, tyd⟩) (withNat_succ Q) h1
  have hB := primsB_sound hpk hpkB hpkD h3
  have hH := headsB_sound hN hB h6
  have hBH : ∀ c ∈ bs.map BEntry.call ++ hs.map HEntry.call ++ lks.map lenCall ++ rks.map repCall,
      CallOK ⟨lenv, Q.withNat, iid, cn, fun _ => none, tyd⟩ c.1 c.2.1 c.2.2.1 c.2.2.2 := by
    intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · rcases List.mem_append.mp hc with hc | hc
      · rcases List.mem_append.mp hc with hc | hc
        · exact hB c hc
        · exact hH c hc
      · obtain ⟨kn, hk, rfl⟩ := List.mem_map.mp hc
        exact lenCsB_sound hpk hpkB hpkD hN (lenvNoFVB_sound h2) (List.all_eq_true.mp h9 kn hk)
    · obtain ⟨kn, hk, rfl⟩ := List.mem_map.mp hc
      exact repCsB_sound hpk hpkB hpkD hN (lenvNoFVB_sound h2) (List.all_eq_true.mp h10 kn hk)
  have hK := blocksB_sound hN bks _ h7 hBH
  have hS := specsB_sound hN sps _ h8 hK
  have hC := entriesB_sound hN (lenvNoFVB_sound h2) es _ h4 hS
  exact root_sim (T := ⟨lenv, Q.withNat, iid, cn, fun _ => none, tyd⟩) hN h5 hC hev

/-- The λ□ constants of `List.replicate` that pass `repCsB`. -/
def mkRks (T : Tab) (pk : Kername → Name → Bool) (bs : List BEntry) (hs : List HEntry)
    (cinv : Name → Option (InductiveId × Nat)) (fuel : Nat) : List Kername :=
  let kn := toKername ``List.replicate
  if (T.P.decl? ``List.replicateTR).isSome && repCsB T pk bs hs cinv fuel kn then
    List.cons kn List.nil
  else List.nil

/-- The plan with both `@[csimp]` rules (`mkPlanNBSC` with the calls of `rks`). -/
def mkPlanNBSR (lenv : GlobalDeclarations) (Q : Prog) (iid : InductiveId)
    (comps : List Erasure.FromLCNF.Component) (bs : List BEntry) (hs : List HEntry)
    (lks rks : List Kername) (fuel : Nat) (tyd : Name → FVarId → Option RTy) :
    List (List (@FixDef LBTerm) × List BMem) × List SpecE × Plan :=
  let cn := cnOf lenv
  let cinv := cinvOf lenv
  let T : Tab := ⟨lenv, Q.withNat, iid, cn, fun _ => none, tyd⟩
  let C0 := bs.map BEntry.call ++ hs.map HEntry.call ++ lks.map lenCall ++ rks.map repCall
  let bks := mkBlocks T cinv fuel C0 comps
  let sps := mkSpecs T cinv fuel (C0 ++ blockCalls bks) comps
  let cands := candidates lenv comps
  let (es, rest) := planEntries T cinv fuel (C0 ++ blockCalls bks ++ specCalls sps)
    (cands.length + 1) List.nil cands none
  let done := fun g => bks.any (fun bk => bk.2.any (·.g == g)) || sps.any (·.g == g) ||
    (!lks.isEmpty && (g == ``List.lengthTR || g == ``List.lengthTRAux)) ||
    (!rks.isEmpty && (g == ``List.replicateTR || g == ``List.replicateTR.loop))
  let rejected := (rest.map (·.g)).filter fun g => !(es.any (·.g == g)) && !done g
  (bks, sps, ⟨cn, cinv, es, rejected.eraseDups⟩)

end LcnfProof.KlSim
