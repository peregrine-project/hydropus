import Middle.E2E.FoldRan
import Middle.E2E.NbeRun
import Middle.E2E.NbeWord

/-!
# The source of the selector computes the checker

`headN` computes the three cases of `chkMain` up to the function that is called there. **`runs_checker`**: the source of `chkMain` computes `checker` on lists
of words, the premise `RunsAtFold` of the end theorem.
-/

set_option autoImplicit false
set_option linter.dupNamespace false

namespace KleeneReal.Nbe
open Lean KleeneReal.RelTest EraseProof Hydropus.IO.Fold
open Hydropus.IO hiding Ty

/-- The term after `j` steps at the head: an application, or a match on a literal. -/
def headN (P : List ConstantInfo) (n : ℕ) : ℕ → Lean.Expr → Option Lean.Expr
  | 0, e => some e
  | j + 1, e => match e with
    | .app (.app (.app (.app (.const c _) _) (.lit (.natVal m))) z) s =>
      if casesD P c = some (``Nat, 1, 4) then match m with
        | 0 => headN P n j z
        | m + 1 => headN P n j (.app s (.lit (.natVal m)))
      else none
    | e => (tail P n 1 e).bind (headN P n j)

theorem _root_.KleeneReal.Runs.of_head {P : List ConstantInfo} {n : ℕ} (j : ℕ) {e e' v : Lean.Expr} (h : headN P n j e = some e') (hv : Runs P e' v) :
    Runs P e v := by
  induction j generalizing e with
  | zero => cases h; exact hv
  | succ j ih =>
    unfold headN at h
    split at h
    · rename_i c us M m z s
      split at h
      case isFalse => cases h
      rename_i hc
      obtain ⟨iv, h1, h2⟩ := Option.map_eq_some_iff.1 hc
      simp only [Prod.mk.injEq] at h2
      obtain ⟨e1, e2, e3⟩ := h2
      cases m with
      | zero =>
        exact fun C => .casesLitZero (as := M :: .lit (.natVal 0) :: z :: s :: .nil) h1 e1 (by rw [e3]; rfl) (by rw [e2]; rfl) .lit (by rw [e2]; rfl) (ih h C)
      | succ m =>
        exact fun C => .casesLitSucc (as := M :: .lit (.natVal (m + 1)) :: z :: s :: .nil) h1 e1 (by rw [e3]; rfl) (by rw [e2]; rfl) .lit (by rw [e2]; rfl)
          (ih h C)
    · obtain ⟨e'', h1, h2⟩ := Option.bind_eq_some_iff.1 h
      exact .of_tail h1 (ih h2)

/-- `chkMain` at a literal. -/
def selE (i : ℕ) : Lean.Expr := .app (.const ``chkMain .nil) (.lit (.natVal i))

theorem sel1_ev : Ev (P := W.P) (selE 1) (.arr W.Rep.KleeneReal.Nbe.St fun _ => .arr (.nat W.natD.ctors) fun _ => W.Rep.KleeneReal.Nbe.St) stepS := by
  obtain ⟨v, h, hv⟩ := stepS_ev
  exact ⟨v, .of_head (n := 100) 6 (by krfl) h, hv⟩

theorem sel2_ev : Ev (P := W.P) (selE 2) (.arr W.Rep.KleeneReal.Nbe.St fun _ => .nat W.natD.ctors) readS := by
  obtain ⟨v, h, hv⟩ := readS_ev
  exact ⟨v, .of_head (n := 100) 7 (by krfl) h, hv⟩

/-- The empty list of elements of `T`. -/
def nilE (T : Name) : Lean.Expr := .app (.const ``List.nil (.zero :: .nil)) (.const T .nil)
/-- The first state. -/
def st0E : Lean.Expr := .app (.app (.app (.app (.const ``St.mk .nil) (.lit (.natVal 0))) (nilE ``Ty)) (nilE ``UTm)) (nilE ``Nat)

theorem sel0_ev : Ev (P := W.P) (selE 0) W.Rep.KleeneReal.Nbe.St (.mk 0 .nil .nil .nil) := by
  have hc : ∀ {T : Name}, ev W.P 100 (.const T .nil) = some (.const T .nil) → Val W.P (.const T .nil) := fun h => ⟨trivial, .of_eval h⟩
  exact ⟨st0E, .of_eval (n := 100) (by krfl), .mk (.lit 0) (.nil (hc (by krfl))) (.nil (hc (by krfl))) (.nil (hc (by krfl)))
    ⟨LcnfProof.Init.HOpInv.lbv_of_B rfl, .of_eval (n := 100) (by krfl)⟩⟩

/-- **The source of `chkMain` computes the checker** on lists of words, one word at a time. -/
theorem runs_checker : RunsAtFold W.P (.const ``chkMain .nil) checker where
  check := by krfl
  run ws _ := by
    have st : ∀ (ws : List ℕ) (o : Obs) (s : St), Ev (P := W.P) (o.expr (.const ``chkMain .nil)) W.Rep.KleeneReal.Nbe.St s →
        Ev (P := W.P) ((ws.foldl stepO o).expr (.const ``chkMain .nil)) W.Rep.KleeneReal.Nbe.St (ws.foldl stepS s) := by
      intro ws
      induction ws with
      | nil => exact fun _ _ h => h
      | cons w ws ih =>
        intro o s ⟨vs, h1, h2⟩
        obtain ⟨vf, h3, h4⟩ := sel1_ev
        obtain ⟨vg, h5, h6⟩ := Rep.arr_app (fun _ => by krfl) h3 h4 h1 h2
        exact ih _ _ (Rep.arr_app (fun _ => by krfl) h5 h6 (.lit w) (IsNum.lit w))
    obtain ⟨vs, h1, h2⟩ := st ws startO _ sel0_ev
    obtain ⟨vf, h3, h4⟩ := sel2_ev
    exact Rep.arr_app (fun _ => by krfl) h3 h4 h1 h2

/-- **The compiled module computes the checker**, from the checks at literals of the two environments and the one premise about compiled code, `outFoldB`.
None of them belongs to one use. -/
theorem checker_compiled {κ : ℕ → Cardinal.{0}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible) {Lf Lc : Middle.FrontProg.EnvLit.CLit}
    {hf : Middle.Prim.LitAt nfU.src.P Lf} (h1 : FrontAt nfU.src Lf hf) (h2 : Middle.ComposeK.Iface9.frontEndB nfU.src = true)
    (h3 : Middle.ComposeK.Iface15.frontChecksCB nfU.src = true) {hc : Middle.Prim.LitAt nfP Lc}
    (h4 : ClassAt 300 nfP nfU.src.view nfU.src.cfg nfU.src.e (.const ``St .nil) Lc hc) (ho : outFoldB nfU.src = true) :
    FoldRuns (outOf nfU.src) checker :=
  foldRuns_of_parts hm hi (by krfl) h1 h2 h3 h4 ho (by rw [W.P_eq, show nfU.src.e = .const ``chkMain .nil by krfl]; exact runs_checker)

/-- **The step back to Lean from a run of the compiled checker.** `hx`, `hy`, `hw` and `hs` belong to the goal, and `r` is the run. -/
theorem eq_of_run {o : Hydropus.Output} (h : FoldRuns o checker) {k : ℕ} {t v : UTm} {A : Ty} {x y : A.den} (ρ : List D) (hx : Dn ρ t A x) (hy : Dn ρ v A y)
    {ws : List ℕ} (hw : codeOf k ρ.length t v = ws) (hs : ws.all (Nat.blt · (2 ^ 63)) = true) (r : Ran foldCfg o (foldObs ws) 1) : x = y :=
  eq_of_checker ρ hx hy (hw ▸ h.value hs (by decide) r)

/-- info: 'KleeneReal.Nbe.checker_compiled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms checker_compiled
/-- info: 'KleeneReal.Nbe.eq_of_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms eq_of_run

end KleeneReal.Nbe
