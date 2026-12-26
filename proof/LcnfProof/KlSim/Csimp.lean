import LcnfProof.KlSim.Spec

/-!
# `@[csimp]` replacements

LCNF compiles a call of `List.length` as a call of its `@[csimp]` replacement `List.lengthTR`
(`List.length_eq_lengthTR`), while the kernel front's λ□ term calls `List.length`; the kernel
front's environment has no constant for `List.lengthTR`. The rule relating the two calls is a
`CallOK` for the pair `(List.length, List.lengthTR)`, obtained in three steps:

* **λ□ side, by the relation itself.** In an auxiliary LCNF program `P.withDecl lenName lenDecl`
  (the program with one more declaration, `lenDecl`: the structural length, `len α l = cases l |
  nil => 0 | cons h t => len α t + 1`), the check of the λ□ simulation relates the λ□ constant `List.length`
  to `lenDecl` (`entryB`): every value of `List.length` on a list is the number that `lenDecl`
  computes. The auxiliary program has the same constructors and builtins, so the values are
  related in both (`VRelE.toAux`, `VRelE.ofAux`).
* **LCNF side.** `lenDecl` returns `k` only on a list of length `k` (`ListLen`, `len_listLen`), and
  the compiled `List.lengthTRAux` and `List.lengthTR`, recognised by their shapes
  (`lenAuxB`, `lenTRB`), return `k + acc` and `k` on it (`lenAux_run`, `lenTR_run`).
* **The call.** `callOK_lengthTR`: the λ□ call of `List.length` and the LCNF call of
  `List.lengthTR` on related values.

This transports `List.length_eq_lengthTR` to the two evaluations without the theorem itself: the
λ□ side is the relation's simulation, the LCNF side two inductions on the list.
-/

open Lean Lean.Compiler.LCNF

namespace LcnfProof.KlSim
open EraseProof

/-! ## The auxiliary program -/

/-- `P` with the declaration `d` named `g` added (replacing one of the same name). -/
def _root_.LcnfProof.Prog.withDecl (P : Prog) (g : Name) (d : Decl .pure) : Prog :=
  { P with decl? := fun h => if h == g then some d else P.decl? h }

/-- The name of the structural length. -/
def lenName : Name := `_klsim_len

/-- Variables of `lenDecl`. -/
def csFv (s : String) : FVarId := ⟨Name.mkSimple ("_klsim_cs_" ++ s)⟩

def natTyE : Expr := Expr.const ``Nat List.nil

/-- The parameters of `lenDecl`: the type and the list. -/
def lenParams : Array (Param .pure) :=
  #[{ fvarId := csFv "a", binderName := `α, type := .sort 1, borrow := false },
    { fvarId := csFv "x", binderName := `x, type := natTyE, borrow := false }]

/-- The alternative of `nil`: `let z := 0; return z`. -/
def lenNil : Code .pure :=
  .let { fvarId := csFv "z", binderName := `z, type := natTyE, value := .lit (.nat 0) }
    (.return (csFv "z"))

/-- The alternative of `cons h t`: `let r := len α t; let o := 1; let s := Nat.add r o; return s`. -/
def lenCons : Code .pure :=
  .let { fvarId := csFv "r", binderName := `r, type := natTyE,
         value := .const lenName List.nil #[.erased, .fvar (csFv "t")] }
    (.let { fvarId := csFv "o", binderName := `o, type := natTyE, value := .lit (.nat 1) }
      (.let { fvarId := csFv "s", binderName := `s, type := natTyE,
              value := .const ``Nat.add List.nil #[.fvar (csFv "r"), .fvar (csFv "o")] }
        (.return (csFv "s"))))

/-- The alternatives of `lenDecl`'s `cases`. -/
def lenAlts : Array (Alt .pure) :=
  #[.alt ``List.nil #[] lenNil,
    .alt ``List.cons
      #[{ fvarId := csFv "h", binderName := `h, type := .sort 1, borrow := false },
        { fvarId := csFv "t", binderName := `t, type := natTyE, borrow := false }]
      lenCons]

/-- The body of `lenDecl`. -/
def lenBody : Code .pure := .cases (.mk ``List natTyE (csFv "x") lenAlts)

/-- The structural length, as an LCNF declaration. -/
def lenDecl : Decl .pure :=
  { name := lenName, levelParams := List.nil, type := natTyE, params := lenParams,
    value := .code lenBody, inlineAttr? := none }

/-- An auxiliary table: the program with the declaration `d` named `g`, no run-time types. -/
def auxTabG (T : Tab) (g : Name) (d : Decl .pure) : Tab :=
  ⟨T.lenv, T.P.withDecl g d, T.iid, T.cn, fun _ => none, fun _ _ => none⟩

/-- The auxiliary table of `List.length`: the program with `lenDecl`. -/
abbrev auxTab (T : Tab) : Tab := auxTabG T lenName lenDecl

variable {T : Tab} {gA : Name} {dA : Decl .pure}

mutual
/-- `VRelE` reads only the constructors of the program. -/
theorem VRelE.toAux : ∀ {v : LBTerm} {w : Val}, VRelE T v w → VRelE (auxTabG T gA dA) v w
  | _, _, .box => .box
  | _, _, .zero => .zero
  | _, _, .succ h => .succ (VRelE.toAux h)
  | _, _, .ctor h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 =>
    .ctor h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 (VRelEL.toAux h11) h12
theorem VRelEL.toAux : ∀ {vs : List LBTerm} {ws : List Val}, VRelEL T vs ws →
    VRelEL (auxTabG T gA dA) vs ws
  | _, _, .nil => .nil
  | _, _, .cons h hs => .cons (VRelE.toAux h) (VRelEL.toAux hs)
end

mutual
theorem VRelE.ofAux : ∀ {v : LBTerm} {w : Val}, VRelE (auxTabG T gA dA) v w → VRelE T v w
  | _, _, .box => .box
  | _, _, .zero => .zero
  | _, _, .succ h => .succ (VRelE.ofAux h)
  | _, _, .ctor h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 =>
    .ctor h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 (VRelEL.ofAux h11) h12
theorem VRelEL.ofAux : ∀ {vs : List LBTerm} {ws : List Val}, VRelEL (auxTabG T gA dA) vs ws →
    VRelEL T vs ws
  | _, _, .nil => .nil
  | _, _, .cons h hs => .cons (VRelE.ofAux h) (VRelEL.ofAux hs)
end

theorem natOK_auxG (hN : NatOK T) (hg : (``Nat.succ == gA) = false) : NatOK (auxTabG T gA dA) := by
  obtain ⟨m0, i0, c0, m1, i1, c1, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, f, h12, h13⟩ := hN
  refine ⟨m0, i0, c0, m1, i1, c1, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, ?_, f, h12, h13⟩
  show (if ``Nat.succ == gA then some dA else T.P.decl? ``Nat.succ) = none
  rw [hg]; exact h11

theorem natOK_aux (hN : NatOK T) : NatOK (auxTab T) := natOK_auxG hN (by decide)

/-! ## Lists of LCNF values -/

/-- `w` is an LCNF list of length `k` (its tail is its constructor argument `2`). -/
inductive ListLen : Val → Nat → Prop
  | nil {ws : List Val} : ListLen (.ctor ``List.nil ws) 0
  | cons {args : List Val} {t : Val} {k : Nat} : args[2]? = some t → ListLen t k →
      ListLen (.ctor ``List.cons args) (k + 1)

theorem rbind_ok' {α β : Type} (a : α) (f : α → Res β) : ((Res.ok a : Res α) >>= f) = f a := rfl
theorem rbind_stuck {α β : Type} (f : α → Res β) : ((Res.stuck : Res α) >>= f) = .stuck := rfl
theorem rbind_timeout {α β : Type} (f : α → Res β) : ((Res.timeout : Res α) >>= f) = .timeout := rfl

theorem rbind_ok {α β : Type} {x : Res α} {f : α → Res β} {b : β} (h : (x >>= f) = .ok b) :
    ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | «ok» a => exact ⟨a, rfl, h⟩
  | stuck => cases h
  | timeout => cases h

/-- A `let` that evaluates. -/
theorem evalCode_let_ok {P : Prog} {n : Nat} {ρ : Env} {d : LetDecl .pure} {k : Code .pure}
    {w : Val} (h : evalCode P (n + 1) ρ (.let d k) = .ok w) :
    ∃ v, evalLet P n ρ d.value = .ok v ∧ evalCode P n ((d.fvarId, v) :: ρ) k = .ok w := by
  simp only [evalCode] at h
  exact rbind_ok h

/-- A saturated call of a declaration that evaluates: its body evaluates. -/
theorem evalLet_decl_ok {P : Prog} {n : Nat} {ρ : Env} {g : Name} {us : List Level}
    {args : Array (Arg .pure)} {d : Decl .pure} {body : Code .pure} {w : Val}
    (hc : P.ctor? g = none) (hd : P.decl? g = some d) (hv : d.value = .code body)
    (hne : d.params.isEmpty = false) (hl : args.size = d.params.size)
    (h : evalLet P (n + 1) ρ (.const g us args) = .ok w) :
    ∃ ws m, argVals ρ args = .ok ws ∧ m < n ∧ ws.length = d.params.size ∧
      evalCode P m (bindParams List.nil (declParams d) ws) body = .ok w := by
  simp only [evalLet] at h
  obtain ⟨ws, hws, h⟩ := rbind_ok h
  have hwl : ws.length = args.size := by simpa using (argVals_fvar hws).1
  simp only [hc, hd, hv, hne, Bool.false_eq_true, if_false] at h
  cases n with
  | zero => simp [applyVal] at h
  | succ m =>
    cases ws with
    | nil =>
      simp at hwl
      have h0 : d.params.size = 0 := by omega
      exact absurd (Array.size_eq_zero_iff.mp h0) (by simpa using hne)
    | cons w0 ws' =>
      simp only [applyVal, List.nil_append, hd, hv] at h
      split at h
      · rename_i hlt; rw [hwl, hl] at hlt; omega
      obtain ⟨r, hr, hr'⟩ := rbind_ok h
      rw [List.drop_of_length_le (by rw [hwl, hl])] at hr'
      rw [List.take_of_length_le (by rw [hwl, hl])] at hr
      cases m with
      | zero => cases hr
      | succ m' =>
        simp only [applyVal] at hr'
        cases hr'
        exact ⟨w0 :: ws', m' + 1, hws, by omega, by rw [hwl, hl], hr⟩

theorem altFor_len (c : Name) :
    altFor lenAlts.toList c =
      if c = ``List.nil then some (List.nil, lenNil)
      else if c = ``List.cons then some (List.cons (csFv "h") (List.cons (csFv "t") List.nil), lenCons)
      else none := by
  by_cases h1 : c = ``List.nil
  · subst h1; simp [altFor, lenAlts]
  · by_cases h2 : c = ``List.cons
    · subst h2; simp [altFor, lenAlts]
    · simp only [h1, h2, ite_false]
      simp [altFor, lenAlts, List.findSome?, Ne.symm h1, Ne.symm h2]

theorem lenNil_run {P : Prog} : ∀ {n : Nat} {ρ : Env} {w : Val},
    evalCode P n ρ lenNil = .ok w → w = .nat 0
  | 0, _, _, h => by simp [evalCode] at h
  | n + 1, ρ, w, h => by
    obtain ⟨v, hv, hk⟩ := evalCode_let_ok (d := { fvarId := csFv "z", binderName := `z, type := natTyE, value := .lit (.nat 0) }) h
    cases n with
    | zero => simp [evalLet] at hv
    | succ n =>
      simp only [evalLet] at hv
      cases hv
      simp only [evalCode] at hk
      have e : Env.find? ((csFv "z", Val.nat 0) :: ρ) (csFv "z") = some (.nat 0) := by
        rw [find?_eq, afind_cons_self]
      rw [e] at hk
      simp only [Res.ofOption, Res.ok.injEq] at hk
      exact hk.symm

/-- A call of the builtin `Nat.add` on two variables that evaluates: both hold numbers. -/
theorem evalLet_add_ok {P : Prog} (had : P.decl? ``Nat.add = none) (hac : P.ctor? ``Nat.add = none)
    (hap : P.prim? ``Nat.add = some (nat2 fun a b => .nat (a + b))) {n : Nat} {ρ : Env}
    {us : List Level} {a b : FVarId} {va vb w : Val} (ha : ρ.find? a = some va)
    (hb : ρ.find? b = some vb)
    (h : evalLet P n ρ (.const ``Nat.add us #[.fvar a, .fvar b]) = .ok w) :
    ∃ x y, va = .nat x ∧ vb = .nat y ∧ w = .nat (x + y) := by
  cases n with
  | zero => simp [evalLet] at h
  | succ n =>
    have hav : argVals ρ #[.fvar a, .fvar b] = .ok (List.cons va (List.cons vb List.nil)) := by
      simp [argVals, argVal, ha, hb, Res.ofOption]; rfl
    simp only [evalLet] at h
    rw [hav] at h
    simp only [hac, had] at h
    change applyVal P n (Val.fn ``Nat.add List.nil) (List.cons va (List.cons vb List.nil)) = _ at h
    cases n with
    | zero => simp [applyVal] at h
    | succ n =>
      simp only [applyVal, List.nil_append, had, hap] at h
      change (do let r ← Res.ofOption ((nat2 fun a b => Val.nat (a + b)).2
        (List.cons va (List.cons vb List.nil))); applyVal P n r List.nil) = _ at h
      cases va <;> cases vb <;> simp [nat2, Res.ofOption, rbind_ok', rbind_stuck] at h
      rename_i x y
      cases n with
      | zero => simp [applyVal] at h
      | succ n =>
        simp only [applyVal, Res.ok.injEq] at h
        exact ⟨x, y, rfl, rfl, h.symm⟩

theorem bind2_find {ρ : Env} {h t : FVarId} (hne : h ≠ t) (hρ : ρ.find? t = none) {vs : List Val}
    {tv : Val} (hf : (bindParams ρ (List.cons h (List.cons t List.nil)) vs).find? t = some tv) :
    vs[1]? = some tv := by
  unfold bindParams at hf
  match vs, hf with
  | List.nil, hf => simp at hf; rw [hρ] at hf; cases hf
  | List.cons v1 List.nil, hf =>
    simp only [List.zip_cons_cons, List.zip_nil_right, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append] at hf
    rw [find?_eq, afind_cons_ne _ _ hne.symm, ← find?_eq, hρ] at hf; cases hf
  | List.cons v1 (List.cons v2 rest), hf =>
    simp only [List.zip_cons_cons, List.zip_nil_left, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append, List.singleton_append] at hf
    rw [find?_eq, afind_cons_self] at hf
    cases hf; rfl

/-- **The structural length returns `k` only on a list of length `k`.** -/
theorem len_listLen {P : Prog} (hd : P.decl? lenName = some lenDecl) (hc : P.ctor? lenName = none)
    (hcc : P.ctor? ``List.cons = some (1, 2))
    (had : P.decl? ``Nat.add = none) (hac : P.ctor? ``Nat.add = none)
    (hap : P.prim? ``Nat.add = some (nat2 fun a b => .nat (a + b))) :
    ∀ n ρ w k, ρ.find? (csFv "x") = some w → ρ.find? (csFv "t") = none →
      evalCode P n ρ lenBody = .ok (.nat k) → ListLen w k := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro ρ w k hx hρt h
  cases n with
  | zero => simp [evalCode] at h
  | succ n =>
    simp only [lenBody, evalCode, Cases.discr, Cases.alts, hx] at h
    cases w with
    | ctor c args =>
      simp only at h
      rw [altFor_len c] at h
      by_cases h1 : c = ``List.nil
      · subst h1
        simp only [ite_true] at h
        cases hcn : P.ctor? ``List.nil with
        | none => simp [hcn] at h
        | some pn =>
          obtain ⟨np, nf⟩ := pn
          simp only [hcn, List.isEmpty_nil, ite_true] at h
          cases lenNil_run h
          exact .nil
      by_cases h2 : c = ``List.cons
      · subst h2
        simp only [show ¬(``List.cons = ``List.nil) from by decide, ite_false, ite_true, hcc,
          List.isEmpty_cons, Bool.false_eq_true] at h
        cases n with
        | zero => simp [evalCode] at h
        | succ n1 =>
        obtain ⟨vr, hv1, hk1⟩ := evalCode_let_ok (d := ⟨csFv "r", `r, natTyE,
          .const lenName List.nil #[.erased, .fvar (csFv "t")]⟩) h
        cases n1 with
        | zero => simp [evalLet] at hv1
        | succ n2 =>
        obtain ⟨ws, m, hargs, hm, hwl, hbody⟩ := evalLet_decl_ok hc hd rfl rfl rfl hv1
        cases ht : (bindParams ρ (List.cons (csFv "h") (List.cons (csFv "t") List.nil))
            (args.drop 1)).find? (csFv "t") with
        | none =>
          obtain ⟨w1, -, f1⟩ := (argVals_fvar (ρ := bindParams ρ (List.cons (csFv "h")
            (List.cons (csFv "t") List.nil)) (args.drop 1))
            (as := List.cons Arg.erased (List.cons (.fvar (csFv "t")) List.nil)) hargs).2 1 _ rfl
          rw [ht] at f1; cases f1
        | some tv =>
        obtain ⟨w0, w1, rfl⟩ : ∃ w0 w1, ws = List.cons w0 (List.cons w1 List.nil) := by
          match ws, hwl with
          | [w0, w1], _ => exact ⟨w0, w1, rfl⟩
        obtain ⟨w1', e1, f1⟩ := (argVals_fvar (ρ := bindParams ρ (List.cons (csFv "h")
            (List.cons (csFv "t") List.nil)) (args.drop 1))
            (as := List.cons Arg.erased (List.cons (.fvar (csFv "t")) List.nil)) hargs).2 1 _ rfl
        rw [ht] at f1; cases f1
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at e1
        subst e1
        obtain ⟨vo, hv2, hk2⟩ := evalCode_let_ok (d := ⟨csFv "o", `o, natTyE, .lit (.nat 1)⟩) hk1
        cases n2 with
        | zero => simp [evalLet] at hv2
        | succ n3 =>
        simp only [evalLet] at hv2
        cases hv2
        obtain ⟨vs, hv3, hk3⟩ := evalCode_let_ok (d := ⟨csFv "s", `s, natTyE,
          .const ``Nat.add List.nil #[.fvar (csFv "r"), .fvar (csFv "o")]⟩) hk2
        have hro : csFv "r" ≠ csFv "o" := by decide
        obtain ⟨x, y, hvr, hvo, hvs⟩ := evalLet_add_ok had hac hap
          (by rw [find?_eq, afind_cons_ne _ _ hro, afind_cons_self]) (by rw [find?_eq, afind_cons_self]) hv3
        cases hvo
        subst hvr hvs
        cases n3 with
        | zero => simp [evalCode] at hk3
        | succ n4 =>
        simp only [evalCode] at hk3
        rw [show Env.find? ((csFv "s", Val.nat (x + 1)) :: (csFv "o", Val.nat 1) ::
          (csFv "r", Val.nat x) :: bindParams ρ (List.cons (csFv "h") (List.cons (csFv "t") List.nil))
            (args.drop 1)) (csFv "s") = some (.nat (x + 1)) by rw [find?_eq, afind_cons_self]] at hk3
        simp only [Res.ofOption, Res.ok.injEq, Val.nat.injEq] at hk3
        subst hk3
        have hxa : csFv "a" ≠ csFv "x" := by decide
        have hta : csFv "t" ≠ csFv "a" := by decide
        have htx : csFv "t" ≠ csFv "x" := by decide
        have hL := ih m (by omega) _ w1 x
          (by
            show Env.find? ((List.zip (List.cons (csFv "a") (List.cons (csFv "x") List.nil))
              (List.cons w0 (List.cons w1 List.nil))).reverse ++ List.nil) (csFv "x") = some w1
            simp only [List.zip_cons_cons, List.zip_nil_left, List.reverse_cons, List.reverse_nil,
              List.nil_append, List.cons_append, List.singleton_append, List.append_nil]
            rw [find?_eq, afind_cons_self])
          (by
            show Env.find? ((List.zip (List.cons (csFv "a") (List.cons (csFv "x") List.nil))
              (List.cons w0 (List.cons w1 List.nil))).reverse ++ List.nil) (csFv "t") = none
            simp only [List.zip_cons_cons, List.zip_nil_left, List.reverse_cons, List.reverse_nil,
              List.nil_append, List.cons_append, List.singleton_append, List.append_nil]
            rw [find?_eq, afind_cons_ne _ _ htx, afind_cons_ne _ _ hta]; rfl)
          hbody
        have h2 := bind2_find (by decide) hρt ht
        rw [List.getElem?_drop] at h2
        exact .cons h2 hL
      · simp [h1, h2] at h
    | nat m => cases m <;> simp [altFor_len] at h
    | erased => simp [onlyAlt, lenAlts] at h
    | _ => simp at h

/-! ## The compiled replacement -/

/-- An argument that is not a variable (a type or `◾`). -/
def nonVarB : Arg .pure → Bool
  | .fvar _ => false
  | _ => true

theorem argVal_nonVar {ρ : Env} {a : Arg .pure} (h : nonVarB a = true) : argVal ρ a = .ok .erased := by
  cases a with
  | fvar _ => cases h
  | erased => rfl
  | type _ _ => rfl

/-- The shape of `List.lengthTRAux α l n`: `cases l | nil => return n | cons h t => let a :=
Nat.succ n; let b := List.lengthTRAux _ t a; return b`. -/
def lenAuxB (d : Decl .pure) : Bool :=
  match declParams d, d.value with
  | [_, p1, p2], .code (.cases cs) =>
    cs.discr == p1 && nodupB (declParams d) &&
    (match altFor cs.alts.toList ``List.nil with
      | some ([], .return x) => x == p2
      | _ => false) &&
    (match altFor cs.alts.toList ``List.cons with
      | some ([h, t], .let d1 (.let d2 (.return y))) =>
        !(h == t) && !(p2 == h) && !(p2 == t) && !(t == d1.fvarId) && y == d2.fvarId &&
        (match d1.value with
          | .const g _ args _ => g == ``Nat.succ && match args.toList with
            | [.fvar q] => q == p2
            | _ => false
          | _ => false) &&
        (match d2.value with
          | .const g _ args _ => g == ``List.lengthTRAux && match args.toList with
            | [a0, .fvar q1, .fvar q2] => nonVarB a0 && q1 == t && q2 == d1.fvarId
            | _ => false
          | _ => false)
      | _ => false)
  | _, _ => false

theorem bind2_get {ρ : Env} {h t : FVarId} (hne : h ≠ t) {vs : List Val} {tv : Val}
    (hv : vs[1]? = some tv) :
    (bindParams ρ (List.cons h (List.cons t List.nil)) vs).find? t = some tv := by
  unfold bindParams
  match vs, hv with
  | List.cons v1 (List.cons v2 rest), hv =>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hv
    subst hv
    simp only [List.zip_cons_cons, List.zip_nil_left, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append, List.singleton_append]
    rw [find?_eq, afind_cons_self]

theorem bind2_other {ρ : Env} {h t x : FVarId} (hxh : x ≠ h) (hxt : x ≠ t) (vs : List Val) :
    (bindParams ρ (List.cons h (List.cons t List.nil)) vs).find? x = ρ.find? x := by
  unfold bindParams
  match vs with
  | List.nil => simp
  | List.cons v1 List.nil =>
    simp only [List.zip_cons_cons, List.zip_nil_right, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append]
    rw [find?_eq, afind_cons_ne _ _ hxh, ← find?_eq]
  | List.cons v1 (List.cons v2 rest) =>
    simp only [List.zip_cons_cons, List.zip_nil_left, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append, List.singleton_append]
    rw [find?_eq, afind_cons_ne _ _ hxt, afind_cons_ne _ _ hxh, ← find?_eq]

/-- `Nat.succ` of a variable holding a number. -/
theorem evalLet_succ {P : Prog} (hsd : P.decl? ``Nat.succ = none) (hsc : P.ctor? ``Nat.succ = none)
    {f : List Val → Option Val} (hsp : P.prim? ``Nat.succ = some (1, f))
    (hf : ∀ m, f (List.cons (.nat m) List.nil) = some (.nat (m + 1))) {ρ : Env} {us : List Level}
    {args : Array (Arg .pure)} {q : FVarId} {m : Nat} (ha : args.toList = List.cons (.fvar q) List.nil)
    (hq : ρ.find? q = some (.nat m)) :
    evalLet P 3 ρ (.const ``Nat.succ us args) = .ok (.nat (m + 1)) := by
  have hav : argVals ρ args = .ok (List.cons (.nat m) List.nil) := by
    unfold argVals; rw [ha]; simp [argVal, hq, Res.ofOption]; rfl
  simp only [evalLet, hav, hsc, hsd]
  show applyVal P 2 (Val.fn ``Nat.succ List.nil) (List.cons (Val.nat m) List.nil) = _
  simp only [applyVal, List.nil_append, hsd, hsp]
  simp [hf, Res.ofOption, applyVal]; rfl

/-- **The compiled `List.lengthTRAux` adds the length of the list to the accumulator.** -/
theorem lenAux_run {P : Prog} {d : Decl .pure} {body : Code .pure}
    (hd : P.decl? ``List.lengthTRAux = some d) (hc : P.ctor? ``List.lengthTRAux = none)
    (hv : d.value = .code body) (hs : lenAuxB d = true)
    (hsd : P.decl? ``Nat.succ = none) (hsc : P.ctor? ``Nat.succ = none)
    {f : List Val → Option Val} (hsp : P.prim? ``Nat.succ = some (1, f))
    (hf : ∀ m, f (List.cons (.nat m) List.nil) = some (.nat (m + 1)))
    (hnil : ∃ nf, P.ctor? ``List.nil = some (1, nf)) (hcc : P.ctor? ``List.cons = some (1, 2)) :
    ∀ {w : Val} {k : Nat}, ListLen w k → ∀ (acc : Nat) (w0 : Val),
      ∃ n, evalCode P n (bindParams List.nil (declParams d)
        (List.cons w0 (List.cons w (List.cons (.nat acc) List.nil)))) body = .ok (.nat (k + acc)) := by
  unfold lenAuxB at hs
  split at hs
  · rename_i p0 p1 p2 cs hps hvc
    rw [hv] at hvc
    cases hvc
    simp only [Bool.and_eq_true, beq_iff_eq] at hs
    obtain ⟨⟨⟨hdis, hnd⟩, hn⟩, hcons⟩ := hs
    split at hn
    · rename_i x hnilA
      simp only [beq_iff_eq] at hn
      rw [hn] at hnilA
      split at hcons
      · rename_i h t d1 d2 y hconsA
        simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, beq_iff_eq] at hcons
        obtain ⟨⟨⟨⟨⟨⟨hht, hph⟩, hpt⟩, htd⟩, hy⟩, h1⟩, h2⟩ := hcons
        split at h1
        · rename_i g1 us1 args1 _ hd1
          simp only [Bool.and_eq_true, beq_iff_eq] at h1
          obtain ⟨rfl, h1⟩ := h1
          split at h1
          · rename_i q hq1
            simp only [beq_iff_eq] at h1
            rw [h1] at hq1
            split at h2
            · rename_i g2 us2 args2 _ hd2
              simp only [Bool.and_eq_true, beq_iff_eq] at h2
              obtain ⟨rfl, h2⟩ := h2
              split at h2
              · rename_i a0 q1 q2 hq2
                simp only [Bool.and_eq_true, beq_iff_eq] at h2
                obtain ⟨⟨ha0, e1⟩, e2⟩ := h2
                rw [e1, e2] at hq2
                subst hy
                have hht : h ≠ t := by simpa using hht
                have hph : p2 ≠ h := by simpa using hph
                have hpt : p2 ≠ t := by simpa using hpt
                have htd : t ≠ d1.fvarId := by simpa using htd
                have hnd' := nodupB_sound hnd
                have hl3 : (declParams d).length = 3 := by rw [hps]; rfl
                have hsz : d.params.size = 3 := by simpa [declParams] using hl3
                -- the lookups of the parameters
                have hlk : ∀ (w0 w : Val) (acc : Nat), (bindParams List.nil (declParams d)
                    (List.cons w0 (List.cons w (List.cons (.nat acc) List.nil)))).find? p1 = some w ∧
                    (bindParams List.nil (declParams d)
                    (List.cons w0 (List.cons w (List.cons (.nat acc) List.nil)))).find? p2 =
                      some (.nat acc) := by
                  intro w0 w acc
                  have e1 := afind_zip_rev (vs := List.cons w0 (List.cons w (List.cons (.nat acc) List.nil)))
                    List.nil hnd' (by rw [hl3]; rfl) 1 (by omega)
                  have e2 := afind_zip_rev (vs := List.cons w0 (List.cons w (List.cons (.nat acc) List.nil)))
                    List.nil hnd' (by rw [hl3]; rfl) 2 (by omega)
                  simp only [hps, List.getElem_cons_succ, List.getElem_cons_zero] at e1 e2
                  unfold bindParams
                  rw [find?_eq, find?_eq, hps]
                  exact ⟨e1, e2⟩
                intro w k hL
                induction hL with
                | @nil ws =>
                  intro acc w0
                  obtain ⟨nf, hn⟩ := hnil
                  obtain ⟨g1, g2⟩ := hlk w0 (.ctor ``List.nil ws) acc
                  refine ⟨2, ?_⟩
                  simp only [evalCode, hdis, g1, hnilA, hn, List.isEmpty_nil, ite_true]
                  simp [g2, Res.ofOption]
                | @cons args t' k ht hL ih =>
                  intro acc w0
                  obtain ⟨n, hn⟩ := ih (acc + 1) .erased
                  obtain ⟨g1, g2⟩ := hlk w0 (.ctor ``List.cons args) acc
                  set ρ' := bindParams (bindParams List.nil (declParams d)
                    (List.cons w0 (List.cons (.ctor ``List.cons args) (List.cons (.nat acc) List.nil))))
                    (List.cons h (List.cons t List.nil)) (args.drop 1) with hρ'
                  have hp2 : ρ'.find? p2 = some (.nat acc) := by rw [hρ', bind2_other hph hpt]; exact g2
                  have hS := evalLet_succ (us := us1) hsd hsc hsp hf hq1 hp2
                  have ht' : ρ'.find? t = some t' :=
                    bind2_get hht (by rw [List.getElem?_drop]; exact ht)
                  have hav : argVals ((d1.fvarId, .nat (acc + 1)) :: ρ') args2 =
                      .ok (List.cons Val.erased (List.cons t' (List.cons (.nat (acc + 1)) List.nil))) := by
                    unfold argVals
                    rw [hq2]
                    have e1 : Env.find? ((d1.fvarId, Val.nat (acc + 1)) :: ρ') t = some t' := by
                      rw [find?_eq, afind_cons_ne _ _ htd, ← find?_eq]; exact ht'
                    have e2 : Env.find? ((d1.fvarId, Val.nat (acc + 1)) :: ρ') d1.fvarId =
                        some (.nat (acc + 1)) := by
                      rw [find?_eq, afind_cons_self]
                    simp only [List.mapM_cons, List.mapM_nil, argVal_nonVar ha0]
                    simp only [argVal, e1, e2, Res.ofOption]
                    rfl
                  have hC := evalLet_call (us := us2) hc hd hv (by rw [hsz]; rfl) (by simp) hav
                    (evalCode_mono hn (Nat.le_succ n))
                  have hR : evalCode P 1 ((d2.fvarId, .nat (k + (acc + 1))) ::
                      (d1.fvarId, .nat (acc + 1)) :: ρ') (.return d2.fvarId) =
                      .ok (.nat (k + (acc + 1))) := by
                    simp [evalCode, find?_eq, afind_cons_self, Res.ofOption]
                  have hL2 := evalCode_let (k := .return d2.fvarId) (by rw [hd2]; exact hC) hR
                  have hL1 := evalCode_let (k := .let d2 (.return d2.fvarId)) (by rw [hd1]; exact hS) hL2
                  refine ⟨max 3 (max (n + 3) 1 + 1) + 1 + 1, ?_⟩
                  have e : k + (acc + 1) = k + 1 + acc := by omega
                  rw [← e]
                  simp only [evalCode, hdis, g1, hconsA, hcc, List.isEmpty_cons, Bool.false_eq_true,
                    ite_false]
                  exact hL1
              · cases h2
            · cases h2
          · cases h1
        · cases h1
      · cases hcons
    · cases hn
  · cases hs

/-- The shape of `List.lengthTR α l`: `let z := 0; let r := List.lengthTRAux _ l z; return r`. -/
def lenTRB (d : Decl .pure) : Bool :=
  match declParams d, d.value with
  | [_, q1], .code (.let z (.let r (.return y))) =>
    nodupB (declParams d) && y == r.fvarId && !(q1 == z.fvarId) &&
    (match z.value with
      | .lit (.nat 0) => true
      | _ => false) &&
    (match r.value with
      | .const g _ args _ => g == ``List.lengthTRAux && match args.toList with
        | [a0, .fvar u1, .fvar u2] => nonVarB a0 && u1 == q1 && u2 == z.fvarId
        | _ => false
      | _ => false)
  | _, _ => false

/-- **The compiled `List.lengthTR` returns the length of the list.** -/
theorem lenTR_run {P : Prog} {d da : Decl .pure} {body bodyA : Code .pure}
    (hv : d.value = .code body) (hs : lenTRB d)
    (hda : P.decl? ``List.lengthTRAux = some da) (hca : P.ctor? ``List.lengthTRAux = none)
    (hva : da.value = .code bodyA) (hsa : lenAuxB da = true)
    (hsd : P.decl? ``Nat.succ = none) (hsc : P.ctor? ``Nat.succ = none)
    {f : List Val → Option Val} (hsp : P.prim? ``Nat.succ = some (1, f))
    (hf : ∀ m, f (List.cons (.nat m) List.nil) = some (.nat (m + 1)))
    (hnil : ∃ nf, P.ctor? ``List.nil = some (1, nf)) (hcc : P.ctor? ``List.cons = some (1, 2))
    {w : Val} {k : Nat} (hL : ListLen w k) (w0 : Val) :
    ∃ n, evalCode P n (bindParams List.nil (declParams d) (List.cons w0 (List.cons w List.nil))) body =
      .ok (.nat k) := by
  have hszA : da.params.size = 3 := by
    unfold lenAuxB at hsa
    split at hsa
    · rename_i hps _
      simpa [declParams] using congrArg List.length hps
    · cases hsa
  obtain ⟨n, hn⟩ := lenAux_run hda hca hva hsa hsd hsc hsp hf hnil hcc hL 0 .erased
  unfold lenTRB at hs
  split at hs
  · rename_i q0 q1 z r y hps hvc
    rw [hv] at hvc
    cases hvc
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not, Bool.not_true] at hs
    obtain ⟨⟨⟨⟨hnd, hy⟩, hqz⟩, hz⟩, hr⟩ := hs
    have hqz : q1 ≠ z.fvarId := by simpa using hqz
    split at hz
    · rename_i hzv
      split at hr
      · rename_i g us args _ hrv
        simp only [Bool.and_eq_true, beq_iff_eq] at hr
        obtain ⟨rfl, hr⟩ := hr
        split at hr
        · rename_i a0 u1 u2 hargs
          simp only [Bool.and_eq_true, beq_iff_eq] at hr
          obtain ⟨⟨ha0, rfl⟩, rfl⟩ := hr
          subst hy
          have hnd' := nodupB_sound hnd
          have hl2 : (declParams d).length = 2 := by rw [hps]; rfl
          have e1 := afind_zip_rev (vs := List.cons w0 (List.cons w List.nil)) List.nil hnd'
            (by rw [hl2]; rfl) 1 (by omega)
          simp only [hps, List.getElem_cons_succ, List.getElem_cons_zero] at e1
          set ρ := bindParams List.nil (declParams d) (List.cons w0 (List.cons w List.nil)) with hρ
          have hq1 : ρ.find? u1 = some w := by
            rw [hρ]; unfold bindParams; rw [find?_eq, hps]; exact e1
          have hZ : evalLet P 1 ρ z.value = .ok (.nat 0) := by rw [hzv]; rfl
          have hav : argVals ((z.fvarId, .nat 0) :: ρ) args =
              .ok (List.cons Val.erased (List.cons w (List.cons (.nat 0) List.nil))) := by
            have f1 : Env.find? ((z.fvarId, Val.nat 0) :: ρ) u1 = some w := by
              rw [find?_eq, afind_cons_ne _ _ hqz, ← find?_eq]; exact hq1
            have f2 : Env.find? ((z.fvarId, Val.nat 0) :: ρ) z.fvarId = some (.nat 0) := by
              rw [find?_eq, afind_cons_self]
            unfold argVals
            rw [hargs]
            simp only [List.mapM_cons, List.mapM_nil, argVal_nonVar ha0]
            simp only [argVal, f1, f2, Res.ofOption]
            rfl
          have hC := evalLet_call (us := us) hca hda hva (by rw [hszA]; rfl) (by simp) hav
            (evalCode_mono hn (Nat.le_succ n))
          have hR : evalCode P 1 ((r.fvarId, .nat (k + 0)) :: (z.fvarId, .nat 0) :: ρ)
              (.return r.fvarId) = .ok (.nat (k + 0)) := by
            simp [evalCode, find?_eq, afind_cons_self, Res.ofOption]
          have hL2 := evalCode_let (k := .return r.fvarId) (by rw [hrv]; exact hC) hR
          have hL1 := evalCode_let (k := .let r (.return r.fvarId)) hZ hL2
          exact ⟨_, by simpa using hL1⟩
        · cases hr
      · cases hr
    · cases hz
  · cases hs

/-! ## The rule -/

open LcnfProof.Total (RTy HasTy)

/-- The return of `List.lengthTR`'s shape has type `Nat` or no type. -/
def lenTRRetB (ty : FVarId → Option RTy) (d : Decl .pure) : Bool :=
  match d.value with
  | .code (.let _ (.let _ (.return y))) => match ty y with
    | some u => u == .nat
    | none => true
  | _ => false

theorem lenTRRetB_sound {ty : FVarId → Option RTy} {d : Decl .pure} {body : Code .pure}
    (h : lenTRRetB ty d = true) (hv : d.value = .code body) :
    ∀ f u, retTyK ty f body u = true → u = .nat := by
  intro f u hr
  unfold lenTRRetB at h
  rw [hv] at h
  split at h
  · rename_i z r y hb
    cases hb
    match f, hr with
    | f + 3, hr =>
      simp only [retTyK, beq_iff_eq] at hr
      rw [hr] at h
      simpa using h
    | 0, hr => simp [retTyK] at hr
    | 1, hr => simp [retTyK] at hr
    | 2, hr => simp [retTyK] at hr
  · cases h

theorem lenTRB_size {d : Decl .pure} (hs : lenTRB d = true) : d.params.size = 2 := by
  unfold lenTRB at hs
  split at hs
  · rename_i hps _
    simpa [declParams] using congrArg List.length hps
  · cases hs

/-- **The rule of `List.length`'s `@[csimp]` replacement.** If the λ□ constant `kn` is related to
the structural length in the auxiliary program (`hA`), and the program's `List.lengthTR` and
`List.lengthTRAux` have the compiled shapes, the λ□ call of `kn` is simulated by the LCNF call of
`List.lengthTR`. -/
theorem callOK_lengthTR (hN : NatOK T) {kn : Kername}
    (hA : CallOK (auxTab T) (.const kn) lenName true (List.cons false (List.cons false List.nil)))
    (hcl : T.P.ctor? lenName = none) (hcc : T.P.ctor? ``List.cons = some (1, 2))
    (hnil : ∃ nf, T.P.ctor? ``List.nil = some (1, nf))
    (had : T.P.decl? ``Nat.add = none) (hac : T.P.ctor? ``Nat.add = none)
    (hap : T.P.prim? ``Nat.add = some (nat2 fun a b => .nat (a + b)))
    {d da : Decl .pure} {body bodyA : Code .pure}
    (hd : T.P.decl? ``List.lengthTR = some d) (hc : T.P.ctor? ``List.lengthTR = none)
    (hv : d.value = .code body) (hs : lenTRB d = true)
    (hda : T.P.decl? ``List.lengthTRAux = some da) (hca : T.P.ctor? ``List.lengthTRAux = none)
    (hva : da.value = .code bodyA) (hsa : lenAuxB da = true)
    (hret : ∀ f u, retTyK (T.tyd ``List.lengthTR) f body u = true → u = .nat) :
    CallOK T (.const kn) ``List.lengthTR true (List.cons false (List.cons false List.nil)) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hsc, hsd, f, hsp, hf⟩ := hN
  intro ρ us args as ws v hargs hrel hal hnat hev hsa'
  obtain ⟨n, w2, h1, h2, h3, -⟩ := hA ρ us args as ws v hargs hrel.toAux hal hnat hev
    (fun _ _ _ _ _ _ _ hp _ => by simp [auxTab, auxTabG] at hp)
  obtain ⟨k, rfl⟩ := h3 rfl
  have hwl : ws.length = 2 := by rw [← hrel.length, hal]; rfl
  have hsz : args.size = 2 := by
    have := (argVals_fvar (as := args.toList) hargs).1
    simp only [Array.length_toList] at this; omega
  have hd' : (auxTab T).P.decl? lenName = some lenDecl := by
    show (if lenName == lenName then some lenDecl else T.P.decl? lenName) = _
    simp
  cases n with
  | zero => simp [evalLet] at h1
  | succ n =>
  obtain ⟨ws', m, hargs', -, -, hbody⟩ := evalLet_decl_ok (P := (auxTab T).P) hcl hd' rfl rfl
    (by rw [hsz]; rfl) h1
  rw [hargs] at hargs'
  cases hargs'
  obtain ⟨w0, w1, rfl⟩ : ∃ w0 w1, ws = List.cons w0 (List.cons w1 List.nil) := by
    match ws, hwl with
    | [w0, w1], _ => exact ⟨w0, w1, rfl⟩
  have hL : ListLen w1 k := by
    refine len_listLen (P := (auxTab T).P) hd' hcl hcc
      (by show (if ``Nat.add == lenName then some lenDecl else T.P.decl? ``Nat.add) = none
          rw [if_neg (by decide)]; exact had) hac hap m _ w1 k ?_ ?_ hbody
    · show Env.find? ((List.zip (List.cons (csFv "a") (List.cons (csFv "x") List.nil))
        (List.cons w0 (List.cons w1 List.nil))).reverse ++ List.nil) (csFv "x") = some w1
      simp only [List.zip_cons_cons, List.zip_nil_left, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.cons_append, List.singleton_append, List.append_nil]
      rw [find?_eq, afind_cons_self]
    · show Env.find? ((List.zip (List.cons (csFv "a") (List.cons (csFv "x") List.nil))
        (List.cons w0 (List.cons w1 List.nil))).reverse ++ List.nil) (csFv "t") = none
      simp only [List.zip_cons_cons, List.zip_nil_left, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.cons_append, List.singleton_append, List.append_nil]
      rw [find?_eq, afind_cons_ne _ _ (by decide), afind_cons_ne _ _ (by decide)]; rfl
  obtain ⟨n', hn'⟩ := lenTR_run hv hs hda hca hva hsa hsd hsc hsp hf hnil hcc hL w0
  refine ⟨n' + 3, .nat k, ?_, h2.ofAux, fun _ => ⟨k, rfl⟩, ?_⟩
  · exact evalLet_call hc hd hv (by rw [lenTRB_size hs]; rfl) (by simp) hargs
      (evalCode_mono hn' (Nat.le_succ n'))
  · intro d' body' f' u hd2 hv2 hr
    rw [hd] at hd2; cases hd2
    rw [hv] at hv2; cases hv2
    rw [hret f' u hr]
    exact .nat k

/-! ## The check -/

/-- The builtin entries in the auxiliary program (`primsB_sound` there). -/
theorem primsB_soundA {Q : Prog} {lenv : GlobalDeclarations} {iid : InductiveId}
    {cn : InductiveId → Nat → Option Name} {ty : FVarId → Option RTy}
    {tyd : Name → FVarId → Option RTy} {pk : Kername → Name → Bool}
    (hpk : ∀ kn g op, pk kn g = true → binOp g = some op → PrimRun lenv iid kn op)
    (hpkB : ∀ kn g op, pk kn g = true → boolOp g = some op →
      PrimRunV ⟨lenv, Q.withNat, iid, cn, ty, tyd⟩ kn fun a b => boolV (op a b))
    (hpkD : ∀ kn g op, pk kn g = true → decOp g = some op →
      PrimRunV ⟨lenv, Q.withNat, iid, cn, ty, tyd⟩ kn fun a b => decV (op a b))
    {bs : List BEntry} (h : primsB (auxTab ⟨lenv, Q.withNat, iid, cn, ty, tyd⟩) pk bs = true) :
    ∀ c ∈ bs.map BEntry.call,
      CallOK (auxTab ⟨lenv, Q.withNat, iid, cn, ty, tyd⟩) c.1 c.2.1 c.2.2.1 c.2.2.2 := by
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

/-- The entry of the structural length in the auxiliary program. -/
def lenEntry (kn : Kername) : Entry :=
  ⟨kn, lenName, true, List.cons false (List.cons false List.nil), true, ⟨`_klsim_rec⟩⟩

/-- The λ□ call of `List.length` (the constant `kn`) and the LCNF call of `List.lengthTR`. -/
def lenCall (kn : Kername) : LBTerm × Name × Bool × List Bool :=
  (.const kn, ``List.lengthTR, true, List.cons false (List.cons false List.nil))

/-- **The check of `List.length`'s `@[csimp]` rule** for the λ□ constant `kn`. -/
def lenCsB (T : Tab) (pk : Kername → Name → Bool) (bs : List BEntry) (hs : List HEntry)
    (cinv : Name → Option (InductiveId × Nat)) (fuel : Nat) (kn : Kername) : Bool :=
  let C0 := bs.map BEntry.call ++ hs.map HEntry.call
  (T.P.ctor? lenName).isNone && decide (T.P.ctor? ``List.cons = some (1, 2)) &&
    (match T.P.ctor? ``List.nil with
      | some (1, _) => true
      | _ => false) &&
    (T.P.decl? ``Nat.add).isNone && (T.P.ctor? ``Nat.add).isNone &&
    primsB (auxTab T) pk bs && headsB (auxTab T) bs hs &&
    entryB (auxTab T) cinv fuel C0 (lenEntry kn) &&
    (T.P.ctor? ``List.lengthTR).isNone && (T.P.ctor? ``List.lengthTRAux).isNone &&
    match T.P.decl? ``List.lengthTR, T.P.decl? ``List.lengthTRAux with
    | some d, some da => match d.value, da.value with
      | .code _, .code _ => lenTRB d && lenAuxB da && lenTRRetB (T.tyd ``List.lengthTR) d
      | _, _ => false
    | _, _ => false

/-- **Soundness of `lenCsB`.** -/
theorem lenCsB_sound {Q : Prog} {lenv : GlobalDeclarations} {iid : InductiveId}
    {cn : InductiveId → Nat → Option Name} {ty : FVarId → Option RTy}
    {tyd : Name → FVarId → Option RTy} {pk : Kername → Name → Bool}
    (hpk : ∀ kn g op, pk kn g = true → binOp g = some op → PrimRun lenv iid kn op)
    (hpkB : ∀ kn g op, pk kn g = true → boolOp g = some op →
      PrimRunV ⟨lenv, Q.withNat, iid, cn, ty, tyd⟩ kn fun a b => boolV (op a b))
    (hpkD : ∀ kn g op, pk kn g = true → decOp g = some op →
      PrimRunV ⟨lenv, Q.withNat, iid, cn, ty, tyd⟩ kn fun a b => decV (op a b))
    (hN : NatOK ⟨lenv, Q.withNat, iid, cn, ty, tyd⟩) (hlnf : LenvNoFV lenv)
    {bs : List BEntry} {hs : List HEntry} {cinv : Name → Option (InductiveId × Nat)} {fuel : Nat}
    {kn : Kername} (h : lenCsB ⟨lenv, Q.withNat, iid, cn, ty, tyd⟩ pk bs hs cinv fuel kn = true) :
    CallOK ⟨lenv, Q.withNat, iid, cn, ty, tyd⟩ (lenCall kn).1 (lenCall kn).2.1 (lenCall kn).2.2.1
      (lenCall kn).2.2.2 := by
  unfold lenCsB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hcl, hcc⟩, hnil⟩, had⟩, hac⟩, hp⟩, hh⟩, he⟩, hct⟩, hca⟩, hd⟩ := h
  have hnil' : ∃ nf, Q.withNat.ctor? ``List.nil = some (1, nf) := by
    split at hnil
    · rename_i nf hn; exact ⟨nf, hn⟩
    · cases hnil
  have hB := primsB_soundA hpk hpkB hpkD hp
  have hH := headsB_sound (natOK_aux hN) hB hh
  have hC : ∀ c ∈ bs.map BEntry.call ++ hs.map HEntry.call,
      CallOK (auxTab ⟨lenv, Q.withNat, iid, cn, ty, tyd⟩) c.1 c.2.1 c.2.2.1 c.2.2.2 := by
    intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact hB c hc
    · exact hH c hc
  have hA := entryB_sound (natOK_aux hN) hlnf hC he
  split at hd
  · rename_i d da hdd hdda
    split at hd
    · rename_i body bodyA hv hva
      simp only [Bool.and_eq_true] at hd
      obtain ⟨⟨h1, h2⟩, h3⟩ := hd
      exact callOK_lengthTR hN hA hcl hcc hnil' had hac (withNat_prim (Q := Q)
        (show binOp ``Nat.add = some (· + ·) from rfl)) hdd hct hv h1 hdda hca hva h2
        (lenTRRetB_sound h3 hv)
    · cases hd
  · cases hd

/-- **The check of a program with builtins, `List.length`'s `@[csimp]` rule (the λ□ constants
`lks`), blocks and specialisations** (`klCheckNBS` with the calls `lenCall` before the blocks). -/
def klCheckNBSC (pk : Kername → Name → Bool) (lenv : GlobalDeclarations) (Q : Prog)
    (iid : InductiveId) (cn : InductiveId → Nat → Option Name)
    (cinv : Name → Option (InductiveId × Nat)) (bs : List BEntry) (hs : List HEntry)
    (lks : List Kername) (bks : List (List (@FixDef LBTerm) × List BMem)) (sps : List SpecE)
    (es : List Entry) (fuel : Nat) (tb : LBTerm) (f : Name) (tyd : Name → FVarId → Option RTy) :
    Bool :=
  let T : Tab := ⟨lenv, Q.withNat, iid, cn, fun _ => none, tyd⟩
  let C0 := bs.map BEntry.call ++ hs.map HEntry.call ++ lks.map lenCall
  natOKB T && lenvNoFVB lenv && primsB T pk bs && headsB T bs hs &&
    lks.all (lenCsB T pk bs hs cinv fuel) && blocksB T cinv fuel C0 bks &&
    specsB T cinv fuel (C0 ++ blockCalls bks) sps &&
    entriesB T cinv fuel (C0 ++ blockCalls bks ++ specCalls sps) es &&
    rootB T cinv fuel (C0 ++ blockCalls bks ++ specCalls sps ++ es.map Entry.call) tb f

theorem klCheckNBSC_sound {pk : Kername → Name → Bool} {lenv : GlobalDeclarations} {Q : Prog}
    {iid : InductiveId} {cn : InductiveId → Nat → Option Name}
    {cinv : Name → Option (InductiveId × Nat)} {bs : List BEntry} {hs : List HEntry}
    {lks : List Kername} {bks : List (List (@FixDef LBTerm) × List BMem)} {sps : List SpecE}
    {es : List Entry} {fuel : Nat} {tb : LBTerm} {f : Name} {tyd : Name → FVarId → Option RTy}
    (hpk : ∀ kn g op, pk kn g = true → binOp g = some op → PrimRun lenv iid kn op)
    (hpkB : ∀ kn g op, pk kn g = true → boolOp g = some op →
      PrimRunV ⟨lenv, Q.withNat, iid, cn, fun _ => none, tyd⟩ kn fun a b => boolV (op a b))
    (hpkD : ∀ kn g op, pk kn g = true → decOp g = some op →
      PrimRunV ⟨lenv, Q.withNat, iid, cn, fun _ => none, tyd⟩ kn fun a b => decV (op a b))
    (h : klCheckNBSC pk lenv Q iid cn cinv bs hs lks bks sps es fuel tb f tyd = true) {n : Nat}
    (hev : LBEval defaultFlags lenv tb (LM.Init.numL iid n)) :
    ∃ k, evalDecl Q.withNat k f = .ok (.nat n) := by
  unfold klCheckNBSC at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h6⟩, h9⟩, h7⟩, h8⟩, h4⟩, h5⟩ := h
  have hN := natOKB_sound (T := ⟨lenv, Q.withNat, iid, cn, fun _ => none, tyd⟩) (withNat_succ Q) h1
  have hB := primsB_sound hpk hpkB hpkD h3
  have hH := headsB_sound hN hB h6
  have hL : ∀ c ∈ lks.map lenCall,
      CallOK ⟨lenv, Q.withNat, iid, cn, fun _ => none, tyd⟩ c.1 c.2.1 c.2.2.1 c.2.2.2 := by
    intro c hc
    obtain ⟨kn, hk, rfl⟩ := List.mem_map.mp hc
    exact lenCsB_sound hpk hpkB hpkD hN (lenvNoFVB_sound h2) (List.all_eq_true.mp h9 kn hk)
  have hBH : ∀ c ∈ bs.map BEntry.call ++ hs.map HEntry.call ++ lks.map lenCall,
      CallOK ⟨lenv, Q.withNat, iid, cn, fun _ => none, tyd⟩ c.1 c.2.1 c.2.2.1 c.2.2.2 := by
    intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · rcases List.mem_append.mp hc with hc | hc
      · exact hB c hc
      · exact hH c hc
    · exact hL c hc
  have hK := blocksB_sound hN bks _ h7 hBH
  have hS := specsB_sound hN sps _ h8 hK
  have hC := entriesB_sound hN (lenvNoFVB_sound h2) es _ h4 hS
  exact root_sim (T := ⟨lenv, Q.withNat, iid, cn, fun _ => none, tyd⟩) hN h5 hC hev

/-- The λ□ constants of `List.length` that pass `lenCsB` (none when LCNF does not call
`List.lengthTR`). -/
def mkLks (T : Tab) (pk : Kername → Name → Bool) (bs : List BEntry) (hs : List HEntry)
    (cinv : Name → Option (InductiveId × Nat)) (fuel : Nat) : List Kername :=
  let kn := toKername ``List.length
  if (T.P.decl? ``List.lengthTR).isSome && lenCsB T pk bs hs cinv fuel kn then List.cons kn List.nil
  else List.nil

/-- The plan of a program with builtins, `List.length`'s `@[csimp]` rule, blocks and
specialisations (`mkPlanNBS` with the calls of `lks`). -/
def mkPlanNBSC (lenv : GlobalDeclarations) (Q : Prog) (iid : InductiveId)
    (comps : List Erasure.FromLCNF.Component)
    (bs : List BEntry) (hs : List HEntry) (lks : List Kername) (fuel : Nat)
    (tyd : Name → FVarId → Option RTy) :
    List (List (@FixDef LBTerm) × List BMem) × List SpecE × Plan :=
  let cn := cnOf lenv
  let cinv := cinvOf lenv
  let T : Tab := ⟨lenv, Q.withNat, iid, cn, fun _ => none, tyd⟩
  let C0 := bs.map BEntry.call ++ hs.map HEntry.call ++ lks.map lenCall
  let bks := mkBlocks T cinv fuel C0 comps
  let sps := mkSpecs T cinv fuel (C0 ++ blockCalls bks) comps
  let cands := candidates lenv comps
  let (es, rest) := planEntries T cinv fuel (C0 ++ blockCalls bks ++ specCalls sps)
    (cands.length + 1) List.nil cands none
  let done := fun g => bks.any (fun bk => bk.2.any (·.g == g)) || sps.any (·.g == g) ||
    (!lks.isEmpty && (g == ``List.lengthTR || g == ``List.lengthTRAux))
  let rejected := (rest.map (·.g)).filter fun g => !(es.any (·.g == g)) && !done g
  (bks, sps, ⟨cn, cinv, es, rejected.eraseDups⟩)

end LcnfProof.KlSim
