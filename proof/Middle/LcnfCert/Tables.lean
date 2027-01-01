import Middle.LcnfCert.NatEqs

/-!
# The tables of the tested builtins are sound

`tables_ok : TablesOK provedLems provedEnts`. An entry: `ent2_ok`, `ent1_ok` from the runs of `Runs.lean`. A lemma: `lem_of`, two terms
that compute the same function of one number.
-/

open Lean Lean.Compiler.LCNF EraseProof Erasure
open LcnfProof LcnfProof.KlSim LcnfProof.KlSim.UnwindP NaturalModel.Unwind

set_option linter.unusedVariables false
set_option autoImplicit false

namespace LcnfGen

local notation "[]" => List.nil

/-! ## 1. The values of the builtins -/

section
variable {T : Tab} {σ : Nat → SemR}

theorem vrt_bool {r : LBTerm} {b : Bool} (h : VRelE T r (boolV b)) : VRT T σ boolRT r (boolV b) := by
  have key : ∀ {name : Name} {w : Val}, w = .ctor name [] → (name = ``Bool.false ∨ name = ``Bool.true) → VRelE T r w →
      VRT T σ boolRT r w := by
    intro name w hw hn h
    cases h with
    | box => cases hw
    | zero => cases hw
    | succ _ => cases hw
    | @ctor ind c name' np nf args ws m i cd a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 =>
      cases hw
      cases a11
      have hm : (name, ([] : List RT)) ∈ List.cons (``Bool.false, ([] : List RT)) (List.cons (``Bool.true, []) []) := by
        rcases hn with rfl | rfl <;> simp
      refine vrt_mu.mpr ⟨name, [], ind, c, np, nf, [], [], ⟨⟨_, rfl, hm⟩, a1, a2, a3, a4, a5, a10, m, i, cd, a6, a7, a8, a9⟩,
        rfl, rfl, rfl, rfl, fun i A a u e _ _ => by simp at e⟩
  cases b
  · exact key rfl (.inl rfl) h
  · exact key rfl (.inr rfl) h

theorem vrt_dec {r : LBTerm} {b : Bool} (h : VRelE T r (decV b)) : VRT T σ decRT r (decV b) := by
  generalize hw : decV b = w at h
  cases h with
  | box => cases hw
  | zero => cases hw
  | succ _ => cases hw
  | @ctor ind c name' np nf args ws m i cd a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 =>
    unfold decV at hw
    cases hw
    cases a11 with
    | cons b1 a11 => cases a11 with
      | cons b2 a11 => cases a11 with
        | cons b3 a11 =>
          cases a11
          cases b1; cases b3
          refine vrt_mu.mpr ⟨_, .erased :: boolRT :: .top :: [], ind, c, np, nf, _, _,
            ⟨⟨_, rfl, List.mem_cons_self ..⟩, a1, a2, a3, a4, a5, a10, m, i, cd, a6, a7, a8, a9⟩, rfl, rfl, rfl, rfl, ?_⟩
          intro i A a u e1 e2 e3
          match i with
          | 0 => cases e1; cases e2; cases e3; simp only [fldTy, VRT, and_self]
          | 1 => cases e1; cases e2; cases e3; exact vrt_bool b2
          | 2 => cases e1; cases e2; cases e3; simp only [fldTy, VRT]; exact kval_box
          | i + 3 => simp at e1

theorem vrt_res {B : RT} {f : Nat → Nat → Val} (hB : ResKind B f) {x y : Nat} {r : LBTerm} (h : VRelE T r (f x y)) :
    VRT T σ B r (f x y) := by
  rcases hB with ⟨rfl, op, rfl⟩ | ⟨rfl, op, rfl⟩ | ⟨rfl, op, rfl⟩
  · simp only [VRT]; exact ⟨op x y, h.nat_inv rfl, rfl⟩
  · exact vrt_bool h
  · exact vrt_dec h

end

/-- The value that `valTerm` reads from an LCNF value is the only one that agrees with it. -/
theorem vrelE_valTerm {E : CEnv} (hu : ∀ n ind c, E.ctorOf n = some (ind, c) → ∀ ind' c', E.T.cn ind' c' = some n → ind' = ind ∧ c' = c) :
    ∀ {m : Nat} (k : Nat) {v u : LBTerm} {w : Val}, VRelE E.T v w → valTerm E m k w = some u → v = u := by
  intro m k
  induction k with
  | zero => intro v u w _ h; cases h
  | succ k ih =>
    have list : ∀ {vs us : List LBTerm} {ws : List Val}, VRelEL E.T vs ws → ws.mapM (valTerm E m k) = some us → vs = us := by
      intro vs us ws
      induction ws generalizing vs us with
      | nil => intro h h'; cases h; simp at h'; exact h'.symm
      | cons w ws ih' =>
        intro h h'
        cases h with
        | cons h1 h2 =>
          rw [List.mapM_cons] at h'
          simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h'
          obtain ⟨u, g1, us', g2, rfl⟩ := h'
          rw [ih h1 g1, ih' h2 g2]
    intro v u w h h'
    cases w with
    | nat n =>
      simp only [valTerm, Option.ite_none_right_eq_some, Option.some.injEq] at h'
      rw [h.nat_inv rfl]; exact h'.2
    | erased => cases h; simp only [valTerm, Option.some.injEq] at h'; exact h'
    | ctor n ws =>
      simp only [valTerm] at h'
      split at h'
      · rename_i ind i vs e1 e2
        cases h'
        cases h with
        | ctor a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 =>
          obtain ⟨rfl, rfl⟩ := hu _ _ _ e1 _ _ a2
          rw [list a11 e2]
      · cases h'
    | _ => simp [valTerm] at h'

/-! ## 2. Entries -/

/-- What `TablesOK` asks of an entry. -/
def EntGood (E : CEnv) (e : Ent) : Prop := ScopedIn e.ps e.t ∧ e.pre = [] ∧ EntOK E.T [] e ∧ EntRun E e

theorem p10 : pv 1 ≠ pv 0 := fun h => by simp [pv] at h

theorem fsub_hd (x : FVarId) (v : LBTerm) (θ : List (FVarId × LBTerm)) : fsub ((x, v) :: θ) (.fvar x) = v := by
  show (tfind _ x).getD _ = v
  rw [tfind_eq, afind_cons_self]; rfl

theorem fsub_tl {x y : FVarId} (h : x ≠ y) (v : LBTerm) (θ : List (FVarId × LBTerm)) :
    fsub ((y, v) :: θ) (.fvar x) = fsub θ (.fvar x) := by
  show (tfind _ x).getD _ = (tfind _ x).getD _
  rw [tfind_eq, afind_cons_ne _ _ h, ← tfind_eq]

section
variable {E : CEnv} (hN : NatOK E.T) (hi : E.T.iid = Middle.AllProg.natIndP')
  (hu : ∀ n ind c, E.ctorOf n = some (ind, c) → ∀ ind' c', E.T.cn ind' c' = some n → ind' = ind ∧ c' = c)

include hN hi in
/-- A term whose value is a numeral has the values of the numeral. -/
theorem num_congr {a : LBTerm} {n : Nat} (h : LBEval defaultFlags E.T.lenv a (LM.Init.numL E.T.iid n)) :
    ∀ w, LBEval defaultFlags E.T.lenv (num n) w → LBEval defaultFlags E.T.lenv a w := fun w hw => by
  rw [Test.LBEval.deterministic hw (num_ev hN hi n)]; rwa [hi] at h

include hN hi hu

theorem ent2_ok {g : Name} {b : LBTerm} (c1 : closedn 0 b = true) (c2 : ∀ y, hasFVar y b = false) {f : Nat → Nat → Val} {B : RT}
    (hp : E.T.P.prim? g = some (nat2 f)) (hd : E.T.P.decl? g = none) (hc : E.T.P.ctor? g = none) (hr : Run2 E.T b f)
    (hB : ResKind B f) : EntGood E { g, ps := pv 0 :: pv 1 :: [], As := .nat :: .nat :: [], B, t := ap2 b (.fvar (pv 0)) (.fvar (pv 1)) } := by
  have hs : ∀ v0 v1 θ, fsub ((pv 0, v0) :: (pv 1, v1) :: θ) (ap2 b (.fvar (pv 0)) (.fvar (pv 1))) = ap2 b v0 v1 := by
    intro v0 v1 θ
    show LBTerm.app (.app (fsub _ b) (fsub _ (.fvar (pv 0)))) (fsub _ (.fvar (pv 1))) = _
    rw [fsub_noFV c2, fsub_hd, fsub_tl p10, fsub_hd]; rfl
  refine ⟨⟨?_, ?_⟩, rfl, ?_, ?_⟩
  · simp [ap2, closedn, c1]
  · intro y hy
    simp only [ap2, hasFVar, c2 y, Bool.false_or, Bool.or_eq_true, fv_beq_iff] at hy
    rcases hy with rfl | rfl <;> simp
  · intro σ hσ vs ws l1 l2 hrel _ r hev
    match vs, ws, l1, l2 with
    | [v0, v1], [w0, w1], _, _ =>
      have h0 := hrel 0 _ _ _ rfl rfl rfl
      have h1 := hrel 1 _ _ _ rfl rfl rfl
      simp only [VRT, hi] at h0 h1
      obtain ⟨x, rfl, rfl⟩ := h0
      obtain ⟨y, rfl, rfl⟩ := h1
      obtain ⟨r', e1, e2⟩ := hr x y
      have hev : LBEval defaultFlags E.T.lenv (ap2 b (num x) (num y)) r := by
        have := hs (num x) (num y) []
        rw [← this]; exact hev
      rw [Test.LBEval.deterministic hev e1]
      refine ⟨3, f x y, ?_, vrt_res hB e2⟩
      simp only [Keq.constApp, hc, hd]
      simp only [applyVal, List.nil_append, hd, hp, nat2]
      rfl
  · intro ns as ar f' v m u hl ha hp' hf hv
    match ns, hl, as, ha with
    | [x, y], _, [a, a'], .cons h1 (.cons h2 _) =>
      have e : some (nat2 f) = some (ar, f') := by rw [← hp]; exact hp'
      cases e
      cases hf
      obtain ⟨r', e1, e2⟩ := hr x y
      have := hs a a' []
      rw [← vrelE_valTerm hu 5 e2 hv]
      show LBEval _ _ (fsub ((pv 0, a) :: (pv 1, a') :: []) _) _
      rw [this]
      exact app_congr (fun _ hr => app_congr (fun _ h => h) (num_congr hN hi h1) hr) (num_congr hN hi h2) e1

theorem ent1_ok {g : Name} {b : LBTerm} (c1 : closedn 0 b = true) (c2 : ∀ y, hasFVar y b = false) {f : List Val → Option Val}
    {op : Nat → Nat} (hp : E.T.P.prim? g = some (1, f)) (hf : ∀ x, f (.nat x :: []) = some (.nat (op x)))
    (hd : E.T.P.decl? g = none) (hc : E.T.P.ctor? g = none)
    (hr : ∀ x, LBEval defaultFlags E.T.lenv (.app b (num x)) (num (op x))) :
    EntGood E { g, ps := pv 0 :: [], As := .nat :: [], B := .nat, t := .app b (.fvar (pv 0)) } := by
  have hs : ∀ v0 θ, fsub ((pv 0, v0) :: θ) (.app b (.fvar (pv 0))) = .app b v0 := by
    intro v0 θ
    show LBTerm.app (fsub _ b) (fsub _ (.fvar (pv 0))) = _
    rw [fsub_noFV c2, fsub_hd]
  refine ⟨⟨?_, ?_⟩, rfl, ?_, ?_⟩
  · simp [closedn, c1]
  · intro y hy
    simp only [hasFVar, c2 y, Bool.false_or, fv_beq_iff] at hy
    subst hy; simp
  · intro σ hσ vs ws l1 l2 hrel _ r hev
    match vs, ws, l1, l2 with
    | [v0], [w0], _, _ =>
      have h0 := hrel 0 _ _ _ rfl rfl rfl
      simp only [VRT, hi] at h0
      obtain ⟨x, rfl, rfl⟩ := h0
      have hev : LBEval defaultFlags E.T.lenv (.app b (num x)) r := by
        rw [← hs (num x) []]; exact hev
      rw [Test.LBEval.deterministic hev (hr x)]
      refine ⟨3, .nat (op x), ?_, by simp only [VRT, hi]; exact ⟨_, rfl, rfl⟩⟩
      simp only [Keq.constApp, hc, hd]
      simp only [applyVal, List.nil_append, hd, hp]
      simp [hf, Res.ofOption, bind, Res.bind, applyVal]
  · intro ns as ar f' v m u hl ha hp' hf' hv
    match ns, hl, as, ha with
    | [x], _, [a], .cons h1 _ =>
      have e : some (1, f) = some (ar, f') := by rw [← hp]; exact hp'
      cases e
      have hf' : f (.nat x :: []) = some v := hf'
      rw [hf] at hf'
      cases hf'
      have e2 : VRelE E.T (num (op x)) (.nat (op x)) := by have := VRelE.numL E.T (op x); rwa [hi] at this
      rw [← vrelE_valTerm hu 5 e2 hv]
      show LBEval _ _ (fsub ((pv 0, a) :: []) _) _
      rw [hs]; exact app_congr (fun _ h => h) (num_congr hN hi h1) (hr x)

end

theorem foldl_inv {α β : Type} {f : β → α → β} {P : β → Prop} : ∀ {l : List α} {m : β}, P m → (∀ m a, a ∈ l → P m → P (f m a)) →
    P (l.foldl f m)
  | [], _, h, _ => h
  | a :: l, m, h, hs => foldl_inv (l := l) (hs m a (List.mem_cons_self ..) h) fun m b hb => hs m b (List.mem_cons_of_mem _ hb)

/-- The builtins of the check, on the names of the table. -/
theorem prim_tab {ci : Option (Name → Option Nat)} {lenvE : GlobalDeclarations} {P : Prog} {g : Name} (h : g ∈ builtinNames) :
    (tabOf ci lenvE P).P.prim? g = natPrims false g := by
  simp only [builtinNames, List.mem_cons, List.not_mem_nil, or_false] at h
  cases ci <;>
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rfl

theorem provedEnts_ok {L : Tab → Array Lem} {C0 : Tab → Array Ent} {ci : Option (Name → Option Nat)} {lenvE : GlobalDeclarations}
    {P : Prog} (hT : TabOK (tabOf ci lenvE P)) :
    ∀ e ∈ (provedEnts (tabOf ci lenvE P)).toList, EntGood (cenvOf L C0 ci lenvE P) e := by
  have hu : ∀ n ind c, (cenvOf L C0 ci lenvE P).ctorOf n = some (ind, c) →
      ∀ ind' c', (cenvOf L C0 ci lenvE P).T.cn ind' c' = some n → ind' = ind ∧ c' = c := fun n ind c h => (ctorOf_ok h).2
  have ev := num_ev hT.nat rfl
  unfold provedEnts tableEnts
  refine foldl_inv (P := fun a : Array Ent => ∀ e ∈ a.toList, EntGood (cenvOf L C0 ci lenvE P) e) ?_ ?_
  · intro e he
    simp only [List.mem_singleton] at he
    subst he
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, n1, n2, f, n3, n4⟩ := hT.nat
    exact ent1_ok hT.nat rfl hu (b :=.construct Middle.AllProg.natIndP' 1 []) (op := (· + 1)) rfl (fun _ => rfl) n3 n4 n2 n1
      fun x => nS_ev hT.nat rfl (ev x)
  · intro a g hg ha
    simp only
    split
    · exact ha
    rename_i hn
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hn
    obtain ⟨⟨h1, h2⟩, h3⟩ := hn
    replace h3 : bodyOK true (tabOf ci lenvE P) g = true := by simpa using h3
    split
    · rename_i b hb
      intro e he
      rw [Array.toList_push, List.mem_append, List.mem_singleton] at he
      rcases he with he | rfl
      · exact ha e he
      obtain ⟨c1, c2, hr⟩ := tested_run hT rfl rfl h3 hb
      have hp := prim_tab (ci := ci) (lenvE := lenvE) (P := P) hg
      rcases hr with ⟨h4, h4', op, f, h5, h6, h7⟩ | ⟨h4, f, h5, h6, h7⟩
      · rw [h4, h4']
        exact ent1_ok hT.nat rfl hu c1 c2 (op := op) (hp.trans h5) h6 h1 h2 h7
      · rw [h4]
        exact ent2_ok hT.nat rfl hu c1 c2 (hp.trans h5) h1 h2 h6 h7
    · exact ha

/-! ## 3. Lemmas -/

/-- The term `s` over the variable `pv 0` computes `h` of its number. -/
structure NumFn (T : Tab) (s : LBTerm) (h : Nat → Nat) : Prop where
  cl : closedn 0 s = true
  fv : ∀ y, hasFVar y s = true → y ∈ pv 0 :: []
  run : ∀ n, LBEval defaultFlags T.lenv (fsub ((pv 0, num n) :: []) s) (num (h n))

/-- The closed term `b` computes `op`. -/
structure NumOp (T : Tab) (b : LBTerm) (op : Nat → Nat → Nat) : Prop where
  cl : closedn 0 b = true
  fv : ∀ y, hasFVar y b = false
  run : ∀ x y, LBEval defaultFlags T.lenv (ap2 b (num x) (num y)) (num (op x y))

section
variable {T : Tab} (hN : NatOK T) (hi : T.iid = Middle.AllProg.natIndP')
include hN hi

theorem nf_var : NumFn T (.fvar (pv 0)) fun n => n where
  cl := rfl
  fv y hy := by rw [(fv_beq_iff _ _).mp hy]; exact List.mem_cons_self ..
  run n := by rw [fsub_hd]; exact num_ev hN hi n

theorem nf_num (k : Nat) : NumFn T (num k) fun _ => k where
  cl := closedn_num k
  fv y hy := by rw [hasFVar_numL] at hy; cases hy
  run n := by rw [fsub_noFV fun y => hasFVar_numL y _ _]; exact num_ev hN hi k

theorem nf_succ {s : LBTerm} {h : Nat → Nat} (hs : NumFn T s h) : NumFn T (nS s) fun n => h n + 1 where
  cl := by simp [nS, closedn, closednL, hs.cl]
  fv y hy := hs.fv y (by simpa [nS, hasFVar, hasFVarL] using hy)
  run n := nS_ev hN hi (hs.run n)

theorem nf_ap2 {b s s' : LBTerm} {op : Nat → Nat → Nat} {h h' : Nat → Nat} (hb : NumOp T b op) (hs : NumFn T s h)
    (hs' : NumFn T s' h') : NumFn T (ap2 b s s') fun n => op (h n) (h' n) where
  cl := by simp [ap2, closedn, hb.cl, hs.cl, hs'.cl]
  fv y hy := by
    simp only [ap2, hasFVar, hb.fv y, Bool.false_or, Bool.or_eq_true] at hy
    exact hy.elim (hs.fv y) (hs'.fv y)
  run n := by
    show LBEval _ _ (.app (.app (fsub _ b) (fsub _ s)) (fsub _ s')) _
    rw [fsub_noFV hb.fv]
    have key : ∀ {t : LBTerm} {m : Nat}, LBEval defaultFlags T.lenv t (num m) →
        ∀ w, LBEval defaultFlags T.lenv (num m) w → LBEval defaultFlags T.lenv t w := fun ht w hw => by
      rw [Test.LBEval.deterministic hw (num_ev hN hi _)]; exact ht
    exact app_congr (fun _ hr => app_congr (fun _ h => h) (key (hs.run n)) hr) (key (hs'.run n)) (hb.run (h n) (h' n))

omit hN in
theorem lem_of {s s' : LBTerm} {h h' : Nat → Nat} (hs : NumFn T s h) (hs' : NumFn T s' h') (e : ∀ n, h n = h' n) :
    LemOK T ⟨pv 0 :: [], s, s'⟩ := by
  refine ⟨by simp, ⟨hs.cl, hs.fv⟩, ⟨hs'.cl, hs'.fv⟩, fun ns hl r hr => ?_⟩
  match ns, hl with
  | [n], _ =>
    rw [hi] at hr ⊢
    have h1 : LBEval defaultFlags T.lenv (fsub ((pv 0, num n) :: []) s) r := hr
    show LBEval defaultFlags T.lenv (fsub ((pv 0, num n) :: []) s') r
    rw [Test.LBEval.deterministic h1 (hs.run n), e]
    exact hs'.run n

end

theorem tested_op {T : Tab} (hT : TabOK T) (hi : T.iid = Middle.AllProg.natIndP') (hcn : T.cn = cnOf T.lenv) {g : Name}
    {op : Nat → Nat → Nat} (hg : natPrims false g = some (nat2 fun a b => .nat (op a b))) {b : LBTerm}
    (h : testedTerm true T g = some b) : NumOp T b op := by
  unfold testedTerm at h
  split at h
  · rename_i h1
    obtain ⟨c1, c2, hr⟩ := tested_run hT hi hcn h1 h
    rcases hr with ⟨-, -, _, f, h2, -⟩ | ⟨-, f, h2, h3, -⟩
    · have := congrArg (fun o => (o.map (·.1))) (h2.symm.trans hg)
      cases this
    · rw [hg, Option.some.injEq] at h2
      refine ⟨c1, c2, fun x y => ?_⟩
      have e : some (Val.nat (op x y)) = some (f x y) := congrArg (fun p => p.2 (.nat x :: .nat y :: [])) h2
      obtain ⟨r, r1, r2⟩ := h3 x y
      rw [← Option.some.inj e] at r2
      rw [r2.nat_inv rfl, hi] at r1
      exact r1
  · cases h

theorem lems_push {T : Tab} {a : Array Lem} {l : Lem} (h : ∀ l ∈ a.toList, LemOK T l) (hl : LemOK T l) :
    ∀ l' ∈ (a.push l).toList, LemOK T l' := by
  intro l' h'
  rw [Array.toList_push, List.mem_append, List.mem_singleton] at h'
  rcases h' with h' | rfl
  · exact h l' h'
  · exact hl

theorem forIn_id {α β : Type} {f : α → β → Id (ForInStep β)} {P : β → Prop} :
    ∀ {l : List α} {b : β}, P b → (∀ a b, P b → ∃ b', f a b = .yield b' ∧ P b') → P (forIn (m := Id) l b f)
  | [], b, h, _ => h
  | a :: l, b, h, hs => by
    obtain ⟨b', e, h'⟩ := hs a b h
    rw [List.forIn_cons]
    simp only [bind]
    rw [e]
    exact forIn_id h' hs

theorem provedLems_ok {T : Tab} (hT : TabOK T) (hi : T.iid = Middle.AllProg.natIndP') (hcn : T.cn = cnOf T.lenv) :
    ∀ l ∈ (provedLems T).toList, LemOK T l := by
  have hN := hT.nat
  have V := nf_var hN hi
  have K := nf_num hN hi
  have Z : NumFn T nZ fun _ => 0 := K 0
  have S := nf_succ hN hi V
  have hadd := fun b (h : testedTerm true T ``Nat.add = some b) => tested_op (op := (· + ·)) hT hi hcn rfl h
  have hsub := fun b (h : testedTerm true T ``Nat.sub = some b) => tested_op (op := (· - ·)) hT hi hcn rfl h
  have hmul := fun b (h : testedTerm true T ``Nat.mul = some b) => tested_op (op := (· * ·)) hT hi hcn rfl h
  have hdiv := fun b (h : testedTerm true T ``Nat.div = some b) => tested_op (op := (· / ·)) hT hi hcn rfl h
  have hshl := fun b (h : testedTerm true T ``Nat.shiftLeft = some b) => tested_op (op := (· <<< ·)) hT hi hcn rfl h
  have hshr := fun b (h : testedTerm true T ``Nat.shiftRight = some b) => tested_op (op := (· >>> ·)) hT hi hcn rfl h
  have ap := fun {b s s' op h h'} => nf_ap2 (b := b) (s := s) (s' := s') (op := op) (h := h) (h' := h') hN hi
  -- the lemmas of the powers of two
  have d1 := fun d s k h h' => lem_of hi (ap (hdiv d h) V (K (2 ^ k))) (ap (hshr s h') V (K k))
    fun n => (Nat.shiftRight_eq_div_pow n k).symm
  have m1 := fun d s k h h' => lem_of hi (ap (hmul d h) V (K (2 ^ k))) (ap (hshl s h') V (K k))
    fun n => (Nat.shiftLeft_eq n k).symm
  have m2 := fun d s k h h' => lem_of hi (ap (hmul d h) (K (2 ^ k)) V) (ap (hshl s h') V (K k))
    fun n => (Nat.mul_comm _ _).trans (Nat.shiftLeft_eq n k).symm
  -- the units
  have a1 := fun b h => lem_of hi (ap (hadd b h) Z V) V Nat.zero_add
  have a2 := fun b h => lem_of hi (ap (hadd b h) V Z) V Nat.add_zero
  have a3 := fun b h => lem_of hi S (ap (hadd b h) V (K 1)) fun _ => rfl
  have a4 := fun b h => lem_of hi (ap (hadd b h) (K 1) V) S fun n => Nat.add_comm 1 n
  have u1 := fun b h => lem_of hi (ap (hmul b h) Z V) Z Nat.zero_mul
  have u2 := fun b h => lem_of hi (ap (hmul b h) V Z) Z Nat.mul_zero
  have u3 := fun b h => lem_of hi (ap (hmul b h) (K 1) V) V Nat.one_mul
  have u4 := fun b h => lem_of hi (ap (hmul b h) V (K 1)) V Nat.mul_one
  have s1 := fun b h => lem_of hi (ap (hsub b h) Z V) Z Nat.zero_sub
  have s2 := fun b h => lem_of hi (ap (hsub b h) V Z) V Nat.sub_zero
  have q1 := fun b h => lem_of hi (ap (hdiv b h) V (K 1)) V Nat.div_one
  unfold provedLems tableLems
  simp only [hi, bind, pure, Id.run]
  generalize hA : forIn (m := Id) (List.range 9) _ _ = a
  have ha : ∀ l ∈ Array.toList a, LemOK T l := by
    rw [← hA]
    refine forIn_id (P := fun a : Array Lem => ∀ l ∈ a.toList, LemOK T l) (by simp) fun k a ha => ?_
    split
    · split
      · split
        · split
          · split
            · exact ⟨_, rfl, lems_push (lems_push (lems_push ha (d1 _ _ k ‹_› ‹_›)) (m1 _ _ k ‹_› ‹_›)) (m2 _ _ k ‹_› ‹_›)⟩
            · exact ⟨_, rfl, lems_push ha (d1 _ _ k ‹_› ‹_›)⟩
          · exact ⟨_, rfl, lems_push ha (d1 _ _ k ‹_› ‹_›)⟩
        · split
          · split
            · exact ⟨_, rfl, lems_push (lems_push ha (m1 _ _ k ‹_› ‹_›)) (m2 _ _ k ‹_› ‹_›)⟩
            · exact ⟨_, rfl, ha⟩
          · exact ⟨_, rfl, ha⟩
      · split
        · split
          · exact ⟨_, rfl, lems_push (lems_push ha (m1 _ _ k ‹_› ‹_›)) (m2 _ _ k ‹_› ‹_›)⟩
          · exact ⟨_, rfl, ha⟩
        · exact ⟨_, rfl, ha⟩
    · exact ⟨_, rfl, ha⟩
  clear hA
  split <;> split <;> split <;> split <;>
    (repeat' refine lems_push ?_ ?_) <;>
    first
    | exact ha
    | exact a1 _ ‹_›
    | exact a2 _ ‹_›
    | exact a3 _ ‹_›
    | exact a4 _ ‹_›
    | exact u1 _ ‹_›
    | exact u2 _ ‹_›
    | exact u3 _ ‹_›
    | exact u4 _ ‹_›
    | exact s1 _ ‹_›
    | exact s2 _ ‹_›
    | exact q1 _ ‹_›

/-- **The tables of the tested builtins are sound**, for every environment and program. (For `natLems`, `builtinEnts` this is not
proved: they have the entries of `pred`, `log2`, `gcd`, `land`, `lor`, `xor`, `blt` and of the shifts also where the body fails its
test `eqTest`.) -/
theorem tables_ok : TablesOK provedLems provedEnts := fun ci lenvE P hT =>
  ⟨provedLems_ok hT rfl rfl, provedEnts_ok hT⟩

end LcnfGen
