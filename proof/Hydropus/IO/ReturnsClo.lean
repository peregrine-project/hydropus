import Hydropus.IO.ReturnsSim
import PureVeir.Proof.RcNumR.Returns

/-!
# Programs that build and apply closures, with reset and reuse: the bytes of the counted program, and `Total`

* **`fwdX`**: the counted program requests at most the bytes of the source, where a reuse costs a new object. Its values and references are those of
  `RcRlink.fwd`. `RcRlink.fwdN` is the same for the bytes of pure-veir, which give a closure the price `2^64`.
* **`need_one`**: an observation of the counted program needs no more than the source, if each closure lacks exactly one argument (`oneB`).
* **`total_one`**: the emission of such a program is `Total`: `main`, and each application of its closures, return within their cost.
* `oneB_of_unary`: the check holds for each program of the gate whose closures are of functions with one parameter.
-/

set_option autoImplicit false
set_option linter.concreteInstances false

open Lean Lean.Compiler.LCNF
open Veir PureVeir.Compiler PureVeir.Impure PureVeir.Proof PureVeir.Proof.RcMain PureVeir.Proof.RcLink PureVeir.Proof.RcRlink
open PureVeir.Proof.RcMain.Live.Reu (Sk Sp progR arR CValP NameOK primRes_nums OSyn FragR semOK semF skName skArity semName semDecl progR_sem)
open PureVeir.Proof.RcRet (Bud)
open PureVeir.Proof.RcRet.Tok (bX bX_eq app_full appBud specX_rtOne RtX rtX_num rtX_arr xR xR_none)

namespace Hydropus.IO

variable {ds dr : List (Decl .impure)} {ss : List Sk}

section
variable [PrimCost]

/-- From some fuel on, the bytes are at most `B`. -/
def EnB (f : Nat → Nat) (B : Nat) : Prop := ∃ m, ∀ M, m ≤ M → f M ≤ B

/-- The bytes of a call of a reset or reuse function are its extra bytes. -/
theorem bytesCall_sem {s : Sk} (h : semOK dr ss s = true) (vs : List IVal) (n : Nat) :
    bytesCall (xR ss).x (progR dr ss) (n + 4) (skName s) vs = (xR ss).x (skName s) vs := by
  have hd := progR_sem h
  have hd0 := semOK_none h
  simp only [semOK, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨-, h2⟩, -⟩, -⟩, h4⟩ := h
  have hcc : ∀ m us, bytesCall (xR ss).x (progR dr ss) m (semName s) us = 0 := by
    intro m us
    cases m with
    | zero => simp only [bytesCall]
    | succ m => simp only [bytesCall, hd0, PrimCost.none h4]; rw [xR_none h2 us]
  simp only [bytesCall, hd, semDecl]
  split
  · simp only [bytesCode, bytesLet, hcc]
    split <;> split <;> rfl
  · rfl

/-- The bytes of a `let` that calls a reset or reuse function. -/
theorem enB_sem {s : Sk} (h : semOK dr ss s = true) {ρ : IEnv} {args : Array (Arg .impure)} {B : Nat} (hB : ∀ vs, (xR ss).x (skName s) vs ≤ B) :
    EnB (fun M => bytesLet (xR ss).x (progR dr ss) M ρ (.fap (skName s) args)) B :=
  from_succ 4 fun M hM => by
    obtain ⟨n, rfl⟩ : ∃ n, M = n + 4 := ⟨M - 4, by omega⟩
    simp only [bytesLet]
    split
    · rw [bytesCall_sem h]; exact hB _
    · exact Nat.zero_le _

/-- What the induction says of code, calls and applications at the fuel `n`. -/
structure FwdX (ds dr : List (Decl .impure)) (ss : List Sk) (n : Nat) : Prop where
  code : ∀ {J : Crd} Γ T cr ρ ρ' c c' w b, CF ds dr ss J Γ T cr c c' → ES ds dr ss J ρ ρ' → GOK Γ T ρ' → evalCodeS (progC ds) n ρ c = .ok (w, b) →
    EnB (fun M => bytesCode (xR ss).x (progR dr ss) M ρ' c') (bytesCode noX (progC ds) n ρ c)
  call : ∀ f vs vs' w b, NameOK ds dr ss f → VSl ds dr ss vs vs' → callDeclS (progC ds) n f vs = .ok (w, b) →
    EnB (fun M => bytesCall (xR ss).x (progR dr ss) M f vs') (bytesCall noX (progC ds) n f vs)
  app : ∀ v v' us us' w b, VS ds dr ss v v' → VSl ds dr ss us us' → applyValS (progC ds) n v us = .ok (w, b) →
    EnB (fun M => bytesApply (xR ss).x (progR dr ss) M v' us') (bytesApply noX (progC ds) n v us)

theorem fwdX_let (hS : SkGood dr ss) {n : Nat} (ih : ∀ m, m < n → FwdX ds dr ss m) {Γ : Szs} {T : List FVarId} {J : Crd} {ρ ρ' : IEnv}
    {l l' : LetValue .impure} (hl : LF ds dr ss Γ T l l') (hJ : ∀ x ∈ RC.letVars l, J x = 0) (he : ES ds dr ss J ρ ρ') {u : IVal} {b : Nat} (hu : evalLetS (progC ds) n ρ l = .ok (u, b)) :
    EnB (fun M => bytesLet (xR ss).x (progR dr ss) M ρ' l') (bytesLet noX (progC ds) n ρ l) := by
  cases n with
  | zero => simp [evalLetS] at hu
  | succ n =>
  have ihm := ih n (Nat.lt_succ_self n)
  cases hl with
  | reuse ci _ _ _ _ _ _ hsem =>
    refine enB_sem hsem fun vs => ?_
    rw [xR_sk hsem]; simp only [bytesLet]
    exact ctorB_ge ((hS _ (semOK_mem hsem)).2 _ _ (.inl rfl))
  | reuseD ci _ _ _ _ _ _ hsem =>
    refine enB_sem hsem fun vs => ?_
    rw [xR_sk hsem]; simp only [bytesLet]
    exact ctorB_ge ((hS _ (semOK_mem hsem)).2 _ _ (.inr rfl))
  | fap f args ha hf =>
    simp only [evalLetS] at hu
    obtain ⟨vs, hvs, hu⟩ := bind_ok_inv hu
    obtain ⟨⟨r, b'⟩, hr, -⟩ := bind_ok_inv hu
    obtain ⟨vs', h1, h2⟩ := he.args ha (fun x hx => hJ x (mem_argsVars hx)) hvs
    obtain ⟨m, h⟩ := ihm.call f vs vs' _ _ hf h2 hr
    exact from_succ m fun M hM => by simp only [bytesLet, show argVals ρ' args = _ from h1, show argVals ρ args = _ from hvs]; exact h M hM
  | app h args hh ha =>
    simp only [evalLetS] at hu
    obtain ⟨vs, hvs, hu⟩ := bind_ok_inv hu
    obtain ⟨vs', h1, h2⟩ := he.args ha (fun x hx => hJ x (List.mem_cons_of_mem _ (mem_argsVars hx))) hvs
    split at hu <;> [skip; cases hu]
    rename_i vh hr
    obtain ⟨⟨r, b'⟩, hr', -⟩ := bind_ok_inv hu
    obtain ⟨v', h3, h4⟩ := he.look hh (hJ _ List.mem_cons_self) hr
    obtain ⟨m, h⟩ := ihm.app vh v' vs vs' _ _ h4 h2 hr'
    exact from_succ m fun M hM => by simp only [bytesLet, show argVals ρ' args = _ from h1, show argVals ρ args = _ from hvs, h3, hr]; exact h M hM
  | _ => exact from_succ 0 fun M _ => by simp [bytesLet]

theorem fwdX_code (hP : FSim ds dr ss) (hS : SkGood dr ss) {n : Nat} (ih : ∀ m, m < n + 1 → FwdX ds dr ss m) {J : Crd} {Γ : Szs} {T : List FVarId} {cr : Nat}
    {c c' : Code .impure} (hc : CF ds dr ss J Γ T cr c c') : ∀ {ρ ρ' : IEnv} {w : IVal} {b : Nat}, ES ds dr ss J ρ ρ' → GOK Γ T ρ' →
      evalCodeS (progC ds) (n + 1) ρ c = .ok (w, b) →
        EnB (fun M => bytesCode (xR ss).x (progR dr ss) M ρ' c') (bytesCode noX (progC ds) (n + 1) ρ c) := by
  have ihn := ih n (Nat.lt_succ_self n)
  induction hc with
  | ret => intro _ _ _ _ _ _ _; exact from_succ 0 fun M _ => by simp [bytesCode]
  | jmp Γ T cr j args hj ha hJ hcr =>
    intro ρ ρ' w b he hG hev
    simp only [evalCodeS] at hev
    obtain ⟨vs, hvs, hev⟩ := bind_ok_inv hev
    obtain ⟨vs', h1, h2⟩ := he.args ha (fun x hx => hJ x (mem_argsVars hx)) hvs
    split at hev <;> [skip; cases hev]
    rename_i hr
    obtain ⟨J₁, ρ₁', b₁', Γ₁, T₁, m₁, h3, h5, hG₁, hn, h6, -⟩ := he.lookJ hj hr
    split at hev <;> [skip; cases hev]
    rename_i hl
    obtain ⟨⟨r, b'⟩, hr', -⟩ := bind_ok_inv hev
    obtain ⟨m, h⟩ := ihn.code _ _ _ _ _ _ _ _ _ h6 (h5.params (beq_iff_eq.1 hl) h2) (hG₁.params hn) hr'
    exact from_succ m fun M hM => by simp only [bytesCode, show argVals ρ' args = _ from h1, show argVals ρ args = _ from hvs, h3, hr]; exact h M hM
  | inc _ _ _ _ _ _ _ _ _ _ _ ih => exact fun he hG hev => let ⟨m, h⟩ := ih he hG hev; from_succ m fun M hM => by simp only [bytesCode]; exact h M hM
  | dec _ _ _ _ _ _ _ _ _ _ _ _ ih => exact fun he hG hev => let ⟨m, h⟩ := ih he hG hev; from_succ m fun M hM => by simp only [bytesCode]; exact h M hM
  | tok Γ Γ' T cr c d' k' x N Mk args hd hv hargs hsem hx hxM hΓ hk ihk =>
    intro ρ ρ' w b he hG hev
    obtain ⟨v1, hx1, hx2⟩ := hG.reset hx hxM
    have hav : argVals ρ' args = .ok (.cons v1 .nil) := by
      simp only [argVals, hargs, List.mapM_cons, List.mapM_nil, argVal, hx1]; rfl
    obtain ⟨m₁, h1⟩ := evL_fap hv hav (evD_sem hsem (w := .erased) rfl (by simp only [semF]; exact ite_eq_left hx2))
    obtain ⟨m₂, h2⟩ := enB_sem (ρ := ρ') (args := args) (B := 0) hsem fun vs => by rw [xR_sk hsem]
    obtain ⟨m₃, h3⟩ := ihk (.tok ρ ρ' d'.fvarId .erased he hd) ((hG.cons hΓ).tokCons) hev
    refine from_succ (max m₁ (max m₂ m₃)) fun M hM => ?_
    simp only [bytesCode, (h1 M (by omega)).1]
    rw [hv]
    exact (Nat.add_le_add (h2 M (by omega)) (h3 M (by omega))).trans (Nat.zero_add _).le
  | «let» Γ Γ' T cr d d' k k' hd hl hJ hΓ hk ihk =>
    intro ρ ρ' w b he hG hev
    simp only [evalCodeS] at hev
    obtain ⟨⟨u, b1⟩, hu, hev⟩ := bind_ok_inv hev
    obtain ⟨⟨r, b2⟩, hr, -⟩ := bind_ok_inv hev
    obtain ⟨u', h1, m₁, h2⟩ := fwd_let hP (fun m _ => fwd hP m) hl hJ he hG hu
    obtain ⟨m₂, h3⟩ := fwdX_let hS (fun m hm => ih m (by omega)) hl hJ he hu
    obtain ⟨m₃, h4⟩ := ihn.code _ _ _ _ _ _ _ _ _ hk (.val ρ ρ' d.fvarId u u' he h1) (hG.letK he hl hJ hu hΓ) hr
    exact from_succ (max m₁ (max m₂ m₃)) fun M hM => by
      simp only [bytesCode, (h2 M (by omega)).1, (evalS_sound (progC ds) n).2.1 _ _ _ hu, hd]
      exact Nat.add_le_add (h3 M (by omega)) (h4 M (by omega))
  | jp Γ Γb Γk T cr mb d d' k k' hd hps hΓb hΓk hb hk ihb ihk =>
    intro ρ ρ' w b he hG hev
    simp only [evalCodeS] at hev
    obtain ⟨m, h⟩ := ihn.code _ _ _ _ _ _ _ _ _ hk (.jp ρ ρ' d.fvarId (jpParams d) _ _ Γb T mb he
      ⟨fun q hq => hG.obj q (hΓb q hq).1, hG.tok⟩ (fun q hq => (hΓb q hq).2) hb) (hG.cons hΓk) hev
    exact from_succ m fun M hM => by simp only [bytesCode, hd, hps]; exact h M hM
  | cases Γ T cr cs cs' Γs crs hdi hx hJ htag hΓ halt ihalt =>
    intro ρ ρ' w b he hG hev
    simp only [evalCodeS] at hev
    iterate 2 (split at hev <;> [skip; cases hev])
    rename_i v hv _ a ha
    obtain ⟨⟨r, b'⟩, hr, -⟩ := bind_ok_inv hev
    obtain ⟨v', h1, h2⟩ := he.look hx hJ hv
    obtain ⟨t, ht, hal⟩ := Option.bind_eq_some_iff.1 ha
    obtain ⟨i, a', q1, q2, q3⟩ := altOf_sim htag hal
    have hGi : GOK (Γs i) T ρ' := by
      refine ⟨fun q hq => ?_, hG.tok⟩
      rcases (hΓ i a q1).1 q hq with hq | ⟨hne, rfl⟩
      · exact hG.obj q hq
      · exact ⟨v', h1, .alt h2 ht hal hne⟩
    obtain ⟨m, h⟩ := ihn.code _ _ _ _ _ _ _ _ _ (halt i a a' q1 q2) he hGi hr
    exact from_succ m fun M hM => by
      simp only [bytesCode, hdi, h1, hv, Option.bind_some, h2.tag, ht, altOf_code, q3, hal, Option.map_some]; exact h M hM

/-- **The counted program requests at most the bytes of the source**, with closures, where a reuse counts as a new object. -/
theorem fwdX (hP : FSim ds dr ss) (hS : SkGood dr ss) (n : Nat) : FwdX ds dr ss n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
  cases n with
  | zero => constructor <;> intros <;> simp_all [evalCodeS, callDeclS, applyValS]
  | succ n =>
    have ihn := ih n (Nat.lt_succ_self n)
    refine ⟨fun Γ T cr ρ ρ' c c' w b hc he hG hev => fwdX_code hP hS ih hc he hG hev, fun f vs vs' w b hf hvs hev => ?_,
      fun v v' us us' w b hv hus hev => ?_⟩
    · have hx := xR_none (nameOK_ne hP hS hf)
      rcases hf.ok with hf | ⟨hf, hd, hd'⟩
      · obtain ⟨d, d', b₁, b₁', e1, e2, e3, e4, e5, e6, e7⟩ := hP.decl f hf
        simp only [callDeclS, e1, e3] at hev
        split at hev <;> [skip; cases hev]
        rename_i hl
        obtain ⟨m, h⟩ := ihn.code _ _ _ _ _ _ _ _ _ e7 (ES.call hl hvs) (GOK.params (Γ := .nil) (T := .nil) (ρ' := .nil)
          ⟨fun q hq => (by cases hq), fun q hq => (by cases hq)⟩ fun q hq => (by cases hq)) hev
        refine from_succ m fun M hM => ?_
        simp only [bytesCall, hx, noX, e1, e2, e3, e4, e5, e6, listRel_length hvs, Nat.zero_add]
        split
        · exact h M hM
        · exact Nat.le_refl _
      · have hp : (progC ds).prim? f = impurePrims false f := by simp [progC, hf]
        obtain ⟨⟨ns, rfl⟩, -⟩ := primRes_nums hf (callDecl_prim hd hp (callDeclS_sound hev))
        have e : vs' = ns.map IVal.num := by
          clear hev
          induction ns generalizing vs' with
          | nil => cases hvs; rfl
          | cons n ns ih => cases hvs with | cons h1 h2 => cases h1; rw [ih _ h2]; rfl
        exact from_succ 0 fun M _ => by simp only [e, bytesCall, hx, noX, hd, hd']; exact Nat.le_refl _
    · cases hus with
      | nil => exact from_succ 0 fun M _ => by simp [bytesApply]
      | cons h1 h2 =>
        cases hv with
        | pap f ps ps' hf hl hps =>
          obtain ⟨d1, d2, b1, b2, e1, e2, -, -, -, e3, -⟩ := hP.decl f hf
          have hall := (vsl_of hl hps).append (ListRel.cons h1 h2)
          have hlen := listRel_length hall
          simp only [applyValS, IProg.arity?, e1] at hev
          split at hev <;> rename_i hlt
          · exact from_succ 0 fun M _ => by
              simp only [bytesApply, IProg.arity?, e1, e2, e3, ← hlen, hlt, ite_true, hl, listRel_length h2]; exact Nat.le_refl _
          · obtain ⟨⟨r, br⟩, hr, hev⟩ := bind_ok_inv hev
            obtain ⟨⟨r', br'⟩, hr', -⟩ := bind_ok_inv hev
            obtain ⟨z, h3, m₁, h4⟩ := (fwd hP n).call f _ _ _ _ ⟨.inl hf⟩ (hall.take _) hr
            obtain ⟨m₂, h5⟩ := ihn.call f _ _ _ _ ⟨.inl hf⟩ (hall.take _) hr
            obtain ⟨m₃, h6⟩ := ihn.app r z _ _ _ _ h3 (hall.drop _) hr'
            exact from_succ (max m₁ (max m₂ m₃)) fun M hM => by
              simp only [bytesApply, IProg.arity?, e1, e2, e3, ← hlen, hlt, ite_false, hl, listRel_length h2, (h4 M (by omega)).1, callDeclS_sound hr]
              exact Nat.add_le_add_left (Nat.add_le_add (h5 M (by omega)) (h6 M (by omega))) _
        | _ => simp [applyValS] at hev

open Classical in
/-- The budget of an application: its cost if the closures in the two values each lack one argument. The program has no other values; for them the budget
is more than any memory has. -/
noncomputable def oneBud (dr : List (Decl .impure)) (ss : List Sk) (vc vx : IVal) : Bud :=
  if @NoClo (oneCl (progR dr ss)) vc ∧ @NoClo (oneCl (progR dr ss)) vx then match vc with
    | .pap g _ => appBud (bX (xR ss).x (progR dr ss) g) vc vx
    | _ => 0
  else ⟨0, 2 ^ 64 + 1⟩

/-- **The counted program needs no more than the source** at an observation, if each closure lacks exactly one argument. -/
theorem need_one (S : FSim ds dr ss) (hS : SkGood dr ss) (hm : LcnfProof.PassB.mainName ∈ ds.map (·.name)) (hone : oneB dr ss = true) {a : Obs} {v : IVal}
    {R A : Nat} (h : CostObs (progC ds) a v R A) : ∃ v' b, VS ds dr ss v v' ∧ @NoClo (oneCl (progR dr ss)) v' ∧ b.r ≤ R ∧ b.b ≤ A ∧
      NeedObs (bX (xR ss).x (progR dr ss) LcnfProof.PassB.mainName .nil) (oneBud dr ss) (progR dr ss) a v' b := by
  let _ := oneCl (progR dr ss)
  have K := no_clo (one_ok hone)
  induction h with
  | @main k v b h =>
    obtain ⟨v', h1, m₁, h2⟩ := (fwd S k).call _ _ _ _ _ ⟨.inl hm⟩ .nil h
    obtain ⟨m₂, h3⟩ := (fwdX S hS k).call _ _ _ _ _ ⟨.inl hm⟩ .nil h
    obtain ⟨h4, h5⟩ := h2 (max m₁ m₂) (by omega)
    exact ⟨v', _, h1, (K _).2.2.1 _ _ _ (fun _ h => by cases h) h4, by rw [bX_eq h4]; exact h5.trans (Nat.le_succ _),
      by rw [bX_eq h4]; exact h3 _ (by omega), .main h4⟩
  | num => exact ⟨_, _, .num _, .num _, Nat.le_refl _, Nat.le_refl _, .num⟩
  | @app f x vf vx r₁ r₂ a₁ a₂ k v b _ _ h ihf ihx =>
    obtain ⟨vf', b₁, f1, f2, f3, f4, f5⟩ := ihf
    obtain ⟨vx', b₂, x1, x2, x3, x4, x5⟩ := ihx
    obtain ⟨v', h1, m₁, h2⟩ := (fwd S k).app _ _ _ _ _ _ f1 (.cons x1 .nil) h
    obtain ⟨m₂, h3⟩ := (fwdX S hS k).app _ _ _ _ _ _ f1 (.cons x1 .nil) h
    obtain ⟨h4, h5⟩ := (h2 (max m₁ m₂ + 1) (by omega)).imp_right (· _ rfl)
    have h6 := h3 (max m₁ m₂ + 1) (by omega)
    have hb : oneBud dr ss vf' vx' = ⟨costApply1 (progR dr ss) (max m₁ m₂ + 1) vf' vx',
        bytesApply (xR ss).x (progR dr ss) (max m₁ m₂ + 1) vf' (.cons vx' .nil)⟩ := by
      rw [oneBud.eq_def, ite_eq_left ⟨f2, x2⟩]
      cases f2 with
      | pap g us hc _ =>
        have har := eq_of_beq hc
        rcases applyVal_pap1 (ar := fun _ => us.length + 1) har (Nat.lt_succ_self _) h4 with ⟨h, -⟩ | ⟨-, h⟩
        · omega
        · exact app_full har h
      | _ => simp [applyVal] at h4
    refine ⟨v', _, h1, (K _).2.2.2 _ _ _ f2 x2 h4, ?_, ?_, .app f5 x5 h4⟩ <;> rw [hb] <;> dsimp only at h6 ⊢ <;> omega

attribute [local instance] PureVeir.Proof.Mpn.Cnt.cntStart PureVeir.Proof.RcMain.Free.cntMode
attribute [local instance 2000] PureVeir.Proof.RcMain.Free.Reu.rankAny
attribute [local instance] PureVeir.Proof.RcNumR.plainB

/-- **The emission of a program whose closures each lack one argument returns within the budget**, with reset and reuse, over run-time functions with `RtX`. -/
theorem total_rt {X : Cnt} (G : CGate LcnfProof.PassB.mainName X) (hc : Live.Reu.compBR X.dr X.ss = true) (ht : Free.Reu.tagsRB X.dr = true)
    (hone : oneB X.dr X.ss = true) {B : Nat} {rt : Nat → CallOracle}
    (hX : ∀ lim ≤ B, RtX E2E.Tm lim X.dr X.ss (X.Cs LcnfProof.PassB.mainName) (X.Bs LcnfProof.PassB.mainName) rt) :
    Total (bX (xR X.ss).x (progR X.dr X.ss) LcnfProof.PassB.mainName .nil) (oneBud X.dr X.ss) (Free.Reu.rtRN X.dr X.ss) (progR X.dr X.ss)
      (X.Cs LcnfProof.PassB.mainName) (arR X.dr X.ss) B (RcNumR.limP rt E2E.Tm (tableGR LcnfProof.PassB.mainName X)) := by
  have FR := Live.Reu.rcFragR_sound G.frag
  have TR := Live.Reu.typR_of_check FR
  have har := G.root_ar
  unfold tableGR
  have H := fun lim b (hB : lim ≤ B) N => @specX_rtOne _ _ _ _ _ _ _ ⟨b⟩ _ lim rt ⟨E2E.tm_ptr, E2E.tm_int⟩ (hX lim hB) G.frag hc ht hone N
  obtain ⟨d₀, hd₀, hn₀⟩ := List.mem_map.1 G.root_decl
  obtain ⟨d, -, hd, hn, body, tys, D⟩ := FR.decl d₀ hd₀
  rw [hn₀] at hd hn
  have hsig : SigT (progR X.dr X.ss) LcnfProof.PassB.mainName d tys .obj := ⟨hd, ⟨body, D.val⟩, D.htys, D.res⟩
  have hF : X.F LcnfProof.PassB.mainName = .nil := by
    simp only [arR, IProg.arity?, hd, Option.getD_some] at har
    exact List.length_eq_zero_iff.1 (har ▸ hn ▸ D.fl)
  let _ := oneCl (progR X.dr X.ss)
  refine {
    main := fun b lim base hB U G' Tx k m m₀ D' h1 h2 h3 h4 h5 h6 h7 ⟨n, w, hw⟩ => let _ : Free.LiveB := ⟨b⟩; let _ : RcRet.LimB := ⟨lim, base⟩; ?_
    app := fun b lim base hB => let _ : Free.LiveB := ⟨b⟩; let _ : RcRet.LimB := ⟨lim, base⟩; ⟨?_⟩
    arity := fun g hg => (TR.clos g hg).2.2.1
    mainVal := fun n w h => (Live.Reu.cval_own TR n).2.1 _ _ _ _ _ hsig (hn ▸ D.sp) (fun _ h => by cases h) h
    appVal := fun n v x w hv hx h => (Live.Reu.cval_own TR n).2.2 v x w hv hx h
    dec := RcNumR.limP_runsDec (hX B (Nat.le_refl B)).mono
    free := (hX B (Nat.le_refl B)).free }
  · have hs := ((H lim b hB (n + 1) base).calls _ _ _ hsig (hn ▸ D.sp)).spec .nil U G' .nil Tx .nil k m m₀ D' h1 h2 h3 (List.forall_mem_map.2 h4) rfl
      (by rw [hF]; rfl) (fun j h => by cases h) (fun a h => by cases h) (fun a h => by rw [hF] at h; cases h)
    rw [hF] at hs
    exact (hs h5 h6 h7 ⟨⟨n, w, Nat.lt_succ_self n, hw⟩, fun _ h => by cases h⟩).mono fun r ⟨w, h, _, h'⟩ => ⟨w, h, h'⟩
  · rintro K U G' c x Tx _ vx k m m₀ D' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 ⟨g, hg, us, rfl, hl, hpre⟩
    by_cases hL : NoClo (.pap g us) ∧ NoClo vx
    · obtain ⟨hlen, hus⟩ : us.length + 1 = arR X.dr X.ss g ∧ ∀ v ∈ us, NoClo v := by
        cases hL.1 with | pap _ _ h h' => exact ⟨by simp [arR, eq_of_beq h], h'⟩
      obtain ⟨⟨n, w, hw⟩, hvs⟩ := hpre hlen
      rw [oneBud.eq_def, ite_eq_left hL] at h11
      refine ((H lim b hB (n + 1) base).app g hg).spec K U G' c x Tx _ vx k m m₀ D' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
        ⟨us, rfl, hlen, ⟨n, w, Nat.lt_succ_self n, hw⟩, fun v hv => ⟨hvs v hv, ?_⟩⟩
      exact (List.mem_append.1 hv).elim (hus v) fun h => List.mem_singleton.1 h ▸ hL.2
    · have r1 := h11.room.le
      have r2 := h11.room.top
      rw [oneBud.eq_def, ite_eq_right hL, RcRet.Bud.add_b] at r1
      dsimp only at r1 r2
      omega
end

/-- **`total_rt` over the ideal kernels for numbers**, at the price `RcRet.primB`. -/
theorem total_one {X : Cnt} (G : CGate LcnfProof.PassB.mainName X) (hc : Live.Reu.compBR X.dr X.ss = true) (ht : Free.Reu.tagsRB X.dr = true)
    (hone : oneB X.dr X.ss = true) (B : Nat) :
    Total (bX (xR X.ss).x (progR X.dr X.ss) LcnfProof.PassB.mainName .nil) (oneBud X.dr X.ss) (Free.Reu.rtRN X.dr X.ss) (progR X.dr X.ss)
      (X.Cs LcnfProof.PassB.mainName) (arR X.dr X.ss) B (RcNumR.limI E2E.Tm B (tableGR LcnfProof.PassB.mainName X)) :=
  total_rt G hc ht hone fun _ hB => rtX_num ⟨E2E.tm_ptr, E2E.tm_int⟩ hB G.frag G.big

/-- **`total_rt` over the ideal kernels with those on arrays**, at the price `arrPrimCost`: a primitive on arrays takes the bytes of its stub. -/
theorem total_arr {X : Cnt} (G : CGate LcnfProof.PassB.mainName X) (hc : Live.Reu.compBR X.dr X.ss = true) (ht : Free.Reu.tagsRB X.dr = true)
    (hone : oneB X.dr X.ss = true) (B : Nat) : letI := arrPrimCost
    Total (bX (xR X.ss).x (progR X.dr X.ss) LcnfProof.PassB.mainName .nil) (oneBud X.dr X.ss) (Free.Reu.rtRN X.dr X.ss) (progR X.dr X.ss)
      (X.Cs LcnfProof.PassB.mainName) (arR X.dr X.ss) B (limIA E2E.Tm B (tableGR LcnfProof.PassB.mainName X)) :=
  letI := arrPrimCost
  total_rt G hc ht hone fun _ hB => rtX_arr ⟨E2E.tm_ptr, E2E.tm_int⟩ hB G.frag G.big

/-! ## The check, from the gate -/

/-- Checked code has only the closures of `Cs`. -/
theorem noCloC_own [Cl] {Pg : IProg} {F : Name → List Bool} {Cs Bs : List Name} {sp : Name → Option Sp} {Y : List FVarId} {K : Live.Reu.JCtx} {Γ : TEnv}
    {O V : List FVarId} {W : List (FVarId × Nat)} {Z : List (FVarId × FVarId × Nat)} {σ δ : Nat} {c : Code .impure}
    (hC : ∀ g ∈ Cs, ∀ fd ps n, SigT Pg g fd ps .obj → n < ps.length → Cl.clo g n = true) (h : OSyn Pg F Cs Bs sp Y K Γ O V W Z σ δ c) :
    noCloC c = true := by
  induction h with
  | ret => rw [noCloC]
  | jmp => rw [noCloC]
  | inc => rwa [noCloC]
  | dec => rwa [noCloC]
  | decTok => rwa [noCloC]
  | reset K Γ O V O' zs W Z σ δ n₀ Mk d k f x fd hdv _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih => rw [noCloC, hdv, ih]; rfl
  | reuse K Γ O V O' ys W W' Z σ δ t n₀ d k f args x fd ps hdv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih => rw [noCloC, hdv, ih]; rfl
  | casesO K Γ O V W Z σ δ cs _ _ _ _ ih => rw [noCloC, Array.all_eq_true']; exact fun a _ => ih a.1 (Array.mem_toList_iff.2 a.2)
  | casesS K Γ O V W Z σ δ cs _ _ _ _ ih => rw [noCloC, Array.all_eq_true']; exact fun a _ => ih a.1 (Array.mem_toList_iff.2 a.2)
  | jp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ihb ihk => rw [noCloC, ihb, ihk]; rfl
  | «let» K Γ O V O' V' W Z σ δ a d k t _ hv _ _ _ _ _ _ _ _ _ ih =>
    have h1 : noCloC (Live.Bor.initK d.value d.fvarId k) = true := by
      unfold Live.Bor.initK; split <;> [(rw [RC.mkInit, noCloC]; exact ih); exact ih]
    rw [noCloC, h1, Bool.and_true]
    generalize d.value = v at hv
    cases hv with
    | pap g args xs fd ps ha _ hg hs hlt =>
      have hz : args.size = xs.length := by rw [← Array.length_toList, ha, List.length_map]
      simp only [noCloL, hz]; exact hC g hg fd ps _ hs hlt
    | _ => rfl

/-- **A program of the gate whose closures are all of functions with one parameter passes the check**, whatever `main` returns and with reset and reuse. -/
theorem oneB_of_unary {F : Name → List Bool} {Yv : Name → List FVarId} {Cs Bs : List Name} (H : FragR dr ss F Yv Cs Bs)
    (h1 : ∀ g ∈ Cs, arR dr ss g = 1) : oneB dr ss = true := by
  refine List.all_eq_true.2 fun d hd => ?_
  obtain ⟨d', hm, -, hn, b, tys, D⟩ := H.decl d hd
  cases List.inj_on_of_nodup_map (List.nodup_append.1 H.nodup).1 hm hd (by simp only [hn])
  rw [D.val]
  refine @noCloC_own (oneCl (progR dr ss)) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fun g hg fd ps n hs hlt => ?_) D.own
  have h2 := h1 g hg
  have h3 : ps.length = fd.params.size := by simpa using mapM_rtyOf_length _ _ hs.2.2.1
  simp only [arR, IProg.arity?, hs.1, Option.getD_some] at h2
  show ((progR dr ss).arity? g == some (n + 1)) = true
  simp only [IProg.arity?, hs.1, beq_iff_eq, Option.some.injEq]
  omega

end Hydropus.IO
