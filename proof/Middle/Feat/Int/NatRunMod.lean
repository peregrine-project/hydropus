import Middle.Feat.Int.NatRunDiv
import Middle.KCheck.RecTransfer

/-!
# The unary `Nat.mod` at `structural := .unsafeRec`

The unary body of `Nat.mod` (de Bruijn indices `#i`):

    Nat.mod          = λ x y. Nat.mod.match_1 □ x y (λ _. 0)
                         (λ a n h y. ite □ □ (Nat.decLe y a) (Nat.modCore a y) a)
    Nat.mod.match_1  = λ motive x y h₁ h₂. case x [h₁ y; n. h₂ (n + 1) n □ y]
    Nat.modCore      = λ x y. dite □ □ (Nat.decLt 0 y) (λ hy. Nat.modCore.go y □ (x + 1) x □) (λ _. x)
    Nat.modCore.go   = λ y hy fuel x hfuel. Nat.brecOn □ fuel (Nat.modCore.go._f y □) x □
    Nat.brecOn       = λ motive t F. (Nat.brecOn.go □ t F).1
    Nat.brecOn.go    = λ motive t F. let z := PProd.mk □ □ (F 0 PUnit.unit) PUnit.unit in
                         let s := λ n ih. PProd.mk □ □ (F (n + 1) ih) ih in
                         fix [rec := λ t. case t [z; n. s n (rec n)]] t
    Nat.modCore.go._f = λ y hy fuel below x hfuel. Nat.modCore.go.match_1 x □ fuel □
                         (λ fuel' _ below'. dite □ □ (Nat.decLe y x)
                           (λ h. below'.1 (x - y) □) (λ _. x)) below

`Nat.modCore.go` is a course-of-values recursion: the value of `Nat.brecOn.go □ n F` is the pair of
the closure for the fuel `n` and the pairs below it. `fixU_run` runs the eraser's inline fixpoint
(`fixU`, the unary form of `Nat.rec`) on a numeral for any invariant of the values;
`brecOn_run` instantiates it with the pairs of `Nat.brecOn.go`.
-/

open Lean EraseProof EraseProof.TargetSubst EraseProof.TargetLift AsmNat LcnfProof.PassB.N
open Middle.FrontProg Middle.FrontProg.Closed Middle.Feat.Int.NatRun Middle.Feat.Int.NatRunD
open Middle.Feat.Int.NatRunDiv
open Middle.MachineFrag (ctorIs ctorIs_sound)

namespace Middle.Feat.Int.NatRunMod

variable {L : GlobalDeclarations}

local notation "ev" => LBEval defaultFlags L

/-! ## The inline fixpoint of `Nat.rec` on a numeral -/

/-- **The run of the inline fixpoint** `fix [rec := λ t. case t [zv; n. sv n (rec n)]]` on the
numeral `n`, for an invariant `Q` of the values that holds at `zv` and is preserved by `sv`. -/
theorem fixU_run (H : NatCtors L) {nr nt nn : BinderName} {zv sv : LBTerm}
    (hcz : closedn 0 zv = true) (hcs : closedn 0 sv = true) (hzv : ev zv zv)
    {Q : Nat → LBTerm → Prop} (h0 : Q 0 zv)
    (hstep : ∀ n V, ev V V → closedn 0 V = true → Q n V →
      ∃ V', ev (.app (.app sv (numP n)) V) V' ∧ ev V' V' ∧ closedn 0 V' = true ∧ Q (n + 1) V') :
    ∀ n, ∃ V, ev (.app (Middle.KCheck.fixUV nr nt nn zv sv) (numP n)) V ∧ ev V V ∧
      closedn 0 V = true ∧ Q n V := by
  have ez : ∀ a k, csubst a k zv = zv := fun a k => Middle.KCheck.csubst_closed0 k hcz
  have es : ∀ a k, csubst a k sv = sv := fun a k => Middle.KCheck.csubst_closed0 k hcs
  have hF := Middle.KCheck.fixUV_closed nr nt nn hcz hcs
  intro n
  induction n with
  | zero =>
    refine ⟨zv, ?_, hzv, hcz, h0⟩
    rw [Middle.KCheck.fixUV_eq nr nt nn hcz hcs]
    refine .fix rfl (argsv := List.nil) (.atom rfl) (numP_ev H 0) rfl
      (.beta (.atom rfl) (numP_ev H 0) ?_)
    simp [Middle.KCheck.caseR, csubst, csubstB, csubstD, ez, es]
    exact caseNat_ev H (fun _ => hzv) (fun m hm => by omega)
  | succ n ih =>
    obtain ⟨V, hV, hVv, hVc, hQ⟩ := ih
    obtain ⟨V', hV', hV'v, hV'c, hQ'⟩ := hstep n V hVv hVc hQ
    refine ⟨V', ?_, hV'v, hV'c, hQ'⟩
    have hV0 := hV
    rw [Middle.KCheck.fixUV_eq nr nt nn hcz hcs] at hV0 ⊢
    refine .fix rfl (argsv := List.nil) (.atom rfl) (numP_ev H (n + 1)) rfl
      (.beta (.atom rfl) (numP_ev H (n + 1)) ?_)
    simp [Middle.KCheck.caseR, csubst, csubstB, csubstD, ez, es]
    refine caseNat_ev H (fun h => by omega) (fun m hm => ?_)
    obtain rfl : n = m := by omega
    simp [csubst, csubstB, csubstD, ez, es]
    exact Middle.KCheck.LBEval.app_arg hV' hVv.idem hV0

/-! ## `Nat.brecOn` -/

/-- The pair `PProd.mk □ □ a b` of the unary program (`pInd` the inductive `PProd`). -/
def pairT (pInd : InductiveId) (a b : LBTerm) : LBTerm :=
  app4 (.construct pInd 0 List.nil) .box .box a b

/-- The unit `PUnit.unit`. -/
def unitT (uInd : InductiveId) : LBTerm := .construct uInd 0 List.nil

theorem pair_ev {pInd : InductiveId} (hp : ctorIs L pInd 0 2 2 = true) {a b a' b' : LBTerm}
    (ha : ev a a') (hb : ev b b') : ev (pairT pInd a b) (pairT pInd a' b') := by
  obtain ⟨m, o, cd, hl, -, hpp, hn⟩ := ctorIs_sound hp
  have h0 : ev (.construct pInd 0 List.nil) (.construct pInd 0 List.nil) :=
    .atom (by simp [lbAtom, defaultFlags, hl])
  have h1 : ev (.app (.construct pInd 0 List.nil) .box) (.app (.construct pInd 0 List.nil) .box) :=
    LBEval.construct (args := List.nil) rfl hl h0 (by simp; omega) (.atom rfl)
  have h2 : ev (.app (.app (.construct pInd 0 List.nil) .box) .box)
      (.app (.app (.construct pInd 0 List.nil) .box) .box) :=
    LBEval.construct (args := List.cons .box List.nil) rfl hl h1 (by simp; omega) (.atom rfl)
  have h3 : ev (.app (.app (.app (.construct pInd 0 List.nil) .box) .box) a)
      (.app (.app (.app (.construct pInd 0 List.nil) .box) .box) a') :=
    LBEval.construct (args := List.cons .box (List.cons .box List.nil)) rfl hl h2 (by simp; omega) ha
  exact LBEval.construct (args := List.cons .box (List.cons .box (List.cons a' List.nil))) rfl hl h3
    (by simp; omega) hb

theorem unit_ev {uInd : InductiveId} (hu : ctorIs L uInd 0 0 0 = true) : ev (unitT uInd) (unitT uInd) := by
  obtain ⟨m, o, cd, hl, -⟩ := ctorIs_sound hu
  exact .atom (by simp [unitT, lbAtom, defaultFlags, hl])

/-- The first minor premise of `Nat.brecOn.go` under its three binders: `PProd.mk □ □ (F 0 ()) ()`. -/
def zB (pInd uInd : InductiveId) : LBTerm :=
  pairT pInd (.app (.app (.bvar 0) (numP 0)) (unitT uInd)) (unitT uInd)

/-- The second minor premise under the `let` of the first: `λ n ih. PProd.mk □ □ (F (n + 1) ih) ih`. -/
def sB (pInd : InductiveId) (n ih : BinderName) : LBTerm :=
  .lambda n (.lambda ih (pairT pInd (.app (.app (.bvar 3) (.app succC (.bvar 1))) (.bvar 0)) (.bvar 0)))

/-- The body of `Nat.brecOn.go` under its three binders (`motive`, `t`, `F`). -/
def goBB (pInd uInd : InductiveId) (nz ns n ih nr nt nn : BinderName) : LBTerm :=
  .letIn nz (zB pInd uInd) (.letIn ns (sB pInd n ih) (.app (fixU nr nt nn) (.bvar 3)))

theorem pairT_closed {pInd : InductiveId} {k : Nat} {a b : LBTerm} (ha : closedn k a = true)
    (hb : closedn k b = true) : closedn k (pairT pInd a b) = true := by
  simp [pairT, app4, closedn, closednL, ha, hb]

/-- **The run of `Nat.brecOn.go □ n F`**, for a closed value `F` whose application to a number and
the pairs below it gives a closure with the property `Q`: the value is a pair of such a closure for
`n` and the pairs below. -/
theorem goB_run (H : NatCtors L) {pInd uInd : InductiveId} (hp : ctorIs L pInd 0 2 2 = true)
    (hu : ctorIs L uInd 0 0 0 = true) {nz ns n ih nr nt nn : BinderName} {F : LBTerm}
    (hFc : closedn 0 F = true) {Q : Nat → LBTerm → Prop}
    (h0 : ∃ G, ev (.app (.app F (numP 0)) (unitT uInd)) G ∧ ev G G ∧ closedn 0 G = true ∧ Q 0 G)
    (hs : ∀ m G W, ev G G → closedn 0 G = true → ev W W → closedn 0 W = true → Q m G →
      ∃ G', ev (.app (.app F (numP (m + 1))) (pairT pInd G W)) G' ∧ ev G' G' ∧
        closedn 0 G' = true ∧ Q (m + 1) G') (k : Nat) :
    ∃ G W, ev (csubst F 0 (csubst (numP k) 1 (csubst .box 2 (goBB pInd uInd nz ns n ih nr nt nn))))
      (pairT pInd G W) ∧ ev G G ∧ closedn 0 G = true ∧ ev W W ∧ closedn 0 W = true ∧ Q k G := by
  have eF : ∀ a j, csubst a j F = F := fun a j => Middle.KCheck.csubst_closed0 j hFc
  obtain ⟨G0, hG0, hG0v, hG0c, hQ0⟩ := h0
  have hUc : ∀ j, closedn j (unitT uInd) = true := fun j => by simp [unitT, closedn, closednL]
  let zv := pairT pInd G0 (unitT uInd)
  let sv : LBTerm := .lambda n (.lambda ih
    (pairT pInd (.app (.app F (.app succC (.bvar 1))) (.bvar 0)) (.bvar 0)))
  have hzc : closedn 0 zv = true := pairT_closed hG0c (hUc 0)
  have hsc : closedn 0 sv = true := by
    simp [sv, pairT, app4, closedn, closednL, closedn_mono _ 0 _ hFc (Nat.zero_le _)]
  have hzv : ev zv zv := pair_ev hp hG0v (unit_ev hu)
  let Q' : Nat → LBTerm → Prop := fun m V => ∃ G W, V = pairT pInd G W ∧ ev G G ∧
    closedn 0 G = true ∧ ev W W ∧ closedn 0 W = true ∧ Q m G
  have hstep : ∀ m V, ev V V → closedn 0 V = true → Q' m V →
      ∃ V', ev (.app (.app sv (numP m)) V) V' ∧ ev V' V' ∧ closedn 0 V' = true ∧ Q' (m + 1) V' := by
    intro m V hV hVc hQ
    obtain ⟨G, W, rfl, hG, hGc, hW, hWc, hQm⟩ := hQ
    obtain ⟨G', hG', hG'v, hG'c, hQ'⟩ := hs m G W hG hGc hW hWc hQm
    refine ⟨pairT pInd G' (pairT pInd G W), ?_, pair_ev hp hG'v hV, pairT_closed hG'c hVc,
      G', pairT pInd G W, rfl, hG'v, hG'c, hV, hVc, hQ'⟩
    refine .beta (.beta (.atom rfl) (numP_ev H m) (by simp only [csubst]; exact .atom rfl)) hV ?_
    have : csubst (pairT pInd G W) 0 (csubst (numP m) 1
        (pairT pInd (.app (.app F (.app succC (.bvar 1))) (.bvar 0)) (.bvar 0))) =
        pairT pInd (.app (.app F (numP (m + 1))) (pairT pInd G W)) (pairT pInd G W) := by
      simp [pairT, app4, csubst, csubstL, eF, csubst_numP, numP]
    rw [this]
    exact pair_ev hp hG' hV
  obtain ⟨V, hV, -, -, G, W, rfl, hG, hGc, hW, hWc, hQk⟩ :=
    fixU_run (nr := nr) (nt := nt) (nn := nn) H hzc hsc hzv (Q := Q')
      ⟨G0, unitT uInd, rfl, hG0v, hG0c, unit_ev hu, hUc 0, hQ0⟩ hstep k
  refine ⟨G, W, ?_, hG, hGc, hW, hWc, hQk⟩
  have eU : ∀ a j, 2 ≤ j → csubst a j (fixU nr nt nn) = fixU nr nt nn := fun a j hj =>
    csubst_closedn a _ 2 j (fixU_closed nr nt nn) hj
  have e1 : csubst F 0 (csubst (numP k) 1 (csubst .box 2 (goBB pInd uInd nz ns n ih nr nt nn))) =
      .letIn nz (pairT pInd (.app (.app F (numP 0)) (unitT uInd)) (unitT uInd))
        (.letIn ns sv (.app (fixU nr nt nn) (numP k))) := by
    simp [goBB, zB, sB, sv, pairT, app4, unitT, csubst, csubstL, csubst_numP, numP,
      eU _ _ (le_refl _), eU _ 3 (by omega), eU _ 4 (by omega)]
  rw [e1]
  refine .zeta (pair_ev hp hG0 (unit_ev hu)) ?_
  have e2 : csubst zv 0 (.letIn ns sv (.app (fixU nr nt nn) (numP k))) =
      .letIn ns sv (.app (csubst zv 1 (fixU nr nt nn)) (numP k)) := by
    simp [csubst, csubst_numP, Middle.KCheck.csubst_closed0 _ hsc]
  rw [e2]
  refine .zeta (.atom rfl) ?_
  simpa [csubst, csubst_numP, Middle.KCheck.fixUV] using hV

/-! ## `Nat.modCore.go._f` -/

/-- The step of `Nat.modCore.go._f` under its nine binders (`below'` 0, `h'` 1, `fuel'` 2, `hfuel` 3,
`x` 4, `below` 5, `fuel` 6, `hy` 7, `y` 8): `dite □ □ (Nat.decLe y x) (λ h. below'.1 (x - y) □) (λ _. x)`. -/
def fStep (K : GoK) (diteK : Kername) (pInd : InductiveId) (nh ne : BinderName) : LBTerm :=
  app5 (.const diteK) .box .box (.app (.app (.const K.le) (.bvar 8)) (.bvar 4))
    (.lambda nh (.app (.app (.proj ⟨pInd, 2, 0⟩ (.bvar 1)) (hsubT K (.bvar 5) (.bvar 9))) .box))
    (.lambda ne (.bvar 5))

/-- The body of `Nat.modCore.go._f` under its six binders (`hfuel` 0, `x` 1, `below` 2, `fuel` 3,
`hy` 4, `y` 5). -/
def fB (K : GoK) (diteK : Kername) (pInd : InductiveId) (n1 n2 n3 nh ne : BinderName) : LBTerm :=
  app6 (.const K.gm) (.bvar 1) .box (.bvar 3) .box
    (.lambda n1 (.lambda n2 (.lambda n3 (fStep K diteK pInd nh ne)))) (.bvar 2)

/-- The value of `Nat.modCore.go._f y □` (`fK` declared as `λ y hy fuel below x hfuel. fB`). -/
def fV (K : GoK) (diteK : Kername) (pInd : InductiveId) (f1 f2 f3 f4 n1 n2 n3 nh ne : BinderName)
    (y : Nat) : LBTerm :=
  .lambda f1 (.lambda f2 (.lambda f3 (.lambda f4
    (csubst .box 4 (csubst (numP y) 5 (fB K diteK pInd n1 n2 n3 nh ne))))))

theorem fStep_closed (K : GoK) (diteK : Kername) (pInd : InductiveId) (nh ne : BinderName) :
    closedn 9 (fStep K diteK pInd nh ne) = true := by
  simp [fStep, app5, hsubT, closedn]

theorem fB_closed (K : GoK) (diteK : Kername) (pInd : InductiveId) (n1 n2 n3 nh ne : BinderName) :
    closedn 6 (fB K diteK pInd n1 n2 n3 nh ne) = true := by
  simp [fB, app6, closedn, fStep_closed]

theorem fV_closed (K : GoK) (diteK : Kername) (pInd : InductiveId)
    (f1 f2 f3 f4 n1 n2 n3 nh ne : BinderName) (y : Nat) :
    closedn 0 (fV K diteK pInd f1 f2 f3 f4 n1 n2 n3 nh ne y) = true := by
  simp only [fV, closedn]
  exact closedn_csubst (by simp [closedn]) _ 4 4
    (closedn_csubst (numP_closed y) _ 5 5 (fB_closed K diteK pInd n1 n2 n3 nh ne) (le_refl _))
    (le_refl _)

/-- The invariant of the closures of `Nat.modCore.go`: on every numeral `x` below the fuel `m`,
the closure applied to `x` and `□` computes `x % y`. -/
def ModQ (L : GlobalDeclarations) (y m : Nat) (G : LBTerm) : Prop :=
  ∀ P x t, LBEval defaultFlags L P G → LBEval defaultFlags L t (numP x) → x < m →
    LBEval defaultFlags L (.app (.app P t) .box) (numP (x % y))

/-- **The step of `Nat.modCore.go._f`**: applied to the fuel `m + 1` and the pair of a closure for
`m` and the pairs below it, it gives a closure for `m + 1`. -/
theorem f_step (H : NatCtors L) (K : GoK) {a1 a2 a3 a4 a5 b1 n b2 p sd : BinderName}
    (hgm : lookupConst L K.gm = some ⟨some (goMatchB K a1 a2 a3 a4 a5 b1 n b2)⟩)
    (hdec : lookupConst L K.dec = some ⟨some (projFn (List.cons p List.nil) sd ⟨decInd, 1, 0⟩)⟩)
    (hcd' : ctorIs L decInd 0 1 2 = true) (hb0 : ctorIs L boolInd 0 0 0 = true)
    (hb1 : ctorIs L boolInd 1 0 0 = true)
    (hle : ∀ a b, ev (.app (.app (.const K.le) (numP a)) (numP b)) (decT (decide (a ≤ b))))
    (hsub : ∀ a b n m, ev a (numP n) → ev b (numP m) → ev (hsubT K a b) (numP (n - m)))
    {diteK : Kername} {d0 dc dh dt de : BinderName}
    (hdite : lookupConst L diteK = some ⟨some (diteB d0 dc dh dt de K.dec)⟩)
    {pInd : InductiveId} (hp : ctorIs L pInd 0 2 2 = true)
    {f1 f2 f3 f4 n1 n2 n3 nh ne : BinderName} {y : Nat} (hy : 0 < y)
    (m : Nat) {G W : LBTerm} (hG : ev G G) (hGc : closedn 0 G = true) (hW : ev W W)
    (hWc : closedn 0 W = true) (hQ : ModQ L y m G) :
    ∃ G', ev (.app (.app (fV K diteK pInd f1 f2 f3 f4 n1 n2 n3 nh ne y) (numP (m + 1)))
      (pairT pInd G W)) G' ∧ ev G' G' ∧ closedn 0 G' = true ∧ ModQ L y (m + 1) G' := by
  have hVc : closedn 0 (pairT pInd G W) = true := pairT_closed hGc hWc
  have hV : ev (pairT pInd G W) (pairT pInd G W) := pair_ev hp hG hW
  let Fb := csubst .box 4 (csubst (numP y) 5 (fB K diteK pInd n1 n2 n3 nh ne))
  let G' : LBTerm := .lambda f3 (.lambda f4 (csubst (pairT pInd G W) 2 (csubst (numP (m + 1)) 3 Fb)))
  have hev : ev (.app (.app (fV K diteK pInd f1 f2 f3 f4 n1 n2 n3 nh ne y) (numP (m + 1)))
      (pairT pInd G W)) G' :=
    .beta (.beta (.atom rfl) (numP_ev H (m + 1)) (by simp only [csubst]; exact .atom rfl)) hV
      (by simp only [csubst]; exact .atom rfl)
  have hG'c : closedn 0 G' = true := by
    have := fV_closed K diteK pInd f1 f2 f3 f4 n1 n2 n3 nh ne y
    simp only [fV, closedn] at this
    simp only [G', closedn]
    exact closedn_csubst hVc _ 2 2 (closedn_csubst (numP_closed _) _ 3 3 this (le_refl _)) (le_refl _)
  refine ⟨G', hev, .atom rfl, hG'c, ?_⟩
  intro P x t hP ht hx
  have eV : ∀ a j, csubst a j (pairT pInd G W) = pairT pInd G W := fun a j =>
    Middle.KCheck.csubst_closed0 j hVc
  refine .beta (.beta hP ht (by simp only [csubst]; exact .atom rfl)) (.atom rfl) ?_
  simp [Fb, fB, fStep, app6, app5, hsubT, csubst, csubst_numP, eV]
  obtain ⟨cd, hcd, hn, -⟩ := ctorDecl_of hp
  have hpr : ev (.proj ⟨pInd, 2, 0⟩ (pairT pInd G W)) G :=
    LBEval.proj (args := List.cons .box (List.cons .box (List.cons G (List.cons W List.nil)))) rfl hV
      (by rw [hcd]) (by simp; omega) rfl hG
  refine .beta (goMatch_ev H K hgm (by simp [closedn, numP_closed]) (.atom rfl) x m
    (.beta (.beta (.atom rfl) (numP_ev H m) (by simp only [csubst]; exact .atom rfl)) (.atom rfl)
      (by simp only [csubst]; exact .atom rfl))) hV ?_
  simp [csubst, csubst_numP]
  refine dite_ev hdite hdec hcd' hb0 hb1 (hle y x)
    (by simp [closedn, numP_closed, closedn_mono _ 0 1 hVc (by omega)])
    (by simp [numP_closed]) (fun hb => ?_) (fun hb => ?_)
  · have hyx : y ≤ x := by simpa using hb
    rw [Nat.mod_eq_sub_mod hyx]
    simpa [csubst, csubstL, csubst_numP, eV, hsubT] using
      hQ _ (x - y) _ hpr (hsub _ _ x y (numP_ev H x) (numP_ev H y)) (by omega)
  · have hxy : x < y := by simpa using hb
    rw [Nat.mod_eq_of_lt hxy]
    simpa [csubst_numP] using numP_ev H x

/-- The closure for the fuel `0` (no numeral is below it). -/
theorem f_zero (H : NatCtors L) {K : GoK} {diteK : Kername} {pInd uInd : InductiveId}
    (hu : ctorIs L uInd 0 0 0 = true) {f1 f2 f3 f4 n1 n2 n3 nh ne : BinderName} (y : Nat) :
    ∃ G, ev (.app (.app (fV K diteK pInd f1 f2 f3 f4 n1 n2 n3 nh ne y) (numP 0)) (unitT uInd)) G ∧
      ev G G ∧ closedn 0 G = true ∧ ModQ L y 0 G := by
  let Fb := csubst .box 4 (csubst (numP y) 5 (fB K diteK pInd n1 n2 n3 nh ne))
  have hc := fV_closed K diteK pInd f1 f2 f3 f4 n1 n2 n3 nh ne y
  simp only [fV, closedn] at hc
  refine ⟨.lambda f3 (.lambda f4 (csubst (unitT uInd) 2 (csubst (numP 0) 3 Fb))),
    .beta (.beta (.atom rfl) (numP_ev H 0) (by simp only [csubst]; exact .atom rfl)) (unit_ev hu)
      (by simp only [csubst]; exact .atom rfl), .atom rfl, ?_, fun _ _ _ _ _ hx => absurd hx (by omega)⟩
  simp only [closedn]
  exact closedn_csubst (by simp [unitT, closedn, closednL]) _ 2 2
    (closedn_csubst (numP_closed _) _ 3 3 hc (le_refl _)) (le_refl _)

/-- The body of `Nat.brecOn` under its three binders: `(Nat.brecOn.go □ t F).1`. -/
def brecOnB (pInd : InductiveId) (goBK : Kername) : LBTerm :=
  .proj ⟨pInd, 2, 0⟩ (.app (.app (.app (.const goBK) .box) (.bvar 1)) (.bvar 0))

/-- **The run of `Nat.brecOn □ k F`** for `F` the value of `Nat.modCore.go._f y □`: a closure that
computes `x % y` on every numeral below `k`. -/
theorem brecOn_run (H : NatCtors L) (K : GoK) {a1 a2 a3 a4 a5 b1 n b2 p sd : BinderName}
    (hgm : lookupConst L K.gm = some ⟨some (goMatchB K a1 a2 a3 a4 a5 b1 n b2)⟩)
    (hdec : lookupConst L K.dec = some ⟨some (projFn (List.cons p List.nil) sd ⟨decInd, 1, 0⟩)⟩)
    (hcd : ctorIs L decInd 0 1 2 = true) (hb0 : ctorIs L boolInd 0 0 0 = true)
    (hb1 : ctorIs L boolInd 1 0 0 = true)
    (hle : ∀ a b, ev (.app (.app (.const K.le) (numP a)) (numP b)) (decT (decide (a ≤ b))))
    (hsub : ∀ a b n m, ev a (numP n) → ev b (numP m) → ev (hsubT K a b) (numP (n - m)))
    {diteK : Kername} {d0 dc dh dt de : BinderName}
    (hdite : lookupConst L diteK = some ⟨some (diteB d0 dc dh dt de K.dec)⟩)
    {pInd uInd : InductiveId} (hp : ctorIs L pInd 0 2 2 = true) (hu : ctorIs L uInd 0 0 0 = true)
    {brecOnK goBK : Kername} {bm bt bF gm gt gF nz ns n' ih nr nt nn : BinderName}
    (hB : lookupConst L brecOnK = some ⟨some (.lambda bm (.lambda bt (.lambda bF (brecOnB pInd goBK))))⟩)
    (hGo : lookupConst L goBK = some ⟨some (.lambda gm (.lambda gt (.lambda gF
      (goBB pInd uInd nz ns n' ih nr nt nn))))⟩)
    {f1 f2 f3 f4 n1 n2 n3 nh ne : BinderName} {y : Nat} (hy : 0 < y) {Fa : LBTerm}
    (hFa : ev Fa (fV K diteK pInd f1 f2 f3 f4 n1 n2 n3 nh ne y)) (k : Nat) :
    ∃ G, ev (.app (.app (.app (.const brecOnK) .box) (numP k)) Fa) G ∧ ModQ L y k G := by
  have hFc := fV_closed K diteK pInd f1 f2 f3 f4 n1 n2 n3 nh ne y
  obtain ⟨G, W, hrun, hG, -, -, -, hQ⟩ := goB_run (nz := nz) (ns := ns) (n := n') (ih := ih)
    (nr := nr) (nt := nt) (nn := nn) H hp hu hFc (Q := ModQ L y) (f_zero H hu y)
    (fun m G W hG hGc hW hWc hQ => f_step H K hgm hdec hcd hb0 hb1 hle hsub hdite hp hy m hG hGc hW
      hWc hQ) k
  have hgo : ev (.app (.app (.app (.const goBK) .box) (numP k))
      (fV K diteK pInd f1 f2 f3 f4 n1 n2 n3 nh ne y)) (pairT pInd G W) :=
    .beta (.beta (.beta (.delta hGo rfl (.atom rfl)) (.atom rfl) (by simp only [csubst]; exact .atom rfl))
      (numP_ev H k) (by simp only [csubst]; exact .atom rfl)) (.atom rfl) hrun
  have eF : ∀ a j, csubst a j (fV K diteK pInd f1 f2 f3 f4 n1 n2 n3 nh ne y) =
      fV K diteK pInd f1 f2 f3 f4 n1 n2 n3 nh ne y := fun a j => Middle.KCheck.csubst_closed0 j hFc
  obtain ⟨cd, hcd', hn, -⟩ := ctorDecl_of hp
  refine ⟨G, .beta (.beta (.beta (.delta hB rfl (.atom rfl)) (.atom rfl)
    (by simp only [csubst]; exact .atom rfl)) (numP_ev H k) (by simp only [csubst]; exact .atom rfl))
    hFa ?_, hQ⟩
  simp [brecOnB, csubst, csubst_numP]
  exact LBEval.proj (args := List.cons .box (List.cons .box (List.cons G (List.cons W List.nil)))) rfl
    hgo (by rw [hcd']) (by simp; omega) rfl hG

/-! ## `Nat.modCore.go`, `Nat.modCore`, `Nat.mod` -/

/-- The body of `Nat.modCore.go` under its five binders (`hfuel` 0, `x` 1, `fuel` 2, `hy` 3, `y` 4):
`Nat.brecOn □ fuel (Nat.modCore.go._f y □) x □`. -/
def mgoB (brecOnK fK : Kername) : LBTerm :=
  app5 (.const brecOnK) .box (.bvar 2) (.app (.app (.const fK) (.bvar 4)) .box) (.bvar 1) .box

/-- The declarations of `Nat.modCore.go` and its helpers (the constants, binder names and
inductives of `brecOn_run`). -/
structure MGoDecl (L : GlobalDeclarations) (K : GoK) (diteK goK : Kername) : Prop where
  run : ∃ (a1 a2 a3 a4 a5 b1 n b2 p sd d0 dc dh dt de : BinderName) (pInd uInd : InductiveId)
      (brecOnK goBK fK : Kername)
      (bm bt bF gm gt gF nz ns n' ih nr nt nn e1 e2 f1 f2 f3 f4 n1 n2 n3 nh ne g1 g2 g3 g4 g5 : BinderName),
    lookupConst L K.gm = some ⟨some (goMatchB K a1 a2 a3 a4 a5 b1 n b2)⟩ ∧
    lookupConst L K.dec = some ⟨some (projFn (List.cons p List.nil) sd ⟨decInd, 1, 0⟩)⟩ ∧
    lookupConst L diteK = some ⟨some (diteB d0 dc dh dt de K.dec)⟩ ∧
    ctorIs L pInd 0 2 2 = true ∧ ctorIs L uInd 0 0 0 = true ∧
    lookupConst L brecOnK = some ⟨some (.lambda bm (.lambda bt (.lambda bF (brecOnB pInd goBK))))⟩ ∧
    lookupConst L goBK = some ⟨some (.lambda gm (.lambda gt (.lambda gF
      (goBB pInd uInd nz ns n' ih nr nt nn))))⟩ ∧
    lookupConst L fK = some ⟨some (.lambda e1 (.lambda e2 (.lambda f1 (.lambda f2 (.lambda f3
      (.lambda f4 (fB K diteK pInd n1 n2 n3 nh ne)))))))⟩ ∧
    lookupConst L goK = some ⟨some (.lambda g1 (.lambda g2 (.lambda g3 (.lambda g4 (.lambda g5
      (mgoB brecOnK fK))))))⟩

/-- **The run of the unary `Nat.modCore.go`**: for `0 < y` and `x < fuel`, `go y □ fuel x □`
evaluates to `x % y`. -/
theorem mgo_run (H : NatCtors L) (K : GoK) {diteK goK : Kername} (D : MGoDecl L K diteK goK)
    (hcd : ctorIs L decInd 0 1 2 = true) (hb0 : ctorIs L boolInd 0 0 0 = true)
    (hb1 : ctorIs L boolInd 1 0 0 = true)
    (hle : ∀ a b, ev (.app (.app (.const K.le) (numP a)) (numP b)) (decT (decide (a ≤ b))))
    (hsub : ∀ a b n m, ev a (numP n) → ev b (numP m) → ev (hsubT K a b) (numP (n - m)))
    {y : Nat} (hy : 0 < y) :
    ∀ fuel x t, ev t (numP x) → x < fuel →
      ev (app5 (.const goK) (numP y) .box (numP fuel) t .box) (numP (x % y)) := by
  obtain ⟨a1, a2, a3, a4, a5, b1, n, b2, p, sd, d0, dc, dh, dt, de, pInd, uInd, brecOnK, goBK, fK,
    bm, bt, bF, gm, gt, gF, nz, ns, n', ih, nr, nt, nn, e1, e2, f1, f2, f3, f4, n1, n2, n3, nh, ne,
    g1, g2, g3, g4, g5, hgm, hdec, hdite, hp, hu, hB, hGo, hfK, hgoK⟩ := D.run
  have hFa : ev (.app (.app (.const fK) (numP y)) .box) (fV K diteK pInd f1 f2 f3 f4 n1 n2 n3 nh ne y) :=
    .beta (.beta (.delta hfK rfl (.atom rfl)) (numP_ev H y) (by simp only [csubst]; exact .atom rfl))
      (.atom rfl) (by simp only [csubst, fV]; exact .atom rfl)
  intro fuel x t ht hx
  obtain ⟨G, hG, hQ⟩ := brecOn_run H K hgm hdec hcd hb0 hb1 hle hsub hdite hp hu hB hGo hy hFa fuel
  refine beta5 (.delta hgoK rfl (.atom rfl)) (numP_ev H y) (.atom rfl) (numP_ev H fuel) ht (.atom rfl) ?_
  simp [mgoB, app5, csubst, csubst_numP]
  exact hQ _ x (numP x) hG (numP_ev H x) hx

/-- The body of `Nat.modCore` under its two binders:
`dite □ □ (Nat.decLt 0 y) (λ hy. Nat.modCore.go y □ (x + 1) x □) (λ _. x)`. -/
def modCoreB (K : GoK) (diteK ltK goK : Kername) (nhy n0 : BinderName) : LBTerm :=
  app5 (.const diteK) .box .box (.app (.app (.const ltK) (litT K 0)) (.bvar 0))
    (.lambda nhy (app5 (.const goK) (.bvar 1) .box (.app succC (.bvar 2)) (.bvar 2) .box))
    (.lambda n0 (.bvar 2))

/-- **The run of the unary `Nat.modCore`**: its body on the numerals of `x` and `y` evaluates to
`x % y`. -/
theorem modCore_run (H : NatCtors L) (K : GoK) {diteK goK : Kername} (D : MGoDecl L K diteK goK)
    (hcd : ctorIs L decInd 0 1 2 = true) (hb0 : ctorIs L boolInd 0 0 0 = true)
    (hb1 : ctorIs L boolInd 1 0 0 = true)
    (hle : ∀ a b, ev (.app (.app (.const K.le) (numP a)) (numP b)) (decT (decide (a ≤ b))))
    (hlit : ∀ n, ev (litT K n) (numP n))
    (hsub : ∀ a b n m, ev a (numP n) → ev b (numP m) → ev (hsubT K a b) (numP (n - m)))
    {d0 dc dh dt de : BinderName}
    (hdite : lookupConst L diteK = some ⟨some (diteB d0 dc dh dt de K.dec)⟩)
    {p sd : BinderName}
    (hdec : lookupConst L K.dec = some ⟨some (projFn (List.cons p List.nil) sd ⟨decInd, 1, 0⟩)⟩)
    {ltK : Kername}
    (hlt : ∀ t a b, ev t (numP a) → ev (.app (.app (.const ltK) t) (numP b)) (decT (decide (a < b))))
    {mhy m0 : BinderName} (x y : Nat) :
    ev (csubst (numP y) 0 (csubst (numP x) 1 (modCoreB K diteK ltK goK mhy m0))) (numP (x % y)) := by
  have hl00 : closedn 0 (litT K 0) = true := by simp [litT, closedn, numP_closed]
  have e0 : ∀ u j, csubst u j (litT K 0) = litT K 0 := fun u j =>
    csubst_closedn u _ 0 j hl00 (Nat.zero_le _)
  simp [modCoreB, app5, csubst, csubstL, csubst_numP, e0]
  refine dite_ev hdite hdec hcd hb0 hb1 (hlt _ 0 y (hlit 0)) ?_ (by simp [numP_closed])
    (fun hb => ?_) (fun hb => ?_)
  · simp [closedn, closednL, numP_closed]
  · have hy : 0 < y := by simpa using hb
    simp only [csubst, csubst_numP]
    exact mgo_run H K D hcd hb0 hb1 hle hsub hy (x + 1) x (numP x) (numP_ev H x) (by omega)
  · have hy : y = 0 := by simpa using hb
    subst hy
    rw [Nat.mod_zero, csubst_numP]
    exact numP_ev H x

/-- The matcher of `Nat.mod` on `x`: `λ motive x y h₁ h₂. case x [h₁ y; n. h₂ (n + 1) n □ y]`. -/
def modMatchB (m1 m2 m3 m4 m5 nn : BinderName) : LBTerm :=
  .lambda m1 (.lambda m2 (.lambda m3 (.lambda m4 (.lambda m5
    (.case (natIndP, 0) (.bvar 3) (List.cons (List.nil, .app (.bvar 1) (.bvar 2))
      (List.cons (List.cons nn List.nil, app4 (.bvar 1) (.app succC (.bvar 0)) (.bvar 0) .box (.bvar 3))
        List.nil)))))))

/-- `ite := λ _ c h t e. dite □ □ h (λ _. t) (λ _. e)`. -/
def iteB (diteK : Kername) (i0 i1 i2 i3 i4 nt ne : BinderName) : LBTerm :=
  .lambda i0 (.lambda i1 (.lambda i2 (.lambda i3 (.lambda i4
    (app5 (.const diteK) .box .box (.bvar 2) (.lambda nt (.bvar 2)) (.lambda ne (.bvar 1)))))))

/-- The body of `Nat.mod` under its two binders:
`Nat.mod.match_1 □ x y (λ _. 0) (λ a n h y. ite □ □ (Nat.decLe y a) (Nat.modCore a y) a)`. -/
def modB (K : GoK) (mmK iteK modCoreK : Kername) (nu na nn nh ny : BinderName) : LBTerm :=
  app5 (.const mmK) .box (.bvar 1) (.bvar 0) (.lambda nu (litT K 0))
    (.lambda na (.lambda nn (.lambda nh (.lambda ny
      (app5 (.const iteK) .box .box (.app (.app (.const K.le) (.bvar 0)) (.bvar 3))
        (.app (.app (.const modCoreK) (.bvar 3)) (.bvar 0)) (.bvar 3))))))

/-- **The run of the unary `Nat.mod`**: its body on the numerals of `x` and `y` evaluates to
`x % y`. -/
theorem mod_runU (H : NatCtors L) (K : GoK) {diteK goK : Kername} (D : MGoDecl L K diteK goK)
    (hcd : ctorIs L decInd 0 1 2 = true) (hb0 : ctorIs L boolInd 0 0 0 = true)
    (hb1 : ctorIs L boolInd 1 0 0 = true)
    (hle : ∀ a b, ev (.app (.app (.const K.le) (numP a)) (numP b)) (decT (decide (a ≤ b))))
    (hlit : ∀ n, ev (litT K n) (numP n))
    (hsub : ∀ a b n m, ev a (numP n) → ev b (numP m) → ev (hsubT K a b) (numP (n - m)))
    {d0 dc dh dt de : BinderName}
    (hdite : lookupConst L diteK = some ⟨some (diteB d0 dc dh dt de K.dec)⟩)
    {p sd : BinderName}
    (hdec : lookupConst L K.dec = some ⟨some (projFn (List.cons p List.nil) sd ⟨decInd, 1, 0⟩)⟩)
    {ltK : Kername}
    (hlt : ∀ t a b, ev t (numP a) → ev (.app (.app (.const ltK) t) (numP b)) (decT (decide (a < b))))
    {modCoreK : Kername} {c1 c2 mhy m0 : BinderName}
    (hmc : lookupConst L modCoreK = some ⟨some (.lambda c1 (.lambda c2 (modCoreB K diteK ltK goK mhy m0)))⟩)
    {mmK : Kername} {m1 m2 m3 m4 m5 nn' : BinderName}
    (hmm : lookupConst L mmK = some ⟨some (modMatchB m1 m2 m3 m4 m5 nn')⟩)
    {iteK : Kername} {i0 i1 i2 i3 i4 it ie : BinderName}
    (hite : lookupConst L iteK = some ⟨some (iteB diteK i0 i1 i2 i3 i4 it ie)⟩)
    {nu na nn nh ny : BinderName} (x y : Nat) :
    ev (csubst (numP y) 0 (csubst (numP x) 1 (modB K mmK iteK modCoreK nu na nn nh ny))) (numP (x % y)) := by
  have hl00 : closedn 0 (litT K 0) = true := by simp [litT, closedn, numP_closed]
  have e0 : ∀ u j, csubst u j (litT K 0) = litT K 0 := fun u j =>
    csubst_closedn u _ 0 j hl00 (Nat.zero_le _)
  simp [modB, app5, csubst, csubst_numP, e0]
  refine beta5 (.delta hmm rfl (.atom rfl)) (.atom rfl) (numP_ev H x) (numP_ev H y) (.atom rfl)
    (.atom rfl) ?_
  simp [app4, csubst, csubstB, csubstL, csubst_numP, e0]
  refine caseNat_ev H (fun hx => ?_) (fun m hm => ?_)
  · subst hx
    refine .beta (.atom rfl) (numP_ev H y) ?_
    rw [e0, Nat.zero_mod]
    exact hlit 0
  · subst hm
    simp [csubst, csubst_numP]
    have hmcE : ev (.app (.app (.const modCoreK) (numP (m + 1))) (numP y)) (numP ((m + 1) % y)) :=
      .beta (.beta (.delta hmc rfl (.atom rfl)) (numP_ev H (m + 1)) (by simp only [csubst]; exact .atom rfl))
        (numP_ev H y) (modCore_run H K D hcd hb0 hb1 hle hlit hsub hdite hdec hlt (m + 1) y)
    have hcd0 : ∀ b, closedn 0 (decT b) = true := fun b => by cases b <;> rfl
    have ed : ∀ b u j, csubst u j (decT b) = decT b := fun b u j =>
      csubst_closedn u _ 0 j (hcd0 b) (Nat.zero_le _)
    refine .beta (.beta (.beta (.beta (.atom rfl) (numP_ev H (m + 1))
      (by simp only [csubst]; exact .atom rfl)) (numP_ev H m) (by simp only [csubst]; exact .atom rfl))
      (.atom rfl) (by simp only [csubst]; exact .atom rfl)) (numP_ev H y) ?_
    simp [csubst, csubst_numP]
    refine beta5 (.delta hite rfl (.atom rfl)) (.atom rfl) (.atom rfl) (hle y (m + 1)) hmcE
      (numP_ev H (m + 1)) ?_
    simp [app5, csubst, csubst_numP, ed]
    refine dite_ev hdite hdec hcd hb0 hb1 (hle y (m + 1)).idem (numP_closed _ 1) (numP_closed _ 1)
      (fun _ => ?_) (fun hb => ?_)
    · rw [csubst_numP]
      exact numP_ev H _
    · have hlt' : m + 1 < y := by simpa using hb
      rw [csubst_numP, Nat.mod_eq_of_lt hlt']
      exact numP_ev H _

end Middle.Feat.Int.NatRunMod
