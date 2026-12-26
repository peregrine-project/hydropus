import Asm.Nat.Model

/-!
# The λ□ term of `Nat.rec` on machine integers

Under `nat := .machine` the eraser leaves `Nat.rec` a constant (`Erasure.recStaysConstant`). This
file defines the λ□ fixpoint `recT` that implements it: it tests its argument `n` with `Nat.beq n 0`,
returns `z` if the test holds, and otherwise applies `s` to `Nat.sub n 1` and to the recursive call.
`NatEnv ρ` states what a proof about `recT` needs of the λ□ environment: `Nat.add`, `Nat.sub` and
`Nat.beq` are declared as axioms and `Bool` as the eraser registers it. The file contains
definitions only.
-/

open Lean EraseProof LcnfProof.Sim
open ZFSet NaturalModel.SetModel NaturalModel.Asm
open NaturalModel.SetModel.Real (RParams)

namespace AsmNat

/-! ## Evaluation lemmas -/

section Eval

variable {R : Realizer} {fl : WcbvFlags} {lenv : GlobalDeclarations}

/-- Replace the evaluated function and argument of an application by their evaluations. -/
theorem LBEvalD.app_vals {f a wf wa r : LBTerm} (hf : LBEvalD R fl lenv f wf)
    (ha : LBEvalD R fl lenv a wa) (hwf : LBEvalD R fl lenv wf wf) (hwa : LBEvalD R fl lenv wa wa)
    (h : LBEvalD R fl lenv (.app wf wa) r) : LBEvalD R fl lenv (.app f a) r := by
  have df : ∀ {x}, LBEvalD R fl lenv wf x → x = wf := fun hx => hx.deterministic hwf
  have da : ∀ {x}, LBEvalD R fl lenv wa x → x = wa := fun hx => hx.deterministic hwa
  cases h with
  | box h1 h2 => cases df h1; cases da h2; exact .box hf ha
  | beta h1 h2 h3 => cases df h1; cases da h2; exact .beta hf ha h3
  | fix g h1 h2 hc h3 =>
    cases df h1; cases da h2; exact .fix g hf ha hc h3
  | fixValue g h1 h2 hc hlt =>
    cases df h1; cases da h2; exact .fixValue g hf ha hc hlt
  | fix' g h1 hc h2 h3 => cases df h1; cases da h2; exact .fix' g hf hc ha h3
  | construct g hl h1 hlt h2 =>
    cases df h1; cases da h2; exact .construct g hl hf hlt ha
  | appCong h1 hc h2 => cases df h1; cases da h2; exact .appCong hf hc ha
  | axPartial h1 hl hR hlt h2 =>
    cases df h1; cases da h2; exact .axPartial hf hl hR hlt ha
  | axFull h1 hl hR heq h2 hg =>
    cases df h1; cases da h2; exact .axFull hf hl hR heq ha hg
  | atom h => simp [lbAtom] at h

/-- Replace the evaluated argument of an application by its evaluation. -/
theorem LBEvalD.app_arg {f a wa r : LBTerm} (ha : LBEvalD R fl lenv a wa)
    (hwa : LBEvalD R fl lenv wa wa) (h : LBEvalD R fl lenv (.app f wa) r) :
    LBEvalD R fl lenv (.app f a) r := by
  have da : ∀ {x}, LBEvalD R fl lenv wa x → x = wa := fun hx => hx.deterministic hwa
  cases h with
  | box h1 h2 => cases da h2; exact .box h1 ha
  | beta h1 h2 h3 => cases da h2; exact .beta h1 ha h3
  | fix g h1 h2 hc h3 => cases da h2; exact .fix g h1 ha hc h3
  | fixValue g h1 h2 hc hlt => cases da h2; exact .fixValue g h1 ha hc hlt
  | fix' g h1 hc h2 h3 => cases da h2; exact .fix' g h1 hc ha h3
  | construct g hl h1 hlt h2 => cases da h2; exact .construct g hl h1 hlt ha
  | appCong h1 hc h2 => cases da h2; exact .appCong h1 hc ha
  | axPartial h1 hl hR hlt h2 => cases da h2; exact .axPartial h1 hl hR hlt ha
  | axFull h1 hl hR heq h2 hg => cases da h2; exact .axFull h1 hl hR heq ha hg
  | atom h => simp [lbAtom] at h

/-- A realised axiom of arity two applied to two arguments. -/
theorem LBEvalD.ax2 {c : Kername} {g : List LBTerm → Option LBTerm} {a b va vb r : LBTerm}
    (hl : lookupConst lenv c = some ⟨none⟩) (hR : R c = some (2, g))
    (ha : LBEvalD R fl lenv a va) (hb : LBEvalD R fl lenv b vb) (hg : g [va, vb] = some r) :
    LBEvalD R fl lenv (.app (.app (LBTerm.const c) a) b) r := by
  have hc : LBEvalD R fl lenv (LBTerm.const c) (mkApps (LBTerm.const c) List.nil) := .axConst hl hR (by omega)
  have hp : LBEvalD R fl lenv (.app (LBTerm.const c) a) (mkApps (LBTerm.const c) (va :: List.nil)) :=
    .axPartial (vs := List.nil) hc hl hR (by simp) ha
  exact .axFull (vs := va :: List.nil) hp hl hR rfl hb hg

/-- `case` on a `Bool` value. -/
theorem LBEvalD.caseBool (hb : fl.with_constructor_as_block = false) {d : LBTerm} {b : Bool}
    {cdecl : ConstructorBody} (hd : LBEvalD R fl lenv d (boolT b))
    (hc : ctorIsPropParsDecl lenv boolInd (if b then 1 else 0) = some (false, 0, cdecl))
    (hn : cdecl.nargs = 0) {brs : List (List BinderName × LBTerm)} {body r : LBTerm}
    (hbr : brs[if b then 1 else 0]? = some ([], body)) (hr : LBEvalD R fl lenv body r) :
    LBEvalD R fl lenv (.case (boolInd, 0) d brs) r :=
  .iota (args := []) hb hd hc hbr (by simp [hn]) rfl hr

end Eval

/-! ## The environment of the block -/

/-- The kername of `Nat.<s>`, as `toKername` gives it. -/
abbrev kNat (n : Name) : Kername := toKername n

/-- `c a b` for an axiom `c`. -/
def app2 (c : Name) (a b : LBTerm) : LBTerm := .app (.app (.const (kNat c)) a) b

/-- What the block needs of the program: flags without constructor blocks and with guarded
fixpoints (`defaultFlags`); `Nat.add`, `Nat.sub`, `Nat.beq` declared as axioms; `Bool` declared as
the eraser registers it (two constructors without fields, no parameter). -/
structure NatEnv (ρ : RParams) : Prop where
  block : ρ.fl.with_constructor_as_block = false
  guarded : ρ.fl.with_guarded_fix = true
  add : IsAx ρ.lenv ``Nat.add
  sub : IsAx ρ.lenv ``Nat.sub
  beq : IsAx ρ.lenv ``Nat.beq
  bool : ∀ b : Bool, ∃ cdecl, ctorIsPropParsDecl ρ.lenv boolInd (if b then 1 else 0) =
    some (false, 0, cdecl) ∧ cdecl.nargs = 0

variable {ρ : RParams} (H : NatEnv ρ)
include H

theorem NatEnv.ev_beq0 (n : Nat) {d : LBTerm} (hd : EvR ρ RNat d (enc n)) :
    EvR ρ RNat (app2 ``Nat.beq d (primN 0)) (boolT (n == 0)) := by
  have h0 : primN 0 = enc 0 := (enc_small (by decide)).symm
  rw [h0]
  exact LBEvalD.ax2 H.beq RNat_beq hd (enc_evalD 0) (opBeq_enc n 0)

theorem NatEnv.ev_sub1 (n : Nat) {d : LBTerm} (hd : EvR ρ RNat d (enc n)) :
    EvR ρ RNat (app2 ``Nat.sub d (primN 1)) (enc (n - 1)) := by
  have h1 : primN 1 = enc 1 := (enc_small (by decide)).symm
  rw [h1]
  exact LBEvalD.ax2 H.sub RNat_sub hd (enc_evalD 1) (opSub_enc n 1)

theorem NatEnv.ev_add1 (n : Nat) {d : LBTerm} (hd : EvR ρ RNat d (enc n)) :
    EvR ρ RNat (app2 ``Nat.add d (primN 1)) (enc (n + 1)) := by
  have h1 : primN 1 = enc 1 := (enc_small (by decide)).symm
  rw [h1]
  exact LBEvalD.ax2 H.add RNat_add hd (enc_evalD 1) (opAdd_enc n 1)

theorem NatEnv.case_bool {d : LBTerm} {b : Bool} (hd : EvR ρ RNat d (boolT b))
    {brs : List (List BinderName × LBTerm)} {body r : LBTerm}
    (hbr : brs[if b then 1 else 0]? = some ([], body)) (hr : EvR ρ RNat body r) :
    EvR ρ RNat (.case (boolInd, 0) d brs) r := by
  obtain ⟨cdecl, hc, hn⟩ := H.bool b
  exact LBEvalD.caseBool H.block hd hc hn hbr hr

omit H in
/-- `CompR` from one evaluation to a final closed realiser (by determinism). -/
theorem compR_of {ℓ : Nat} {c : AU.{u} ℓ} {x : AEl c} {t w : LBTerm} (ht : EvR ρ RNat t w)
    (hw : EvR ρ RNat w w) (hcl : closedn 0 w = true) (hr : c.rel x w) : CompR ρ RNat c x t := by
  refine ⟨⟨w, ht⟩, fun w' hw' => ?_⟩
  cases LBEvalD.deterministic hw' ht
  exact ⟨⟨hw, fun v hv => LBEvalD.deterministic hv hw⟩, hcl, hr⟩

omit H in
/-- The value of a `CompR`. -/
theorem CompR.get {ℓ : Nat} {c : AU.{u} ℓ} {x : AEl c} {t : LBTerm} (h : CompR ρ RNat c x t) :
    ∃ w, EvR ρ RNat t w ∧ EvR ρ RNat w w ∧ closedn 0 w = true ∧ c.rel x w := by
  obtain ⟨⟨w, hw⟩, hall⟩ := h
  obtain ⟨hf, hc, hr⟩ := hall w hw
  exact ⟨w, hw, hf.1, hc, hr⟩

/-! ## Constructors -/

omit H in
/-- `Nat.zero` erases to `primN 0`, which realises `0`. -/
theorem zero_realises : CompR ρ RNat anat.{u} (natEl 0) (primN 0) := by
  have h0 : primN 0 = enc 0 := (enc_small (by decide)).symm
  rw [h0]
  exact compR_of (enc_evalD 0) (enc_evalD 0) (enc_closed0 0) ((anat_rel 0 _).mpr rfl)

/-- `Nat.succ e` erases to `Nat.add e 1`: strict in `e`, and realising `n + 1` when `e`
evaluates to a realiser of `n`. -/
theorem succT_eval {e : LBTerm} {n : Nat} (he : EvR ρ RNat e (enc n)) :
    CompR ρ RNat anat.{u} (natEl (n + 1)) (app2 ``Nat.add e (primN 1)) :=
  compR_of (H.ev_add1 n he) (enc_evalD _) (enc_closed0 _) ((anat_rel _ _).mpr rfl)

/-- `Nat.succ` as a function: `λn. Nat.add n 1`. -/
def succV : LBTerm := .lambda (.named "n") (app2 ``Nat.add (.bvar 0) (primN 1))

/-- The successor function as an element of the `Π`-code. -/
noncomputable def succEl : AEl (apiR.{u} ρ RNat anat fun _ => anat) :=
  (spiEquiv anat.car fun _ => anat.car).symm fun x => natEl (snatEquiv x + 1)

/-- **`Nat.succ` is realised** by `succV` at `anat → anat` in `asmModelR ρ RNat`. -/
theorem succV_realises : (apiR.{u} ρ RNat anat fun _ => anat).rel (succEl (ρ := ρ)) succV := by
  have hfin : EvR ρ RNat succV succV := .atom (by simp [succV, lbAtom])
  refine ⟨⟨hfin, fun w hw => LBEvalD.deterministic hw hfin⟩, ?_, fun x vx _ _ hx => ?_⟩
  · simp [succV, app2, closedn, primN]
  · cases hx
    rw [succEl, Equiv.apply_symm_apply]
    have hb : EvR ρ RNat (.app succV (enc (snatEquiv x))) (enc (snatEquiv x + 1)) := by
      refine .beta (.atom (by simp [succV, lbAtom])) (enc_evalD _) ?_
      have : csubst (enc (snatEquiv x)) 0 (app2 ``Nat.add (.bvar 0) (primN 1)) =
          app2 ``Nat.add (enc (snatEquiv x)) (primN 1) := by
        simp [app2, csubst, primN]
      rw [this]
      exact H.ev_add1 _ (enc_evalD _)
    exact compR_of hb (enc_evalD _) (enc_closed0 _) ((anat_rel _ _).mpr rfl)

/-! ## `casesOn` -/

/-- The eraser's `Nat.casesOn d z g` under `nat := .machine` (`Erasure.visitCases`):
`let n := d in case Bool (Nat.beq n 0) [g (Nat.sub n 1), z]`, with the erased arms `zt`, `gt`
closed. -/
def casesT (d zt gt : LBTerm) : LBTerm :=
  .letIn (.named "n") d (.case (boolInd, 0) (app2 ``Nat.beq (.bvar 0) (primN 0))
    ([([], .app gt (app2 ``Nat.sub (.bvar 0) (primN 1))), ([], zt)]))

omit H in
theorem csubst_of_closed {t : LBTerm} (ht : closedn 0 t = true) (x : LBTerm) (k : Nat) :
    csubst x k t = t := TargetSubst.csubst_closedn x t 0 k ht (Nat.zero_le k)

/-- **`Nat.casesOn` is realised** by the eraser's term, at every dependent motive: if `d`
evaluates to `enc n`, the zero arm realises `z` and the successor arm applied to `enc m`
realises `g m`, then `casesT d zt gt` realises `Nat.casesOn n z g`. -/
theorem casesT_realises {ℓ : Nat} {C : Nat → AU.{u} ℓ} {z : AEl (C 0)}
    {g : (m : Nat) → AEl (C (m + 1))} {d zt gt : LBTerm} (hzc : closedn 0 zt = true)
    (hgc : closedn 0 gt = true) {n : Nat} (hd : EvR ρ RNat d (enc n))
    (hz : CompR ρ RNat (C 0) z zt) (hg : ∀ m, CompR ρ RNat (C (m + 1)) (g m) (.app gt (enc m))) :
    CompR ρ RNat (C n) (Nat.casesOn (motive := fun n => AEl (C n)) n z g) (casesT d zt gt) := by
  have hsub : csubst (enc n) 0 (.case (boolInd, 0) (app2 ``Nat.beq (.bvar 0) (primN 0))
      ([([], .app gt (app2 ``Nat.sub (.bvar 0) (primN 1))), ([], zt)])) =
      .case (boolInd, 0) (app2 ``Nat.beq (enc n) (primN 0))
        ([([], .app gt (app2 ``Nat.sub (enc n) (primN 1))), ([], zt)]) := by
    simp [csubst, csubstB, app2, primN, csubst_of_closed hzc, csubst_of_closed hgc]
  cases n with
  | zero =>
    obtain ⟨w, hw, hww, hcl, hr⟩ := hz.get
    refine compR_of (.zeta hd ?_) hww hcl hr
    rw [hsub]
    exact H.case_bool (b := true) (H.ev_beq0 0 (enc_evalD 0)) rfl hw
  | succ m =>
    obtain ⟨w, hw, hww, hcl, hr⟩ := (hg m).get
    refine compR_of (.zeta hd ?_) hww hcl hr
    rw [hsub]
    refine H.case_bool (b := false) (H.ev_beq0 (m + 1) (enc_evalD _)) rfl ?_
    exact LBEvalD.app_arg (H.ev_sub1 (m + 1) (enc_evalD _)) (enc_evalD _) hw

/-! ## `Nat.rec` -/

/-- The body of the recursor's fixpoint, under the binders `rec, motive, z, s, n` (`n` is
`bvar 0`): `case Bool (Nat.beq n 0) [let p := Nat.sub n 1 in s p (rec motive z s p), z]`. -/
def recInner : LBTerm :=
  .case (boolInd, 0) (app2 ``Nat.beq (.bvar 0) (primN 0))
    ([([], .letIn (.named "p") (app2 ``Nat.sub (.bvar 0) (primN 1))
        (.app (.app (.bvar 2) (.bvar 0))
          (mkApps (.bvar 5) ([.bvar 4, .bvar 3, .bvar 2, .bvar 0])))),
     ([], .bvar 2)])

/-- `λ motive z s n. recInner`. -/
def recBody : LBTerm :=
  .lambda (.named "motive") (.lambda (.named "z") (.lambda (.named "s")
    (.lambda (.named "n") recInner)))

/-- **The recursor of the block**: a guarded fixpoint on its fourth argument. -/
def recT : LBTerm := .fix ([⟨.named "Nat.rec", recBody, 3⟩]) 0

omit H in
theorem recT_closed : closedn 0 recT = true := by
  simp [recT, recBody, recInner, closedn, closednD, closednB, app2, primN, mkApps]

/-- The instance of the recursor's body at `z`, `s` and the major `nv`. -/
def recInst (zv sv nv : LBTerm) : LBTerm :=
  .case (boolInd, 0) (app2 ``Nat.beq nv (primN 0))
    ([([], .letIn (.named "p") (app2 ``Nat.sub nv (primN 1))
        (.app (.app sv (.bvar 0)) (mkApps recT ([.box, zv, sv, .bvar 0])))),
     ([], zv)])

omit H in
theorem recInner_inst {zv sv : LBTerm} (hzc : closedn 0 zv = true) (hsc : closedn 0 sv = true)
    (n : Nat) :
    csubst (enc n) 0 (csubst sv 1 (csubst zv 2 (csubst .box 3 (csubst recT 4 recInner)))) =
      recInst zv sv (enc n) := by
  simp [recInner, recInst, csubst, csubstB, app2, primN, mkApps, csubst_of_closed hzc,
    csubst_of_closed hsc, csubst_of_closed recT_closed]

/-- The recursor's body after the unfolding of the fixpoint. -/
def recFn : LBTerm :=
  .lambda (.named "motive") (.lambda (.named "z") (.lambda (.named "s")
    (.lambda (.named "n") (csubst recT 4 recInner))))

omit H in
theorem recT_unfold : cunfoldFix ([⟨.named "Nat.rec", recBody, 3⟩]) 0 = some (3, recFn) := rfl

/-- One step of the recursor: the spine `recT □ zv sv (enc n)` evaluates as the instance of the
body. -/
theorem recT_step {zv sv r : LBTerm} (hzv : EvR ρ RNat zv zv) (hsv : EvR ρ RNat sv sv)
    (hzc : closedn 0 zv = true) (hsc : closedn 0 sv = true) (n : Nat)
    (h : EvR ρ RNat (recInst zv sv (enc n)) r) :
    EvR ρ RNat (mkApps recT ([.box, zv, sv, enc n])) r := by
  have h0 : EvR ρ RNat recT (mkApps recT List.nil) := .atom (by simp [recT, lbAtom])
  have h1 : EvR ρ RNat (.app recT .box) (.app (mkApps recT List.nil) .box) :=
    .fixValue (argsv := List.nil) H.guarded h0 (.atom rfl) recT_unfold (by simp)
  have h2 : EvR ρ RNat (.app (.app recT .box) zv) (.app (mkApps recT ([.box])) zv) :=
    .fixValue (argsv := [.box]) H.guarded h1 hzv recT_unfold (by simp)
  have h3 : EvR ρ RNat (.app (.app (.app recT .box) zv) sv) (.app (mkApps recT ([.box, zv])) sv) :=
    .fixValue (argsv := [.box, zv]) H.guarded h2 hsv recT_unfold (by simp)
  refine .fix (argsv := [.box, zv, sv]) H.guarded h3 (enc_evalD n) recT_unfold ?_
  have b1 : EvR ρ RNat (.app recFn .box) (.lambda (.named "z") (.lambda (.named "s")
      (.lambda (.named "n") (csubst .box 3 (csubst recT 4 recInner))))) :=
    .beta (.atom rfl) (.atom rfl) (.atom rfl)
  have b2 : EvR ρ RNat (.app (.app recFn .box) zv) (.lambda (.named "s")
      (.lambda (.named "n") (csubst zv 2 (csubst .box 3 (csubst recT 4 recInner))))) :=
    .beta b1 hzv (.atom rfl)
  have b3 : EvR ρ RNat (.app (.app (.app recFn .box) zv) sv)
      (.lambda (.named "n") (csubst sv 1 (csubst zv 2 (csubst .box 3 (csubst recT 4 recInner))))) :=
    .beta b2 hsv (.atom rfl)
  refine .beta b3 (enc_evalD n) ?_
  rw [recInner_inst hzc hsc n]
  exact h

/-- **`Nat.rec` is realised** by the fixpoint `recT`, at every dependent motive (realised by `□`):
if `zv` realises `z` and `sv` applied to `enc m` and a realiser of `c` evaluates to a realiser of
`s m c`, then `recT □ zv sv (enc n)` realises `Nat.rec z s n`. -/
theorem recT_realises {ℓ : Nat} {C : Nat → AU.{u} ℓ} {z : AEl (C 0)}
    {s : (m : Nat) → AEl (C m) → AEl (C (m + 1))} {zv sv : LBTerm}
    (hzv : EvR ρ RNat zv zv) (hzc : closedn 0 zv = true) (hz : (C 0).rel z zv)
    (hsv : EvR ρ RNat sv sv) (hsc : closedn 0 sv = true)
    (hs : ∀ m c vc, (C m).rel c vc → EvR ρ RNat vc vc → closedn 0 vc = true →
      CompR ρ RNat (C (m + 1)) (s m c) (.app (.app sv (enc m)) vc)) (n : Nat) :
    CompR ρ RNat (C n) (Nat.rec (motive := fun n => AEl (C n)) z s n)
      (mkApps recT ([.box, zv, sv, enc n])) := by
  suffices ∀ n, ∃ w, EvR ρ RNat (mkApps recT ([.box, zv, sv, enc n])) w ∧ EvR ρ RNat w w ∧
      closedn 0 w = true ∧ (C n).rel (Nat.rec (motive := fun n => AEl (C n)) z s n) w by
    obtain ⟨w, h1, h2, h3, h4⟩ := this n
    exact compR_of h1 h2 h3 h4
  intro n
  induction n with
  | zero =>
    refine ⟨zv, recT_step H hzv hsv hzc hsc 0 ?_, hzv, hzc, hz⟩
    exact H.case_bool (b := true) (H.ev_beq0 0 (enc_evalD 0)) rfl hzv
  | succ m ih =>
    obtain ⟨wm, hm, hwm, hcm, hrm⟩ := ih
    obtain ⟨w, hw, hww, hcl, hr⟩ := (hs m _ wm hrm hwm hcm).get
    refine ⟨w, recT_step H hzv hsv hzc hsc (m + 1) ?_, hww, hcl, hr⟩
    refine H.case_bool (b := false) (H.ev_beq0 (m + 1) (enc_evalD _)) rfl ?_
    have hsub := H.ev_sub1 (m + 1) (enc_evalD _)
    rw [Nat.add_sub_cancel] at hsub
    refine .zeta hsub ?_
    have : csubst (enc m) 0 (.app (.app sv (.bvar 0)) (mkApps recT ([.box, zv, sv, .bvar 0]))) =
        .app (.app sv (enc m)) (mkApps recT ([.box, zv, sv, enc m])) := by
      simp [csubst, mkApps, csubst_of_closed hzc, csubst_of_closed hsc,
        csubst_of_closed recT_closed]
    rw [this]
    exact LBEvalD.app_arg hm hwm hw

/-- The program links the constant `Nat.rec` (which the eraser leaves as a constant under
`nat := .machine`) to the fixpoint `recT`. -/
def RecLinked (ρ : RParams) : Prop :=
  lookupConst ρ.lenv (kNat ``Nat.rec) = some ⟨some recT⟩

/-- **The constant `Nat.rec`**, linked to `recT`, realises `Nat.rec` as `recT` does. -/
theorem recConst_realises (hlink : RecLinked ρ) {ℓ : Nat} {C : Nat → AU.{u} ℓ} {z : AEl (C 0)}
    {s : (m : Nat) → AEl (C m) → AEl (C (m + 1))} {zv sv : LBTerm}
    (hzv : EvR ρ RNat zv zv) (hzc : closedn 0 zv = true) (hz : (C 0).rel z zv)
    (hsv : EvR ρ RNat sv sv) (hsc : closedn 0 sv = true)
    (hs : ∀ m c vc, (C m).rel c vc → EvR ρ RNat vc vc → closedn 0 vc = true →
      CompR ρ RNat (C (m + 1)) (s m c) (.app (.app sv (enc m)) vc)) (n : Nat) :
    CompR ρ RNat (C n) (Nat.rec (motive := fun n => AEl (C n)) z s n)
      (mkApps (LBTerm.const (kNat ``Nat.rec)) ([.box, zv, sv, enc n])) := by
  obtain ⟨w, hw, hww, hcl, hr⟩ := (recT_realises H hzv hzc hz hsv hsc hs n).get
  refine compR_of ?_ hww hcl hr
  have hc : EvR ρ RNat (LBTerm.const (kNat ``Nat.rec)) recT :=
    .delta hlink rfl (.atom (by simp [recT, lbAtom]))
  have hT : EvR ρ RNat recT recT := .atom (by simp [recT, lbAtom])
  have h1 : EvR ρ RNat (.app recT .box) (.app recT .box) :=
    .fixValue (argsv := List.nil) H.guarded hT (.atom rfl) recT_unfold (by simp)
  have h2 : EvR ρ RNat (.app (.app recT .box) zv) (.app (.app recT .box) zv) :=
    .fixValue (argsv := [.box]) H.guarded h1 hzv recT_unfold (by simp)
  have h3 : EvR ρ RNat (.app (.app (.app recT .box) zv) sv) (.app (.app (.app recT .box) zv) sv) :=
    .fixValue (argsv := [.box, zv]) H.guarded h2 hsv recT_unfold (by simp)
  have g1 : EvR ρ RNat (.app (LBTerm.const (kNat ``Nat.rec)) .box) (.app recT .box) :=
    LBEvalD.app_vals hc (.atom rfl) hT (.atom rfl) h1
  have g2 := LBEvalD.app_vals g1 hzv h1 hzv h2
  have g3 := LBEvalD.app_vals g2 hsv h2 hsv h3
  exact LBEvalD.app_vals g3 (enc_evalD n) h3 (enc_evalD n) hw

end AsmNat
