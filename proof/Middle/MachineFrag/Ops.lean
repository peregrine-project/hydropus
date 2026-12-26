import Middle.FrontProg.Closed.FOLit
import Middle.FrontProg.Closed.BCheck
import Middle.MachineFrag.FragX
import Middle.InstSpec.Prune
import Middle.InstSpec.Chain
import Middle.LBoxNat.CompositeF
import LcnfProof.PassBN.Check

/-!
# The rule for every argument, per operation

`OpsOK LM LS` (`ElimCheck.lean`): in the environment of the elimination `LS`, the logical
definition of each realised `Array`/`Int` axiom of `LM` computes its realised operation on every
list of evaluated arguments. Here it is split per operation (`OpOK LM LS c`, `opsOK_of_opOK`) and
reduced to canonical arguments (`opOK_of_vals`: the realizer reads only canonical encodings,
`gFO_args`, `toLB_decFV`). It is then proved for every argument list, for every environment in
which the logical definitions have the shape of the erasure of Lean's definitions (checked by
`tEq`, the Boolean equality of terms, against the terms below):

* `Array.toList` (`λ _ self. self.1`): `opOK_toList`;
* `Array.emptyWithCapacity` (`λ _ c. Array.mk □ (List.nil □)`): `opOK_empty`;
* `Array.push` (`λ _ a v. Array.mk □ (List.concat □ (Array.toList □ a) v)`), with `List.concat`
  a fixpoint over `List.concat.match_1`: `opOK_push`, by induction on the list
  (`concat_eval`).

`opsOKB LM LS` decides that every realised axiom of `LM` is one of these three with its shape in
`LS`; `opsOK_of_B` gives `OpsOK LM LS` from it. The terms are those of the eraser at
`nat := .machine` over `viewNoAI` for Lean v4.36.0 (binder names included, as `tEq` compares
them).
-/

open Lean EraseProof AsmNat
open LcnfProof.Sim (Realizer)
open LcnfProof.PassB.N (LBEvalS RNatS encLit? tEq tEq_sound)

namespace Middle.MachineFrag

open Middle.LBoxNat

/-! ## The rule per operation -/

theorem eq_map_of_mapM_decFV : ∀ {ws : List LBTerm} {vs : List FV}, ws.mapM decFV = some vs →
    ws = vs.map FV.toLB
  | List.nil, vs, h => by simp at h; subst h; rfl
  | w :: ws, vs, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨v, hv, vs', hvs, rfl⟩ := h
    rw [List.map_cons, toLB_decFV w hv, ← eq_map_of_mapM_decFV hvs]

/-! ## Shapes -/

/-- The body of the constant `k` in `L` is `b` (decided by `tEq`). -/
def bodyIs (L : GlobalDeclarations) (k : Kername) (b : LBTerm) : Bool :=
  match lookupConst L k with
  | some ⟨some b'⟩ => tEq b' b
  | _ => false

theorem bodyIs_sound {L : GlobalDeclarations} {k : Kername} {b : LBTerm}
    (h : bodyIs L k b = true) : lookupConst L k = some ⟨some b⟩ := by
  unfold bodyIs at h
  split at h
  · rename_i b' hl
    rw [hl, tEq_sound _ _ h]
  · cases h

/-- The constructor `c` of `i` in `L`: not propositional, `p` parameters, `n` fields. -/
def ctorIs (L : GlobalDeclarations) (i : InductiveId) (c p n : Nat) : Bool :=
  match lookupCtor L i c with
  | some (m, o, cd) => !o.propositional && m.npars == p && cd.nargs == n
  | none => false

theorem ctorIs_sound {L : GlobalDeclarations} {i : InductiveId} {c p n : Nat}
    (h : ctorIs L i c p n = true) : ∃ m o cd, lookupCtor L i c = some (m, o, cd) ∧
      o.propositional = false ∧ m.npars = p ∧ cd.nargs = n := by
  unfold ctorIs at h
  split at h
  · rename_i m o cd hl
    simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, beq_iff_eq] at h
    exact ⟨m, o, cd, hl, h.1.1, h.1.2, h.2⟩
  · cases h

theorem ctorIs_pp {L : GlobalDeclarations} {i : InductiveId} {c p n : Nat}
    (h : ctorIs L i c p n = true) : ∃ cd, ctorIsPropParsDecl L i c = some (false, p, cd) ∧
      cd.nargs = n := by
  obtain ⟨m, o, cd, hl, h1, h2, h3⟩ := ctorIs_sound h
  exact ⟨cd, by simp [ctorIsPropParsDecl, hl, h1, h2], h3⟩

/-! ## The terms -/

def tlK : Kername := toKername ``Array.toList
def pushK : Kername := toKername ``Array.push
def emptyK : Kername := toKername ``Array.emptyWithCapacity
def concatK : Kername := toKername ``List.concat
def m1K : Kername := toKername `List.concat.match_1

/-- `List.cons □ h t`. -/
def consT (h t : LBTerm) : LBTerm := .app (.app (.app (.construct listInd 1 List.nil) .box) h) t
/-- `List.nil □`. -/
def nilT : LBTerm := .app (.construct listInd 0 List.nil) .box
/-- `Array.mk □ l`. -/
def arrT (l : LBTerm) : LBTerm := .app (.app (.construct arrInd 0 List.nil) .box) l

theorem listV_nil_toLB : (listV List.nil).toLB = nilT := by rfl
theorem listV_cons_toLB (x : FV) (xs : List FV) :
    (listV (x :: xs)).toLB = consT x.toLB (listV xs).toLB := by rfl
theorem arrV_toLB (xs : List FV) : (arrV xs).toLB = arrT (listV xs).toLB := by rfl

/-- The erasure of `Array.toList`. -/
def tlT : LBTerm :=
  .lambda .anon (.lambda (.named "self")
    (.proj { indType := arrInd, paramCount := 1, fieldIdx := 0 } (.bvar 0)))

/-- The erasure of `Array.emptyWithCapacity`. -/
def emptyT : LBTerm := .lambda .anon (.lambda (.named "c") (arrT nilT))

/-- The erasure of `Array.push`. -/
def pushT : LBTerm :=
  .lambda .anon (.lambda (.named "a") (.lambda (.named "v")
    (arrT (.app (.app (.app (.const concatK) .box) (.app (.app (.const tlK) .box) (.bvar 1)))
      (.bvar 0)))))

/-- The arm `nil` of `List.concat`: `λ b. [b]`. -/
def hnT : LBTerm := .lambda (.named "b") (consT (.bvar 0) nilT)

/-- The arm `cons` of `List.concat` with the recursive call `r`: `λ a as b. a :: r □ as b`. -/
def hcT (r : LBTerm) : LBTerm :=
  .lambda (.named "a") (.lambda (.named "as") (.lambda (.named "b")
    (consT (.bvar 2) (.app (.app (.app r .box) (.bvar 1)) (.bvar 0)))))

/-- The body of `List.concat` with the recursive call `r`. -/
def concatBodyT (r : LBTerm) : LBTerm :=
  .lambda .anon (.lambda (.named "x._@.Init.Prelude.2376136994._hygCtx._hyg.10")
    (.lambda (.named "x._@.Init.Prelude.2376136994._hygCtx._hyg.11")
      (mkApps (.const m1K) (.box :: .box :: .bvar 1 :: .bvar 0 :: hnT :: hcT r :: List.nil))))

/-- The fixpoint block of `List.concat`. -/
def concatDefs : List (@FixDef LBTerm) :=
  { name := .named "List.concat", body := concatBodyT (.bvar 6), principalArgIdx := 0 } :: List.nil

/-- The erasure of `List.concat`. -/
def concatT : LBTerm := .fix concatDefs 0

/-- The erasure of `List.concat.match_1`. -/
def m1T : LBTerm :=
  .lambda .anon (.lambda (.named "motive")
    (.lambda (.named "x._@.Init.Prelude.2376136994._hygCtx.10.Init.Prelude.2376136994._hygCtx._hyg.29")
    (.lambda (.named "x._@.Init.Prelude.2376136994._hygCtx.11.Init.Prelude.2376136994._hygCtx._hyg.32")
    (.lambda (.named "h_1") (.lambda (.named "h_2")
      (.case (listInd, 1) (.bvar 3)
        ((List.nil, .app (.bvar 1) (.bvar 2)) ::
          ((.named "head._@.Init.Prelude.2376136994._hygCtx._hyg.61") ::
              (.named "tail._@.Init.Prelude.2376136994._hygCtx._hyg.62") :: List.nil,
            .app (.app (.app (.bvar 2) (.bvar 1)) (.bvar 0)) (.bvar 4)) :: List.nil)))))))


/-! ## Evaluation steps -/

section Eval

variable {L : GlobalDeclarations}

theorem FV.toLB_closed {sig : Sig} (v : FV) (hv : v.ok sig = true) : closedn 0 v.toLB = true :=
  RVal.closed (FV.toLB_rval v (FV.ok_inI sig v hv)) 0

theorem closed_concatT : closedn 0 concatT = true := rfl
theorem closed_hnT : closedn 0 hnT = true := rfl
theorem closed_hcT : closedn 0 (hcT concatT) = true := rfl

/-- The application of `List.concat.match_1` to its six arguments is its `case`. -/
theorem m1_app (hm1 : lookupConst L m1K = some ⟨some m1T⟩) {lx wv : LBTerm}
    (hlx : LBEvalS RNatS defaultFlags L lx lx) (hwv : LBEvalS RNatS defaultFlags L wv wv)
    (clx : closedn 0 lx = true) (cwv : closedn 0 wv = true) {r : LBTerm}
    (h : LBEvalS RNatS defaultFlags L (.case (listInd, 1) lx
      ((List.nil, .app hnT wv) ::
        ((.named "head._@.Init.Prelude.2376136994._hygCtx._hyg.61") ::
            (.named "tail._@.Init.Prelude.2376136994._hygCtx._hyg.62") :: List.nil,
          .app (.app (.app (hcT concatT) (.bvar 1)) (.bvar 0)) wv) :: List.nil)) r) :
    LBEvalS RNatS defaultFlags L
      (mkApps (.const m1K) (.box :: .box :: lx :: wv :: hnT :: hcT concatT :: List.nil)) r := by
  simp only [mkApps]
  refine .beta (.beta (.beta (.beta (.beta (.beta (.delta hm1 rfl (.atom rfl)) rfl (.atom rfl)
    (.atom rfl)) (by simp [encLit?]) (.atom rfl) (.atom rfl)) (by simp [encLit?]) hlx (.atom rfl))
    (by simp [encLit?]) hwv (.atom rfl)) (by simp [encLit?]) (.atom rfl) (.atom rfl))
    (by simp [encLit?]) (.atom rfl) ?_
  simpa [csubst, csubstB, csubst_of_closed clx, csubst_of_closed cwv,
    csubst_of_closed closed_hnT, csubst_of_closed closed_hcT] using h

/-- The `case` of the matcher, with its two arms. -/
def m1Case (lx wv : LBTerm) : LBTerm :=
  .case (listInd, 1) lx
    ((List.nil, .app hnT wv) ::
      ((.named "head._@.Init.Prelude.2376136994._hygCtx._hyg.61") ::
          (.named "tail._@.Init.Prelude.2376136994._hygCtx._hyg.62") :: List.nil,
        .app (.app (.app (hcT concatT) (.bvar 1)) (.bvar 0)) wv) :: List.nil)

/-- The arm `nil`. -/
theorem m1Case_nil (hl0 : ctorIs L listInd 0 1 0 = true) {wv r : LBTerm}
    (h : LBEvalS RNatS defaultFlags L (.app hnT wv) r) :
    LBEvalS RNatS defaultFlags L (m1Case nilT wv) r := by
  obtain ⟨m, o, cd, hl, -, hp, hn⟩ := ctorIs_sound hl0
  obtain ⟨cd', hpp, hn'⟩ := ctorIs_pp hl0
  have hd : LBEvalS RNatS defaultFlags L nilT
      (mkApps (.construct listInd 0 List.nil) (.box :: List.nil)) :=
    ctorSpine_self hl (.box :: List.nil) (by simp; omega) (fun x hx => by
      simp at hx; subst hx; exact .atom rfl)
  refine .iota rfl hd hpp rfl (by simp [hn']) (by simp) ?_
  simpa [iotaRed, substl] using h

/-- The arm `cons`. -/
theorem m1Case_cons (hl1 : ctorIs L listInd 1 1 2 = true) {xT lx wv r : LBTerm}
    (hx : LBEvalS RNatS defaultFlags L xT xT) (hlx : LBEvalS RNatS defaultFlags L lx lx)
    (cx : closedn 0 xT = true) (clx : closedn 0 lx = true) (cwv : closedn 0 wv = true)
    (h : LBEvalS RNatS defaultFlags L (.app (.app (.app (hcT concatT) xT) lx) wv) r) :
    LBEvalS RNatS defaultFlags L (m1Case (consT xT lx) wv) r := by
  obtain ⟨m, o, cd, hl, -, hp, hn⟩ := ctorIs_sound hl1
  obtain ⟨cd', hpp, hn'⟩ := ctorIs_pp hl1
  have hd : LBEvalS RNatS defaultFlags L (consT xT lx)
      (mkApps (.construct listInd 1 List.nil) (.box :: xT :: lx :: List.nil)) :=
    ctorSpine_self hl (.box :: xT :: lx :: List.nil) (by simp; omega) (fun y hy => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl
      · exact .atom rfl
      · exact hx
      · exact hlx)
  refine .iota rfl hd hpp rfl (by simp [hn']) (by simp) ?_
  simpa [iotaRed, substl, csubst, csubst_of_closed cx, csubst_of_closed clx,
    csubst_of_closed cwv, csubst_of_closed closed_hcT] using h

/-- The arm `nil` applied: `[v]`. -/
theorem hn_app (hl0 : ctorIs L listInd 0 1 0 = true) (hl1 : ctorIs L listInd 1 1 2 = true)
    {wv : LBTerm} (hwv : LBEvalS RNatS defaultFlags L wv wv) :
    LBEvalS RNatS defaultFlags L (.app hnT wv) (consT wv nilT) := by
  obtain ⟨m, o, cd, hl, -, hp, hn⟩ := ctorIs_sound hl1
  obtain ⟨m0, o0, cd0, hl0', -, hp0, hn0⟩ := ctorIs_sound hl0
  refine .beta (.atom rfl) (by simp [encLit?]) hwv ?_
  simp only [consT, nilT, csubst, csubstL, ↓reduceIte]
  have hnil : LBEvalS RNatS defaultFlags L nilT nilT :=
    ctorSpine_self hl0' (.box :: List.nil) (by simp; omega) (fun x hx => by
      simp at hx; subst hx; exact .atom rfl)
  exact ctorSpine_self hl (.box :: wv :: nilT :: List.nil) (by simp; omega) (fun y hy => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl
    · exact .atom rfl
    · exact hwv
    · exact hnil)

/-- A `List.cons` cell whose tail evaluates. -/
theorem cons_eval (hl1 : ctorIs L listInd 1 1 2 = true) {xT t t' : LBTerm}
    (hx : LBEvalS RNatS defaultFlags L xT xT) (ht : LBEvalS RNatS defaultFlags L t t') :
    LBEvalS RNatS defaultFlags L (consT xT t) (consT xT t') := by
  obtain ⟨m, o, cd, hl, -, hp, hn⟩ := ctorIs_sound hl1
  have hf : LBEvalS RNatS defaultFlags L (.app (.app (.construct listInd 1 List.nil) .box) xT)
      (mkApps (.construct listInd 1 List.nil) (.box :: xT :: List.nil)) :=
    ctorSpine_self hl (.box :: xT :: List.nil) (by simp; omega) (fun y hy => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · exact .atom rfl
      · exact hx)
  exact .construct rfl hl hf (by simp; omega) ht

/-- The arm `cons` applied: the head, then the recursive call. -/
theorem hc_app (hl1 : ctorIs L listInd 1 1 2 = true) {xT lx wv t' : LBTerm}
    (hx : LBEvalS RNatS defaultFlags L xT xT) (hlx : LBEvalS RNatS defaultFlags L lx lx)
    (hwv : LBEvalS RNatS defaultFlags L wv wv)
    (cx : closedn 0 xT = true) (clx : closedn 0 lx = true)
    (ih : LBEvalS RNatS defaultFlags L (.app (.app (.app concatT .box) lx) wv) t') :
    LBEvalS RNatS defaultFlags L (.app (.app (.app (hcT concatT) xT) lx) wv) (consT xT t') := by
  refine .beta (.beta (.beta (.atom rfl) (by simp [encLit?]) hx (.atom rfl)) (by simp [encLit?])
    hlx (.atom rfl)) (by simp [encLit?]) hwv ?_
  have e : csubst wv 0 (csubst lx 1 (csubst xT 2
      (consT (.bvar 2) (.app (.app (.app concatT .box) (.bvar 1)) (.bvar 0))))) =
      consT xT (.app (.app (.app concatT .box) lx) wv) := by
    simp [consT, csubst, csubstL, csubst_of_closed cx, csubst_of_closed clx,
      csubst_of_closed closed_concatT]
  show LBEvalS RNatS defaultFlags L (csubst wv 0 (csubst lx 1 (csubst xT 2
      (consT (.bvar 2) (.app (.app (.app concatT .box) (.bvar 1)) (.bvar 0)))))) _
  rw [e]
  exact cons_eval hl1 hx ih

/-- `List.concat □ l v` unfolds to the matcher. -/
theorem concat_app (hm1 : lookupConst L m1K = some ⟨some m1T⟩) {lx wv r : LBTerm}
    (hlx : LBEvalS RNatS defaultFlags L lx lx) (hwv : LBEvalS RNatS defaultFlags L wv wv)
    (clx : closedn 0 lx = true) (cwv : closedn 0 wv = true)
    (h : LBEvalS RNatS defaultFlags L (m1Case lx wv) r) :
    LBEvalS RNatS defaultFlags L (.app (.app (.app concatT .box) lx) wv) r := by
  have hfix : LBEvalS RNatS defaultFlags L (.app concatT .box)
      (.lambda (.named "x._@.Init.Prelude.2376136994._hygCtx._hyg.10")
        (.lambda (.named "x._@.Init.Prelude.2376136994._hygCtx._hyg.11")
          (mkApps (.const m1K) (.box :: .box :: .bvar 1 :: .bvar 0 :: hnT :: hcT concatT ::
            List.nil)))) := by
    refine .fix (argsv := List.nil) rfl (.atom rfl) (.atom rfl) rfl ?_
    exact .beta (.atom rfl) rfl (.atom rfl) (.atom rfl)
  refine .beta (.beta hfix (by simp [encLit?]) hlx (.atom rfl)) (by simp [encLit?]) hwv ?_
  have e : csubst wv 0 (csubst lx 1 (mkApps (.const m1K) (.box :: .box :: .bvar 1 :: .bvar 0 ::
      hnT :: hcT concatT :: List.nil))) =
      mkApps (.const m1K) (.box :: .box :: lx :: wv :: hnT :: hcT concatT :: List.nil) := by
    simp [mkApps, csubst, csubst_of_closed clx, csubst_of_closed closed_hnT,
      csubst_of_closed closed_hcT]
  show LBEvalS RNatS defaultFlags L (csubst wv 0 (csubst lx 1 (mkApps (.const m1K)
    (.box :: .box :: .bvar 1 :: .bvar 0 :: hnT :: hcT concatT :: List.nil)))) _
  rw [e]
  exact m1_app hm1 hlx hwv clx cwv h

/-- **`List.concat` on every list**: `List.concat □ l v` evaluates to the encoding of `l ++ [v]`. -/
theorem concat_eval {sig : Sig} (hg : sigGood sig L = true) (hm1 : lookupConst L m1K = some ⟨some m1T⟩)
    (hl0 : ctorIs L listInd 0 1 0 = true) (hl1 : ctorIs L listInd 1 1 2 = true)
    {v : FV} (hv : v.ok sig = true) :
    ∀ (xs : List FV), (listV xs).ok sig = true →
      LBEvalS RNatS defaultFlags L (.app (.app (.app concatT .box) (listV xs).toLB) v.toLB)
        (listV (xs ++ v :: List.nil)).toLB := by
  have hwv := FV.toLB_self (R := RNatS) hg v hv
  have cwv := FV.toLB_closed v hv
  intro xs
  induction xs with
  | nil =>
    intro hok
    refine concat_app hm1 (FV.toLB_self hg _ hok) hwv (FV.toLB_closed _ hok) cwv ?_
    exact m1Case_nil hl0 (hn_app hl0 hl1 hwv)
  | cons x xs ih =>
    intro hok
    have hx : x.ok sig = true ∧ (listV xs).ok sig = true := by
      simp only [listV, FV.ok, FV.oks, Bool.and_eq_true] at hok
      exact ⟨hok.2.2.1, hok.2.2.2.1⟩
    refine concat_app hm1 (FV.toLB_self hg _ hok) hwv (FV.toLB_closed _ hok) cwv ?_
    rw [listV_cons_toLB]
    refine m1Case_cons hl1 (FV.toLB_self hg x hx.1) (FV.toLB_self hg _ hx.2)
      (FV.toLB_closed x hx.1) (FV.toLB_closed _ hx.2) cwv ?_
    rw [List.cons_append, listV_cons_toLB]
    exact hc_app hl1 (FV.toLB_self hg x hx.1) (FV.toLB_self hg _ hx.2) hwv
      (FV.toLB_closed x hx.1) (FV.toLB_closed _ hx.2) (ih hx.2)

theorem eval_det_self {t x : LBTerm} (hs : LBEvalS RNatS defaultFlags L t t)
    (h : LBEvalS RNatS defaultFlags L t x) : x = t :=
  AsmNat.LBEvalD.deterministic h.toD hs.toD

theorem arr_eval (harr : ctorIs L arrInd 0 1 1 = true) {t t' : LBTerm}
    (ht : LBEvalS RNatS defaultFlags L t t') :
    LBEvalS RNatS defaultFlags L (arrT t) (arrT t') := by
  obtain ⟨m, o, cd, hl, -, hp, hn⟩ := ctorIs_sound harr
  have hf : LBEvalS RNatS defaultFlags L (.app (.construct arrInd 0 List.nil) .box)
      (mkApps (.construct arrInd 0 List.nil) (.box :: List.nil)) :=
    ctorSpine_self hl (.box :: List.nil) (by simp; omega) (fun y hy => by
      simp at hy; subst hy; exact .atom rfl)
  exact .construct rfl hl hf (by simp; omega) ht

/-- `Array.toList □ (Array.mk □ l)` is `l`. -/
theorem tl_eval (htl : lookupConst L tlK = some ⟨some tlT⟩) (harr : ctorIs L arrInd 0 1 1 = true)
    {w0 l : LBTerm} (hw0 : LBEvalS RNatS defaultFlags L w0 w0)
    (hl : LBEvalS RNatS defaultFlags L l l) :
    LBEvalS RNatS defaultFlags L (.app (.app (.const tlK) w0) (arrT l)) l := by
  obtain ⟨cd, hpp, hn⟩ := ctorIs_pp harr
  have ha : LBEvalS RNatS defaultFlags L (arrT l) (arrT l) := arr_eval harr hl
  refine .beta (.beta (.delta htl rfl (.atom rfl)) rfl hw0 (.atom rfl)) (by simp [encLit?]) ha ?_
  show LBEvalS RNatS defaultFlags L (.proj { indType := arrInd, paramCount := 1, fieldIdx := 0 }
    (arrT l)) l
  have ha' : LBEvalS RNatS defaultFlags L (arrT l)
      (mkApps (.construct arrInd 0 List.nil) (.box :: l :: List.nil)) := ha
  exact .proj rfl ha' hpp (by simp [hn]) rfl hl

end Eval

/-! ## The operations -/

theorem asList_listV (xs : List FV) : ∀ {l : FV}, asList l = some xs → listV xs = l := by
  induction xs with
  | nil =>
    intro l h
    unfold asList at h
    split at h
    · split at h
      · rename_i i hi
        rw [indEq_eq hi]
        rfl
      · cases h
    · split at h
      · simp at h
      · cases h
    · cases h
  | cons y ys ih =>
    intro l h
    unfold asList at h
    split at h
    · split at h
      · cases h
      · cases h
    · split at h
      · rename_i i x xs' hi
        simp only [Option.map_eq_some_iff, List.cons.injEq] at h
        obtain ⟨zs, hzs, rfl, rfl⟩ := h
        rw [indEq_eq hi, listV, ih hzs]
      · cases h
    · cases h

theorem asArr_arrV {v : FV} {xs : List FV} (h : asArr v = some xs) :
    ∃ l, v = .ctor arrInd 0 (.box :: l :: List.nil) ∧ listV xs = l := by
  unfold asArr at h
  split at h
  · split at h
    · rename_i i l hi
      exact ⟨l, by rw [indEq_eq hi], asList_listV xs h⟩
    · cases h
  · cases h

section Ops

variable {LM LS : GlobalDeclarations}

/-! ## The decision -/

/-- The shape of one realised operation in `LS`. -/
def opShapeB (LS : GlobalDeclarations) (c : Kername) : Bool :=
  (c == tlK && bodyIs LS tlK tlT && ctorIs LS arrInd 0 1 1) ||
  (c == emptyK && bodyIs LS emptyK emptyT && ctorIs LS listInd 0 1 0 && ctorIs LS arrInd 0 1 1) ||
  (c == pushK && bodyIs LS pushK pushT && bodyIs LS tlK tlT && bodyIs LS concatK concatT &&
    bodyIs LS m1K m1T && ctorIs LS listInd 0 1 0 && ctorIs LS listInd 1 1 2 &&
    ctorIs LS arrInd 0 1 1)

/-- **The decision of `OpsOK`**: the signature of `LM` is well formed in `LS`, and every realised
`Array`/`Int` axiom of `LM` is `toList`, `emptyWithCapacity` or `push` with its shape in `LS`. -/
def opsOKB (LM LS : GlobalDeclarations) : Bool :=
  sigGood (sigOf LM) LS && LM.all fun e => match e.2 with
    | .constantDecl ⟨none⟩ => !(aiTable e.1).isSome || opShapeB LS e.1
    | _ => true

end Ops

end Middle.MachineFrag

