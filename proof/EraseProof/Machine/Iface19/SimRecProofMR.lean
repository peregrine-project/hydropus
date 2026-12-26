import EraseProof.Machine.Iface19.RecProof
import EraseProof.Machine.Rec.EvalS
import EraseProof.Machine.Rec.MR.RecInv
import EraseProof.Machine.Iota.MR.DepsEval
import EraseProof.Machine.Iota.MR.SimMACases
import EraseProof.Machine.Iota.MR.Closed

/-!
# The case `recProof` of the simulation, over `ErasesMR`

`simM_recProofA`: the case of the source rule `SrcEvalMA.recProof` (a recursor of a `Prop` inductive
such as `Eq`, at a major premise that is a neutral proof) in the simulation, for the relation
`ErasesMR`. `SimRecProof.lean` has the same statement for the relation `ErasesM`.

Counterpart: the `eval_iota_sing` case of MetaRocq's `erases_correct` (`MR E/ErasureCorrectness.v`).
-/

open Lean Erasure EraseProof AsmNat
open LcnfProof.PassB.N
open Pipeline.Spec
open Metalean (Defeq EnvWF)
open TargetSubst TargetLift RecEval RecFix SimRec

namespace EraseProof.MachineMR.Iface19
open EraseProof.Machine EraseProof.Machine.Rec EraseProof.RecIdx
open EraseProof.Machine.Iface19 (evalS_recProof recProof_fix spine_split_idx recProof_args)

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
  {σ : EvalEnv} {lps : List Name} {lenv : GlobalDeclarations}

/-- The dependencies of a chain of `let`s (`MachineMR.Rec.deps_letChainM`, `Rec/MR/Iota.lean`, which imports the
assembled induction and so this file). -/
theorem deps_letChain19 : ∀ {ms : List (LBTerm × RecMinor)} {b : LBTerm},
    ErasesDepsMR E B σ lenv (letChain ms b) →
      (∀ p ∈ ms, ErasesDepsMR E B σ lenv p.1) ∧ ErasesDepsMR E B σ lenv b
  | [], _, h => ⟨by simp, h⟩
  | (m, mi) :: ms, b, h => by
    cases h with
    | letIn hv hb =>
      obtain ⟨h1, h2⟩ := deps_letChain19 hb
      refine ⟨fun p hp => ?_, h2⟩
      rcases List.mem_cons.1 hp with rfl | hp
      · exact hv
      · exact h1 p hp

/-- The dependencies of the fixpoint of `recProof_fix` give those of the minor. -/
theorem deps_recProof {nm x : BinderName} {ys : List BinderName} {k : Nat} {w : LBTerm}
    (h : ErasesDepsMR E B σ lenv (.fix [⟨nm, ys.foldr .lambda (.lambda x w), k⟩] 0)) :
    ErasesDepsMR E B σ lenv w := by
  cases h with
  | fix hd =>
    have h1 := hd _ (.head _)
    dsimp only at h1
    clear hd
    induction ys with
    | nil => cases h1 with | lambda h => exact h
    | cons y ys ih => cases h1 with | lambda h => exact ih h

/-- **`Eq.rec` at a neutral proof** (`SrcEvalMA.recProof`). -/
theorem simM_recProofA (H : MachineEnv E B lps σ lenv) (sr : SubjRedMA E B lps σ)
    (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P)
    {c : Name} {rv : RecursorVal} {T : Name} {iv : InductiveVal} {cvs : List ConstructorVal}
    {motives : List (List Name)} {minors : List RecMinor} {m maj mj v st : Lean.Expr}
    {us vs : List Level} {l : Level} {cn : Name} {cv : ConstructorVal}
    {ps ms is iws qs : List Lean.Expr}
    (hcr : findDecl σ.decls c = some (.recInfo rv)) (hK : rv.k = true) (hall : rv.all = [T])
    (hTN : T ≠ ``Nat) (hcT : c = mkRecName T) (hblk : σ.recBlock? rv = some ([iv], cvs)) (hni : rv.numIndices ≠ 0)
    (hshape : recShape rv.numParams rv.numMotives rv.type (cvs.map (·.numFields)) =
      some (motives, minors))
    (hnoih : ∀ mi ∈ minors, mi.ihs = [])
    (hps : ps.length = rv.numParams) (hms : ms.length = rv.numMotives) (hmn : rv.numMinors = 1)
    (his : is.length = rv.numIndices) (hli : is.length = iws.length)
    (hidx : ∀ (i : Nat) a w, is[i]? = some a → iws[i]? = some w → SrcEvalMA σ (SrcConv E B lps) a w)
    (hmaj : SrcEvalMA σ (SrcConv E B lps) maj mj) (hat : AtomSpine σ mj)
    (hl : casesSortLevel iv us = some l) (hz : EvidentZero l = true) (hcn : iv.ctors = [cn])
    (hcv : findDecl σ.decls cn = some (.ctorInfo cv)) (hnf : cv.numFields = 0)
    (hst : σ.spineType? mj = some st) (hqs : qs.length = cv.numParams)
    (hpi : piInst qs (Pure.instLevels cv.levelParams vs cv.type) = some st) (hlit : litEqB st = true)
    (hv : SrcEvalMA σ (SrcConv E B lps) m v)
    (ihidx : ∀ (i : Nat) a w, is[i]? = some a → iws[i]? = some w → SimM E B lps σ lenv a w)
    (ihmaj : SimM E B lps σ lenv maj mj) (ihv : SimM E B lps σ lenv m v) :
    SimM E B lps σ lenv (mkAppN (.const c us) (ps ++ ms ++ [m] ++ is ++ [maj]).toArray) v := by
  intro t tb he ⟨T₀, ht⟩ her hdeps
  have hsrc : SrcEvalMA σ (SrcConv E B lps)
      (mkAppN (.const c us) (ps ++ ms ++ [m] ++ is ++ [maj]).toArray) v :=
    .recProof hcr hK hall hTN hcT hblk hni hshape hnoih hps hms hmn his hli hidx hmaj hat hl hz hcn hcv
      hnf hst hqs hpi hlit hv
  obtain ⟨hmTr, hiTr, ⟨maj₀, Mj, hmaj₀, hMj⟩⟩ :=
    recProof_args henv hE hsub hcr hall hcT hblk hshape hnoih hps hms (mins := [m]) (by rw [hmn]; rfl)
      his he ht
  obtain ⟨m₀, M, hm₀, hM⟩ := hmTr 0 m rfl
  have hidem : ∀ s t, LBEvalS RNatS defaultFlags lenv s t → LBEvalS RNatS defaultFlags lenv t t :=
    fun _ _ h => Middle.LBoxNat.evalS_idem H.rgood h
  -- the erased indices have values
  have hargs : ∀ {is' : List LBTerm}, is.length = is'.length →
      (∀ (i : Nat) x x', is[i]? = some x → is'[i]? = some x' → ErasesMR E B lps σ .nil List.nil x x') →
      (∀ a ∈ is', ErasesDepsMR E B σ lenv a) →
      ∃ ws, List.Forall₂ (LBEvalS RNatS defaultFlags lenv) is' ws := by
    intro is' hlen hx hd
    have hW : ∀ i < is'.length, ∃ w, ∃ a', is'[i]? = some a' ∧
        LBEvalS RNatS defaultFlags lenv a' w := by
      intro i hi
      obtain ⟨a', ha'⟩ : ∃ a', is'[i]? = some a' := ⟨_, List.getElem?_eq_getElem hi⟩
      obtain ⟨a, ha⟩ : ∃ a, is[i]? = some a := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨w, hw⟩ : ∃ w, iws[i]? = some w := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨a₀, A, ha₀, hA⟩ := hiTr i a ha
      obtain ⟨z, -, hz, -⟩ := ihidx i a w ha hw ha₀ ⟨A, hA⟩ (hx i a a' ha ha')
        (hd a' (List.mem_of_getElem? ha'))
      exact ⟨z, a', ha', hz⟩
    obtain ⟨ws, hwl, hws⟩ := choose_list _ hW
    exact ⟨ws, CasesWhred.forall₂_of_getElem? hwl.symm fun i a' w h1 h2 => by
      obtain ⟨a'', ha'', hev⟩ := hws i w h2
      rw [h1] at ha''; cases ha''; exact hev⟩
  have hcl : ∀ {is' : List LBTerm} {majE : LBTerm}, is.length = is'.length →
      (∀ (i : Nat) x x', is[i]? = some x → is'[i]? = some x' → ErasesMR E B lps σ .nil List.nil x x') →
      ErasesMR E B lps σ .nil List.nil maj majE → ∀ a ∈ is' ++ [majE], closedn 0 a = true := by
    intro is' majE hlen hx hmj a ha
    rcases List.mem_append.1 ha with ha | ha
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
      obtain ⟨b, hb⟩ : ∃ b, is[i]? = some b := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨b₀, -, hb₀, -⟩ := hiTr i b hb
      exact closed0M hb₀ (hx i b _ hb (List.getElem?_eq_getElem hi))
    · rw [List.mem_singleton.1 ha]; exact closed0M hmaj₀ hmj
  rcases ErasesMR.rec_inv H hcr
      (by simp only [List.length_append, List.length_singleton, hps, hms, his, hmn]; omega) her
    with ⟨rfl, hbx⟩ | ⟨hNat, -⟩ |
    ⟨-, minors', F, ps', ms', mins', is₁, maj', extra, minsE, is', majE, extra', hRF, has, hps',
      hms', hmins', his', hlmE, hminE, hli', hidxE, hmajE, hle, -, rfl⟩ |
    ⟨-, minors', F, ps', ms', mins', is₁, maj', extra, ws, is', majE, extra', hRF, has, hps', hms',
      hmins', his', hlw, hwE, hws, hli', hidxE, hmajE, hle, -, rfl⟩
  · exact simM_boxA H sr hsrc hbx
  · exact absurd (hall.symm.trans hNat) (by simpa using hTN)
  · -- the fixpoint under the `let` of the erased minor
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ :=
      spine_split_idx has (by omega) (by omega) (by simp; omega) (by omega)
    obtain rfl : extra' = [] := List.eq_nil_of_length_eq_zero (by simpa using hle.symm)
    obtain ⟨hm1, nm, ys, x, hys, hfix⟩ := recProof_fix henv hsub hcr hall hcT hblk hshape hnoih hl hz
      hcn hcv hnf hRF
    obtain ⟨mE, rfl⟩ : ∃ mE, minsE = [mE] := List.length_eq_one_iff.1 (by simpa using hlmE.symm)
    obtain ⟨mi, rfl⟩ : ∃ mi, minors' = [mi] := List.length_eq_one_iff.1 hm1
    have hmE := hminE 0 m mE rfl rfl
    have hclm : closedn 0 mE = true := closed0M hm₀ hmE
    have hcla := hcl hli' hidxE hmajE
    have hlift : (is' ++ [majE]).map (lbLift rv.numMinors 0) = is' ++ [majE] := by
      conv_rhs => rw [← List.map_id (is' ++ [majE])]
      exact List.map_congr_left fun a ha => lbLift_closedn _ _ 0 (hcla a ha)
    have hclZ : ∀ p ∈ [mE].zip [mi], closedn 0 p.1 = true := fun p hp => by
      rw [List.mem_singleton.1 (List.of_mem_zip hp).1]; exact hclm
    simp only [mkApps] at hdeps ⊢
    rw [hlift, RecLam.recLets_closed _ 0 _ hclZ] at hdeps ⊢
    obtain ⟨hdZ, hdb⟩ := deps_letChain19 hdeps
    obtain ⟨-, hda⟩ := ErasesDepsMR.mkApps_iff.1 hdb
    obtain ⟨vb, hvb, hevb, hnum⟩ := ihv hm₀ ⟨M, hM⟩ hmE (hdZ (mE, mi) (.head _))
    obtain ⟨vm, -, hevm, -⟩ := ihmaj hmaj₀ ⟨Mj, hMj⟩ hmajE (hda majE (by simp))
    obtain ⟨as, has'⟩ := hargs hli' hidxE fun a ha => hda a (List.mem_append_left _ ha)
    obtain ⟨v₀, V, hv₀, hV⟩ : ∃ (v₀ V : Metalean.Expr ζ lps.length 0),
        TrM E B lps .nil List.nil v v₀ ∧ E[.nil] ⊢ v₀ : V := by
      obtain ⟨v₀, h1, h2⟩ := sr hm₀ hM hv
      exact ⟨v₀, M, h1, h2.right⟩
    have hclv : closedn 0 vb = true := closed0M hv₀ hvb
    refine ⟨vb, hvb, evalS_letChain _ (List.cons vb List.nil) _ vb rfl ?_ hclZ (fun w hw => ?_) ?_, hnum⟩
    · intro i p w hp hw
      cases i with
      | zero => cases hp; cases hw; exact hevb
      | succ i => simp at hw
    · rw [List.mem_singleton.1 hw]; exact hclv
    · rw [show ([vb] : List LBTerm).reverse = [vb] from rfl, substl_mkApps_closed _ _ _ hcla,
        hfix vb hclv]
      exact evalS_recProof hidem hclv (by omega) has' hevm (hidem _ _ hevb)
  · -- the fixpoint with the minor's erasure substituted
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ :=
      spine_split_idx has (by omega) (by omega) (by simp; omega) (by omega)
    obtain rfl : extra' = [] := List.eq_nil_of_length_eq_zero (by simpa using hle.symm)
    obtain ⟨-, nm, ys, x, hys, hfix⟩ := recProof_fix henv hsub hcr hall hcT hblk hshape hnoih hl hz
      hcn hcv hnf hRF
    obtain ⟨w, rfl⟩ : ∃ w, ws = [w] := List.length_eq_one_iff.1 (by simpa using hlw.symm)
    have hclw : closedn 0 w = true := (hws w (.head _)).1
    rw [show ([w] : List LBTerm).reverse = [w] from rfl, List.append_nil, hfix w hclw] at hdeps ⊢
    obtain ⟨hdF, hda⟩ := ErasesDepsMR.mkApps_iff.1 hdeps
    obtain ⟨vb, hvb, hevb, hnum⟩ := ihv hm₀ ⟨M, hM⟩ (hwE 0 m w rfl rfl) (deps_recProof hdF)
    obtain ⟨vm, -, hevm, -⟩ := ihmaj hmaj₀ ⟨Mj, hMj⟩ hmajE (hda majE (by simp))
    obtain ⟨as, has'⟩ := hargs hli' hidxE fun a ha => hda a (List.mem_append_left _ ha)
    exact ⟨vb, hvb, evalS_recProof hidem hclw (by omega) has' hevm hevb, hnum⟩

end EraseProof.MachineMR.Iface19
