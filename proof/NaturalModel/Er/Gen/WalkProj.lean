import NaturalModel.Er.Gen.WalkCases
import NaturalModel.Er.Gen.Sim

/-!
# The walk at a projection

`proj_snd`: a projection of data out of a structure. In λ□ a projection has the values of a `case` with one branch,
the variable of the field (`SimE.proj`); in this branch the kernel projection is the field (`cvG_proj`).

`LEnvOK`: what the walk needs of the parameters of the evaluation.
-/

set_option autoImplicit false

namespace NaturalModel.E4.Gen

open Lean Erasure EraseProof
open Metalean (EnvWF Defeq TypeEq SubstWF Env Sigs Ctx Head IndSig ConstKind Subst)
open NaturalModel.SetModel.Real (RParams)
open NaturalModel.Struct3 NaturalModel.E4
open NaturalModel.Struct3.Anon (an)

variable {ζ : Sigs}

/-- **The evaluation runs in the declarations that the walk reads.** -/
structure LEnvOK (ρ : RParams) (lenv : GlobalDeclarations) : Prop where
  fl : ρ.fl = defaultFlags
  ev : EvClosed ρ
  decl : ∀ i k, ctorIsPropParsDecl ρ.lenv i k = ctorIsPropParsDecl lenv i k
  body : ∀ {kn : Kername} {b : LBTerm}, bodyOf? lenv kn = some b → lookupConst ρ.lenv kn = some ⟨some (an b)⟩

/-- **In the branch of a structure a projection is the field.** -/
theorem cvG_proj {E : Env ζ} {n : Nat} {Γ : Ctx ζ 0 0 n} (hE : EnvWF E) (hΓ : E[Γ] ⊢ ok) {ι : IndSig}
    {η : Head ζ (.inductive ι)} {s : Fin ι.nsorts} {c : Fin (ι.nctors s)}
    (hst : (E.get η).block.IsStructure s c) {ls : Fin ι.nlevels → Metalean.Level 0}
    {ps : Fin ι.nparams → Metalean.Expr ζ 0 n} {maj T : Metalean.Expr ζ 0 n} (f : Fin (ι.ctors s c).nfields)
    (ht : E[Γ] ⊢ hst.projTerm η ls ps f maj : T)
    {G : Guards ζ (n + (ι.ctors s c).nfields + (ι.ctors s c).nrecFields)}
    (hG : (wkF s c maj, fieldNode η s c ls ps) ∈ G) :
    CvG E (Γ ++ ((E.get η).block.ctors s c).fieldTele η ls ps) G (wkF s c (hst.projTerm η ls ps f maj))
      ((ι.ctors s c).fieldOrdinary f) := by
  have hB : Metalean.InductiveWF E (E.get η).block := (hE.entryWF η).block
  have hR := ht
  rw [hst.projTerm_eq_recr] at hR
  obtain ⟨-, hps, -, -, -, hmaj⟩ := Defeq.recr_typed hE hR
  have hok : E[Γ ++ ((E.get η).block.ctors s c).fieldTele η ls ps] ⊢ ok :=
    Metalean.TeleWF.appendCtxWF ((hB.ctors s c).fieldTele rfl hΓ hps) hΓ
  have hps' := fun p => Metalean.CtorWF.fieldParams ((E.get η).block.ctors s c) p hps
  have hfo := fun f => (hB.ctors s c).fieldOrdinary (η := η) (Γ := Γ) (ls := ls) f hps
  have hfr := fun f => (hB.ctors s c).fieldRecursive (η := η) (ls := ls) f hΓ hps
  have hn := Defeq.ctor_congr hB hps' hfo hfr
  have e1 : wkF s c (hst.projTerm η ls ps f maj) =
      hst.projTerm η ls ((ι.ctors s c).fieldParams ps) f (wkF s c maj) := by
    rw [wkF_eq, Metalean.Inductive.IsStructure.projTerm_subst, ← wkF_eq]
    congr 1
    funext p
    exact (wkF_eq (ps p)).symm
  have hw : E[Γ ++ ((E.get η).block.ctors s c).fieldTele η ls ps] ⊢ wkF s c (hst.projTerm η ls ps f maj) :
      wkF s c T := wk2_typed ht
  have hp := hst.projTerm_hasType hB f hok hps' (maj := fieldNode η s c ls ps) (by
    have := hn
    rw [hst.indices_eq (((E.get η).block.ctors s c).targetIndex ls _ _)] at this
    exact this)
  rw [e1] at hw ⊢
  refine .trans ?_ (.defeq (hst.projTerm_ctor_defeq f hE hok hp))
  rw [hst.projTerm_eq_recr] at hw hp ⊢
  rw [hst.projTerm_eq_recr]
  exact .recr η s ls _ _ _ _ _ _ _ _ ⟨_, hw⟩ ⟨_, hp⟩ (fun i => (hst.no_indices.false i).elim)
    (.guard hG ⟨_, wk2_typed hmaj⟩ ⟨_, hn⟩)

section

variable {R : Option (Rc ζ)} {E : Env ζ} {P : List ConstantInfo} {B : Binds ζ} {N : Names ζ} {A : AllowG ζ} {ρ : RParams} {w : WCtx}
  {us : Fin w.lps.length → Metalean.Level 0} {Old : Name → Prop}
  {m n₀ n : Nat} {Γ₀ : Ctx ζ w.lps.length 0 n₀} {Δ₀ : MLCtx ζ w.lps.length n₀} {τ : Subst ζ 0 n₀ n}
  {C : Cx ζ (Lab ζ) m n} {ls : List Local} {xs : List Slot} {k : Nat}

/-- **A projection.** -/
theorem proj_snd {rec : WalkT} (W : WEnv E P B R N A w us Old) (hL : LEnvOK ρ w.lenv)
    (hr : Snd E B R ρ N A w us Old rec) (h : Node E B R us Γ₀ Δ₀ τ C ls xs k) {S : Name} {i : Nat} {e : Expr}
    {t : Metalean.Expr ζ w.lps.length n₀} (ho : ConstsIn Old e) (he : TrM E B w.lps Γ₀ Δ₀ (.proj S i e) t)
    (ht : ∃ T, E[Γ₀] ⊢ t : T) {iv : InductiveVal} (hiv : findDecl P S = some (.inductInfo iv)) {pi : ProjectionInfo}
    {te : LBTerm} (hi : pi.indType = WCtx.iid iv) (hp : pi.paramCount = iv.numParams) (hf : pi.fieldIdx = i)
    (hd : w.declB iv false = true) (hde : w.isData ls (.proj S i e) = true) (hdm : w.isData ls e = true)
    (hw : rec ls xs k e te = true) : ErV E (genSys E ρ N A) C (tm us τ t) (an (.proj pi te)) := by
  subst hf
  have hpT := isData_snd W h he ht hde
  have htyT := h.typed ht
  generalize hx : Expr.proj S pi.fieldIdx e = x at he
  cases he with
  | special => exact absurd hx (CasesWhred.ne_mkAppN_const fun _ _ h => by cases h)
  | projProof hi0 hB hs hc hnr hi' hns he' hty =>
    cases hx
    exfalso
    obtain ⟨T, ht⟩ := ht
    have h0 := ht
    rw [projProofTerm] at h0
    obtain ⟨_, _, _, _, _, -, -, -, -, -, -, hres, hT⟩ := Defeq.recr_inv h0
    have := (pfL2_ok W.wf _ _ _ _ h.wfC (h.defeq (hT.conv ht)) (h.defeq hres.left)).2 rfl
    exact Bool.false_ne_true (hpT.symm.trans this)
  | projStruct hst hi' hB he' hty =>
    cases hx
    rename_i ι η s c ls₀ e' ps₀ is₀
    have hT : tm us τ (hst.projTerm η ls₀ ps₀ ⟨pi.fieldIdx, hi'⟩ e') =
        hst.projTerm η ls₀{us} (fun p => tm us τ (ps₀ p)) ⟨pi.fieldIdx, hi'⟩ (tm us τ e') := by
      show ((hst.projTerm η ls₀ ps₀ ⟨pi.fieldIdx, hi'⟩ e'){us}).subst τ = _
      rw [Metalean.Inductive.IsStructure.projTerm_instL, Metalean.Inductive.IsStructure.projTerm_subst]
      rfl
    have hte : ∃ T, E[Γ₀] ⊢ e' : T := by
      obtain ⟨T, ht⟩ := ht
      rw [hst.projTerm_eq_recr] at ht
      exact ⟨_, recr_major ht⟩
    have hnr : (ι.ctors s c).nrecFields = 0 :=
      Nat.eq_zero_of_not_pos fun h => hst.no_recursive.false ⟨0, h⟩
    have hdecl := declB_snd W hiv hB hd
    obtain ⟨cv, o, -, -, -, -, hmo, hN⟩ := ctor_data W hB hiv c
    have hc0 : c.val = 0 := by
      have := hst.ctor_unique ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) c.isLt⟩
      exact (congrArg Fin.val this).symm
    obtain ⟨b, cd, hcd, hcn, hb⟩ := hdecl s c
    obtain rfl : b = false := by
      cases b with
      | false => rfl
      | true => exact absurd (hb rfl) (by simp)
    have hnp : ι.nparams = iv.numParams := by
      obtain ⟨ι', η', s', hB', hnp, -⟩ := W.prog.lookup_ind hiv
      rw [hB] at hB'
      cases hB'
      exact hnp.symm
    have hme := hr h ho he' hte hw
    rw [hT] at hpT htyT ⊢
    obtain ⟨U, htyU⟩ := htyT
    have htyR := htyU
    rw [hst.projTerm_eq_recr] at htyR
    obtain ⟨-, hps, -, -, -, hmajT⟩ := Defeq.recr_typed W.wf htyR
    obtain ⟨hOl, hmem, hperm⟩ := fieldArg_perm (ζ := ζ) (n := n) hmo
    have hfa := field_of_order (lps := []) hnr hmo hperm hi'
    have hord : (N.ctor η s.val c.val).order = (List.range o.length).map o.idxOf := by rw [hN]
    have hnm : (N.ctor η s.val c.val).order.length = (ι.ctors s c).nfields + (ι.ctors s c).nrecFields := by
      rw [hord, hOl]
    rw [← hord] at hfa hmem
    have hcov := h.cover.branch (E := E) (η := η) (ls := ls₀{us}) (ps := fun p => tm us τ (ps₀ p))
      (is := hst.indices) (maj := tm us τ e') hmem
    have hlt : pi.fieldIdx < (N.ctor η s.val c.val).order.length := by rw [hnm]; omega
    rw [List.getElem?_ofFn, dif_pos hlt] at hfa
    have key : ErV E (genSys E ρ N A) C
        (hst.projTerm η ls₀{us} (fun p => tm us τ (ps₀ p)) ⟨pi.fieldIdx, hi'⟩ (tm us τ e'))
        (.case (pi.indType, pi.paramCount) (an te)
          ((List.replicate cd.nargs .anon, .bvar (cd.nargs - 1 - pi.fieldIdx)) :: List.nil)) := by
      refine ErV.cas (X := genSys E ρ N A) (η := η) (si := s) (nms := fun _ => List.replicate cd.nargs .anon)
        (tb := fun _ => .bvar (cd.nargs - 1 - pi.fieldIdx)) cvIn_gen h.cover (W.cas hdecl) hpT
        (isData_snd W h he' hte hdm) hmajT ?_ ?_ ?_ ?_ hme (fun q => ⟨_, wk2_typed htyU⟩) ?_
      · intro q
        obtain rfl := hst.ctor_unique q
        show (N.ctor η s.val q.val).ind = _ ∧ (N.ctor η s.val q.val).npars = _
        rw [hN, hi, hp]
        exact ⟨rfl, hnp⟩
      · intro q
        obtain rfl := hst.ctor_unique q
        show (_ :: _)[(N.ctor η s.val q.val).tag]? = _
        rw [hN, hc0]
        rfl
      · intro b hb
        exact ⟨c, List.mem_singleton.1 hb⟩
      · intro q
        obtain rfl := hst.ctor_unique q
        show (List.replicate _ _).length = (N.ctor η s.val q.val).order.length
        rw [List.length_replicate, hcn]
      · intro q
        obtain rfl := hst.ctor_unique q
        refine .conv cvIn_gen hcov ?_ (cvG_proj W.wf h.wfC hst ⟨pi.fieldIdx, hi'⟩ htyU (List.mem_cons_self ..))
        refine .var (v := Fin.natAdd m ⟨pi.fieldIdx, hlt⟩) ?_ ?_ ?_
        · exact (Fin.append_right _ _ _).trans (Option.some.inj hfa)
        · exact Fin.append_right (α := Option (Mark ζ (Lab ζ) _)) _ (fun _ => none) _
        · show m + pi.fieldIdx + (cd.nargs - 1 - pi.fieldIdx) + 1 = m + _
          rw [hcn]
          omega
    obtain ⟨e₀, he₀, hk⟩ := key
    have hcl : closedn m (an te) = true := by
      obtain ⟨_, _, h⟩ := hme
      exact h.closed
    refine ⟨e₀, he₀, .run (SimE.proj hL.fl hL.ev (cd := cd) ?_ List.length_replicate (by rw [hcn]; exact hlt) hcl) ?_ hk⟩
    · rw [hL.decl, hi, hp, ← hnp]
      rw [hN, hc0] at hcd
      exact hcd
    · exact hcl
  | _ => cases hx

end

end NaturalModel.E4.Gen
