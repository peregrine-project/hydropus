import EraseProof.Machine.CasesProof
import MetaleanExt.Compat.Typing.Inversion
import EraseProof.Simulation.Iota

/-!
# The simulation for machine naturals: `casesOn` on a constructor without fields

`simM_casesIota0`: the case `SrcEvalM.casesIota` of the simulation, for a constructor value without
fields of an inductive other than `Nat` (for example `Bool`, `Unit`). The `casesOn` is erased by
`ErasesM.cases`, by `ErasesM.casesReduced` or to `□`. Under `ErasesM.cases`, λ□'s ι substitutes no
field into the erased branch, which is an erasure of the alternative itself (`ErasesAltM.done`);
under `ErasesM.casesReduced`, the erased alternative is applied to no `□`. Either way the induction
hypothesis of the alternative closes the case; no induction hypothesis about head-β-reducts is needed.

Counterpart: the `eval_iota` case of MetaRocq's `erases_correct` (`MR E/ErasureCorrectness.v:182`).
-/

open Lean Erasure EraseProof AsmNat
open Pipeline.Spec
open Metalean (Defeq EnvWF WHRedS)

namespace EraseProof.Machine

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {σ : EvalEnv}
variable {P : List ConstantInfo} {lps : List Name} {lenv : GlobalDeclarations}

/-- **`casesOn` on a constructor without fields** (`SrcEvalM.casesIota`), for an inductive other
than `Nat`. -/
theorem simM_casesIota0 (H : MachineEnv E B lps σ lenv) (sr : SubjRedM E B lps σ)
    (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P)
    (hbinj : BlockNamesInj σ.decls) (harity : ArityTypes σ.decls)
    {c : Name} {us : List Level} {iv : InductiveVal} {as : List Lean.Expr}
    {m mv alt v : Lean.Expr} {i : Nat}
    (hnN : iv.name ≠ ``Nat)
    (hcs : σ.casesOn? c = some iv) (hlen : as.length = casesArity iv)
    (hm : as[casesMajor iv]? = some m) (hmv : SrcEvalM σ (SrcConv E B lps) m mv)
    (hcv : CtorValue σ iv.name mv i List.nil)
    (halt : as[casesMajor iv + 1 + i]? = some alt)
    (hv : SrcEvalM σ (SrcConv E B lps) (mkAppN alt (List.nil : List Lean.Expr).toArray) v)
    (ihm : SimM E B lps σ lenv m mv)
    (iha : SimM E B lps σ lenv (mkAppN alt (List.nil : List Lean.Expr).toArray) v) :
    SimM E B lps σ lenv (mkAppN (.const c us) as.toArray) v := by
  intro t tb he ⟨T, ht⟩ her hdeps
  have hok := SrcDefeq.nil_ok (E := E) (lps := lps)
  have hsrc : SrcEvalM σ (SrcConv E B lps) (mkAppN (.const c us) as.toArray) v :=
    .casesIota hcs hlen hm hmv hcv halt hv
  have hivD := SimInd.casesOn?_ind hcs
  have hsnd : SrcDefeq.Sound E B lps m mv := fun he ht => sr he ht hmv
  obtain ⟨t₂, ht₂, hd2⟩ := SrcDefeq.major_congr henv hE hsub hcs hm hsnd he ht
  have hjlt : casesMajor iv < as.length := (List.getElem?_eq_some_iff.mp hm).1
  obtain ⟨ι, η, s, L, l', ps₀, ms, mins, is₀, m', hBT, hm', hredR, hlev, -, -⟩ :=
    SrcProof.casesOn_recr henv hE hsub hcs (by simp [hlen]) (List.getElem?_set_self hjlt) ht₂
  have hR := (WHRedS.defeq hE hok hredR hd2.right).right
  obtain ⟨-, hps₀, -, -, his₀, hmaj⟩ := Defeq.recr_typed hE hR
  obtain ⟨cn, us', cv, ps, hC, hind, hcidx, hps, hfs, rfl⟩ := hcv
  have hlenC : (ps ++ List.nil).length = cv.numParams + cv.numFields := by simp [hps, ← hfs]
  obtain ⟨ι', η', s', c', ls, ps', fds, rfs, hBC, rfl⟩ := SimInd.ctorNode_tr henv hsub hC hlenC hm'
  rw [hind, hBT] at hBC
  cases hBC
  obtain ⟨hCi, hnpI⟩ := SimInd.ctor_block henv hsub hC (by rw [hind]; exact hivD)
  obtain ⟨ι₂, η₂, s₂, hB₂, -, -, hnc⟩ := henv.lookup_ind (SrcDefeq.findDecl_sub hsub hivD)
  rw [hBT] at hB₂
  cases hB₂
  have hipos : cv.cidx < iv.ctors.length := (List.getElem?_eq_some_iff.mp hCi).1
  rcases ErasesM.cases_inv H hcs hnN (by omega) her with ⟨rfl, hbx⟩ |
    ⟨pre, maj, alts, extra, iid, maj', brs, extra', rfl, hnr, hss, hid, hpre, halts, hmaj', hbrs,
      -, halt', hlex, -, rfl⟩ |
    ⟨pre, maj, alt₁, extra, cn₁, cv₁, alt', extra', rfl, -, hcn₁, hcv₁, -, hpre, halt₁, hlex, -,
      rfl⟩
  · exact simM_box H sr hsrc hbx
  · have hex : extra = List.nil := by
      apply List.eq_nil_of_length_eq_zero
      simp only [List.length_append, List.length_singleton, hpre, casesArity, halts] at hlen
      omega
    subst hex
    obtain rfl : extra' = List.nil := List.eq_nil_of_length_eq_zero hlex.symm
    have hmaj'' : maj = m := by
      rw [← hpre, List.append_assoc, SimInd.get_major] at hm
      simpa using hm
    subst hmaj''
    cases hdeps with
    | case hidT hindT hdmaj hdbrs =>
    rw [SimInd.indIdOf_inj hbinj hidT hid] at hindT
    obtain ⟨m₀, M, hm₀, hM⟩ := SimInd.casesOn_arg henv hsub hcs hm he ht
    obtain ⟨mb, hmb, hevmb, -⟩ := ihm hm₀ ⟨M, hM⟩ hmaj' hdmaj
    -- the inductive is not at level `0`
    have hnz : (E.get η).block.level{L} ≠ .zero := by
      intro hz
      by_cases h1 : iv.ctors.length = 1
      · have harS := harity iv ⟨_, (findDecl_eq_some hivD).1, rfl⟩
        obtain ⟨⟨n, u⟩, hau⟩ := Option.isSome_iff_exists.mp harS
        have hl₀ : casesSortLevel iv us = some (Pure.instLevel iv.levelParams
            (us.drop (us.length - iv.levelParams.length)) u) := by
          simp [casesSortLevel, hau]
        have hnz₀ : (Pure.instLevel iv.levelParams
            (us.drop (us.length - iv.levelParams.length)) u).isNeverZero = true := by
          cases hz' : (Pure.instLevel iv.levelParams
              (us.drop (us.length - iv.levelParams.length)) u).isNeverZero
          · exact absurd ⟨h1, _, hl₀, hz'⟩ hnr
          · rfl
        have := SimInd.isNeverZero_tr hnz₀ (hlev _ hl₀) (fun _ => 0)
        rw [hz, Metalean.Level.eval_zero] at this
        omega
      · have hind' := Defeq.indDF hps₀ his₀
        rw [hz] at hind'
        have hprf : EraseProof.IsProof E .nil (.ctor η s c' ls ps' fds rfs) := ⟨_, hmaj, hind'⟩
        have := (hss ι η s hBT .nil c' ls ps' fds rfs hE hok hprf).1
        omega
    have hnN' : cv.induct ≠ ``Nat := by rw [hind]; exact hnN
    rcases ErasesM.ctor_inv H hC hnN' (by simp [hps, ← hfs]) (fun _ => rfl) hmb with
      ⟨rfl, hbx⟩ | ⟨iid', as', hnp, hid', rfl, hlen', hall⟩
    · exfalso
      obtain ⟨w, hw, Tw, hwT, hwA⟩ := hbx
      exact SimIota.ind_not_erasable hE hmaj hnz
        (RelInst.IsErasable.of_defeq (SimCases.trM_defeq hE hw hm' hwT hmaj) hwA)
    rw [hind, hid] at hid'
    cases hid'
    obtain ⟨mib, ob, cb, hlk, hnpars, hnargs, hprop⟩ :=
      SimInd.lookupCtor_of henv hsub hC (by rw [hind]; exact hid) (by rw [hind]; exact hindT)
    have hpf : ob.propositional = false := by
      cases h : ob.propositional
      · rfl
      · exact absurd (hprop.mp h) hnp
    -- the alternative and its branch
    have halti : alts[cv.cidx]? = some alt := by
      have := SimInd.get_alt pre alts List.nil maj (j := cv.cidx) (by omega)
      rw [hpre, hcidx] at this
      rw [hcidx, ← this]
      simpa using halt
    obtain ⟨br, hbr⟩ : ∃ br, brs[cv.cidx]? = some br :=
      ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have hk : ctorFields σ cn = some cv.numFields := by unfold ctorFields; rw [hC]
    obtain ⟨ns, tbr⟩ := br
    have halt'' := halt' _ cn alt _ _ hCi halti hbr hk
    rw [← hfs] at halt''
    obtain ⟨rfl, hbe⟩ : ns = List.nil ∧ ErasesM E B lps σ .nil List.nil alt tbr := by
      cases halt'' with
      | done h => exact ⟨rfl, h⟩
    obtain ⟨a₀, A, ha₀, hA⟩ := SimInd.casesOn_arg henv hsub hcs halt he ht
    have hdbr : ErasesDepsM E B σ lenv tbr := hdbrs _ (List.mem_of_getElem? hbr)
    obtain ⟨vb, hvb, hevb, hnum⟩ := iha ha₀ ⟨A, hA⟩ hbe hdbr
    have hlas : as'.length = cv.numParams := by
      rw [← hlen']; simp [hps]
    refine ⟨vb, hvb, .iota (xargs := as') (cdecl := cb) rfl hevmb ?_ hbr ?_ ?_ ?_, hnum⟩
    · show (lookupCtor lenv iid cv.cidx).map _ = _
      rw [hlk]
      simp [hpf, hnpars, hnpI]
    · rw [hlas, hnpI, hnargs, ← hfs]; rfl
    · simp [hnpI, hlas]
    · have hdr : as'.drop cv.numParams = List.nil := by simp [hlas]
      simpa [iotaRed, hnpI, hdr, substl] using hevb
  · -- the reduced form: the alternative applied to `□` for no field
    have hcn1 : iv.ctors.length = 1 := by rw [hcn₁]; rfl
    have hex : extra = List.nil := by
      apply List.eq_nil_of_length_eq_zero
      simp only [List.length_append, List.length_singleton, hpre, casesArity, hcn1] at hlen
      omega
    subst hex
    obtain rfl : extra' = List.nil := List.eq_nil_of_length_eq_zero hlex.symm
    have hi0 : cv.cidx = 0 := by omega
    rw [hcn₁, hi0] at hCi
    cases hCi
    rw [hC] at hcv₁
    cases hcv₁
    have halt₁' : alt₁ = alt := by
      rw [hcidx.symm.trans hi0, Nat.add_zero, ← hpre] at halt
      simpa using halt
    subst halt₁'
    obtain ⟨a₀, A, ha₀, hA⟩ := SimInd.casesOn_arg henv hsub hcs halt he ht
    have hnf : cv.numFields = 0 := by simpa using hfs.symm
    rw [hnf] at hdeps ⊢
    exact iha ha₀ ⟨A, hA⟩ halt₁ hdeps

/-- An alternative that is no special spine applied to erasable arguments erases, by
`ErasesM.app`, to its erasure applied to `□` for each argument. -/
theorem erasesM_mkAppN_boxes :
    ∀ (fs : List Lean.Expr) {alt : Lean.Expr} {alt' : LBTerm}, ¬ SpecialSpine σ alt →
      ErasesM E B lps σ .nil List.nil alt alt' →
      (∀ f ∈ fs, ErasableS E B lps .nil List.nil f) →
      ErasesM E B lps σ .nil List.nil (mkAppN alt fs.toArray)
        (mkApps alt' (List.replicate fs.length .box))
  | [], _, _, _, h, _ => h
  | f :: fs, alt, alt', hns, h, hfs => by
    have hns' : ¬ SpecialSpine σ (.app alt f) := fun ⟨c, us, hc, hs⟩ => hns ⟨c, us, hc, hs⟩
    have := erasesM_mkAppN_boxes fs hns' (.app hns h (.box (hfs f (List.mem_cons_self ..))))
      (fun g hg => hfs g (List.mem_cons_of_mem _ hg))
    rw [SimIota.mkAppN_cons, List.length_cons, List.replicate_succ]
    exact this

/-- **`casesOn` reduced at erasure time** (`SrcEvalM.casesIota` under `CasesReduced`), for an
inductive other than `Nat` and an alternative that is no special spine: the erasure is `□` or the
erased alternative applied to `□` for each field (`ErasesM.casesReduced`); the fields are erasable
(`SimIota.fields_erasable`), so the same λ□ term erases the alternative applied to the fields
(`erasesM_mkAppN_boxes`), whose evaluation is the induction hypothesis. -/
theorem simM_casesIotaRed (H : MachineEnv E B lps σ lenv) (sr : SubjRedM E B lps σ)
    (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P)
    {c : Name} {us : List Level} {iv : InductiveVal} {as fs : List Lean.Expr}
    {m mv alt v : Lean.Expr} {i : Nat}
    (hnN : iv.name ≠ ``Nat) (hred : CasesReduced iv us) (hns : ¬ SpecialSpine σ alt)
    (hcs : σ.casesOn? c = some iv) (hlen : as.length = casesArity iv)
    (hm : as[casesMajor iv]? = some m) (hmv : SrcEvalM σ (SrcConv E B lps) m mv)
    (hcv : CtorValue σ iv.name mv i fs)
    (halt : as[casesMajor iv + 1 + i]? = some alt)
    (hv : SrcEvalM σ (SrcConv E B lps) (mkAppN alt fs.toArray) v)
    (iha : SimM E B lps σ lenv (mkAppN alt fs.toArray) v) :
    SimM E B lps σ lenv (mkAppN (.const c us) as.toArray) v := by
  intro t tb he ⟨T, ht⟩ her hdeps
  have hok := SrcDefeq.nil_ok (E := E) (lps := lps)
  have hsrc : SrcEvalM σ (SrcConv E B lps) (mkAppN (.const c us) as.toArray) v :=
    .casesIota hcs hlen hm hmv hcv halt hv
  have hsnd : SrcDefeq.Sound E B lps m mv := fun he ht => sr he ht hmv
  obtain ⟨t₂, ht₂, hd2⟩ := SrcDefeq.major_congr henv hE hsub hcs hm hsnd he ht
  have hjlt : casesMajor iv < as.length := (List.getElem?_eq_some_iff.mp hm).1
  obtain ⟨ι, η, s, L, l', ps₀, ms, mins, is₀, m', hBT, hm', hredR, -, -, -⟩ :=
    SrcProof.casesOn_recr henv hE hsub hcs (by simp [hlen]) (List.getElem?_set_self hjlt) ht₂
  have hR := (WHRedS.defeq hE hok hredR hd2.right).right
  obtain ⟨-, -, -, -, -, hmaj⟩ := Defeq.recr_typed hE hR
  have hj : casesMajor iv + 1 < as.length := by
    have := (List.getElem?_eq_some_iff.mp halt).1; omega
  obtain ⟨args, a, hsplit, hlen₂, hm₂, hrest⟩ := SrcDefeq.split_set mv hj
  have ht₂' := ht₂
  rw [hsplit] at ht₂'
  obtain ⟨alt₀, fs₀, halt₀, hfs₀, hredI⟩ := CasesWhred.casesOn_whred_spine henv hsub hcs (by omega)
    hm₂ hcv (by rw [hrest _ (by omega)]; exact halt) ht₂'
  have hTI := (WHRedS.defeq hE hok hredI hd2.right).right
  obtain ⟨cn, us', cv, ps, hC, hind, hcidx, hps, hfs, rfl⟩ := hcv
  have hCi := (SimInd.ctor_block henv hsub hC (by rw [hind]; exact SimInd.casesOn?_ind hcs)).1
  rcases ErasesM.cases_inv H hcs hnN (by omega) her with ⟨rfl, hbx⟩ |
    ⟨-, -, -, -, -, -, -, -, -, hnr, -⟩ |
    ⟨pre, maj, alt₁, extra, cn₁, cv₁, alt', extra', rfl, hfe, hcn₁, hcv₁, -, hpre, halt₁, hlex, -,
      rfl⟩
  · exact simM_box H sr hsrc hbx
  · exact absurd hred hnr
  have hcn1 : iv.ctors.length = 1 := by rw [hcn₁]; rfl
  have hex : extra = List.nil := by
    apply List.eq_nil_of_length_eq_zero
    simp only [List.length_append, List.length_singleton, hpre, casesArity, hcn1] at hlen
    omega
  subst hex
  obtain rfl : extra' = List.nil := List.eq_nil_of_length_eq_zero hlex.symm
  have hipos : cv.cidx < iv.ctors.length := (List.getElem?_eq_some_iff.mp hCi).1
  have hi0 : cv.cidx = 0 := by omega
  rw [hcn₁, hi0] at hCi
  cases hCi
  rw [hC] at hcv₁
  cases hcv₁
  have halt₁' : alt₁ = alt := by
    rw [hcidx.symm.trans hi0, Nat.add_zero, ← hpre] at halt
    simpa using halt
  subst halt₁'
  have hfv := SimIota.fields_erasable henv hE hsub hC hps hfs hm' hmaj (hind ▸ hfe)
  have hG := erasesM_mkAppN_boxes fs hns halt₁ hfv
  obtain ⟨tA, htA, hredA⟩ := TrM.apps halt₀ hfs₀
  have htAT := (WHRedS.defeq hE hok hredA hTI).right
  rw [hfs] at hG
  rw [List.append_nil] at hdeps ⊢
  exact iha htA ⟨_, htAT⟩ hG hdeps

/-- `SrcEvalM.casesIota`: `simM_casesIota0` at a constructor without fields of an inductive other
than `Nat`, `simM_casesIotaRed` under `CasesReduced` at an alternative that is no special spine;
`hO` for the other cases. -/
theorem simM_casesIota_or (H : MachineEnv E B lps σ lenv) (sr : SubjRedM E B lps σ)
    (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P)
    (hbinj : BlockNamesInj σ.decls) (harity : ArityTypes σ.decls)
    {c : Name} {us : List Level} {iv : InductiveVal} {as fs : List Lean.Expr}
    {m mv alt v : Lean.Expr} {i : Nat}
    (hO : ¬ (fs = List.nil ∧ iv.name ≠ ``Nat) →
      ¬ (iv.name ≠ ``Nat ∧ CasesReduced iv us ∧ ¬ SpecialSpine σ alt) →
      SimM E B lps σ lenv (mkAppN (.const c us) as.toArray) v)
    (hcs : σ.casesOn? c = some iv) (hlen : as.length = casesArity iv)
    (hm : as[casesMajor iv]? = some m) (hmv : SrcEvalM σ (SrcConv E B lps) m mv)
    (hcv : CtorValue σ iv.name mv i fs)
    (halt : as[casesMajor iv + 1 + i]? = some alt)
    (hv : SrcEvalM σ (SrcConv E B lps) (mkAppN alt fs.toArray) v)
    (ihm : SimM E B lps σ lenv m mv)
    (iha : SimM E B lps σ lenv (mkAppN alt fs.toArray) v) :
    SimM E B lps σ lenv (mkAppN (.const c us) as.toArray) v := by
  by_cases h0 : fs = List.nil ∧ iv.name ≠ ``Nat
  · obtain ⟨rfl, hN⟩ := h0
    exact simM_casesIota0 H sr henv hE hsub hbinj harity hN hcs hlen hm hmv hcv halt hv ihm iha
  by_cases h1 : iv.name ≠ ``Nat ∧ CasesReduced iv us ∧ ¬ SpecialSpine σ alt
  · obtain ⟨hN, hr, hns⟩ := h1
    exact simM_casesIotaRed H sr henv hE hsub hN hr hns hcs hlen hm hmv hcv halt hv iha
  exact hO h0 h1

end EraseProof.Machine
