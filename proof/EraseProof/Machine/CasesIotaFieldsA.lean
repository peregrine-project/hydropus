import EraseProof.Machine.FieldsMA
import MetaleanExt.Compat.Typing.Inversion
import EraseProof.Machine.CasesIota0

/-!
# `casesIota` at a constructor with fields over the rules `SrcEvalMA`

`simM_casesIotaFieldsA`: the case `SrcEvalMA.casesIota` with an induction hypothesis `ihb` for
every head-β-reduct of the alternative applied to the fields, at an inductive other than `Nat` whose fields are not erasable (the `casesOn` is then not reduced at erasure time). The
λ□ ι substitutes the fields' erasures into the erased branch, which erases a head-β-reduct of the
alternative applied to the fields (`driveMA`).
-/

open Lean Erasure EraseProof AsmNat
open LcnfProof.PassB.N
open Pipeline.Spec
open Metalean (Defeq EnvWF TypeEq WHRed WHRedS)

namespace EraseProof.Machine

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {σ : EvalEnv}
variable {P : List ConstantInfo} {lps : List Name} {lenv : GlobalDeclarations}

/-- **`casesIota` at a constructor with fields**, over `SrcEvalMA`, from the head-β-closed
induction hypothesis. -/
theorem simM_casesIotaFieldsA (H : MachineEnv E B lps σ lenv) (sr : SubjRedMA E B lps σ)
    (hT : TableOK σ) (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P)
    (hbinj : BlockNamesInj σ.decls) (harity : ArityTypes σ.decls)
    {c : Name} {us : List Level} {iv : InductiveVal} {as fs : List Lean.Expr}
    {m mv alt v : Lean.Expr} {i : Nat}
    (hnN : iv.name ≠ ``Nat) (hnF : ¬ FieldsErasable E B iv.name)
    (hcs : σ.casesOn? c = some iv) (hlen : as.length = casesArity iv)
    (hm : as[casesMajor iv]? = some m) (hmv : SrcEvalMA σ (SrcConv E B lps) m mv)
    (hcv : CtorValue σ iv.name mv i fs)
    (halt : as[casesMajor iv + 1 + i]? = some alt)
    (hv : SrcEvalMA σ (SrcConv E B lps) (mkAppN alt fs.toArray) v)
    (ihm : SimM E B lps σ lenv m mv)
    (ihb : ∀ X, HeadBetaA σ (SrcConv E B lps) (mkAppN alt fs.toArray) X →
      SimM E B lps σ lenv X v) :
    SimM E B lps σ lenv (mkAppN (.const c us) as.toArray) v := by
  intro t tb he ⟨T, ht⟩ her hdeps
  have hok := SrcDefeq.nil_ok (E := E) (lps := lps)
  have hsrc : SrcEvalMA σ (SrcConv E B lps) (mkAppN (.const c us) as.toArray) v :=
    .casesIota hcs hlen hm hmv hcv halt hv
  have hivD := SimInd.casesOn?_ind hcs
  have hsnd : SrcDefeq.Sound E B lps m mv := fun he ht => sr he ht hmv
  obtain ⟨t₂, ht₂, hd2⟩ := SrcDefeq.major_congr henv hE hsub hcs hm hsnd he ht
  have hjlt : casesMajor iv < as.length := (List.getElem?_eq_some_iff.mp hm).1
  obtain ⟨ι, η, s, L, l', ps₀, ms, mins, is₀, m', hBT, hm', hredR, hlev, -, -⟩ :=
    SrcProof.casesOn_recr henv hE hsub hcs (by simp [hlen]) (List.getElem?_set_self hjlt) ht₂
  have hR := (WHRedS.defeq hE hok hredR hd2.right).right
  obtain ⟨-, hps₀, -, -, his₀, hmaj⟩ := Defeq.recr_typed hE hR
  have hfields := fieldsShapeMA_of_eval hT hmv hcv
  have hj : casesMajor iv + 1 < as.length := by
    have := (List.getElem?_eq_some_iff.mp halt).1; omega
  obtain ⟨args, a, hsplit, hlen₂, hm₂, hrest⟩ := SrcDefeq.split_set mv hj
  have ht₂' := ht₂
  rw [hsplit] at ht₂'
  obtain ⟨alt₀, fs₀, halt₀, hfs₀, hredI⟩ := CasesWhred.casesOn_whred_spine henv hsub hcs (by omega)
    hm₂ hcv (by rw [hrest _ (by omega)]; exact halt) ht₂'
  have hI : ∃ T, E[.nil] ⊢ alt₀.appList fs₀ : T := ⟨T, (WHRedS.defeq hE hok hredI hd2.right).right⟩
  obtain ⟨cn, us', cv, ps, hC, hind, hcidx, hps, hfs, rfl⟩ := hcv
  have hlenC : (ps ++ fs).length = cv.numParams + cv.numFields := by simp [hps, hfs]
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
    ⟨pre, maj, alt₁, extra, cn₁, cv₁, alt', extra', rfl, hfe, -⟩
  · exact simM_boxA H sr hsrc hbx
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
    rcases ErasesM.ctor_inv H hC hnN' (by simp [hps, hfs]) (fun _ => rfl) hmb with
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
    -- the fields
    have hfs' : (as'.drop cv.numParams).length = fs.length := by simp; omega
    have hok' : List.Forall₂ (FieldOKMA E B lps σ (SrcConv E B lps)) fs (as'.drop cv.numParams) := by
      refine CasesWhred.forall₂_of_getElem? hfs'.symm fun j f f' hf hf' => ?_
      obtain ⟨hsv, hfx⟩ := hfields f (List.mem_of_getElem? hf)
      have hf'' : as'[cv.numParams + j]? = some f' := by
        rw [List.getElem?_drop] at hf'; exact hf'
      have hpf' : (ps ++ fs)[cv.numParams + j]? = some f := by
        rw [List.getElem?_append_right (by omega), hps, Nat.add_sub_cancel_left]; exact hf
      have herf := hall _ _ _ hpf' hf''
      obtain ⟨f₀, hf₀, hff₀⟩ := CasesWhred.forall₂_getElem? hfs₀ hf
      exact ⟨hsv, hfx, herf, closed0M hff₀ herf⟩
    rw [← hfs] at halt''
    obtain ⟨X, tX, hXb, hXe, hXt, hXT⟩ := driveMA henv hE hsub hok' halt'' halt₀ hfs₀ hI
    have hdmb := ErasesDepsM.eval H.resDeps hdmaj hevmb
    have hdX : ErasesDepsM E B σ lenv (substl (as'.drop cv.numParams).reverse tbr) := by
      have hargs := (ErasesDepsM.mkApps_iff.1 hdmb).2
      exact ErasesDepsM.substl
        (fun x hx => hargs x (List.mem_of_mem_drop (List.mem_reverse.mp hx)))
        (hdbrs _ (List.mem_of_getElem? hbr))
    obtain ⟨vb, hvb, hevb, hnum⟩ := ihb X hXb hXt hXT hXe hdX
    refine ⟨vb, hvb, .iota (xargs := as') (cdecl := cb) rfl hevmb ?_ hbr ?_ ?_ ?_, hnum⟩
    · show (lookupCtor lenv iid cv.cidx).map _ = _
      rw [hlk]
      simp [hpf, hnpars, hnpI]
    · rw [← hlen', hlenC, hnpI, hnargs]
    · rw [hnpI, hfs', erasesAltM_length halt'']
    · simpa [iotaRed, hnpI] using hevb
  · exact absurd hfe hnF

end EraseProof.Machine
