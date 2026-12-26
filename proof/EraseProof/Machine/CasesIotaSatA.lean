import EraseProof.Machine.TabRes
import EraseProof.Machine.CasesIotaSat

/-!
# `casesIota` reduced at erasure time at a saturated special-spine alternative, over the rules
`SrcEvalMA`

`simM_casesIotaRed_satA`: `simM_casesIotaRed_sat` (`CasesIotaSat.lean`) for `SrcEvalMA`.
`OpenCasesMA5` collects the cases of the simulation that remain as hypotheses; its field `casesIota`
excludes the alternatives that `simM_casesIotaRed_satA` covers (`SatAltNE`). `simMA_ofE5` proves the
simulation from it.
-/

open Lean Erasure EraseProof AsmNat
open LcnfProof.PassB.N
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF WHRedS)

namespace EraseProof.Machine

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {σ : EvalEnv}
variable {P : List ConstantInfo} {lps : List Name} {lenv : GlobalDeclarations}

/-- **`casesOn` reduced at erasure time** (`SrcEvalMA.casesIota` under `CasesReduced`), for an
inductive other than `Nat` and a saturated special-spine alternative `c' bs` (`c'` neither
`Nat.zero` nor `Nat.succ`) no prefix of whose application to the fields is erasable: the proof of
`simM_casesIotaRed` with `erasesM_mkAppN_boxes_sat` in place of `erasesM_mkAppN_boxes`. -/
theorem simM_casesIotaRed_satA (H : MachineEnv E B lps σ lenv) (sr : SubjRedMA E B lps σ)
    (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P)
    {c : Name} {us : List Level} {iv : InductiveVal} {as fs : List Lean.Expr}
    {m mv alt v : Lean.Expr} {i : Nat}
    (hnN : iv.name ≠ ``Nat) (hred : CasesReduced iv us)
    {c' : Name} {us' : List Level} {bs : List Lean.Expr} {ar : Nat}
    (hsp : alt = mkAppN (.const c' us') bs.toArray) (har : specialArity σ c' = some ar)
    (hge : ar ≤ bs.length) (hz : c' ≠ ``Nat.zero) (hsu : c' ≠ ``Nat.succ)
    (hne : ∀ k, ¬ ErasableS E B lps .nil List.nil (mkAppN (.const c' us') (bs ++ fs.take k).toArray))
    (hcs : σ.casesOn? c = some iv) (hlen : as.length = casesArity iv)
    (hm : as[casesMajor iv]? = some m) (hmv : SrcEvalMA σ (SrcConv E B lps) m mv)
    (hcv : CtorValue σ iv.name mv i fs)
    (halt : as[casesMajor iv + 1 + i]? = some alt)
    (hv : SrcEvalMA σ (SrcConv E B lps) (mkAppN alt fs.toArray) v)
    (iha : SimM E B lps σ lenv (mkAppN alt fs.toArray) v) :
    SimM E B lps σ lenv (mkAppN (.const c us) as.toArray) v := by
  intro t tb he ⟨T, ht⟩ her hdeps
  have hok := SrcDefeq.nil_ok (E := E) (lps := lps)
  have hsrc : SrcEvalMA σ (SrcConv E B lps) (mkAppN (.const c us) as.toArray) v :=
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
  · exact simM_boxA H sr hsrc hbx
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
  subst hsp
  have hG := erasesM_mkAppN_boxes_sat har hz hsu fs bs hge halt₁ hfv hne
  obtain ⟨tA, htA, hredA⟩ := TrM.apps halt₀ hfs₀
  have htAT := (WHRedS.defeq hE hok hredA hTI).right
  rw [hfs] at hG
  rw [List.append_nil] at hdeps ⊢
  exact iha htA ⟨_, htAT⟩ hG hdeps

/-- The alternatives of `simM_casesIotaRed_satA`: a saturated special spine of a constant other
than `Nat.zero` and `Nat.succ`, no prefix of whose application to the fields is erasable. -/
def SatAltNE {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (lps : List Name)
    (σ : EvalEnv) (alt : Lean.Expr) (fs : List Lean.Expr) : Prop :=
  ∃ c' us' bs ar, alt = mkAppN (.const c' us') (bs : List Lean.Expr).toArray ∧
    specialArity σ c' = some ar ∧ ar ≤ bs.length ∧ c' ≠ ``Nat.zero ∧ c' ≠ ``Nat.succ ∧
    ∀ k, ¬ ErasableS E B lps .nil List.nil (mkAppN (.const c' us') (bs ++ fs.take k).toArray)

/-- The cases of the simulation over `SrcEvalMA` that `simMA_ofE5` takes as hypotheses. The case
`casesIota` excludes the alternatives with `SatAltNE`. -/
structure OpenCasesMA5 {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (lps : List Name)
    (σ : EvalEnv) (lenv : GlobalDeclarations) : Prop where
  /-- The `eta` case (`SrcEvalMA.eta`) at the recursor of `Nat` (false for the rule
  `ErasesM.natRec`; the other heads are proved). -/
  etaNatRec : ∀ {as : List Lean.Expr} {rv : RecursorVal}, σ.etaSpine? c us as = some e' →
      findDecl σ.decls c = some (.recInfo rv) → rv.all = [``Nat] →
      SimM E B lps σ lenv (mkAppN (.const c us) as.toArray) e'
  /-- The `casesIota` case (`SrcEvalMA.casesIota`) at a constructor value with fields or of `Nat`,
  other than a `casesOn` reduced at erasure time at an alternative that is no special spine (the
  others: `simM_casesIota0A`, `simM_casesIotaRedA`). -/
  casesIota : ∀ {as : List Lean.Expr}, ¬ (fs = List.nil ∧ iv.name ≠ ``Nat) →
      ¬ (iv.name ≠ ``Nat ∧ CasesReduced iv us ∧ ¬ SpecialSpine σ alt) →
      ¬ (iv.name ≠ ``Nat ∧ CasesReduced iv us ∧ SatAltNE E B lps σ alt fs) →
      σ.casesOn? c = some iv → as.length = casesArity iv →
      as[casesMajor iv]? = some m → SrcEvalMA σ (SrcConv E B lps) m mv → CtorValue σ iv.name mv i fs →
      as[casesMajor iv + 1 + i]? = some alt → SrcEvalMA σ (SrcConv E B lps) (mkAppN alt fs.toArray) v →
      SimM E B lps σ lenv m mv → SimM E B lps σ lenv (mkAppN alt fs.toArray) v →
      SimM E B lps σ lenv (mkAppN (.const c us) as.toArray) v
  /-- The `recIota` case (`SrcEvalMA.recIota`). -/
  recIota : ∀ {ps ms mins mvs fs rfs ihvs : List Lean.Expr}, findDecl σ.decls c = some (.recInfo rv) →
      rv.all = [T] → c = mkRecName T → σ.recBlock? rv = some ([iv], cvs) → rv.numIndices = 0 →
      recShape rv.numParams rv.numMotives rv.type (cvs.map (·.numFields)) = some (motives, minors) →
      (∀ mi ∈ minors, ∀ h ∈ mi.ihs, h.binders = []) → ps.length = rv.numParams →
      ms.length = rv.numMotives → mins.length = rv.numMinors → mins.length = mvs.length →
      (∀ (i : Nat) m mv, mins[i]? = some m → mvs[i]? = some mv → SrcEvalMA σ (SrcConv E B lps) m mv) →
      (∀ (i : Nat) m mi, mins[i]? = some m → minors[i]? = some mi →
      mi.ihs.map (fun h => (h.field, h.binders)) ≠ (List.range' (mi.fields.length - mi.ihs.length) mi.ihs.length).map (fun f => (f, [])) →
      SrcAtom m) → SrcEvalMA σ (SrcConv E B lps) maj mj → CtorValue σ T (natLitCtor mj) k fs →
      minors[k]? = some mi → mvs[k]? = some mk → (mi.ihs.mapM fun h => fs[h.field]?) = some rfs →
      rfs.length = ihvs.length → (∀ (i : Nat) f w, rfs[i]? = some f → ihvs[i]? = some w →
      SrcEvalMA σ (SrcConv E B lps) (mkAppN (.const c us) (ps ++ ms ++ mvs ++ [f]).toArray) w) →
      SrcEvalMA σ (SrcConv E B lps) (mkAppN mk (fs ++ ihvs).toArray) v →
      (∀ (i : Nat) m mv, mins[i]? = some m → mvs[i]? = some mv → SimM E B lps σ lenv m mv) →
      SimM E B lps σ lenv maj mj → (∀ (i : Nat) f w, rfs[i]? = some f → ihvs[i]? = some w →
      SimM E B lps σ lenv (mkAppN (.const c us) (ps ++ ms ++ mvs ++ [f]).toArray) w) →
      SimM E B lps σ lenv (mkAppN mk (fs ++ ihvs).toArray) v →
      SimM E B lps σ lenv (mkAppN (.const c us) (ps ++ ms ++ mins ++ [maj]).toArray) v
  /-- The `recIotaMut` case (`SrcEvalMA.recIotaMut`). -/
  recIotaMut : ∀ {ps ms mins mvs fs rfs ihvs : List Lean.Expr} {ivs : List InductiveVal} {j : Nat}, findDecl σ.decls c = some (.recInfo rv) →
      T ∈ rv.all → c = mkRecName T → σ.recBlock? rv = some (ivs, cvs) → rv.numIndices = 0 →
      (∀ iv ∈ ivs, iv.numIndices = 0) → rv.all.idxOf? T = some j →
      recShape rv.numParams rv.numMotives rv.type (cvs.map (·.numFields)) = some (motives, minors) →
      (∀ mi ∈ minors, mi.ihs.map (fun h => (h.field, h.binders)) = (List.range' (mi.fields.length - mi.ihs.length) mi.ihs.length).map fun f => (f, [])) →
      (∀ mi ∈ minors, ∀ h ∈ mi.ihs, h.member < rv.all.length) →
      (∀ T' ∈ rv.all, ∃ rv', findDecl σ.decls (mkRecName T') = some (.recInfo rv') ∧ rv'.all = rv.all ∧ recShape rv'.numParams rv'.numMotives rv'.type (cvs.map (·.numFields)) = some (motives, minors)) →
      (∀ iv ∈ ivs, ∀ iv' ∈ ivs, (arityShape iv.type).map Prod.snd = (arityShape iv'.type).map Prod.snd) →
      ps.length = rv.numParams → ms.length = rv.numMotives → mins.length = rv.numMinors →
      mins.length = mvs.length → (∀ (i : Nat) m mv, mins[i]? = some m → mvs[i]? = some mv →
      SrcEvalMA σ (SrcConv E B lps) m mv) → SrcEvalMA σ (SrcConv E B lps) maj mj →
      CtorValue σ T (natLitCtor mj) k fs →
      minors[((ivs.take j).map (·.ctors.length)).sum + k]? = some mi →
      mvs[((ivs.take j).map (·.ctors.length)).sum + k]? = some mk →
      (mi.ihs.mapM fun h => fs[h.field]?) = some rfs → rfs.length = ihvs.length →
      (∀ (i : Nat) h f w, mi.ihs[i]? = some h → rfs[i]? = some f → ihvs[i]? = some w →
      SrcEvalMA σ (SrcConv E B lps) (mkAppN (.const (mkRecName (rv.all.getD h.member .anonymous)) us) (ps ++ ms ++ mvs ++ [f]).toArray) w) →
      SrcEvalMA σ (SrcConv E B lps) (mkAppN mk (fs ++ ihvs).toArray) v →
      (∀ (i : Nat) m mv, mins[i]? = some m → mvs[i]? = some mv → SimM E B lps σ lenv m mv) →
      SimM E B lps σ lenv maj mj → (∀ (i : Nat) h f w, mi.ihs[i]? = some h → rfs[i]? = some f →
      ihvs[i]? = some w →
      SimM E B lps σ lenv (mkAppN (.const (mkRecName (rv.all.getD h.member .anonymous)) us) (ps ++ ms ++ mvs ++ [f]).toArray) w) →
      SimM E B lps σ lenv (mkAppN mk (fs ++ ihvs).toArray) v →
      SimM E B lps σ lenv (mkAppN (.const c us) (ps ++ ms ++ mins ++ [maj]).toArray) v

/-- The case `casesIota` for every alternative, from the field `casesIota` of `OpenCasesMA5` and
`simM_casesIotaRed_satA`. -/
theorem simM_casesIota_5 (H : MachineEnv E B lps σ lenv) (sr : SubjRedMA E B lps σ)
    (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P)
    (O : OpenCasesMA5 E B lps σ lenv)
    {c : Name} {us : List Level} {iv : InductiveVal} {as fs : List Lean.Expr}
    {m mv alt v : Lean.Expr} {i : Nat}
    (h0 : ¬ (fs = List.nil ∧ iv.name ≠ ``Nat))
    (h0' : ¬ (iv.name ≠ ``Nat ∧ CasesReduced iv us ∧ ¬ SpecialSpine σ alt))
    (hcs : σ.casesOn? c = some iv) (hlen : as.length = casesArity iv)
    (hm : as[casesMajor iv]? = some m) (hmv : SrcEvalMA σ (SrcConv E B lps) m mv)
    (hcv : CtorValue σ iv.name mv i fs)
    (halt : as[casesMajor iv + 1 + i]? = some alt)
    (hv : SrcEvalMA σ (SrcConv E B lps) (mkAppN alt fs.toArray) v)
    (ihm : SimM E B lps σ lenv m mv)
    (iha : SimM E B lps σ lenv (mkAppN alt fs.toArray) v) :
    SimM E B lps σ lenv (mkAppN (.const c us) as.toArray) v := by
  by_cases hs : iv.name ≠ ``Nat ∧ CasesReduced iv us ∧ SatAltNE E B lps σ alt fs
  · obtain ⟨hN, hred, c', us', bs, ar, rfl, har, hge, hz, hsu, hne⟩ := hs
    exact simM_casesIotaRed_satA H sr henv hE hsub hN hred rfl har hge hz hsu hne hcs hlen hm
      hmv hcv halt hv iha
  · exact O.casesIota h0 h0' hs hcs hlen hm hmv hcv halt hv ihm iha

/-- **The simulation over `SrcEvalMA` under `EtaTotal`**, from `OpenCasesMA5`. -/
theorem simMA_ofE5 (H : MachineEnv E B lps σ lenv) (hT : EtaTotal σ) (O : OpenCasesMA5 E B lps σ lenv)
    (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P) (hB : BoolDecl σ)
    (hinj : KernameInj σ.decls) (hbinj : BlockNamesInj σ.decls) (harity : ArityTypes σ.decls)
    {e v : Lean.Expr}
    (hev : SrcEvalMA σ (SrcConv E B lps) e v) : SimM E B lps σ lenv e v :=
  have sr : SubjRedMA E B lps σ := subjRedMA_holds H (natLitSound_of H.natBinds) henv hE hsub
  simMA_ofE4 H hT
    { etaNatRec := O.etaNatRec
      casesIota := fun h0 h0' hcs hlen hm hmv hcv halt hv ihm iha =>
        simM_casesIota_5 H sr henv hE hsub O h0 h0' hcs hlen hm hmv hcv halt hv ihm iha
      recIota := O.recIota
      recIotaMut := O.recIotaMut }
    henv hE hsub hB hinj hbinj harity hev


end EraseProof.Machine
