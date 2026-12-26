import EraseProof.Machine.SimMACases6
import EraseProof.Machine.CasesSuccOver
import EraseProof.Machine.EtaTotalEnv

/-!
# `casesLitSucc` under `EtaTotal` over the corrected rules

`simM_casesLitSucc_ET`: the case `casesLitSucc` at a special-spine alternative, in an environment
with `EtaTotal`, for `SrcEvalMA`: the alternatives `ShortAltM2` (`simM_casesLitSucc_etaA`, no binder
named `limbs`), `SatAltM` (`simM_casesLitSucc_satA`), `CtorOverAltM`
(`simM_casesLitSucc_ctorOverA`), and no other (`casesLitSucc_rest`, `not_restAltM`). Hence
`OpenCasesMA3` (`OpenCasesMA` without `casesLitSucc`) and `simMA_ofE`. Under `EtaTotal`, the open
cases of the simulation over the corrected rules are `etaNatRec`, `casesIota`, `recIota`,
`recIotaMut` and `appCongTable` above the operation's arity. `EtaTotal` holds on the closures of
two test programs (`etaTotal_ble`, `etaTotal_ops`).
-/

open Lean Erasure EraseProof AsmNat
open LcnfProof.PassB.N
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF WHRed WHRedS)
open EraseProof.SrcDefeq

namespace EraseProof.Machine

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
  {lps : List Name} {σ : EvalEnv} {lenv : GlobalDeclarations}

/-- **`Nat.casesOn` on `k + 1` at a constructor alternative with at least its parameters and
fields**: vacuous (the over-applied `Nat.zero`/`Nat.succ` spines among them). -/
theorem simM_casesLitSucc_ctorOverA (henv : ProgEnv P ζ E B) (hE : EnvWF E)
    (hsub : SubEnv σ.decls P) (sr : SubjRedMA E B lps σ) {c : Name} {us : List Level}
    {iv : InductiveVal} {as : List Lean.Expr} {m alt v : Lean.Expr} {k : Nat}
    (hct : CtorOverAltM σ alt)
    (hcs : σ.casesOn? c = some iv) (hnat : iv.name = ``Nat) (hlen : as.length = casesArity iv)
    (hm : as[casesMajor iv]? = some m)
    (hmv : SrcEvalMA σ (SrcConv E B lps) m (.lit (.natVal (k + 1))))
    (halt : as[casesMajor iv + 2]? = some alt) :
    SimM E B lps σ lenv (mkAppN (.const c us) as.toArray) v := by
  intro t tb he ⟨T, ht⟩ _ _
  have hok := SrcDefeq.nil_ok (E := E) (lps := lps)
  have hS : SrcDefeq.Sound E B lps m (.lit (.natVal (k + 1))) := fun he ht => sr he ht hmv
  obtain ⟨t₂, ht₂, hd2⟩ := SrcDefeq.major_congr henv hE hsub hcs hm hS he ht
  have hj : casesMajor iv + 1 < as.length := by
    have := (List.getElem?_eq_some_iff.mp halt).1; omega
  obtain ⟨args, a, hsplit, hlen₂, hm₂, hrest⟩ := SrcDefeq.split_set (.lit (.natVal (k + 1))) hj
  rw [hsplit] at ht₂
  obtain ⟨alt₂, alt₀, fs', halt₂, halt₀, hfs', hred'⟩ :=
    CasesWhred.casesOnLit_whred_spine henv hsub hcs hnat (by omega) hm₂ ht₂
  have h2 : casesMajor iv + 1 + min (k + 1) 1 = casesMajor iv + 2 := by omega
  rw [h2, hrest _ (by omega), halt, Option.some.injEq] at halt₂
  subst halt₂
  simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hfs'
  obtain ⟨k₀, rfl⟩ : ∃ k₀, fs' = [k₀] := by
    cases hfs' with
    | cons _ hr => cases hr; exact ⟨_, rfl⟩
  have hd4 := WHRedS.defeq hE hok hred' hd2.right
  have happ : E[.nil] ⊢ .app alt₀ k₀ : T := by simpa [Metalean.Expr.appList] using hd4.right
  obtain ⟨X, Y, hl, -, -⟩ := happ.app_inv
  obtain ⟨c', us', bs, cv, rfl, hC, hlenC⟩ := hct
  obtain ⟨ι, η, s, c₀, ls, ps, fds, rfs, rest, rfl⟩ := ctorNode_tr_over henv hsub hC hlenC halt₀
  exact (appList_ctor_not_pi hE rest hl).elim

/-- **`casesLitSucc` at a special-spine alternative under `EtaTotal`**, for `SrcEvalMA`. -/
theorem simM_casesLitSucc_ET (H : MachineEnv E B lps σ lenv) (sr : SubjRedMA E B lps σ)
    (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P) (hT : EtaTotal σ)
    {c : Name} {us : List Level} {iv : InductiveVal} {m alt v : Lean.Expr} {k : Nat}
    {as : List Lean.Expr} (hsp : SpecialSpine σ alt)
    (hcs : σ.casesOn? c = some iv) (hnat : iv.name = ``Nat) (hlen : as.length = casesArity iv)
    (hm : as[casesMajor iv]? = some m)
    (hmv : SrcEvalMA σ (SrcConv E B lps) m (.lit (.natVal (k + 1))))
    (halt : as[casesMajor iv + 2]? = some alt)
    (hv : SrcEvalMA σ (SrcConv E B lps) (.app alt (.lit (.natVal k))) v)
    (ihm : SimM E B lps σ lenv m (.lit (.natVal (k + 1))))
    (iha : SimM E B lps σ lenv (.app alt (.lit (.natVal k))) v) :
    SimM E B lps σ lenv (mkAppN (.const c us) as.toArray) v := by
  by_cases hs : ShortAltM2 σ alt
  · obtain ⟨c', us', bs, x, A, b, bi, hfn, heta⟩ := hs
    exact simM_casesLitSucc_etaA H sr henv hE hsub hfn heta (binderNameOf_ne_limbs x) hcs hnat hlen
      hm hmv halt hv ihm iha
  by_cases hsat : SatAltM σ alt
  · obtain ⟨c', us', bs, ar, hfn, har, hge, hz, hsu⟩ := hsat
    exact simM_casesLitSucc_satA H sr henv hE hsub hfn har hge hz hsu hcs hnat hlen hm hmv halt hv
      ihm iha
  by_cases hco : CtorOverAltM σ alt
  · exact simM_casesLitSucc_ctorOverA henv hE hsub sr hco hcs hnat hlen hm hmv halt
  exact absurd (casesLitSucc_rest H.natDecl hsp hs hsat hco) (not_restAltM hT)

/-- The open cases of the simulation over `SrcEvalMA` under `EtaTotal`: `OpenCasesMA` without
`casesLitSucc`. -/
structure OpenCasesMA3 {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (lps : List Name)
    (σ : EvalEnv) (lenv : GlobalDeclarations) : Prop where
  /-- The `eta` case (`SrcEvalMA.eta`) at the recursor of `Nat` (false as `ErasesM.natRec` stands;
  the other heads: `simM_etaA`). -/
  etaNatRec : ∀ {as : List Lean.Expr} {rv : RecursorVal}, σ.etaSpine? c us as = some e' →
      findDecl σ.decls c = some (.recInfo rv) → rv.all = [``Nat] →
      SimM E B lps σ lenv (mkAppN (.const c us) as.toArray) e'
  /-- The `casesIota` case (`SrcEvalMA.casesIota`) at a constructor value with fields or of `Nat`,
  other than a `casesOn` reduced at erasure time at an alternative that is no special spine (the
  others: `simM_casesIota0A`, `simM_casesIotaRedA`). -/
  casesIota : ∀ {as : List Lean.Expr}, ¬ (fs = List.nil ∧ iv.name ≠ ``Nat) →
      ¬ (iv.name ≠ ``Nat ∧ CasesReduced iv us ∧ ¬ SpecialSpine σ alt) →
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
  /-- The `appCong` case (`SrcEvalMA.appCong`) at a head whose value is a spine of a table constant
  and an application above the operation's arity (at the arity the corrected `appCong` does not
  apply, `kernelFull_app_of_table`; the partial applications: `simM_appCongPartialA`; the other
  heads: `simM_appCongA`). -/
  appCongTable : ∀ {c : Name} {us : List Level} {op : NatOp}, f'.getAppFn = .const c us →
      kernelOp? c = some op → op.ar < f'.getAppNumArgs + 1 → ¬ ShortSpine σ (.app f a) → ¬ KernelFull (.app f' a') → SrcEvalMA σ (SrcConv E B lps) f f' →
      ¬ BlocksCong σ f' → SrcEvalMA σ (SrcConv E B lps) a a' → SimM E B lps σ lenv f f' →
      SimM E B lps σ lenv a a' → SimM E B lps σ lenv (.app f a) (.app f' a')

/-- **The simulation over `SrcEvalMA` under `EtaTotal`**, from `OpenCasesMA3`. -/
theorem simMA_ofE (H : MachineEnv E B lps σ lenv) (hT : EtaTotal σ) (O : OpenCasesMA3 E B lps σ lenv)
    (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P) (hB : BoolDecl σ)
    (hinj : KernameInj σ.decls) (hbinj : BlockNamesInj σ.decls) (harity : ArityTypes σ.decls)
    {e v : Lean.Expr}
    (hev : SrcEvalMA σ (SrcConv E B lps) e v) : SimM E B lps σ lenv e v :=
  have sr : SubjRedMA E B lps σ := subjRedMA_holds H (natLitSound_of H.natBinds) henv hE hsub
  simMA_of H
    { etaNatRec := O.etaNatRec
      casesIota := O.casesIota
      casesLitSucc := fun hsp h1 h2 h3 h4 h5 h6 h7 i1 i2 =>
        simM_casesLitSucc_ET H sr henv hE hsub hT hsp h1 h2 h3 h4 h5 h6 h7 i1 i2
      recIota := O.recIota
      recIotaMut := O.recIotaMut
      appCongTable := O.appCongTable }
    henv hE hsub hB hinj hbinj harity hev

end EraseProof.Machine
