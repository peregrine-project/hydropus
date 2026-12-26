import EraseProof.Machine.NoLimbs

/-!
# K1 at `nat := .machine`: the simulation for programs without `limbs` binders

`simM_nl`: the induction of `simM_of` (`Machine/Main.lean`) for a term without a binder named
`limbs`, in an environment whose declarations have none (`NoLimbsEnv`): the value has none
either, so the λ of `beta` and of `quotLift` is no encoding of a number, and the open cases are
those of `OpenCasesM` without its two cases for `limbs` binders (`OpenCasesNL`).
`erases_correct_M_nl` is the corrected simulation statement for such programs.

Counterpart: MetaRocq `erases_correct` (`erasure/theories/ErasureCorrectness.v:51`).
-/

open Lean Erasure EraseProof AsmNat
open LcnfProof.PassB.N
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)
open Pipeline

namespace EraseProof.Machine

/-- **The open cases for programs without `limbs` binders** (`OpenCasesM` without the cases of
β and `Quot.lift` at a `limbs` binder). -/
structure OpenCasesNL {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (lps : List Name)
    (σ : EvalEnv) (lenv : GlobalDeclarations) : Prop where
  /-- The `eta` case (`SrcEvalM.eta`) at the recursor of `Nat` (false as `ErasesM.natRec` stands). -/
  etaNatRec : ∀ {as : List Lean.Expr} {rv : RecursorVal}, σ.etaSpine? c us as = some e' →
      findDecl σ.decls c = some (.recInfo rv) → rv.all = [``Nat] →
      SimM E B lps σ lenv (mkAppN (.const c us) as.toArray) e'
  /-- The `casesIota` case (`SrcEvalM.casesIota`) at a constructor value with fields or of `Nat`,
  other than a `casesOn` reduced at erasure time at an alternative that is no special spine (the
  others: `simM_casesIota0`, `simM_casesIotaRed`). -/
  casesIota : ∀ {as : List Lean.Expr}, ¬ (fs = List.nil ∧ iv.name ≠ ``Nat) →
      ¬ (iv.name ≠ ``Nat ∧ CasesReduced iv us ∧ ¬ SpecialSpine σ alt) →
      σ.casesOn? c = some iv → as.length = casesArity iv →
      as[casesMajor iv]? = some m → SrcEvalM σ (SrcConv E B lps) m mv → CtorValue σ iv.name mv i fs →
      as[casesMajor iv + 1 + i]? = some alt → SrcEvalM σ (SrcConv E B lps) (mkAppN alt fs.toArray) v →
      SimM E B lps σ lenv m mv → SimM E B lps σ lenv (mkAppN alt fs.toArray) v →
      SimM E B lps σ lenv (mkAppN (.const c us) as.toArray) v
  /-- The `casesLitSucc` case (`SrcEvalM.casesLitSucc`) at a successor alternative that is a special
  spine, neither a short spine that η-expands, nor a `SatAltM` one, nor a saturated constructor
  spine. -/
  casesLitSucc : ∀ {as : List Lean.Expr}, SpecialSpine σ alt → ¬ ShortAltM σ alt →
      ¬ SatAltM σ alt → ¬ CtorSatAltM σ alt →
      σ.casesOn? c = some iv → iv.name = ``Nat →
      as.length = casesArity iv → as[casesMajor iv]? = some m →
      SrcEvalM σ (SrcConv E B lps) m (.lit (.natVal (k + 1))) → as[casesMajor iv + 2]? = some alt →
      SrcEvalM σ (SrcConv E B lps) (.app alt (.lit (.natVal k))) v →
      SimM E B lps σ lenv m (.lit (.natVal (k + 1))) →
      SimM E B lps σ lenv (.app alt (.lit (.natVal k))) v →
      SimM E B lps σ lenv (mkAppN (.const c us) as.toArray) v
  /-- The `recIota` case (`SrcEvalM.recIota`). -/
  recIota : ∀ {ps ms mins mvs fs rfs ihvs : List Lean.Expr}, findDecl σ.decls c = some (.recInfo rv) →
      rv.all = [T] → c = mkRecName T → σ.recBlock? rv = some ([iv], cvs) → rv.numIndices = 0 →
      recShape rv.numParams rv.numMotives rv.type (cvs.map (·.numFields)) = some (motives, minors) →
      (∀ mi ∈ minors, ∀ h ∈ mi.ihs, h.binders = []) → ps.length = rv.numParams →
      ms.length = rv.numMotives → mins.length = rv.numMinors → mins.length = mvs.length →
      (∀ (i : Nat) m mv, mins[i]? = some m → mvs[i]? = some mv → SrcEvalM σ (SrcConv E B lps) m mv) →
      (∀ (i : Nat) m mi, mins[i]? = some m → minors[i]? = some mi →
      mi.ihs.map (fun h => (h.field, h.binders)) ≠ (List.range' (mi.fields.length - mi.ihs.length) mi.ihs.length).map (fun f => (f, [])) →
      SrcAtom m) → SrcEvalM σ (SrcConv E B lps) maj mj → CtorValue σ T (natLitCtor mj) k fs →
      minors[k]? = some mi → mvs[k]? = some mk → (mi.ihs.mapM fun h => fs[h.field]?) = some rfs →
      rfs.length = ihvs.length → (∀ (i : Nat) f w, rfs[i]? = some f → ihvs[i]? = some w →
      SrcEvalM σ (SrcConv E B lps) (mkAppN (.const c us) (ps ++ ms ++ mvs ++ [f]).toArray) w) →
      SrcEvalM σ (SrcConv E B lps) (mkAppN mk (fs ++ ihvs).toArray) v →
      (∀ (i : Nat) m mv, mins[i]? = some m → mvs[i]? = some mv → SimM E B lps σ lenv m mv) →
      SimM E B lps σ lenv maj mj → (∀ (i : Nat) f w, rfs[i]? = some f → ihvs[i]? = some w →
      SimM E B lps σ lenv (mkAppN (.const c us) (ps ++ ms ++ mvs ++ [f]).toArray) w) →
      SimM E B lps σ lenv (mkAppN mk (fs ++ ihvs).toArray) v →
      SimM E B lps σ lenv (mkAppN (.const c us) (ps ++ ms ++ mins ++ [maj]).toArray) v
  /-- The `recIotaMut` case (`SrcEvalM.recIotaMut`). -/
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
      SrcEvalM σ (SrcConv E B lps) m mv) → SrcEvalM σ (SrcConv E B lps) maj mj →
      CtorValue σ T (natLitCtor mj) k fs →
      minors[((ivs.take j).map (·.ctors.length)).sum + k]? = some mi →
      mvs[((ivs.take j).map (·.ctors.length)).sum + k]? = some mk →
      (mi.ihs.mapM fun h => fs[h.field]?) = some rfs → rfs.length = ihvs.length →
      (∀ (i : Nat) h f w, mi.ihs[i]? = some h → rfs[i]? = some f → ihvs[i]? = some w →
      SrcEvalM σ (SrcConv E B lps) (mkAppN (.const (mkRecName (rv.all.getD h.member .anonymous)) us) (ps ++ ms ++ mvs ++ [f]).toArray) w) →
      SrcEvalM σ (SrcConv E B lps) (mkAppN mk (fs ++ ihvs).toArray) v →
      (∀ (i : Nat) m mv, mins[i]? = some m → mvs[i]? = some mv → SimM E B lps σ lenv m mv) →
      SimM E B lps σ lenv maj mj → (∀ (i : Nat) h f w, mi.ihs[i]? = some h → rfs[i]? = some f →
      ihvs[i]? = some w →
      SimM E B lps σ lenv (mkAppN (.const (mkRecName (rv.all.getD h.member .anonymous)) us) (ps ++ ms ++ mvs ++ [f]).toArray) w) →
      SimM E B lps σ lenv (mkAppN mk (fs ++ ihvs).toArray) v →
      SimM E B lps σ lenv (mkAppN (.const c us) (ps ++ ms ++ mins ++ [maj]).toArray) v
  /-- The `appCong` case (`SrcEvalM.appCong`) at a head whose value is a spine of a table constant
  and an application that reaches the operation's arity (this case is false as stated; the other
  heads: `simM_appCong`). -/
  appCongTable : ∀ {c : Name} {us : List Level} {op : NatOp}, f'.getAppFn = .const c us →
      kernelOp? c = some op → op.ar ≤ f'.getAppNumArgs + 1 → ¬ ShortSpine σ (.app f a) → ¬ KernelFull (.app f a) → SrcEvalM σ (SrcConv E B lps) f f' →
      ¬ BlocksCong σ f' → SrcEvalM σ (SrcConv E B lps) a a' → SimM E B lps σ lenv f f' →
      SimM E B lps σ lenv a a' → SimM E B lps σ lenv (.app f a) (.app f' a')


variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
  {lps : List Name} {σ : EvalEnv} {lenv : GlobalDeclarations}

/-- The values of arguments without `limbs` binders have none. -/
theorem noLimbs_vals {as ws : List Lean.Expr} {Q : Lean.Expr → Lean.Expr → Prop}
    (hlen : as.length = ws.length)
    (ih : ∀ (i : Nat) a w, as[i]? = some a → ws[i]? = some w → NoLimbs a → NoLimbs w ∧ Q a w)
    (has : ∀ a ∈ as, NoLimbs a) : ∀ w ∈ ws, NoLimbs w := by
  intro w hw
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
  have ha : as[i]? = some as[i] := List.getElem?_eq_getElem (by omega)
  exact (ih i _ _ ha (List.getElem?_eq_getElem hi) (has _ (List.mem_of_getElem? ha))).1

theorem noLimbs_unfold {σ : EvalEnv} (hσ : NoLimbsEnv σ) {c : Name} {ci : ConstantInfo}
    {body : Lean.Expr} (h : σ.unfold? c = some (ci, body)) : NoLimbs body := by
  unfold EvalEnv.unfold? at h
  split at h
  · rename_i d hd
    split at h
    · cases h
    · cases h; exact (hσ _ _ hd).2.1 d rfl
  · cases h

theorem noLimbs_res {r : AsmNat.NatRes} {w : Lean.Expr} (h : resExpr r = some w) : NoLimbs w := by
  cases r <;> simp only [resExpr, Option.some.injEq, reduceCtorEq] at h <;> subst h <;> trivial

/-- **The induction on `SrcEvalM` for programs without `limbs` binders**: the value has no
`limbs` binder, and the motive `SimM` holds, from the open cases without the two `limbs` cases. -/
theorem simM_nl (H : MachineEnv E B lps σ lenv) (O : OpenCasesNL E B lps σ lenv)
    (sr : SubjRedM E B lps σ) (hσ : NoLimbsEnv σ)
    (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P) (hB : BoolDecl σ)
    (hinj : KernameInj σ.decls) (hbinj : BlockNamesInj σ.decls) (harity : ArityTypes σ.decls)
    {e v : Lean.Expr}
    (hev : SrcEvalM σ (SrcConv E B lps) e v) : NoLimbs e → NoLimbs v ∧ SimM E B lps σ lenv e v := by
  have mem : ∀ {l : List Lean.Expr} {i : Nat} {x : Lean.Expr}, l[i]? = some x → x ∈ l :=
    fun h => List.mem_of_getElem? h
  have args : ∀ {c : Name} {us : List Level} {as : List Lean.Expr},
      NoLimbs (mkAppN (.const c us) as.toArray) → ∀ a ∈ as, NoLimbs a :=
    fun h => (noLimbs_mkAppN.1 h).2
  induction hev with
  | @beta f a n A b bi a' v h1 h2 h3 h4 i1 i2 i3 =>
    intro hnl
    obtain ⟨nf, sf⟩ := i1 hnl.1
    obtain ⟨na, sa⟩ := i2 hnl.2
    obtain ⟨nb, sb⟩ := i3 (noLimbs_inst na nf.2.2)
    exact ⟨nb, simM_beta H sr henv hE hsub hB h1 nf.1 h2 h3 h4 sf sa sb⟩
  | zeta h1 h2 i1 i2 =>
    intro hnl
    obtain ⟨nv, sv⟩ := i1 hnl.2.1
    obtain ⟨nb, sb⟩ := i2 (noLimbs_inst nv hnl.2.2)
    exact ⟨nb, simM_zeta H sr (valueSpecial H.table hB) H.resDeps henv hE hsub h1 h2 sv sb⟩
  | delta h1 h2 h3 i1 =>
    intro _
    obtain ⟨nb, sb⟩ := i1 (noLimbs_instLevels (noLimbs_unfold hσ h2))
    exact ⟨nb, simM_delta H sr henv hE hsub hinj h1 h2 h3 sb⟩
  | deltaRec h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 i1 i2 =>
    intro hnl
    have has := args hnl
    have hvs := noLimbs_vals h10 i1 has
    obtain ⟨nb, sb⟩ := i2 (noLimbs_mkAppN.2 ⟨noLimbs_instLevels ((hσ _ _ h2).2.2 _ h7), hvs⟩)
    exact ⟨nb, simM_deltaRec H sr henv hE hsub hinj h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
      (fun i a w ha hw => (i1 i a w ha hw (has a (mem ha))).2) sb⟩
  | constAtom h1 => exact fun hnl => ⟨hnl, simM_constAtom h1⟩
  | @eta c us e' as h1 =>
    intro hnl
    refine ⟨noLimbs_etaSpine hσ h1 (args hnl), ?_⟩
    by_cases hr : ∃ rv, findDecl σ.decls c = some (.recInfo rv) ∧ rv.all = [``Nat]
    · obtain ⟨rv, hrv, hall⟩ := hr
      exact O.etaNatRec h1 hrv hall
    · exact simM_eta H sr h1 fun rv hrv hall => hr ⟨rv, hrv, hall⟩
  | ctor h1 h2 h3 h4 h5 i1 =>
    intro hnl
    have has := args hnl
    exact ⟨noLimbs_mkAppN.2 ⟨trivial, noLimbs_vals h4 i1 has⟩,
      simM_ctor H sr henv hsub hbinj h1 h2 h3 h4 h5
        fun i a w ha hw => (i1 i a w ha hw (has a (mem ha))).2⟩
  | casesIota h1 h2 h3 h4 h5 h6 h7 i1 i2 =>
    intro hnl
    have has := args hnl
    obtain ⟨nmv, smv⟩ := i1 (has _ (mem h3))
    obtain ⟨nv, sv⟩ := i2 (noLimbs_mkAppN.2 ⟨has _ (mem h6), noLimbs_ctorValue h5 nmv⟩)
    exact ⟨nv, simM_casesIota_or H sr henv hE hsub hbinj harity
      (fun h0 h0' => O.casesIota h0 h0' h1 h2 h3 h4 h5 h6 h7 smv sv)
      h1 h2 h3 h4 h5 h6 h7 smv sv⟩
  | casesLitZero h1 h2 h3 h4 h5 h6 h7 i1 i2 =>
    intro hnl
    have has := args hnl
    obtain ⟨-, sm⟩ := i1 (has _ (mem h4))
    obtain ⟨nv, sv⟩ := i2 (has _ (mem h6))
    exact ⟨nv, simM_casesLitZero H sr henv hsub h1 h2 h3 h4 h5 h6 h7 sm sv⟩
  | casesLitSucc h1 h2 h3 h4 h5 h6 h7 i1 i2 =>
    intro hnl
    have has := args hnl
    obtain ⟨-, sm⟩ := i1 (has _ (mem h4))
    obtain ⟨nv, sv⟩ := i2 ⟨has _ (mem h6), trivial⟩
    exact ⟨nv, (Classical.em (SpecialSpine σ _)).elim
      (fun hs => simM_casesLitSucc_or H sr henv hE hsub
        (fun hn hn' hn'' => O.casesLitSucc hs hn hn' hn'' h1 h2 h3 h4 h5 h6 h7 sm sv)
        h1 h2 h3 h4 h5 h6 h7 sm sv)
      (fun hs => simM_casesLitSucc H sr henv hE hsub hs h1 h2 h3 h4 h5 h6 h7 sm sv)⟩
  | casesProof h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 i1 i2 =>
    intro hnl
    have has := args hnl
    obtain ⟨-, sm⟩ := i1 (has _ (mem h3))
    obtain ⟨nv, sv⟩ := i2 (has _ (mem h14))
    exact ⟨nv, simM_casesProof H sr henv hsub h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
      sm sv⟩
  | quotMk h1 h2 h3 i1 =>
    intro hnl
    have has := args hnl
    obtain ⟨na, sa⟩ := i1 (has _ (by simp))
    refine ⟨noLimbs_mkAppN.2 ⟨trivial, fun x hx => ?_⟩, simM_quotMk H sr henv hsub h1 h2 h3 sa⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact has _ (by simp)
    · exact has _ (by simp)
    · exact na
  | quotLift h1 h2 h3 h4 h5 h6 h7 i1 i2 i3 =>
    intro hnl
    have has := args hnl
    obtain ⟨nf, sf⟩ := i1 (has _ (by simp))
    obtain ⟨nq, sq⟩ := i2 (has _ (by simp))
    obtain ⟨nb, sb⟩ := i3 (noLimbs_inst ((noLimbs_mkAppN.1 nq).2 _ (by simp)) nf.2.2)
    exact ⟨nb, simM_quotLift H sr hB henv hE hsub nf.1 h1 h2 h3 h4 h5 h6 h7 sf sq sb⟩
  | recIota h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21
      i1 i2 i3 i4 =>
    intro hnl
    have has := args hnl
    have hmvs := noLimbs_vals h11 i1 (fun a ha => has a (by simp [ha]))
    obtain ⟨nmj, smj⟩ := i2 (has _ (by simp))
    have hfs := noLimbs_ctorValue h15 (noLimbs_natLitCtor nmj)
    have hrfs : ∀ f ∈ _, NoLimbs f := fun f hf => by
      obtain ⟨h, -, hh⟩ := EraseProof.Restrict.mem_mapM h18 f hf
      exact hfs f (mem hh)
    have hrec : ∀ (i : Nat) f w, _ → _ → NoLimbs w ∧ _ := fun i f w h1' h2' =>
      i3 i f w h1' h2' (noLimbs_mkAppN.2 ⟨trivial, fun y hy => by
        simp only [List.mem_append, List.mem_singleton] at hy
        rcases hy with ((hy | hy) | hy) | hy
        · exact has y (by simp [hy])
        · exact has y (by simp [hy])
        · exact hmvs y hy
        · exact hy ▸ hrfs f (mem h1')⟩)
    obtain ⟨nv, sv⟩ := i4 (noLimbs_mkAppN.2 ⟨hmvs _ (mem h17), fun x hx => by
      rcases List.mem_append.1 hx with hx | hx
      · exact hfs x hx
      · exact noLimbs_vals h19 (fun i f w h1' h2' _ => hrec i f w h1' h2') hrfs x hx⟩)
    exact ⟨nv, O.recIota h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21
      (fun i m mv h1' h2' => (i1 i m mv h1' h2' (has m (by simp [mem h1']))).2) smj
      (fun i f w h1' h2' => (hrec i f w h1' h2').2) sv⟩
  | @recIotaMut c rv T cvs motives minors maj mj k mi mk us v ps ms mins mvs fs rfs ihvs ivs j
      h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22
      h23 h24 h25 i1 i2 i3 i4 =>
    intro hnl
    have has := args hnl
    have hmvs := noLimbs_vals h16 i1 (fun a ha => has a (by simp [ha]))
    obtain ⟨nmj, smj⟩ := i2 (has _ (by simp))
    have hfs := noLimbs_ctorValue h19 (noLimbs_natLitCtor nmj)
    have hrfs : ∀ f ∈ rfs, NoLimbs f := fun f hf => by
      obtain ⟨h, -, hh⟩ := EraseProof.Restrict.mem_mapM h22 f hf
      exact hfs f (mem hh)
    have hrec : ∀ (i : Nat) (h : RecIH) f w, mi.ihs[i]? = some h → rfs[i]? = some f →
        ihvs[i]? = some w → NoLimbs w ∧
          SimM E B lps σ lenv (mkAppN (.const (mkRecName (rv.all.getD h.member .anonymous)) us)
            (ps ++ ms ++ mvs ++ [f]).toArray) w := fun i h f w e1 e2 e3 =>
      i3 i h f w e1 e2 e3 (noLimbs_mkAppN.2 ⟨trivial, fun y hy => by
        simp only [List.mem_append, List.mem_singleton] at hy
        rcases hy with ((hy | hy) | hy) | hy
        · exact has y (by simp [hy])
        · exact has y (by simp [hy])
        · exact hmvs y hy
        · exact hy ▸ hrfs f (mem e2)⟩)
    have hihvs : ∀ w ∈ ihvs, NoLimbs w := by
      intro w hw
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
      obtain ⟨hl, hget⟩ := EraseProof.Restrict.mapM_get' h22
      have hi2 : i < mi.ihs.length := by omega
      obtain ⟨f, hf, -⟩ := hget i _ (List.getElem?_eq_getElem hi2)
      exact (hrec i _ f _ (List.getElem?_eq_getElem hi2) hf (List.getElem?_eq_getElem hi)).1
    obtain ⟨nv, sv⟩ := i4 (noLimbs_mkAppN.2 ⟨hmvs _ (mem h21), fun x hx => by
      rcases List.mem_append.1 hx with hx | hx
      · exact hfs x hx
      · exact hihvs x hx⟩)
    exact ⟨nv, O.recIotaMut h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20
      h21 h22 h23 h24 h25
      (fun i m mv h1' h2' => (i1 i m mv h1' h2' (has m (by simp [mem h1']))).2) smj
      (fun i h f w e1 e2 e3 => (hrec i h f w e1 e2 e3).2) sv⟩
  | recIotaNested _ _ hind hnn => exact absurd (SrcDefeq.numNested_eq_zero henv hsub hind) hnn
  | proj h1 h2 h3 i1 =>
    intro hnl
    obtain ⟨nm, sm⟩ := i1 hnl
    exact ⟨noLimbs_ctorValue h2 nm _ (mem h3), simM_proj H sr henv hE hsub hB hbinj h1 h2 h3 sm⟩
  | projProp h1 h2 h3 i1 =>
    intro hnl
    obtain ⟨nm, sm⟩ := i1 hnl
    exact ⟨nm, simM_projProp H sr henv hE hsub hbinj h1 h2 h3 sm⟩
  | lit => exact fun _ => ⟨trivial, simM_lit H _⟩
  | @appCong f a f' a' h1 h2 h3 h4 h5 i1 i2 =>
    intro hnl
    obtain ⟨nf, sf⟩ := i1 hnl.1
    obtain ⟨na, sa⟩ := i2 hnl.2
    refine ⟨⟨nf, na⟩, ?_⟩
    by_cases ht : ∃ c us op, f'.getAppFn = .const c us ∧ kernelOp? c = some op
    · obtain ⟨c, us, op, hfn, hk⟩ := ht
      by_cases hp : f'.getAppNumArgs + 1 < op.ar
      · exact simM_appCongPartial H sr henv hE hsub h1 h2 h3 h4 h5 hfn hk hp sf sa
      · exact O.appCongTable hfn hk (by omega) h1 h2 h3 h4 h5 sf sa
    · exact simM_appCong H sr henv hE hsub hB h1 h2 h3 h4 h5 ht sf sa
  | mdata h1 i1 =>
    intro hnl
    obtain ⟨nv, sv⟩ := i1 hnl
    exact ⟨nv, simM_mdata H sr h1 sv⟩
  | atom h1 => exact fun hnl => ⟨hnl, simM_atom h1⟩
  | kernelConst h1 => exact fun hnl => ⟨hnl, simM_kernelConst H sr h1⟩
  | kernelOp h1 h2 h3 h4 h5 i1 =>
    intro hnl
    have has := args hnl
    exact ⟨noLimbs_res h5, simM_kernelOp H sr hE hB h1 h2 h3 h4 h5
      fun i a x ha hx => (i1 i a x ha hx (has a (mem ha))).2⟩
  | natZero => exact fun _ => ⟨trivial, simM_natZero H sr⟩
  | natSucc h1 i1 =>
    intro hnl
    exact ⟨trivial, simM_natSucc H sr henv hsub h1 (i1 hnl.2).2⟩

/-- **K1, the simulation, for programs without `limbs` binders**: the corrected `.machine`
simulation statement with `NoLimbsEnv σ` and `NoLimbs e` among the hypotheses. -/
def erases_correct_M_nl_statement : Prop :=
  ∀ {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
    {σ : EvalEnv} {lps : List Name} {lenv : GlobalDeclarations} {e : Lean.Expr} {tb : LBTerm}
    {v : Lean.Expr},
    ProgEnv P ζ E B → Metalean.EnvWF E → SubEnv σ.decls P → KernameInj σ.decls →
    BlockNamesInj σ.decls → ArityTypes σ.decls → LenvClosed lenv → BoolDecl σ →
    MachineEnv E B lps σ lenv → NoLimbsEnv σ → NoLimbs e →
    ∀ {t : Metalean.Expr ζ lps.length 0},
      TrM E B lps .nil List.nil e t → (∃ T, E[.nil] ⊢ t : T) →
      ErasesM E B lps σ .nil List.nil e tb → ErasesDepsM E B σ lenv tb →
      SrcEvalM σ (SrcConv E B lps) e v →
      ∃ vb, ErasesM E B lps σ .nil List.nil v vb ∧
        LBEvalS RNatS defaultFlags lenv tb vb

/-- `erases_correct_M_nl_statement` from the open cases without the `limbs` cases. -/
theorem erases_correct_M_nl
    (hO : ∀ {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
      {σ : EvalEnv} {lps : List Name} {lenv : GlobalDeclarations},
      ProgEnv P ζ E B → EnvWF E → SubEnv σ.decls P → KernameInj σ.decls →
      BlockNamesInj σ.decls → ArityTypes σ.decls → LenvClosed lenv → BoolDecl σ →
      MachineEnv E B lps σ lenv → OpenCasesNL E B lps σ lenv) :
    erases_correct_M_nl_statement := by
  intro ζ E B P σ lps lenv e tb v henv hE hsub hinj hbinj har hcl hB H hσ hnl t he ht her hdeps hev
  obtain ⟨vb, hvb, hevb, -⟩ :=
    (simM_nl H (hO henv hE hsub hinj hbinj har hcl hB H)
      (subjRedM_of H (natLitSound_of H.natBinds) henv hE hsub) hσ henv hE hsub hB hinj hbinj har
      hev hnl).2 he ht her hdeps
  exact ⟨vb, hvb, hevb⟩

/-- `NoLimbsEnv` passes to a sub-environment. -/
theorem NoLimbsEnv.sub {D P : List ConstantInfo} {a : ConstantInfo → Bool}
    {rp : ConstantInfo → Option Lean.Expr} (hsub : SubEnv D P) (h : NoLimbsEnv ⟨P, a, rp⟩) :
    NoLimbsEnv ⟨D, a, rp⟩ := fun c ci hci => h c ci (EraseProof.Extend.findDecl_sub hsub hci)

/-- **K1, the front form, for programs without `limbs` binders**: the front statement over
`frontM`, with `NoLimbs` of the term and `NoLimbsEnv` of the program in the precondition. -/
def K1_front_statement_nl : Prop :=
  ∀ (p : FrontProg) (q : LProg), FrontHyp p → p.cfg.nat = .machine →
    MachineSrc p.E p.B p.lps p.σ → CollectMHyp p.P p.view p.cfg → NoLimbs p.e → NoLimbsEnv p.σ →
    frontM p = .ok q → WfLB q ∧ ∀ n, LeanMNP.Eval p n → LBoxN.Eval q n

/-- `K1_front_statement_nl` over the compiler `frontMP`, which erases with `erasePure`; false at
`Nat.ble 1 2` (`NV.k1nv_ble_cex`). -/
def K1_front_statementP_nl : Prop :=
  ∀ (p : FrontProg) (q : LProg), FrontHyp p → p.cfg.nat = .machine →
    MachineSrc p.E p.B p.lps p.σ → CollectMHyp p.P p.view p.cfg → NoLimbs p.e → NoLimbsEnv p.σ →
    frontMP p = .ok q → WfLB q ∧ ∀ n, LeanMNP.Eval p n → LBoxN.Eval q n

/-- **K1, the front form, from the simulation for programs without `limbs` binders** and the
erasure statement. -/
theorem K1_front_of_nl (h1 : erases_correct_M_nl_statement) (h2 : erasePure_erasesM_statement') :
    K1_front_statementP_nl := by
  intro p q hp hnat hS hH hnl hσ hq
  unfold frontMP at hq
  split at hq
  · cases hq
  rename_i decls hcd
  split at hq
  · cases hq
  rename_i lenv tb inl hep
  · cases hq
    obtain ⟨lenv', tb', hpq, her, hdeps, hlc, hwf, hL⟩ :=
      h2 hp.henv hp.hwf hp.hview hp.hpre hnat hp.he hp.hty hcd hep
    cases hpq
    obtain ⟨hsub, hcl, hpcl, hscl, hc, hinj, hbinj, harity, hS'⟩ :=
      collectMSpec'_of hp.henv hp.hview hp.hpre hp.he hH hS hcd
    refine ⟨hwf, fun n ⟨v, hev, hnum⟩ => ?_⟩
    obtain ⟨hev', -⟩ := SrcEvalM.restrictA hsub hcl hpcl hscl
      (fun _ _ h => SimInd.ctor_listed hp.henv h) (res_in hsub
        (collectDepsMachine_spec hp.henv hp.hview hp.hpre hp.he hH hS hcd).2.2.2.2.2.2.2.2
        hS.boolDecl) hc hev
    have H := MachineEnv.of hS' hL
    obtain ⟨vb, hvb, hevb⟩ :=
      h1 hp.henv hp.hwf hsub hinj hbinj harity hlc hS'.boolDecl H (NoLimbsEnv.sub hsub hσ) hnl
        hp.he hp.hty her hdeps hev'
    have hnum' : v = .lit (.natVal n) := hnum
    subst hnum'
    have hvv := Middle.LBoxNat.evalS_idem H.rgood hevb
    have henc := erasesM_case_lit H.table H.natNE H.add H.shl n vb hvb
    have := AsmNat.LBEvalD.deterministic henc.toD hvv.toD
    rw [← this] at hevb
    exact hevb
  · cases hq

/-- **K1 as a pass for programs without `limbs` binders**, from the open cases without the
`limbs` cases and the erasure statement. -/
def k1PassM_nl
    (hO : ∀ {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
      {σ : EvalEnv} {lps : List Name} {lenv : GlobalDeclarations},
      ProgEnv P ζ E B → EnvWF E → SubEnv σ.decls P → KernameInj σ.decls →
      BlockNamesInj σ.decls → ArityTypes σ.decls → LenvClosed lenv → BoolDecl σ →
      MachineEnv E B lps σ lenv → OpenCasesNL E B lps σ lenv)
    (h2 : erasePure_erasesM_statement') : PassI LeanMNP LBoxN where
  Err := EraseError
  compile := frontMP
  pre p := FrontHyp p ∧ p.cfg.nat = .machine ∧ MachineSrc p.E p.B p.lps p.σ ∧
    CollectMHyp p.P p.view p.cfg ∧ NoLimbs p.e ∧ NoLimbsEnv p.σ
  post := WfLB
  Rel _ n m := m = n
  wf := fun hp hq =>
    (K1_front_of_nl (erases_correct_M_nl hO) h2 _ _ hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1
      hp.2.2.2.2.2 hq).1
  correct := fun {p q n} hp hq hv =>
    ⟨n, (K1_front_of_nl (erases_correct_M_nl hO) h2 p q hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1
      hp.2.2.2.2.1 hp.2.2.2.2.2 hq).2 n hv, rfl⟩

end EraseProof.Machine
