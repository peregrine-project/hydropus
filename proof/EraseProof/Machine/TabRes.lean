import EraseProof.Machine.SimMAEta

/-!
# Table spines among the values of `SrcEvalMA`

`tabRes_of_eval`: a value of `SrcEvalMA` headed by a constant of the kernel table has fewer
arguments than the operation's arity, and so have the arguments of its constructor spines
(`TabRes`). The rule `appCong` adds one argument at a time and refuses the arity (`¬ KernelFull` on
the value). Hence no term evaluates to a table spine with at least the arity of arguments
(`appCongTable_vacuous`), and the simulation has no case for the application of such a value.
-/

open Lean Erasure EraseProof AsmNat
open LcnfProof.PassB.N
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)
open EraseProof.SrcDefeq

namespace EraseProof.Machine

variable {σ : EvalEnv} {C : Lean.Expr → Lean.Expr → Prop}

/-- A value whose table-headed spines are partial, hereditarily through constructor arguments. -/
inductive TabRes (σ : EvalEnv) : Lean.Expr → Prop
  | mk {v : Lean.Expr} :
      (∀ c us (as : List Lean.Expr) op, v = mkAppN (.const c us) as.toArray → kernelOp? c = some op →
        as.length < op.ar) →
      (∀ c us cv (as : List Lean.Expr), findDecl σ.decls c = some (.ctorInfo cv) →
        v = mkAppN (.const c us) as.toArray → ∀ a ∈ as, TabRes σ a) → TabRes σ v

/-- **Every value of `SrcEvalMA` is a `TabRes`.** -/
theorem tabRes_of_eval (hT : TableOK σ) {e v : Lean.Expr} (hev : SrcEvalMA σ C e v) :
    TabRes σ v := by
  have nonspine : ∀ {x : Lean.Expr}, (∀ c us, x.getAppFn ≠ .const c us) → TabRes σ x := by
    intro x hfn
    refine .mk (fun _ _ _ _ hx _ => absurd hx (CasesWhred.ne_mkAppN_const hfn))
      (fun _ _ _ _ _ hx => absurd hx (CasesWhred.ne_mkAppN_const hfn))
  have arity : ∀ {c : Name} {us : List Level} {bs : List Lean.Expr} {ar : Nat},
      specialArity σ c = some ar →
      (∀ c' us' (as : List Lean.Expr) op, mkAppN (.const c us) bs.toArray = mkAppN (.const c' us') as.toArray →
        kernelOp? c' = some op → as.length < op.ar) := by
    intro c us bs ar har c' us' as op hx hk
    obtain ⟨rfl, -, -⟩ := SimIota.mkAppN_inj hx
    rw [hT.noArity _ _ hk] at har; cases har
  have resv : ∀ {c : Name} {us : List Level} {xs : List Nat} {r : NatRes} {v : Lean.Expr},
      resExprA σ c us xs r = some v → TabRes σ v := by
    have boolv : ∀ b, TabRes σ (boolE b) := by
      intro b
      refine .mk ?_ ?_
      · intro c' us' as op hx hk
        obtain ⟨rfl, -, -⟩ := SrcDefeq.spine_const hx.symm
        have := (kernelOp_ar hk).1
        simp; omega
      · intro c' us' cv as _ hx
        obtain ⟨rfl, -, -⟩ := SrcDefeq.spine_const hx.symm
        simp
    intro c us xs r v h
    rcases resExprA_cases h with h | ⟨b, o, x, y, -, ho, -, -, hd, rfl⟩
    · cases r with
      | nat n => cases h; exact nonspine fun _ _ h => by cases h
      | dec _ => cases h
      | bool b => cases h; exact boolv b
    · obtain ⟨-, -, ⟨cv, hcv, hi, -, hp, hf⟩, -, -⟩ := decDeclB_spec hd
      have har : specialArity σ ``Decidable.intro = some (cv.numParams + cv.numFields) := by
        unfold specialArity; rw [hcv]
      unfold decV decE
      refine .mk (arity har) ?_
      intro c' us' cv' as' _ hx a ha
      obtain ⟨-, -, rfl⟩ := SimIota.mkAppN_inj hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl
      · obtain ⟨hn, us₁, as₁, he⟩ := ValueM.decProp_spine ho (.lit (.natVal x))
          (.lit (.natVal (x + 1))) (.lit (.natVal y))
        obtain ⟨-, -, -, -, hat⟩ := decDeclB_spec hd
        rw [he]
        refine .mk ?_ ?_
        · intro c' us' as op hx hk
          obtain ⟨rfl, -, -⟩ := SimIota.mkAppN_inj hx
          rw [hn] at hk; cases hk
        · intro c' us' cv as hc hx
          obtain ⟨rfl, -, -⟩ := SimIota.mkAppN_inj hx
          rw [SimIota.special_not_atom (by unfold specialArity; rw [hc])] at hat
          cases hat
      · exact boolv b
      · exact nonspine fun _ _ h => by cases h
  have constv : ∀ {c : Name} {us : List Level}, TabRes σ (.const c us) := by
    intro c us
    refine .mk ?_ ?_
    · intro c' us' as op hx hk
      obtain ⟨rfl, -, -⟩ := SrcDefeq.spine_const hx.symm
      have := (kernelOp_ar hk).1
      simp; omega
    · intro c' us' cv as _ hx
      obtain ⟨rfl, -, -⟩ := SrcDefeq.spine_const hx.symm
      simp
  induction hev with
  | beta _ _ _ _ _ _ ih => exact ih
  | zeta _ _ _ ih => exact ih
  | delta _ _ _ ih => exact ih
  | deltaRec => rename_i ih; exact ih
  | constAtom => exact constv
  | kernelConst => exact constv
  | eta h =>
    obtain ⟨x, A, b, bi, rfl⟩ := SimInd.etaSpine?_lam h
    exact nonspine fun _ _ h => by cases h
  | @ctor c cv us as vs hc hnN hl hlv hev ih =>
    have har : specialArity σ c = some (cv.numParams + cv.numFields) := by
      unfold specialArity; rw [hc]
    refine .mk (arity har) ?_
    intro c' us' cv' as' _ hx a ha
    obtain ⟨-, -, rfl⟩ := SimIota.mkAppN_inj hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    exact ih i as[i] _ (List.getElem?_eq_getElem (by omega)) (List.getElem?_eq_getElem hi)
  | casesIota _ _ _ _ _ _ _ _ ih => exact ih
  | casesLitZero _ _ _ _ _ _ _ _ ih => exact ih
  | casesLitSucc _ _ _ _ _ _ _ _ ih => exact ih
  | casesProof _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih => exact ih
  | @quotMk c qv us a a' α r hc hk _ ih =>
    have har : specialArity σ c = some 3 := by simp [specialArity, hc, hk, quotEvalArity]
    refine .mk (arity har) ?_
    intro c' us' cv as hc' hx
    obtain ⟨rfl, -, -⟩ := SimIota.mkAppN_inj hx
    rw [hc] at hc'; cases hc'
  | quotLift _ _ _ _ _ _ _ _ _ ih => exact ih
  | recIota => rename_i ih; exact ih
  | recIotaMut => rename_i ih; exact ih
  | recIotaNested => rename_i ih; exact ih
  | recProof => rename_i ih; exact ih
  | proj _ hcv hfs ihm =>
    obtain ⟨C, us, cv, ps, hC, -, -, -, -, rfl⟩ := hcv
    obtain ⟨-, hargs⟩ := ihm
    exact hargs _ _ _ _ hC rfl _ (List.mem_append_right _ (List.mem_of_getElem? hfs))
  | projProp => exact nonspine fun _ _ h => by cases h
  | lit => exact nonspine fun _ _ h => by cases h
  | @appCong f a f' a' hns hnk hf hb ha ihf iha =>
    obtain ⟨hfk, -⟩ := ihf
    refine .mk ?_ ?_
    · intro c us as op hx hk
      obtain ⟨bs, hbs, hf'⟩ := SrcDefeq.spine_app hx.symm
      have h1 := hfk c us bs op hf' hk
      have h2 : as.length ≠ op.ar := fun h => hnk ⟨c, us, as, op, hx, hk, h⟩
      subst hbs
      simp at h2 ⊢; omega
    · intro c us cv as hc hx
      obtain ⟨bs, -, rfl⟩ := SrcDefeq.spine_app hx.symm
      exact absurd (SrcDefeq.blocksCong_ctor (SrcDefeq.getAppFn_mkAppN_const c us bs) hc) hb
  | mdata _ ih => exact ih
  | atom h =>
    rename_i e
    exact nonspine fun c us h' => by cases e <;> simp [SrcAtom, Lean.Expr.getAppFn] at h h'
  | kernelOp _ _ _ _ hres => exact resv hres
  | natZero => exact nonspine fun _ _ h => by cases h
  | natSucc => exact nonspine fun _ _ h => by cases h
  | kernelOpApp _ _ _ _ _ hres => exact resv hres

/-- **No term evaluates to a table spine with at least the arity of arguments**: a value that is a
table spine has fewer arguments than the arity (`tabRes_of_eval`). -/
theorem appCongTable_vacuous (hT : TableOK σ) {f f' : Lean.Expr} {c : Name} {us : List Level}
    {op : NatOp} (hfn : f'.getAppFn = .const c us) (hk : kernelOp? c = some op)
    (hlt : op.ar < f'.getAppNumArgs + 1) (hf : SrcEvalMA σ C f f') : False := by
  obtain ⟨htab, -⟩ := tabRes_of_eval hT hf
  obtain ⟨bs, rfl⟩ := eq_mkAppN_of_getAppFn hfn
  rw [SrcDefeq.getAppNumArgs_mkAppN_const] at hlt
  have := htab c us bs op rfl hk
  omega

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
  {lps : List Name} {lenv : GlobalDeclarations}

/-- The open cases of the simulation over `SrcEvalMA` under `EtaTotal`: `etaNatRec`, `casesIota`,
`recIota`, `recIotaMut` (`OpenCasesMA3` without `appCongTable`). -/
structure OpenCasesMA4 {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (lps : List Name)
    (σ : EvalEnv) (lenv : GlobalDeclarations) : Prop where
  /-- The `eta` case (`SrcEvalMA.eta`) at the recursor of `Nat` (false as `ErasesM.natRec` stands,
  the other heads: `simM_eta`). -/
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

/-- **The simulation over `SrcEvalMA` under `EtaTotal`**, from `OpenCasesMA4`. -/
theorem simMA_ofE4 (H : MachineEnv E B lps σ lenv) (hT : EtaTotal σ) (O : OpenCasesMA4 E B lps σ lenv)
    (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P) (hB : BoolDecl σ)
    (hinj : KernameInj σ.decls) (hbinj : BlockNamesInj σ.decls) (harity : ArityTypes σ.decls)
    {e v : Lean.Expr}
    (hev : SrcEvalMA σ (SrcConv E B lps) e v) : SimM E B lps σ lenv e v :=
  simMA_ofE H hT
    { etaNatRec := O.etaNatRec
      casesIota := O.casesIota
      recIota := O.recIota
      recIotaMut := O.recIotaMut
      appCongTable := fun hfn hk hlt _ _ hf _ _ _ _ =>
        (appCongTable_vacuous (tableOK_of H.table H.natDecl hB) hfn hk hlt hf).elim }
    henv hE hsub hB hinj hbinj harity hev

end EraseProof.Machine
