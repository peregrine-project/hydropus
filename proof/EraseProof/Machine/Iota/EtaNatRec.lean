import EraseProof.Machine.Iota.NoShortRec

/-!
# `etaNatRec` at terms without a short recursor spine of `Nat`

The field `etaNatRec` (the rule `SrcEvalMA.eta` at the recursor of `Nat`) is false under
`ErasesM` and holds under the corrected relation `ErasesMR`
(`simMR_etaNatRec`). This module works with `ErasesM`
and excludes the rule instead: in an evaluation of a term with
`NoSNR` in an environment whose bodies have `NoSNR` (`NoSNREnv`), every evaluated term has `NoSNR`
(`simMH_nsr_gen`, a joint induction), and `SrcEvalMA.eta` at the recursor of `Nat` needs a short
spine. Under `NoSNR` the two relations agree (`erasesM_toMR`), so the statement holds for `ErasesMR`
as well. The open cases are then `OpenCasesMA7`: `recIota` and `recIotaMut`.

Counterpart: MetaRocq `erases_correct` (`ErasureCorrectness.v`), case `eval_beta` and the
η-expanded fixpoints (`EEtaExpanded.v`, whose η-expansion invariant plays the role of `NoSNR`).
-/

open Lean Erasure EraseProof AsmNat
open LcnfProof.PassB.N
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.Machine

/-- The environment side of `NoSNR`: the bodies that `SrcEvalMA.delta` and `SrcEvalMA.deltaRec`
evaluate have `NoSNR`. -/
structure NoSNREnv (σ : EvalEnv) : Prop where
  /-- The body of every definition. -/
  defn : ∀ {v : DefinitionVal}, ConstantInfo.defnInfo v ∈ σ.decls → NoSNR σ v.value
  /-- Every compiled pre-definition. -/
  recPre : ∀ {ci : ConstantInfo} {pre : Lean.Expr}, ci ∈ σ.decls → σ.recPre? ci = some pre →
    NoSNR σ pre

/-- The open cases of the simulation over `SrcEvalMA` under `EtaTotal`, `NoSNR` and `NoSNREnv`:
`recIota` and `recIotaMut`. -/
structure OpenCasesMA7 {ζ : Metalean.Sigs} (E : Metalean.Env ζ) (B : Binds ζ) (lps : List Name)
    (σ : EvalEnv) (lenv : GlobalDeclarations) : Prop where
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

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
  {lps : List Name} {σ : EvalEnv} {lenv : GlobalDeclarations}

/-- `OpenCasesMA7` is implied by `OpenCasesMA6`. -/
theorem OpenCasesMA6.to7 (O : OpenCasesMA6 E B lps σ lenv) : OpenCasesMA7 E B lps σ lenv :=
  { recIota := O.recIota, recIotaMut := O.recIotaMut }

/-! ## Closure lemmas -/

theorem noSNR_app {f a : Lean.Expr} (hf : NoSNR σ f) (ha : NoSNR σ a) : NoSNR σ (.app f a) :=
  ⟨⟨hf.1, ha.1, ha.2⟩, fun h => hf.2 (shortNRk_mono (shortNRk_app.1 h) (Nat.zero_le _))⟩

theorem noSNR_app_arg {f a : Lean.Expr} (h : NoSNR σ (.app f a)) : NoSNR σ a :=
  ⟨h.1.2.1, h.1.2.2⟩

/-- The head of an application that is no short special spine has `NoSNR`. -/
theorem noSNR_head {f a : Lean.Expr} (h : NoSNR σ (.app f a)) (hns : ¬ ShortSpine σ (.app f a)) :
    NoSNR σ f := by
  refine ⟨h.1.1, fun ⟨c, us, rv, h1, h2, h3, h4⟩ => hns ⟨c, us,
    rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices + 1, ?_, ?_, ?_⟩⟩
  · simpa [Lean.Expr.getAppFn] using h1
  · unfold specialArity; rw [h2]
  · rw [SrcDefeq.getAppNumArgs_app]; omega

theorem noSNR_lit {l : Literal} : NoSNR σ (.lit l) :=
  ⟨trivial, not_shortNRk_of fun _ _ h => by cases h⟩

/-- A spine of a constant that is no recursor of `Nat`, with `NoSNR` arguments. -/
theorem noSNR_mkAppN_const {c : Name} {us : List Level}
    (hc : ∀ rv, findDecl σ.decls c = some (.recInfo rv) → rv.all ≠ [``Nat])
    {as : List Lean.Expr} (has : ∀ a ∈ as, NoSNR σ a) : NoSNR σ (mkAppN (.const c us) as.toArray) :=
  ⟨(noSNRH_mkAppN as _).2 ⟨trivial, has⟩, not_shortNR_const hc as⟩

theorem not_rec_of_ctor {c : Name} {cv : ConstructorVal}
    (h : findDecl σ.decls c = some (.ctorInfo cv)) :
    ∀ rv, findDecl σ.decls c = some (.recInfo rv) → rv.all ≠ [``Nat] := by
  intro rv h'; rw [h] at h'; cases h'

theorem not_rec_of_quot {c : Name} {qv : QuotVal}
    (h : findDecl σ.decls c = some (.quotInfo qv)) :
    ∀ rv, findDecl σ.decls c = some (.recInfo rv) → rv.all ≠ [``Nat] := by
  intro rv h'; rw [h] at h'; cases h'

theorem noSNR_resExpr (hB : BoolDecl σ) {r : NatRes} {v : Lean.Expr} (h : resExpr r = some v) :
    NoSNR σ v := by
  cases r with
  | nat n => cases h; exact noSNR_lit
  | dec _ => cases h
  | bool b =>
    cases h
    obtain ⟨-, ⟨cf, hcf, -⟩, ⟨ct, hct, -⟩⟩ := hB
    have hc : ∀ rv, findDecl σ.decls (if b then ``Bool.true else ``Bool.false) =
        some (.recInfo rv) → rv.all ≠ [``Nat] := by
      cases b
      · exact not_rec_of_ctor hcf
      · exact not_rec_of_ctor hct
    simpa [mkAppN] using noSNR_mkAppN_const (us := List.nil) hc (as := List.nil) (by simp)

theorem noSNR_proj {S : Name} {i : Nat} {e : Lean.Expr} (h : NoSNR σ e) :
    NoSNR σ (.proj S i e) :=
  ⟨h, not_shortNRk_of fun _ _ h => by cases h⟩

/-- An inductive type or an axiom is no recursor. -/
theorem not_rec_of_atom {c : Name} (h : σ.isAtom c = true) :
    ∀ rv, findDecl σ.decls c = some (.recInfo rv) → rv.all ≠ [``Nat] := by
  intro rv hrv
  obtain ⟨ci, hci, hnr⟩ := isAtom_decl h
  exact absurd (Option.some.inj (hci.symm.trans hrv)) (hnr rv)

/-- The value of a comparison on literals has no short spine of the recursor of `Nat`. -/
theorem noSNR_decV (hB : BoolDecl σ) (hT : TableOK σ) {c : Name} {o : DecOp} {op : NatOp}
    (hk : kernelOp? c = some op) (ho : decOp? c = some o) (hd : decDeclB σ o = true) (x y : Nat)
    (b : Bool) : NoSNR σ (decV c x y b) := by
  obtain ⟨-, -, ⟨cv, hcv, -⟩, hN, hh⟩ := decDeclB_spec hd
  have hb : NoSNR σ (boolE b) := noSNR_resExpr hB (r := .bool b) rfl
  have hp : NoSNR σ (decProp c (.lit (.natVal x)) (.lit (.natVal (x + 1))) (.lit (.natVal y))) := by
    have hn : NoSNR σ (.const ``Nat List.nil) := by
      simpa [mkAppN] using noSNR_mkAppN_const (us := List.nil) (not_rec_of_atom hN)
        (as := List.nil) (by simp)
    obtain ⟨hm, rfl⟩ := decOp?_spec ho
    simp only [decOps, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · show NoSNR σ (mkAppN (.const ``Eq (List.cons (.succ .zero) List.nil))
        (List.cons (.const ``Nat List.nil) (List.cons (.lit (.natVal x))
          (List.cons (.lit (.natVal y)) List.nil))).toArray)
      refine noSNR_mkAppN_const (not_rec_of_atom hh) fun a ha => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl
      · exact hn
      · exact noSNR_lit
      · exact noSNR_lit
    · show NoSNR σ (mkAppN (.const ``Nat.le List.nil) (List.cons (.lit (.natVal (x + 1)))
        (List.cons (.lit (.natVal y)) List.nil)).toArray)
      refine noSNR_mkAppN_const (not_rec_of_atom hh) fun a ha => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;> exact noSNR_lit
    · show NoSNR σ (mkAppN (.const ``Nat.le List.nil) (List.cons (.lit (.natVal x))
        (List.cons (.lit (.natVal y)) List.nil)).toArray)
      refine noSNR_mkAppN_const (not_rec_of_atom hh) fun a ha => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;> exact noSNR_lit
  have hf : NoSNR σ (decPf c (.lit (.natVal x)) (.lit (.natVal y))) := by
    refine noSNR_proj (noSNR_mkAppN_const (fun rv hrv _ => ?_) fun a ha => ?_)
    · have har : specialArity σ c =
          some (rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices + 1) := by
        unfold specialArity; rw [hrv]
      rw [kernelOp_none_of_arity hT har] at hk
      cases hk
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;> exact noSNR_lit
  unfold decV decE
  refine noSNR_mkAppN_const (not_rec_of_ctor hcv) fun a ha => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl
  · exact hp
  · exact hb
  · exact hf

theorem noSNR_resExprA (hB : BoolDecl σ) (hT : TableOK σ) {c : Name} {us : List Level} {op : NatOp}
    {xs : List Nat} {r : NatRes} {v : Lean.Expr} (hk : kernelOp? c = some op)
    (h : resExprA σ c us xs r = some v) : NoSNR σ v := by
  rcases resExprA_cases h with h | ⟨b, o, x, y, rfl, ho, rfl, rfl, hd, rfl⟩
  · exact noSNR_resExpr hB h
  · exact noSNR_decV hB hT hk ho hd x y b

theorem noSNR_natLitCtor (hT : TableOK σ) {mj : Lean.Expr} (h : NoSNR σ mj) :
    NoSNR σ (natLitCtor mj) := by
  unfold natLitCtor
  split
  · obtain ⟨cv, hcv, -⟩ := hT.zero
    simpa [mkAppN] using noSNR_mkAppN_const (us := List.nil) (not_rec_of_ctor hcv)
      (as := List.nil) (by simp)
  · rename_i k _
    obtain ⟨cv, hcv, -⟩ := hT.succ
    have := noSNR_mkAppN_const (us := List.nil) (not_rec_of_ctor hcv)
      (as := [Lean.Expr.lit (.natVal k)]) (by simp [noSNR_lit])
    exact this
  · exact h

theorem noSNR_ctorValue_fields {T : Name} {mv : Lean.Expr} {i : Nat} {fs : List Lean.Expr}
    (h : NoSNR σ mv) (hcv : CtorValue σ T mv i fs) : ∀ f ∈ fs, NoSNR σ f := by
  obtain ⟨C, us, cv, ps, -, -, -, -, -, rfl⟩ := hcv
  exact fun f hf => noSNR_args h.1 f (List.mem_append_right _ hf)

/-- A recursor spine with at least its arity of arguments is no short spine. -/
theorem not_shortNR_recSpine {c : Name} {us : List Level} {rv : RecursorVal}
    {args : List Lean.Expr} (hc : findDecl σ.decls c = some (.recInfo rv))
    (hlen : rv.numParams + rv.numMotives + rv.numMinors + rv.numIndices + 1 ≤ args.length) :
    ¬ ShortNRk σ 0 (mkAppN (.const c us) args.toArray) := by
  rintro ⟨c', us', rv', h1, h2, -, h4⟩
  rw [SrcDefeq.getAppFn_mkAppN_const] at h1
  cases h1
  rw [hc] at h2
  cases h2
  rw [SrcDefeq.getAppNumArgs_mkAppN_const] at h4
  omega

theorem mem_of_mapM_getElem? {α β : Type} {fs : List β} (g : α → Nat) :
    ∀ {hs : List α} {rfs : List β}, (hs.mapM fun h => fs[g h]?) = some rfs → ∀ f ∈ rfs, f ∈ fs
  | [], rfs, h => by simp at h; subst h; simp
  | a :: hs, rfs, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨x, hx, ys, hys, rfl⟩ := h
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact List.mem_of_getElem? hx
    · exact mem_of_mapM_getElem? g hys f hf

/-- The values of the arguments of an evaluation family have `NoSNR`. -/
theorem noSNR_vals {as vs : List Lean.Expr} (hlen : as.length = vs.length)
    (h : ∀ (i : Nat) a w, as[i]? = some a → vs[i]? = some w → NoSNR σ w) : ∀ w ∈ vs, NoSNR σ w := by
  intro w hw
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
  exact h i (as[i]'(by omega)) _ (List.getElem?_eq_getElem _) (List.getElem?_eq_getElem _)

/-! ## Head β-steps -/

theorem hstep_nsr {C : Lean.Expr → Lean.Expr → Prop} {e e' : Lean.Expr} (h : HStepA σ C e e') :
    NoSNRH σ e → NoSNRH σ e' ∧ ∀ k, ShortNRk σ k e' → ShortNRk σ k e := by
  induction h with
  | beta _ =>
    intro hh
    simp only [NoSNRH] at hh
    refine ⟨noSNRH_inst ⟨hh.2.1, hh.2.2⟩ _ 0 hh.1.1, fun k hk => ?_⟩
    rcases shortNRk_inst _ k 0 hk with h1 | h1
    · exact absurd (shortNRk_mono h1 (Nat.zero_le _)) hh.1.2
    · exact absurd h1 hh.2.2
  | app _ _ ih =>
    intro hh
    simp only [NoSNRH] at hh ⊢
    obtain ⟨h1, h2⟩ := ih hh.1
    exact ⟨⟨h1, hh.2⟩, fun k hk => shortNRk_app.2 (h2 _ (shortNRk_app.1 hk))⟩

/-- **Head β-reduction keeps `NoSNRH` and reflects short spines.** -/
theorem headBeta_nsr {C : Lean.Expr → Lean.Expr → Prop} {e X : Lean.Expr}
    (h : HeadBetaA σ C e X) :
    NoSNRH σ e → NoSNRH σ X ∧ ∀ k, ShortNRk σ k X → ShortNRk σ k e := by
  induction h with
  | refl => exact fun hh => ⟨hh, fun _ h => h⟩
  | step hs _ ih =>
    intro hh
    obtain ⟨h1, h2⟩ := hstep_nsr hs hh
    obtain ⟨h3, h4⟩ := ih h1
    exact ⟨h3, fun k hk => h2 k (h4 k hk)⟩

/-- `simMH_beta` with the `eta` case only at spines that are no short recursor spine of `Nat`, at an
application with `NoSNR`. -/
theorem simMH_beta_nsr (H : MachineEnv E B lps σ lenv) (hN : NatLitSound E B lps)
    (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P) (hB : BoolDecl σ)
    (hET : ∀ {c : Name} {us : List Level} {as : List Lean.Expr} {e' : Lean.Expr},
      ¬ ShortNRk σ 0 (mkAppN (.const c us) as.toArray) →
      σ.etaSpine? c us as = some e' → SimM E B lps σ lenv (mkAppN (.const c us) as.toArray) e')
    {f a a' b v A : Lean.Expr} {x : Name} {bi : BinderInfo} (hnsr : NoSNR σ (.app f a))
    (hns : ¬ ShortSpine σ (.app f a))
    (hf : SrcEvalMA σ (SrcConv E B lps) f (.lam x A b bi))
    (ha : SrcEvalMA σ (SrcConv E B lps) a a')
    (hb : SrcEvalMA σ (SrcConv E B lps) (b.instantiate1' a') v)
    (ihf : SimMH E B lps σ lenv f (.lam x A b bi)) (iha : SimMH E B lps σ lenv a a')
    (ihb : SimMH E B lps σ lenv (b.instantiate1' a') v) :
    SimMH E B lps σ lenv (.app f a) v := by
  have hT := tableOK_of H.table H.natDecl hB
  have sr : SubjRedMA E B lps σ := subjRedMA_holds H hN henv hE hsub
  intro X hX
  rcases hX.app_inv with rfl | ⟨hfix, ⟨XF, hXF, rfl⟩ | ⟨n', A', b', bi', hFl, hX'⟩⟩
  · exact ⟨.beta hns hf ha hb, simM_betaA H sr henv hE hsub hB hns (binderNameOf_ne_limbs _) hf ha hb
      (simM_of_simMH ihf) (simM_of_simMH iha) (simM_of_simMH ihb)⟩
  · have hX1 : ¬ ShortNRk σ 1 XF := fun h =>
      hnsr.2 (shortNRk_app.2 ((headBeta_nsr hXF hnsr.1.1).2 _ h))
    have haa : a' = a := hfix _ ha
    subst haa
    obtain ⟨hXFe, hXFs⟩ := ihf XF hXF
    by_cases hsh : ShortSpine σ (.app XF a')
    · obtain ⟨c, us, ar, as, rfl, har, hle⟩ := short_headA hsh
      obtain ⟨⟨cz, hcz, -, -, hzp, hzf⟩, ⟨cs, hcs, -, -, hsp, hsf⟩⟩ := H.natDecl
      have heta : σ.etaSpine? c us as = some (.lam x A b bi) := by
        by_cases hs : c = ``Nat.succ
        · subst hs
          rw [show specialArity σ ``Nat.succ = some (cs.numParams + cs.numFields) by
            unfold specialArity; rw [hcs]] at har
          cases har
          rw [hsp, hsf] at hle
          obtain rfl : as = List.nil := List.eq_nil_of_length_eq_zero (by omega)
          exact evalMA_succConst_eta hT hXFe
        by_cases hz : c = ``Nat.zero
        · subst hz
          rw [show specialArity σ ``Nat.zero = some (cz.numParams + cz.numFields) by
            unfold specialArity; rw [hcz]] at har
          cases har
          omega
        exact eval_shortMA hT hXFe har (by omega) hz hs
      obtain ⟨ar', har', -, hstep1, hstep2⟩ := SimIota.etaSpine?_snoc a' heta
      rw [har] at har'
      cases har'
      rw [SrcDefeq.mkAppN_snoc] at *
      rcases Nat.lt_or_eq_of_le hle with hlt | heq
      · have he' := hstep1 hlt
        obtain ⟨y, A₁, b₁, bi₁, hlam⟩ := SimInd.etaSpine?_lam he'
        have hvv : v = b.instantiate1' a' :=
          fixedMA_atom (by rw [hlam]; trivial) _ hb
        subst hvv
        rw [← SrcDefeq.mkAppN_snoc]
        refine ⟨.eta he', hET ?_ he'⟩
        rw [SrcDefeq.mkAppN_snoc, shortNRk_app]
        exact hX1
      · rw [← hstep2 heq]
        exact ihb _ .refl
    · exact ⟨.beta hsh hXFe ha hb, simM_betaA H sr henv hE hsub hB hsh (binderNameOf_ne_limbs _) hXFe
        ha hb hXFs (simM_of_simMH iha) (simM_of_simMH ihb)⟩
  · obtain ⟨hl, -⟩ := ihf _ hFl
    have hll := fixedMA_atom (σ := σ) (C := SrcConv E B lps)
      (show SrcAtom (Lean.Expr.lam n' A' b' bi') from trivial) _ hl
    cases hll
    have haa : a' = a := hfix _ ha
    subst haa
    exact ihb X hX'


/-- The recursor of a member of a block, at the arity of the block's recursor, is no short spine. -/
theorem not_shortNR_recMut {c : Name} {us' : List Level} {rv : RecursorVal} {T : Name} {m : Nat}
    {motives minors cvs} {args : List Lean.Expr}
    (h1 : findDecl σ.decls c = some (.recInfo rv)) (h2 : T ∈ rv.all) (h3 : c = mkRecName T)
    (h5 : rv.numIndices = 0)
    (h11 : ∀ T' ∈ rv.all, ∃ rv', findDecl σ.decls (mkRecName T') = some (.recInfo rv') ∧
      rv'.all = rv.all ∧ recShape rv'.numParams rv'.numMotives rv'.type
        ((cvs : List ConstructorVal).map (·.numFields)) = some (motives, minors))
    (hm : m < rv.all.length)
    (hlen : args.length = rv.numParams + rv.numMotives + rv.numMinors + 1) :
    ¬ ShortNRk σ 0 (mkAppN (.const (mkRecName (rv.all.getD m .anonymous)) us') args.toArray) := by
  rintro ⟨c', us'', rv'', h1', h2', h3', h4'⟩
  rw [SrcDefeq.getAppFn_mkAppN_const] at h1'
  cases h1'
  have hmem : rv.all.getD m .anonymous ∈ rv.all := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm, Option.getD_some]
    exact List.getElem_mem hm
  obtain ⟨rv', hrv', hall', -⟩ := h11 _ hmem
  rw [hrv'] at h2'
  cases h2'
  rw [h3', eq_comm] at hall'
  rw [hall'] at h2 hm
  have hT : T = ``Nat := by simpa using h2
  have hm0 : m = 0 := by simpa using hm
  subst hT hm0 h3
  have hc : rv.all.getD 0 Name.anonymous = ``Nat := by rw [hall']; rfl
  rw [hc, h1] at hrv'
  cases hrv'
  rw [SrcDefeq.getAppNumArgs_mkAppN_const] at h4'
  omega

/-- The bodies that `SrcEvalMA.delta` unfolds have `NoSNR`. -/
theorem noSNR_unfold (hEnv : NoSNREnv σ) {c : Name} {ci : ConstantInfo} {body : Lean.Expr}
    (h : σ.unfold? c = some (ci, body)) : NoSNR σ body := by
  unfold EvalEnv.unfold? at h
  split at h
  · rename_i ci' v' hci'
    split at h
    · cases h
    · cases h
      exact hEnv.defn (findDecl_eq_some hci').1
  · cases h

theorem mem4_l {ps ms mins : List Lean.Expr} {maj x : Lean.Expr} (h : x ∈ ps) :
    x ∈ ps ++ ms ++ mins ++ [maj] := by simp [h]
theorem mem4_m {ps ms mins : List Lean.Expr} {maj x : Lean.Expr} (h : x ∈ ms) :
    x ∈ ps ++ ms ++ mins ++ [maj] := by simp [h]
theorem mem4_n {ps ms mins : List Lean.Expr} {maj x : Lean.Expr} (h : x ∈ mins) :
    x ∈ ps ++ ms ++ mins ++ [maj] := by simp [h]
theorem mem4_last {ps ms mins : List Lean.Expr} {maj : Lean.Expr} :
    maj ∈ ps ++ ms ++ mins ++ [maj] := by simp

theorem mapM_getElem?_length {α β : Type} {fs : List β} (g : α → Nat) :
    ∀ {hs : List α} {rfs : List β}, (hs.mapM fun h => fs[g h]?) = some rfs →
      rfs.length = hs.length
  | [], rfs, h => by simp at h; subst h; rfl
  | a :: hs, rfs, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨x, -, ys, hys, rfl⟩ := h
    simp [mapM_getElem?_length g hys]

/-- **The joint induction**: in an environment with `NoSNREnv`, an evaluation of a term with
`NoSNR` has a value with `NoSNR` and satisfies the head-β motive `SimMH`, from `OpenCasesMA7`
(no `etaNatRec`: the rule `eta` at the recursor of `Nat` needs a short spine). -/
theorem simMH_nsr_gen (H : MachineEnv E B lps σ lenv) (hT : EtaTotal σ) (hEnv : NoSNREnv σ)
    (O : OpenCasesMA7 E B lps σ lenv)
    (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P) (hB : BoolDecl σ)
    (hinj : KernameInj σ.decls) (hbinj : BlockNamesInj σ.decls) (harity : ArityTypes σ.decls)
    {e v : Lean.Expr}
    (hev : SrcEvalMA σ (SrcConv E B lps) e v) :
    NoSNR σ e → NoSNR σ v ∧ SimMH E B lps σ lenv e v := by
  have hN : NatLitSound E B lps := natLitSound_of H.natBinds
  have sr : SubjRedMA E B lps σ := subjRedMA_holds H hN henv hE hsub
  have hTo : TableOK σ := tableOK_of H.table H.natDecl hB
  have hci : CasesIotaH E B lps σ lenv :=
    casesIotaH_of H sr hTo hT henv hE hsub hbinj harity
  have hET : ∀ {c : Name} {us : List Level} {as : List Lean.Expr} {e' : Lean.Expr},
      ¬ ShortNRk σ 0 (mkAppN (.const c us) as.toArray) →
      σ.etaSpine? c us as = some e' → SimM E B lps σ lenv (mkAppN (.const c us) as.toArray) e' := by
    intro c us as e' hns h1
    by_cases hr : ∃ rv, findDecl σ.decls c = some (.recInfo rv) ∧ rv.all = [``Nat]
    · obtain ⟨rv, hrv, hall⟩ := hr
      exfalso
      obtain ⟨ar, har, hlt⟩ := SimCases.etaSpine?_lt h1
      have har' : specialArity σ c = some (rv.numParams + rv.numMotives + rv.numMinors +
          rv.numIndices + 1) := by unfold specialArity; rw [hrv]
      rw [har'] at har
      cases har
      exact hns ⟨c, us, rv, SrcDefeq.getAppFn_mkAppN_const c us as, hrv, hall,
        by rw [SrcDefeq.getAppNumArgs_mkAppN_const]; omega⟩
    · exact simM_etaA H sr h1 fun rv hrv hall => hr ⟨rv, hrv, hall⟩
  induction hev with
  | beta h1 h2 h3 h4 i1 i2 i3 =>
    intro hn
    obtain ⟨hlam, sf⟩ := i1 (noSNR_head hn h1)
    obtain ⟨ha', sa⟩ := i2 (noSNR_app_arg hn)
    obtain ⟨hv, sb⟩ := i3 (noSNR_inst ⟨hlam.1.1, hlam.1.2⟩ ha')
    exact ⟨hv, simMH_beta_nsr H hN henv hE hsub hB hET hn h1 h2 h3 h4 sf sa sb⟩
  | zeta h1 h2 i1 i2 =>
    intro hn
    obtain ⟨hv', s1⟩ := i1 hn.1.1
    obtain ⟨hv, s2⟩ := i2 (noSNR_inst hn.1.2 hv')
    exact ⟨hv, simMH_of_noHead (noHead_of_notApp fun _ _ h => by cases h) (.zeta h1 h2)
      (simM_zetaA H sr (valueSpecialA hTo) H.resDeps henv hE hsub
        h1 h2 (simM_of_simMH s1) (simM_of_simMH s2))⟩
  | delta h1 h2 h3 i1 =>
    intro _
    obtain ⟨hv, s⟩ := i1 (noSNR_instLevels (noSNR_unfold hEnv h2))
    exact ⟨hv, simMH_of_noHead noHead_const' (.delta h1 h2 h3)
      (simM_deltaA H sr henv hE hsub hinj h1 h2 h3 (simM_of_simMH s))⟩
  | deltaRec h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 i1 i2 =>
    intro hn
    have has := noSNR_args hn.1
    have hvs := noSNR_vals h10 fun i a w ha hw => (i1 i a w ha hw (has a (List.mem_of_getElem? ha))).1
    obtain ⟨hv, s2⟩ := i2 (noSNR_mkAppN (noSNR_instLevels (hEnv.recPre (findDecl_eq_some h2).1 h7)) hvs)
    exact ⟨hv, simMH_of_noHead noHead_spine (.deltaRec h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13)
      (simM_deltaRecA H sr henv hE hsub hinj h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
        (fun i a w ha hw => simM_of_simMH (i1 i a w ha hw (has a (List.mem_of_getElem? ha))).2)
        (simM_of_simMH s2))⟩
  | constAtom h1 =>
    exact fun hn => ⟨hn, simMH_of_noHead noHead_const' (.constAtom h1) (simM_constAtom h1)⟩
  | eta h1 =>
    intro hn
    exact ⟨noSNR_etaSpine h1 (noSNR_args hn.1),
      simMH_of_noHead noHead_spine (.eta h1) (hET hn.2 h1)⟩
  | ctor h1 h2 h3 h4 h5 i1 =>
    intro hn
    have has := noSNR_args hn.1
    have hvs := noSNR_vals h4 fun i a w ha hw => (i1 i a w ha hw (has a (List.mem_of_getElem? ha))).1
    exact ⟨noSNR_mkAppN_const (not_rec_of_ctor h1) hvs,
      simMH_of_noHead noHead_spine (.ctor h1 h2 h3 h4 h5)
      (simM_ctorA H sr henv hsub hbinj h1 h2 h3 h4 h5
        (fun i a w ha hw => simM_of_simMH (i1 i a w ha hw (has a (List.mem_of_getElem? ha))).2))⟩
  | casesIota h1 h2 h3 h4 h5 h6 h7 i1 i2 =>
    intro hn
    have has := noSNR_args hn.1
    obtain ⟨hmv, sm⟩ := i1 (has _ (List.mem_of_getElem? h3))
    obtain ⟨hv, sa⟩ := i2 (noSNR_mkAppN (has _ (List.mem_of_getElem? h6))
      (noSNR_ctorValue_fields hmv h5))
    exact ⟨hv, simMH_of_noHead noHead_spine (.casesIota h1 h2 h3 h4 h5 h6 h7)
      (simM_casesIota_orA H sr henv hE hsub hbinj harity
        (fun h0 h0' => hci h0 h0' h1 h2 h3 h4 h5 h6 h7 (simM_of_simMH sm) sa)
        h1 h2 h3 h4 h5 h6 h7 (simM_of_simMH sm) (simM_of_simMH sa))⟩
  | casesLitZero h1 h2 h3 h4 h5 h6 h7 i1 i2 =>
    intro hn
    have has := noSNR_args hn.1
    obtain ⟨-, sm⟩ := i1 (has _ (List.mem_of_getElem? h4))
    obtain ⟨hv, sa⟩ := i2 (has _ (List.mem_of_getElem? h6))
    exact ⟨hv, simMH_of_noHead noHead_spine (.casesLitZero h1 h2 h3 h4 h5 h6 h7)
      (simM_casesLitZeroA H sr henv hsub h1 h2 h3 h4 h5 h6 h7 (simM_of_simMH sm)
        (simM_of_simMH sa))⟩
  | casesLitSucc h1 h2 h3 h4 h5 h6 h7 i1 i2 =>
    intro hn
    have has := noSNR_args hn.1
    obtain ⟨-, sm⟩ := i1 (has _ (List.mem_of_getElem? h4))
    obtain ⟨hv, sa⟩ := i2 (noSNR_app (has _ (List.mem_of_getElem? h6)) noSNR_lit)
    exact ⟨hv, simMH_of_noHead noHead_spine (.casesLitSucc h1 h2 h3 h4 h5 h6 h7)
      ((Classical.em (SpecialSpine σ _)).elim
        (fun hs => simM_casesLitSucc_ET H sr henv hE hsub hT hs h1 h2 h3 h4 h5 h6 h7
          (simM_of_simMH sm) (simM_of_simMH sa))
        (fun hs => simM_casesLitSuccA H sr henv hE hsub hs h1 h2 h3 h4 h5 h6 h7
          (simM_of_simMH sm) (simM_of_simMH sa)))⟩
  | casesProof h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 i1 i2 =>
    intro hn
    have has := noSNR_args hn.1
    obtain ⟨-, sm⟩ := i1 (has _ (List.mem_of_getElem? h3))
    obtain ⟨hv, sa⟩ := i2 (has _ (List.mem_of_getElem? h14))
    exact ⟨hv, simMH_of_noHead noHead_spine
      (.casesProof h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15)
      (simM_casesProofA H sr henv hsub h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
        (simM_of_simMH sm) (simM_of_simMH sa))⟩
  | quotMk h1 h2 h3 i1 =>
    intro hn
    have has := noSNR_args hn.1
    obtain ⟨ha', s⟩ := i1 (has _ (by simp))
    refine ⟨noSNR_mkAppN_const (not_rec_of_quot h1) ?_, simMH_of_noHead noHead_spine
      (.quotMk h1 h2 h3) (simM_quotMkA H sr henv hsub h1 h2 h3 (simM_of_simMH s))⟩
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact has _ (by simp)
    · exact has _ (by simp)
    · exact ha'
  | quotLift h1 h2 h3 h4 h5 h6 h7 i1 i2 i3 =>
    intro hn
    have has := noSNR_args hn.1
    obtain ⟨hlam, sf⟩ := i1 (has _ (by simp))
    obtain ⟨hq, sq⟩ := i2 (has _ (by simp))
    obtain ⟨hv, sb⟩ := i3 (noSNR_inst ⟨hlam.1.1, hlam.1.2⟩ (noSNR_args hq.1 _ (by simp)))
    exact ⟨hv, simMH_of_noHead noHead_spine (.quotLift h1 h2 h3 h4 h5 h6 h7)
      (simM_quotLift_orA H sr hB henv hE hsub
        (fun hl => absurd hl (binderNameOf_ne_limbs _)) h1 h2 h3 h4 h5 h6 h7
        (simM_of_simMH sf) (simM_of_simMH sq) (simM_of_simMH sb))⟩
  | recIota h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21
      i1 i2 i3 i4 =>
    rename_i c rv T iv cvs motives minors maj mj k mi mk us v ps ms mins mvs fs rfs ihvs
    intro hn
    have has := noSNR_args hn.1
    have hmvs := noSNR_vals h11 fun i a w ha hw =>
      (i1 i a w ha hw (has a (mem4_n (List.mem_of_getElem? ha)))).1
    obtain ⟨hmj, smj⟩ := i2 (has _ mem4_last)
    have hfs := noSNR_ctorValue_fields (noSNR_natLitCtor hTo hmj) h15
    have hrfs := mem_of_mapM_getElem? _ h18
    have hIH : ∀ f ∈ rfs, NoSNR σ (mkAppN (.const c us) (ps ++ ms ++ mvs ++ [f]).toArray) := by
      intro f hf
      refine ⟨(noSNRH_mkAppN _ _).2 ⟨trivial, fun x hx => ?_⟩, not_shortNR_recSpine h1 ?_⟩
      · simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with ((hx | hx) | hx) | rfl
        · exact has x (mem4_l hx)
        · exact has x (mem4_m hx)
        · exact hmvs x hx
        · exact hfs _ (hrfs _ hf)
      · simp only [List.length_append, List.length_singleton]; omega
    have hihvs := noSNR_vals h19 fun i f w hf hw =>
      (i3 i f w hf hw (hIH f (List.mem_of_getElem? hf))).1
    obtain ⟨hv, s4⟩ := i4 (noSNR_mkAppN (hmvs _ (List.mem_of_getElem? h17))
      (fun x hx => (List.mem_append.mp hx).elim (hfs x) (hihvs x)))
    exact ⟨hv, simMH_of_noHead noHead_spine
      (.recIota h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21)
      (O.recIota h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21
        (fun i a w ha hw => simM_of_simMH (i1 i a w ha hw (has a (mem4_n (List.mem_of_getElem? ha)))).2)
        (simM_of_simMH smj)
        (fun i f w hf hw => simM_of_simMH (i3 i f w hf hw (hIH f (List.mem_of_getElem? hf))).2)
        (simM_of_simMH s4))⟩
  | recIotaMut h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22
      h23 h24 h25 i1 i2 i3 i4 =>
    rename_i c rv T cvs motives minors maj mj k mi mk us v ps ms mins mvs fs rfs ihvs ivs j
    intro hn
    have has := noSNR_args hn.1
    have hmvs := noSNR_vals h16 fun i a w ha hw =>
      (i1 i a w ha hw (has a (mem4_n (List.mem_of_getElem? ha)))).1
    obtain ⟨hmj, smj⟩ := i2 (has _ mem4_last)
    have hfs := noSNR_ctorValue_fields (noSNR_natLitCtor hTo hmj) h19
    have hrfs := mem_of_mapM_getElem? _ h22
    have hmi := List.mem_of_getElem? h20
    have hIH : ∀ (hh : RecIH) (f : Lean.Expr), hh ∈ mi.ihs → f ∈ rfs →
        NoSNR σ (mkAppN (.const (mkRecName (rv.all.getD hh.member .anonymous)) us)
          (ps ++ ms ++ mvs ++ [f]).toArray) := by
      intro hh f hih hf
      refine ⟨(noSNRH_mkAppN _ _).2 ⟨trivial, fun x hx => ?_⟩,
        not_shortNR_recMut h1 h2 h3 h5 h11 (h10 _ hmi _ hih) ?_⟩
      · simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with ((hx | hx) | hx) | rfl
        · exact has x (mem4_l hx)
        · exact has x (mem4_m hx)
        · exact hmvs x hx
        · exact hfs _ (hrfs _ hf)
      · simp only [List.length_append, List.length_singleton]; omega
    have hlenI := mapM_getElem?_length _ h22
    have hihvs : ∀ w ∈ ihvs, NoSNR σ w := by
      intro w hw
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
      have hi1 : i < rfs.length := by omega
      have hi2 : i < mi.ihs.length := by omega
      exact (i3 i (mi.ihs[i]) (rfs[i]) _ (List.getElem?_eq_getElem hi2)
        (List.getElem?_eq_getElem hi1) (List.getElem?_eq_getElem hi)
        (hIH _ _ (List.getElem_mem hi2) (List.getElem_mem hi1))).1
    obtain ⟨hv, s4⟩ := i4 (noSNR_mkAppN (hmvs _ (List.mem_of_getElem? h21))
      (fun x hx => (List.mem_append.mp hx).elim (hfs x) (hihvs x)))
    exact ⟨hv, simMH_of_noHead noHead_spine
      (.recIotaMut h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21
        h22 h23 h24 h25)
      (O.recIotaMut h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21
        h22 h23 h24 h25
        (fun i a w ha hw => simM_of_simMH (i1 i a w ha hw (has a (mem4_n (List.mem_of_getElem? ha)))).2)
        (simM_of_simMH smj)
        (fun i hh f w hih hf hw => simM_of_simMH (i3 i hh f w hih hf hw
          (hIH hh f (List.mem_of_getElem? hih) (List.mem_of_getElem? hf))).2)
        (simM_of_simMH s4))⟩
  | recIotaNested _ _ hind hnn => exact absurd (SrcDefeq.numNested_eq_zero henv hsub hind) hnn
  | recProof h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24
      h25 h26 h27 i1 i2 i3 =>
    intro hn
    have has := noSNR_args hn.1
    obtain ⟨-, sm⟩ := i2 (has _ (by simp))
    obtain ⟨hv, sv⟩ := i3 (has _ (by simp))
    exact ⟨hv, simMH_of_noHead noHead_spine
      (.recProof h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23
        h24 h25 h26 h27)
      (Iface19.simM_recProofA H sr henv hE hsub h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
        h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27
        (fun i a w ha hw => simM_of_simMH
          (i1 i a w ha hw (has a (by simp [List.mem_of_getElem? ha]))).2)
        (simM_of_simMH sm) (simM_of_simMH sv))⟩
  | proj h1 h2 h3 i1 =>
    intro hn
    obtain ⟨hm, s⟩ := i1 ⟨hn.1.1, hn.1.2⟩
    exact ⟨noSNR_ctorValue_fields hm h2 _ (List.mem_of_getElem? h3),
      simMH_of_noHead (noHead_of_notApp fun _ _ h => by cases h) (.proj h1 h2 h3)
      (simM_projA H sr henv hE hsub hB hbinj h1 h2 h3 (simM_of_simMH s))⟩
  | projProp h1 h2 h3 i1 =>
    intro hn
    obtain ⟨hm, s⟩ := i1 ⟨hn.1.1, hn.1.2⟩
    exact ⟨⟨⟨hm.1, hm.2⟩, not_shortNRk_of fun _ _ h => by cases h⟩,
      simMH_of_noHead (noHead_of_notApp fun _ _ h => by cases h) (.projProp h1 h2 h3)
      (simM_projPropA H sr henv hE hsub hbinj h1 h2 h3 (simM_of_simMH s))⟩
  | lit =>
    exact fun hn => ⟨hn, simMH_of_noHead (noHead_of_notApp fun _ _ h => by cases h) .lit
      (simM_lit H _)⟩
  | appCong h1 h2 h3 h4 h5 i1 i2 =>
    intro hn
    obtain ⟨hf', s1⟩ := i1 (noSNR_head hn h1)
    obtain ⟨ha', s2⟩ := i2 (noSNR_app_arg hn)
    exact ⟨noSNR_app hf' ha', simMH_appCong H hN henv hE hsub hB h1 h2 h3 h4 h5 s1 s2⟩
  | mdata h1 i1 =>
    intro hn
    obtain ⟨hv, s⟩ := i1 ⟨hn.1.1, hn.1.2⟩
    exact ⟨hv, simMH_of_noHead (noHead_of_notApp fun _ _ h => by cases h) (.mdata h1)
      (simM_mdataA H sr h1 (simM_of_simMH s))⟩
  | atom h1 =>
    exact fun hn => ⟨hn, simMH_of_noHead
      (noHead_of_notApp fun _ _ h => by subst h; exact h1.elim) (.atom h1) (simM_atom h1)⟩
  | kernelConst h1 =>
    exact fun hn => ⟨hn, simMH_of_noHead noHead_const' (.kernelConst h1)
      (simM_kernelConstA H sr h1)⟩
  | kernelOp h1 h2 h3 h4 h5 i1 =>
    intro hn
    have has := noSNR_args hn.1
    exact ⟨noSNR_resExprA hB hTo h1 h5, simMH_of_noHead noHead_spine (.kernelOp h1 h2 h3 h4 h5)
      (simM_kernelOpA H sr hE hB h1 h2 h3 h4 h5
        (fun i a w ha hw => simM_of_simMH (i1 i a w ha hw (has a (List.mem_of_getElem? ha))).2))⟩
  | natZero =>
    exact fun _ => ⟨noSNR_lit, simMH_of_noHead noHead_const' .natZero (simM_natZeroA H sr)⟩
  | natSucc h1 i1 =>
    intro hn
    obtain ⟨-, s⟩ := i1 (noSNR_app_arg hn)
    exact ⟨noSNR_lit, simMH_of_noHead (noHead_of_const rfl) (.natSucc h1)
      (simM_natSuccA H sr henv hsub h1 (simM_of_simMH s))⟩
  | kernelOpApp h1 h2 h3 h4 h5 h6 i1 i2 =>
    intro hn
    obtain ⟨-, s1⟩ := i1 (noSNR_head hn h1)
    obtain ⟨-, s2⟩ := i2 (noSNR_app_arg hn)
    exact ⟨noSNR_resExprA hB hTo h2 h6,
      simMH_kernelOpApp H hN hE hB henv hsub h1 h2 h3 h4 h5 h6 s1 s2⟩

end EraseProof.Machine
