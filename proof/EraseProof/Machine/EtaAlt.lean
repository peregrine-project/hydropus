import EraseProof.Machine.CasesIota0
import EraseProof.Machine.CasesSucc
import EraseProof.Machine.Beta

/-!
# Saturated successor alternatives of `Nat.casesOn`

`SatAltM σ alt`: the successor alternative `alt` is a constant with an arity (a constructor,
`casesOn`, quotient or recursor constant) applied to at least that many arguments, and the constant
is neither `Nat.zero` nor `Nat.succ`.
-/

open Lean Erasure EraseProof AsmNat
open LcnfProof.PassB.N
open Pipeline.Spec
open Metalean (Defeq TypeEq EnvWF WHRedS)

namespace EraseProof.Machine

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {σ : EvalEnv}
variable {lps : List Name}

/-- **An erasure of a λ**: `□`, or a λ□ λ erasing the body under the binder's translation. -/
theorem ErasesM.lam_inv {x : Name} {A b : Lean.Expr} {bi : BinderInfo} {F' : LBTerm}
    (h : ErasesM E B lps σ .nil List.nil (.lam x A b bi) F') :
    (F' = .box ∧ ErasableS E B lps .nil List.nil (.lam x A b bi)) ∨
      ∃ A' b', F' = .lambda (binderNameOf x) b' ∧ TrM E B lps .nil List.nil A A' ∧
        E[.nil] ⊢ A' typ ∧
        ErasesM E B lps σ (Metalean.Ctx.nil.snoc A') (MLCtx.pushLam List.nil none) b b' := by
  generalize hx : Lean.Expr.lam x A b bi = y at h
  cases h with
  | box hb => subst hx; exact .inl ⟨rfl, hb⟩
  | lam hA hAt hb => cases hx; exact .inr ⟨_, _, rfl, hA, hAt, hb⟩
  | ctor | cases | casesReduced | eta | quotMk | quotLift | recLet | recFix | casesNat | natRec =>
    exact absurd hx (CasesWhred.ne_mkAppN_const fun _ _ h => by cases h)
  | bvar | fvar | letE | app | const | fixVar | constFix | proj | litSmall | litBig | litVal
  | natZero | natSucc | mdata =>
    cases hx

variable {P : List ConstantInfo} {lenv : GlobalDeclarations}

/-- **An erasure of a short spine of the recursor of `Nat`**: `□`, an erasure of its η-expansion,
or `ErasesM.natRec`, which erases the spine with one more argument to the λ□ application. -/
theorem ErasesM.natRec_inv (H : MachineEnv E B lps σ lenv) {c : Name} {us : List Level}
    {bs : List Lean.Expr} {rv : RecursorVal} {e' a : Lean.Expr} {s' a' : LBTerm}
    (hc : findDecl σ.decls c = some (.recInfo rv)) (hall : rv.all = [``Nat])
    (heta : σ.etaSpine? c us bs = some e')
    (h : ErasesM E B lps σ .nil List.nil (mkAppN (.const c us) bs.toArray) s')
    (ha : ErasesM E B lps σ .nil List.nil a a') :
    (s' = .box ∧ ErasableS E B lps .nil List.nil (mkAppN (.const c us) bs.toArray)) ∨
      ErasesM E B lps σ .nil List.nil e' s' ∨
      ErasesM E B lps σ .nil List.nil (.app (mkAppN (.const c us) bs.toArray) a) (.app s' a') := by
  have key : ∀ (l : List Lean.Expr),
      mkAppN (.const c us) (l ++ [a]).toArray = .app (mkAppN (.const c us) l.toArray) a :=
    fun l => SrcDefeq.mkAppN_snoc c us l a
  have hfn := SrcDefeq.getAppFn_mkAppN_const c us bs
  have hsa : specialArity σ c = some (rv.numParams + rv.numMotives + rv.numMinors +
      rv.numIndices + 1) := by simp [specialArity, hc]
  have hnd : ∀ d, findDecl σ.decls c = some d → d = .recInfo rv := fun d hd => by
    rw [hc] at hd; cases hd; rfl
  generalize hx : mkAppN (.const c us) bs.toArray = x at h hfn
  cases h with
  | box hb => subst hx; exact .inl ⟨rfl, hb⟩
  | eta he h' =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hx
    rw [heta] at he; cases he
    exact .inr (.inl h')
  | natRec hcr hall' hlen hargs =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hx
    refine .inr (.inr ?_)
    have := ErasesM.natRec (us := us) hcr hall' (by simp [hlen])
      (SimIota.forall_snoc_intro hlen hargs ha)
    rwa [key, RecEval.mkApps_snoc] at this
  | ctor hc' =>
    obtain ⟨rfl, -, -⟩ := SimIota.mkAppN_inj hx
    cases hnd _ hc'
  | cases hco | casesReduced hco | casesNat hco =>
    obtain ⟨rfl, -, -⟩ := SimIota.mkAppN_inj hx
    obtain ⟨d, hd⟩ := SrcDefeq.casesOn?_defn hco
    cases hnd _ hd
  | quotMk hcq | quotLift hcq =>
    obtain ⟨rfl, -, -⟩ := SimIota.mkAppN_inj hx
    cases hnd _ hcq
  | recLet hcr hnn | recFix hcr hnn =>
    obtain ⟨rfl, -, -⟩ := SimIota.mkAppN_inj hx
    rw [hc] at hcr; cases hcr
    exact absurd hall hnn
  | app hns => exact absurd ⟨c, us, hfn, .inr (.inr (.inr ⟨rv, hc⟩))⟩ hns
  | const _ hsa' =>
    obtain ⟨-, rfl, -⟩ := SrcDefeq.spine_const hx
    rw [hsa] at hsa'; cases hsa'
  | fixVar _ _ hF => cases hF
  | constFix hci hdef =>
    obtain ⟨-, rfl, -⟩ := SrcDefeq.spine_const hx
    cases hnd _ hci
    simp [ConstantInfo.isDefinition] at hdef
  | natZero =>
    obtain ⟨-, rfl, -⟩ := SrcDefeq.spine_const hx
    obtain ⟨⟨cv, hcv, -⟩, -⟩ := H.natDecl
    cases hnd _ hcv
  | natSucc =>
    simp only [Lean.Expr.getAppFn] at hfn
    cases hfn
    obtain ⟨-, ⟨cv, hcv, -⟩⟩ := H.natDecl
    cases hnd _ hcv
  | bvar | fvar | lam | letE | proj | litSmall | litBig | litVal | mdata => cases hfn

/-- **`Nat.casesOn` on `k + 1` at a short special alternative** (`SrcEvalM.casesLitSucc`): the
successor alternative is a spine with an arity and missing arguments (for example `Nat.succ`),
whose η-expansion binds a name other than `limbs`. Its erasure is `□`, a λ□ λ (`ErasesM.eta_inv`,
`ErasesM.lam_inv`) or, for the recursor of `Nat`, the λ□ constant `Nat.rec` applied to the erased
arguments, which erases `alt k` with one more argument (`ErasesM.natRec_inv`). λ□ applies the λ
to `enc k`, and the substituted body
(`ErasesM.instS`) erases the application `alt k` (`SimIota.etaSpine?_snoc`). The typing of the
literal at the λ's domain comes from the weak-head reduct of the `casesOn` spine, the alternative's
translation applied to the literal's (`CasesWhred.casesOnLit_whred_spine`). -/
theorem simM_casesLitSucc_eta (H : MachineEnv E B lps σ lenv) (sr : SubjRedM E B lps σ)
    (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P) {c c' : Name}
    {us us' : List Level} {iv : InductiveVal} {as bs : List Lean.Expr} {m alt v : Lean.Expr}
    {k : Nat} {x : Name} {A b : Lean.Expr} {bi : BinderInfo}
    (hfn : alt = mkAppN (.const c' us') bs.toArray)
    (heta : σ.etaSpine? c' us' bs = some (.lam x A b bi))
    (hlimbs : binderNameOf x ≠ .named "limbs")
    (hcs : σ.casesOn? c = some iv) (hnat : iv.name = ``Nat) (hlen : as.length = casesArity iv)
    (hm : as[casesMajor iv]? = some m)
    (hmv : SrcEvalM σ (SrcConv E B lps) m (.lit (.natVal (k + 1))))
    (halt : as[casesMajor iv + 2]? = some alt)
    (hv : SrcEvalM σ (SrcConv E B lps) (.app alt (.lit (.natVal k))) v)
    (ihm : SimM E B lps σ lenv m (.lit (.natVal (k + 1))))
    (iha : SimM E B lps σ lenv (.app alt (.lit (.natVal k))) v) :
    SimM E B lps σ lenv (mkAppN (.const c us) as.toArray) v := by
  intro t tb he ⟨T, ht⟩ her hdeps
  have hok := SrcDefeq.nil_ok (E := E) (lps := lps)
  have hord := henv.metaOrderOK
  have hsrc : SrcEvalM σ (SrcConv E B lps) (mkAppN (.const c us) as.toArray) v :=
    .casesLitSucc hcs hnat hlen hm hmv halt hv
  have hiv := H.natCases c iv hcs hnat
  -- the typed translations of the major, of `alt k` and of `alt₀ k₀`
  obtain ⟨m₀, M, hm₀, hM⟩ := SimInd.casesOn_arg henv hsub hcs hm he ht
  have hS : SrcDefeq.Sound E B lps m (.lit (.natVal (k + 1))) := fun he ht => sr he ht hmv
  obtain ⟨t₂, ht₂, hd2⟩ := SrcDefeq.major_congr henv hE hsub hcs hm hS he ht
  have hj : casesMajor iv + 1 < as.length := by
    have := (List.getElem?_eq_some_iff.mp halt).1; omega
  obtain ⟨args, a, hsplit, hlen₂, hm₂, hrest⟩ := SrcDefeq.split_set (.lit (.natVal (k + 1))) hj
  rw [hsplit] at ht₂
  obtain ⟨alt₁, t₃, halt₁, ht₃, hred⟩ := casesOnLit_whred henv hsub hcs hnat (by omega) hm₂ ht₂
  obtain ⟨alt₂, alt₀, fs', halt₂, halt₀, hfs', hred'⟩ :=
    CasesWhred.casesOnLit_whred_spine henv hsub hcs hnat (by omega) hm₂ ht₂
  have h2 : casesMajor iv + 1 + min (k + 1) 1 = casesMajor iv + 2 := by omega
  rw [h2, hrest _ (by omega), halt, Option.some.injEq] at halt₁ halt₂
  subst halt₁ halt₂
  simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at ht₃ hfs'
  obtain ⟨k₀, rfl⟩ : ∃ k₀, fs' = [k₀] := by
    cases hfs' with
    | cons _ hr => cases hr; exact ⟨_, rfl⟩
  have hk₀ : TrM E B lps .nil List.nil (.lit (.natVal k)) k₀ := by
    cases hfs' with
    | cons h _ => exact h
  have hd3 := WHRedS.defeq hE hok hred hd2.right
  have hd4 := WHRedS.defeq hE hok hred' hd2.right
  have happ : E[.nil] ⊢ .app alt₀ k₀ : T := by simpa [Metalean.Expr.appList] using hd4.right
  -- the erasure
  rcases ErasesM.casesNat_inv hcs hiv hlen (findFix_nil (ζ := ζ) (lps := lps)) her with
    ⟨rfl, hbx⟩ | ⟨mot, d, z, s, d', z', s', nn, rfl, rfl, hd, -, hs⟩
  · exact simM_box H sr hsrc hbx
  have h1 : casesMajor iv = 1 := by rw [casesMajor, hiv.params, hiv.indices]
  rw [h1] at hm halt
  cases hm; cases halt
  obtain ⟨hdd, -, hds⟩ := deps_casesNatT hdeps
  obtain ⟨mb, -, hevm, hnum⟩ := ihm hm₀ ⟨M, hM⟩ hd hdd
  rw [hnum (k + 1) rfl] at hevm
  -- the alternative's value: its η-expansion
  obtain ⟨X, Y, hl, hka, -⟩ := happ.app_inv
  have hevη : SrcEvalM σ (SrcConv E B lps) alt (.lam x A b bi) := by
    subst hfn; exact .eta heta
  obtain ⟨tl, htl, hdl⟩ := sr halt₀ hl hevη
  obtain ⟨ta', hta', hda'⟩ := sr hk₀ hka .lit
  subst hfn
  -- `□`: the application is erasable
  have hbox : ErasableS E B lps .nil List.nil (mkAppN (.const c' us') bs.toArray) →
      ∃ vb, ErasesM E B lps σ .nil List.nil v vb ∧
        LBEvalS RNatS defaultFlags lenv (casesNatT nn d' (lbLift 1 0 z') (lbLift 1 0 .box)) vb ∧
        ∀ y, v = .lit (.natVal y) → vb = enc y := by
    intro hbA
    have hEv := ErasableS.evalM sr hv (SimIota.erasable_app hE hbA halt₀ hk₀ happ)
    refine ⟨.box, .box hEv,
      evalS_casesNat_succ H.cases hevm (.box (.atom rfl) (Middle.LBoxNat.enc_self k)), ?_⟩
    intro y hy
    subst hy
    exact absurd hEv (H.natNE _ (.lit y))
  have hcase : (s' = .box ∧ ErasableS E B lps .nil List.nil (mkAppN (.const c' us') bs.toArray)) ∨
      ErasesM E B lps σ .nil List.nil
        (.app (mkAppN (.const c' us') bs.toArray) (.lit (.natVal k))) (.app s' (enc k)) ∨
      ErasesM E B lps σ .nil List.nil (.lam x A b bi) s' := by
    by_cases hrec : ∃ rv, findDecl σ.decls c' = some (.recInfo rv) ∧ rv.all = [``Nat]
    · obtain ⟨rv, hcr, hall⟩ := hrec
      rcases ErasesM.natRec_inv H hcr hall heta hs (.litVal (k := k)) with h | h | h
      · exact .inl h
      · exact .inr (.inr h)
      · exact .inr (.inl h)
    · rcases ErasesM.eta_inv H (findFix_nil (ζ := ζ) (lps := lps)) heta
        (fun rv h1 h2 => hrec ⟨rv, h1, h2⟩) hs with h | h
      · exact .inl h
      · exact .inr (.inr h)
  rcases hcase with ⟨rfl, hbA⟩ | hext | hse
  · exact hbox hbA
  · obtain ⟨vb, hvb, hevb, hnumv⟩ := iha ht₃ ⟨T, hd3.right⟩ hext (.app hds (deps_enc k))
    exact ⟨vb, hvb, evalS_casesNat_succ H.cases hevm hevb, hnumv⟩
  rcases ErasesM.lam_inv hse with ⟨rfl, hbL⟩ | ⟨A', b', rfl, hA', hA't, hb'⟩
  · obtain ⟨w, hw, Tw, hwT, hwA⟩ := hbL
    have hwt := SimCases.trM_defeq hE hw htl hwT hdl.right
    exact hbox ⟨alt₀, halt₀,
      RelInst.IsErasable.of_defeq (Defeq.retype hE hok hdl.symm hwt.right) hwA⟩
  -- a λ□ λ: β with the encoding of `k`
  obtain ⟨A₀, b₀, rfl, hA₀, hb₀⟩ := SimCases.trM_lam_inv htl
  have h1 : E[.nil] ⊢ .app alt₀ k₀ ≡ .app (.lam A₀ b₀) ta' : T :=
    DCong.defeq hE not_false (.app (.leaf hdl) (.leaf hda')) hok (DCong.CtxConv.refl hok) happ
  obtain ⟨X', Y', hl', hta'', -⟩ := h1.right.app_inv
  obtain ⟨T₀, -, hb₀T, hπ⟩ := hl'.lam_inv
  have htaA : E[.nil] ⊢ ta' : A₀ := (TypeEq.forallE_inj hE hok hπ).1.conv hta''
  obtain ⟨u, hA₀u⟩ := htaA.regular
  have hval : SpecialSpine σ (.lit (.natVal k)) → ShapeM σ (.lit (.natVal k)) := by
    rintro ⟨_, _, h, -⟩
    cases h
  obtain ⟨l, hl''⟩ := hA't
  have hAA : E[.nil] ⊢ A₀ ≡ _ : .sort u := SimCases.trM_defeq hE hA₀ hA' hA₀u hl''
  have hb₀T'' := Defeq.snocConv hAA hb₀T
  have hokA : E[Metalean.Ctx.nil.snoc _] ⊢ ok := .snoc hok ⟨l, hl''⟩
  have htb'' := InstPre.PreTr.recover hord (InstPre.PreTr.ofTrM hb₀) (InstPre.Thin.id _) hokA
    ⟨T₀, by rw [Metalean.Expr.rename_id]; exact hb₀T''⟩
  have hsubst := ErasesM.instS henv hE hok hsub hval hb' htb'' hb₀T'' .litVal hta'
    (Defeq.defeqDF hAA htaA) (closed0M (σ := σ) hta' .litVal) fun _ => rfl
  -- the substituted body erases `alt k`
  have hEapp : ErasesM E B lps σ .nil List.nil
      (.app (mkAppN (.const c' us') bs.toArray) (.lit (.natVal k))) (csubst (enc k) 0 b') := by
    obtain ⟨ar, -, hlt, hshort, hsat⟩ := SimIota.etaSpine?_snoc (.lit (.natVal k)) heta
    rw [← SrcDefeq.mkAppN_snoc]
    by_cases hlt' : bs.length + 1 < ar
    · exact .eta (hshort hlt') hsubst
    · rw [← hsat (by omega)]
      exact hsubst
  cases hds with
  | lambda hdb =>
  obtain ⟨vb, hvb, hevb, hnumv⟩ :=
    iha ht₃ ⟨T, hd3.right⟩ hEapp (ErasesDepsM.csubst (deps_enc k) hdb)
  exact ⟨vb, hvb, evalS_casesNat_succ H.cases hevm
    (.beta (.atom rfl) (encLit_none_of hlimbs) (Middle.LBoxNat.enc_self k) hevb), hnumv⟩

/-- A successor alternative that `simM_casesLitSucc_eta` covers: a short special spine whose
η-expansion binds a name other than `limbs`. -/
def ShortAltM (σ : EvalEnv) (alt : Lean.Expr) : Prop :=
  ∃ c' us' bs x A b bi, alt = mkAppN (.const c' us') (bs : List Lean.Expr).toArray ∧
    σ.etaSpine? c' us' bs = some (.lam x A b bi) ∧ binderNameOf x ≠ .named "limbs"

/-- **λ□ β, inverted**: an application whose head evaluates to a λ that encodes no number, applied
to an argument that evaluates only to itself, evaluates as the substituted body (the other rules
of `LBEvalS` at an application ask a head value that is not a λ; `evalS_det'`). The base case of
the λ□-side route. -/
theorem evalS_beta_inv {f a res b : LBTerm} {na : BinderName}
    (hf : LBEvalS RNatS defaultFlags lenv f (.lambda na b))
    (ha : Middle.LBoxNat.FixedS RNatS lenv a)
    (h : LBEvalS RNatS defaultFlags lenv (.app f a) res) :
    LBEvalS RNatS defaultFlags lenv (csubst a 0 b) res := by
  have hd : ∀ {X : LBTerm}, LBEvalS RNatS defaultFlags lenv f X → X = .lambda na b :=
    fun hX => evalS_det' hX hf
  have hh : ∀ {h : LBTerm} {xs : List LBTerm}, mkApps h xs = .lambda na b → headOf h = .lambda na b :=
    fun hx => by rw [← headOf_mkApps (args := _), hx]; rfl
  cases h with
  | box h1 => cases hd h1
  | beta h1 _ h3 h4 =>
    cases hd h1
    rw [← ha _ h3]
    exact h4
  | fix _ h1 => have := hh (hd h1); simp [headOf] at this
  | fixValue _ h1 => have := hh (hd h1); simp [headOf] at this
  | fix' _ h1 => cases hd h1
  | construct _ _ h1 => have := hh (hd h1); simp [headOf] at this
  | appCong h1 h2 =>
    cases hd h1
    simp [isLambdaT] at h2
  | axPartial h1 => have := hh (hd h1); simp [headOf] at this
  | axFull h1 => have := hh (hd h1); simp [headOf] at this
  | atom hat => simp [lbAtom] at hat

/-- λ□ λs over a body, the outermost binder first. -/
def lbLams (ns : List BinderName) (t : LBTerm) : LBTerm := ns.foldr .lambda t

/-- Substitution under λ□ λs. -/
theorem csubst_lbLams (w : LBTerm) (t : LBTerm) :
    ∀ (ns : List BinderName) (k : Nat),
      csubst w k (lbLams ns t) = lbLams ns (csubst w (k + ns.length) t)
  | [], k => rfl
  | n :: ns, k => by
    show LBTerm.lambda n (csubst w (k + 1) (lbLams ns t)) = .lambda n (lbLams ns _)
    rw [csubst_lbLams w t ns (k + 1), List.length_cons, Nat.add_assoc, Nat.add_comm 1]

/-- **λ□ β on λs, inverted**: a head that evaluates to `n + 1` λs, applied to `n + 1` closed
arguments that evaluate to themselves only, evaluates as the body with the arguments substituted
(`substl` of the reversed arguments, the form of `iotaRed`). E14's step 2. -/
theorem evalS_lams_inv {res : LBTerm} :
    ∀ (ws : List LBTerm) (f : LBTerm) (n : BinderName) (ns : List BinderName) (t : LBTerm),
      ws.length = ns.length + 1 →
      (∀ w ∈ ws, LBEvalS RNatS defaultFlags lenv w w ∧ Middle.LBoxNat.FixedS RNatS lenv w ∧
        closedn 0 w = true) →
      (∀ m ∈ n :: ns, m ≠ .named "limbs") →
      LBEvalS RNatS defaultFlags lenv f (lbLams (n :: ns) t) →
      LBEvalS RNatS defaultFlags lenv (mkApps f ws) res →
      LBEvalS RNatS defaultFlags lenv (substl ws.reverse t) res
  | [], _, _, _, _, hl, _, _, _, _ => by simp at hl
  | w :: ws, f, n, ns, t, hl, hw, hn, hf, h => by
    obtain ⟨hww, hwF, hwc⟩ := hw w (List.mem_cons_self ..)
    have hws : ∀ w' ∈ ws, LBEvalS RNatS defaultFlags lenv w' w' ∧
        Middle.LBoxNat.FixedS RNatS lenv w' ∧ closedn 0 w' = true :=
      fun w' h' => hw w' (List.mem_cons_of_mem _ h')
    have hnl : encLit? (.lambda n (lbLams ns t)) = none := by
      have := hn n (List.mem_cons_self ..)
      cases n with
      | named s =>
        have hs : s ≠ "limbs" := fun e => this (by rw [e])
        simp [encLit?, hs]
      | _ => rfl
    have hwcs : ∀ g ∈ ws, closedn 0 g = true := fun g hg => (hws g hg).2.2
    cases ns with
    | nil =>
      obtain rfl : ws = List.nil := List.eq_nil_of_length_eq_zero (by simpa using hl)
      exact evalS_beta_inv hf hwF h
    | cons n' ns' =>
      have hg : LBEvalS RNatS defaultFlags lenv (.app f w)
          (lbLams (n' :: ns') (csubst w (ns'.length + 1) t)) := by
        refine .beta hf hnl hww ?_
        have : csubst w 0 (lbLams (n' :: ns') t) =
            lbLams (n' :: ns') (csubst w (ns'.length + 1) t) := by
          rw [csubst_lbLams]; simp
        exact this ▸ .atom rfl
      have hl' : ws.length = ns'.length + 1 := by simpa using hl
      have ih := evalS_lams_inv ws (.app f w) n' ns' (csubst w (ns'.length + 1) t) hl' hws
        (fun m hm => hn m (List.mem_cons_of_mem _ hm)) hg h
      rw [substl_cons_closed hwc hwcs, hl']
      exact ih

/-- **One more argument on a saturated special spine**: an erasure of a spine with its arity or
more arguments, whose head is neither `Nat.zero` nor `Nat.succ`, is `□`, or its rule (`ctor`,
`cases`, `casesReduced`, `casesNat`, `natRec`, `quotMk`, `quotLift`, `recLet`, `recFix`) erases the
spine with one more argument to the λ□ application. -/
theorem ErasesM.app_extend {c : Name} {us : List Level} {bs : List Lean.Expr} {ar : Nat}
    {s' a' : LBTerm} {a : Lean.Expr} (har : specialArity σ c = some ar) (hge : ar ≤ bs.length)
    (hz : c ≠ ``Nat.zero) (hsu : c ≠ ``Nat.succ)
    (h : ErasesM E B lps σ .nil List.nil (mkAppN (.const c us) bs.toArray) s')
    (ha : ErasesM E B lps σ .nil List.nil a a') :
    (s' = .box ∧ ErasableS E B lps .nil List.nil (mkAppN (.const c us) bs.toArray)) ∨
      ErasesM E B lps σ .nil List.nil (.app (mkAppN (.const c us) bs.toArray) a) (.app s' a') := by
  have key : ∀ (l : List Lean.Expr),
      mkAppN (.const c us) (l ++ [a]).toArray = .app (mkAppN (.const c us) l.toArray) a :=
    fun l => SrcDefeq.mkAppN_snoc c us l a
  have hfn := SrcDefeq.getAppFn_mkAppN_const c us bs
  generalize hx : mkAppN (.const c us) bs.toArray = x at h hfn
  cases h with
  | box hb => subst hx; exact .inl ⟨rfl, hb⟩
  | eta he _ =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hx
    obtain ⟨ar', har', hlt⟩ := SimCases.etaSpine?_lt he
    rw [har] at har'; cases har'; omega
  | ctor hc hnN hnp hid hle hlen hall =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hx
    refine .inr ?_
    have := ErasesM.ctor (us := us) hc hnN hnp hid (by simp; omega) (by simp [hlen])
      (SimIota.forall_snoc_intro hlen hall ha)
    rwa [key, RecEval.mkApps_snoc] at this
  | cases hco hnN hnr hss hid hpre halts hm hbrs hcf halt hlex hext =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hx
    refine .inr ?_
    have := ErasesM.cases (us := us) hco hnN hnr hss hid hpre halts hm hbrs hcf halt
      (by simp [hlex]) (SimIota.forall_snoc_intro hlex hext ha)
    rwa [← List.append_assoc, key, RecEval.mkApps_snoc] at this
  | casesReduced hco hfe hcs hcv hidx hpre hal hlex hext =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hx
    refine .inr ?_
    rw [← key, ← RecEval.mkApps_snoc, List.append_assoc _ _ (List.cons a' List.nil),
      List.append_assoc _ _ (List.cons a List.nil)]
    exact ErasesM.casesReduced hco hfe hcs hcv hidx hpre hal
      (by simp [hlex]) (SimIota.forall_snoc_intro hlex hext ha)
  | casesNat hco hnat hd hzz hs hlex hext =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hx
    refine .inr ?_
    rw [← key, ← RecEval.mkApps_snoc, List.append_assoc _ _ (List.cons a List.nil)]
    exact ErasesM.casesNat hco hnat hd hzz hs
      (by simp [hlex]) (SimIota.forall_snoc_intro hlex hext ha)
  | natRec hcr hall hlen hargs =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hx
    refine .inr ?_
    have := ErasesM.natRec (us := us) hcr hall (by simp [hlen])
      (SimIota.forall_snoc_intro hlen hargs ha)
    rwa [key, RecEval.mkApps_snoc] at this
  | quotMk hcq hk hq hlex hext =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hx
    refine .inr ?_
    rw [← key, ← RecEval.mkApps_snoc, List.append_assoc _ _ (List.cons a List.nil)]
    exact ErasesM.quotMk hcq hk hq (by simp [hlex]) (SimIota.forall_snoc_intro hlex hext ha)
  | quotLift hcq hk hf hq hlex hext =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hx
    refine .inr ?_
    rw [← key, ← RecEval.mkApps_snoc, List.append_assoc _ _ (List.cons a List.nil),
      List.cons_append]
    exact ErasesM.quotLift hcq hk hf hq (by simp [hlex]) (SimIota.forall_snoc_intro hlex hext ha)
  | recLet hcr hnn hF hps hms hmins his hml hmins' hil his' hmaj hlex hext =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hx
    refine .inr ?_
    rw [← key, ← RecEval.mkApps_snoc, List.append_assoc _ _ (List.cons a List.nil)]
    exact ErasesM.recLet hcr hnn hF hps hms hmins his hml hmins' hil his' hmaj
      (by simp [hlex]) (SimIota.forall_snoc_intro hlex hext ha)
  | recFix hcr hnn hF hps hms hmins his hml hmins' hws hil his' hmaj hlex hext =>
    obtain ⟨rfl, rfl, rfl⟩ := SimIota.mkAppN_inj hx
    refine .inr ?_
    rw [← key, ← RecEval.mkApps_snoc, List.append_assoc _ _ (List.cons a' List.nil),
      List.append_assoc _ _ (List.cons a List.nil)]
    exact ErasesM.recFix hcr hnn hF hps hms hmins his hml hmins' hws hil his' hmaj
      (by simp [hlex]) (SimIota.forall_snoc_intro hlex hext ha)
  | app hns =>
    rcases SrcDefeq.specialArity_some har with ⟨cv, hcv, -⟩ | ⟨iv, hiv⟩ | ⟨qv, hqv, hq⟩ |
      ⟨rv, hrv, -⟩
    · exact absurd ⟨c, us, hfn, .inl ⟨cv, hcv⟩⟩ hns
    · exact absurd ⟨c, us, hfn, .inr (.inl (by rw [hiv]; rfl))⟩ hns
    · exact absurd ⟨c, us, hfn, .inr (.inr (.inl ⟨qv, hqv, by rw [hq]; rfl⟩))⟩ hns
    · exact absurd ⟨c, us, hfn, .inr (.inr (.inr ⟨rv, hrv⟩))⟩ hns
  | const _ hsa =>
    obtain ⟨-, rfl, -⟩ := SrcDefeq.spine_const hx
    rw [hsa] at har; cases har
  | fixVar _ _ hF => cases hF
  | constFix hci hdef hco =>
    obtain ⟨-, rfl, -⟩ := SrcDefeq.spine_const hx
    rw [SimCases.specialArity_defn hci hdef hco] at har; cases har
  | natZero =>
    obtain ⟨-, rfl, -⟩ := SrcDefeq.spine_const hx
    exact absurd rfl hz
  | natSucc =>
    simp only [Lean.Expr.getAppFn] at hfn
    cases hfn
    exact absurd rfl hsu
  | bvar | fvar | lam | letE | proj | litSmall | litBig | litVal | mdata => cases hfn

/-- A saturated successor alternative: a special spine with its arity or
more arguments, headed by neither `Nat.zero` nor `Nat.succ`. -/
def SatAltM (σ : EvalEnv) (alt : Lean.Expr) : Prop :=
  ∃ c' us' bs ar, alt = mkAppN (.const c' us') (bs : List Lean.Expr).toArray ∧
    specialArity σ c' = some ar ∧ ar ≤ bs.length ∧ c' ≠ ``Nat.zero ∧ c' ≠ ``Nat.succ

/-- **`Nat.casesOn` on `k + 1` at a saturated special alternative** (`SrcEvalM.casesLitSucc`): the
alternative's rule erases `alt k` to the λ□ application of its erasure to `enc k`
(`ErasesM.app_extend`), which is what `casesNatT` evaluates; at `□`, `alt k` is erasable
(`SimIota.erasable_app`, typed through `CasesWhred.casesOnLit_whred_spine`). -/
theorem simM_casesLitSucc_sat (H : MachineEnv E B lps σ lenv) (sr : SubjRedM E B lps σ)
    (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P) {c c' : Name}
    {us us' : List Level} {iv : InductiveVal} {as bs : List Lean.Expr} {m alt v : Lean.Expr}
    {k ar : Nat}
    (hfn : alt = mkAppN (.const c' us') bs.toArray)
    (har : specialArity σ c' = some ar) (hge : ar ≤ bs.length)
    (hz : c' ≠ ``Nat.zero) (hsu : c' ≠ ``Nat.succ)
    (hcs : σ.casesOn? c = some iv) (hnat : iv.name = ``Nat) (hlen : as.length = casesArity iv)
    (hm : as[casesMajor iv]? = some m)
    (hmv : SrcEvalM σ (SrcConv E B lps) m (.lit (.natVal (k + 1))))
    (halt : as[casesMajor iv + 2]? = some alt)
    (hv : SrcEvalM σ (SrcConv E B lps) (.app alt (.lit (.natVal k))) v)
    (ihm : SimM E B lps σ lenv m (.lit (.natVal (k + 1))))
    (iha : SimM E B lps σ lenv (.app alt (.lit (.natVal k))) v) :
    SimM E B lps σ lenv (mkAppN (.const c us) as.toArray) v := by
  intro t tb he ⟨T, ht⟩ her hdeps
  have hok := SrcDefeq.nil_ok (E := E) (lps := lps)
  have hord := henv.metaOrderOK
  have hsrc : SrcEvalM σ (SrcConv E B lps) (mkAppN (.const c us) as.toArray) v :=
    .casesLitSucc hcs hnat hlen hm hmv halt hv
  have hiv := H.natCases c iv hcs hnat
  -- the typed translations of the major, of `alt k` and of `alt₀ k₀`
  obtain ⟨m₀, M, hm₀, hM⟩ := SimInd.casesOn_arg henv hsub hcs hm he ht
  have hS : SrcDefeq.Sound E B lps m (.lit (.natVal (k + 1))) := fun he ht => sr he ht hmv
  obtain ⟨t₂, ht₂, hd2⟩ := SrcDefeq.major_congr henv hE hsub hcs hm hS he ht
  have hj : casesMajor iv + 1 < as.length := by
    have := (List.getElem?_eq_some_iff.mp halt).1; omega
  obtain ⟨args, a, hsplit, hlen₂, hm₂, hrest⟩ := SrcDefeq.split_set (.lit (.natVal (k + 1))) hj
  rw [hsplit] at ht₂
  obtain ⟨alt₁, t₃, halt₁, ht₃, hred⟩ := casesOnLit_whred henv hsub hcs hnat (by omega) hm₂ ht₂
  obtain ⟨alt₂, alt₀, fs', halt₂, halt₀, hfs', hred'⟩ :=
    CasesWhred.casesOnLit_whred_spine henv hsub hcs hnat (by omega) hm₂ ht₂
  have h2 : casesMajor iv + 1 + min (k + 1) 1 = casesMajor iv + 2 := by omega
  rw [h2, hrest _ (by omega), halt, Option.some.injEq] at halt₁ halt₂
  subst halt₁ halt₂
  simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at ht₃ hfs'
  obtain ⟨k₀, rfl⟩ : ∃ k₀, fs' = [k₀] := by
    cases hfs' with
    | cons _ hr => cases hr; exact ⟨_, rfl⟩
  have hk₀ : TrM E B lps .nil List.nil (.lit (.natVal k)) k₀ := by
    cases hfs' with
    | cons h _ => exact h
  have hd3 := WHRedS.defeq hE hok hred hd2.right
  have hd4 := WHRedS.defeq hE hok hred' hd2.right
  have happ : E[.nil] ⊢ .app alt₀ k₀ : T := by simpa [Metalean.Expr.appList] using hd4.right
  -- the erasure
  rcases ErasesM.casesNat_inv hcs hiv hlen (findFix_nil (ζ := ζ) (lps := lps)) her with
    ⟨rfl, hbx⟩ | ⟨mot, d, z, s, d', z', s', nn, rfl, rfl, hd, -, hs⟩
  · exact simM_box H sr hsrc hbx
  have h1 : casesMajor iv = 1 := by rw [casesMajor, hiv.params, hiv.indices]
  rw [h1] at hm halt
  cases hm; cases halt
  obtain ⟨hdd, -, hds⟩ := deps_casesNatT hdeps
  obtain ⟨mb, -, hevm, hnum⟩ := ihm hm₀ ⟨M, hM⟩ hd hdd
  rw [hnum (k + 1) rfl] at hevm
  subst hfn
  rcases ErasesM.app_extend har hge hz hsu hs (.litVal (k := k)) with ⟨rfl, hbA⟩ | hext
  · have hEv := ErasableS.evalM sr hv (SimIota.erasable_app hE hbA halt₀ hk₀ happ)
    refine ⟨.box, .box hEv,
      evalS_casesNat_succ H.cases hevm (.box (.atom rfl) (Middle.LBoxNat.enc_self k)), ?_⟩
    intro y hy
    subst hy
    exact absurd hEv (H.natNE _ (.lit y))
  obtain ⟨vb, hvb, hevb, hnumv⟩ := iha ht₃ ⟨T, hd3.right⟩ hext (.app hds (deps_enc k))
  exact ⟨vb, hvb, evalS_casesNat_succ H.cases hevm hevb, hnumv⟩

/-- A successor alternative that is a constructor with exactly its parameters and fields:
`alt k` is ill-typed (`simM_casesLitSucc_ctor`). -/
def CtorSatAltM (σ : EvalEnv) (alt : Lean.Expr) : Prop :=
  ∃ c' us' bs cv, alt = mkAppN (.const c' us') (bs : List Lean.Expr).toArray ∧
    findDecl σ.decls c' = some (.ctorInfo cv) ∧ bs.length = cv.numParams + cv.numFields

/-- **`Nat.casesOn` on `k + 1` at a saturated constructor alternative**: vacuous. The weak-head
reduct of the `casesOn` spine types the alternative's translation, a constructor node of an
inductive type, at a Π-type (`RelInst.HB.false`). -/
theorem simM_casesLitSucc_ctor (henv : ProgEnv P ζ E B) (hE : EnvWF E)
    (hsub : SubEnv σ.decls P) (sr : SubjRedM E B lps σ) {c : Name} {us : List Level}
    {iv : InductiveVal} {as : List Lean.Expr} {m alt v : Lean.Expr} {k : Nat}
    (hct : CtorSatAltM σ alt)
    (hcs : σ.casesOn? c = some iv) (hnat : iv.name = ``Nat) (hlen : as.length = casesArity iv)
    (hm : as[casesMajor iv]? = some m)
    (hmv : SrcEvalM σ (SrcConv E B lps) m (.lit (.natVal (k + 1))))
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
  obtain ⟨ι, η, s, c₀, ls, ps, fds, rfs, -, rfl⟩ := SimInd.ctorNode_tr henv hsub hC hlenC halt₀
  exact (RelInst.HB.false hE hok (.inr (.inl ⟨_, _, _, _, _, _, _, _, rfl⟩)) hl).elim

/-- `SrcEvalM.casesLitSucc` at a special-spine alternative: `simM_casesLitSucc_eta` at a
`ShortAltM` alternative, `simM_casesLitSucc_sat` at a `SatAltM` one, `simM_casesLitSucc_ctor` at
a `CtorSatAltM` one, `hO` at the others. -/
theorem simM_casesLitSucc_or (H : MachineEnv E B lps σ lenv) (sr : SubjRedM E B lps σ)
    (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P) {c : Name}
    {us : List Level} {iv : InductiveVal} {as : List Lean.Expr} {m alt v : Lean.Expr} {k : Nat}
    (hO : ¬ ShortAltM σ alt → ¬ SatAltM σ alt → ¬ CtorSatAltM σ alt →
      SimM E B lps σ lenv (mkAppN (.const c us) as.toArray) v)
    (hcs : σ.casesOn? c = some iv) (hnat : iv.name = ``Nat) (hlen : as.length = casesArity iv)
    (hm : as[casesMajor iv]? = some m)
    (hmv : SrcEvalM σ (SrcConv E B lps) m (.lit (.natVal (k + 1))))
    (halt : as[casesMajor iv + 2]? = some alt)
    (hv : SrcEvalM σ (SrcConv E B lps) (.app alt (.lit (.natVal k))) v)
    (ihm : SimM E B lps σ lenv m (.lit (.natVal (k + 1))))
    (iha : SimM E B lps σ lenv (.app alt (.lit (.natVal k))) v) :
    SimM E B lps σ lenv (mkAppN (.const c us) as.toArray) v := by
  by_cases h : ShortAltM σ alt
  · obtain ⟨c', us', bs, x, A, b, bi, hfn, heta, hlimbs⟩ := h
    exact simM_casesLitSucc_eta H sr henv hE hsub hfn heta hlimbs hcs hnat hlen hm hmv halt hv
      ihm iha
  by_cases h' : SatAltM σ alt
  · obtain ⟨c', us', bs, ar, hfn, har, hge, hz, hsu⟩ := h'
    exact simM_casesLitSucc_sat H sr henv hE hsub hfn har hge hz hsu hcs hnat hlen hm hmv halt hv
      ihm iha
  by_cases h'' : CtorSatAltM σ alt
  · exact simM_casesLitSucc_ctor henv hE hsub sr h'' hcs hnat hlen hm hmv halt
  exact hO h h' h''

end EraseProof.Machine
