import EraseProof.Machine.Cases
import EraseProof.Simulation.Ind

/-!
# Spines of the kernel's `Nat` operations

The kernel table (`kernelOp?`) lists the constants on `Nat` that the kernel computes on literals.
`not_specialHead_table`: under the hypotheses `MachineEnv` on the environment, a term headed by a
table constant has no head that the translation saturates (`SpecialHead`), so its translation is an
application of a Metalean constant. `mkAppN_head` and `mkAppN_args`: the head constant and the
arguments of an application spine are determined by the term.
-/

open Lean Erasure EraseProof AsmNat
open LcnfProof.PassB.N
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.Machine

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
  {lps : List Name} {σ : EvalEnv} {lenv : GlobalDeclarations}

/-- A term headed by a table constant has no saturating head in the translation. -/
theorem not_specialHead_table (H : MachineEnv E B lps σ lenv) {c : Name} {op : NatOp}
    (hk : kernelOp? c = some op) {f : Lean.Expr} {us : List Level}
    (hfn : f.getAppFn = .const c us) : ¬ SpecialHead B f := by
  rintro ⟨c', us', bb, hfn', hb, hs⟩
  rw [hfn] at hfn'
  cases hfn'
  rw [H.tableNS _ _ _ hk hb] at hs
  cases hs

/-- **The value of a comparison erases to `Decidable.intro □ b □`** (`decT`), given an erasure of the
`Bool`: the proposition is a type and the second field a proof (`DecOpsOK`). -/
theorem erasesM_decV (H : MachineEnv E B lps σ lenv) {c : Name} {o : DecOp} {x y : Nat} {b : Bool}
    (ho : decOp? c = some o) (hd : decDeclB σ o = true)
    (hb : ErasesM E B lps σ .nil List.nil (boolE b) (boolT b)) :
    ErasesM E B lps σ .nil List.nil (decV c x y b) (decT b) := by
  obtain ⟨-, -, ⟨cv, hcv, hi, h0, hp, hf⟩, -, -⟩ := decDeclB_spec hd
  have h := ErasesM.ctor (E := E) (B := B) (lps := lps) (Γ := .nil) (Δ := List.nil)
    (us := List.nil)
    (as := [decProp c (.lit (.natVal x)) (.lit (.natVal (x + 1))) (.lit (.natVal y)), boolE b,
      decPf c (.lit (.natVal x)) (.lit (.natVal y))])
    (as' := [.box, boolT b, .box]) hcv (by rw [hi]; decide) (hi ▸ H.dec.np c o ho hd)
    (hi ▸ decDeclB_indId hd) (by simp [hp, hf]) rfl (fun i a a' ha ha' => by
      match i with
      | 0 => cases ha; cases ha'; exact .box (H.dec.prop x y ho hd)
      | 1 => cases ha; cases ha'; exact hb
      | 2 => cases ha; cases ha'; exact .box (H.dec.pf x y ho hd)
      | i + 3 => simp at ha)
  rw [h0] at h
  exact h

/-- The source value of a table operation's result erases to the result's λ□ form, which is the
encoding when the value is a literal. -/
theorem erasesM_res (H : MachineEnv E B lps σ lenv) (hB : BoolDecl σ) {c : Name} {us : List Level}
    {xs : List Nat} {r : NatRes} {v : Lean.Expr} (hres : resExprA σ c us xs r = some v) :
    ErasesM E B lps σ .nil List.nil v r.toLB ∧ ∀ x, v = .lit (.natVal x) → r.toLB = enc x := by
  cases r with
  | nat m =>
    cases hres
    refine ⟨.litVal, fun x hx => ?_⟩
    cases hx; rfl
  | bool b =>
    refine ⟨erasesM_res_bool hB H.boolNP b hres, fun x hx => ?_⟩
    subst hx
    cases b <;> simp [resExprA, resExpr] at hres
  | dec b =>
    rcases resExprA_cases hres with h | ⟨b', o, x, y, hr, ho, rfl, rfl, hd, rfl⟩
    · cases h
    · cases hr
      exact ⟨erasesM_decV H ho hd (erasesM_res_bool hB H.boolNP b rfl), fun z hz => by
        have h : Lean.Expr.const ``Decidable.intro List.nil = .lit (.natVal z) :=
          congrArg Lean.Expr.getAppFn hz
        cases h⟩

/-- **A binary operation of the kernel table** (`SrcEvalM.kernelOp`, arity 2). -/
theorem simM_kernelOp2 (H : MachineEnv E B lps σ lenv) (sr : SubjRedM E B lps σ) (hE : EnvWF E)
    (hB : BoolDecl σ) {c : Name} {us : List Level} {op : NatOp} {a b v : Lean.Expr} {x y : Nat}
    (hk : kernelOp? c = some op) (har : op.ar = 2)
    (hev : SrcEvalM σ (SrcConv E B lps) (.app (.app (.const c us) a) b) v)
    (hres : resExpr (op.f ([x, y])) = some v)
    (iha : SimM E B lps σ lenv a (.lit (.natVal x))) (ihb : SimM E B lps σ lenv b (.lit (.natVal y))) :
    SimM E B lps σ lenv (.app (.app (.const c us) a) b) v := by
  intro t tb he ⟨T, ht⟩ her hdeps
  have hok := SrcDefeq.nil_ok (E := E) (lps := lps)
  obtain ⟨f₀, b₀, hf₀, hb₀, rfl, ⟨F, hF⟩, ⟨B₁, hB₁⟩⟩ :=
    TrM.wf_app hE hok (not_specialHead_table H hk rfl) he ht
  obtain ⟨c₀, a₀, -, ha₀, rfl, -, ⟨A₁, hA₁⟩⟩ :=
    TrM.wf_app hE hok (not_specialHead_table H hk rfl) hf₀ hF
  rcases ErasesM.plain_inv (H.table _ _ hk) rfl (findFix_nil (ζ := ζ) (lps := lps)) her with
    ⟨rfl, hbx⟩ | ⟨f, x', f', b', he', rfl, hf, hb⟩ | ⟨_, he', -⟩
  · exact simM_box H sr hev hbx
  · cases he'
    cases hdeps with
    | app hdf hdb =>
    rcases ErasesM.plain_inv (H.table _ _ hk) rfl (findFix_nil (ζ := ζ) (lps := lps)) hf with
      ⟨rfl, hbx⟩ | ⟨g, y', g', a', he'', rfl, hg, ha⟩ | ⟨_, he'', -⟩
    · exact absurd hbx (H.spineNE c us ([a] : List Lean.Expr) op hk (by simp [har]))
    · cases he''
      cases hdf with
      | app hdg hda =>
      rcases ErasesM.plain_inv (H.table _ _ hk) rfl (findFix_nil (ζ := ζ) (lps := lps)) hg with
        ⟨rfl, hbx⟩ | ⟨_, _, _, _, he''', -⟩ | ⟨_, -, rfl⟩
      · exact absurd hbx (H.spineNE c us List.nil op hk (by simp [har]))
      · cases he'''
      · obtain ⟨va, -, heva, hnuma⟩ := iha ha₀ ⟨A₁, hA₁⟩ ha hda
        obtain ⟨vb, -, hevb, hnumb⟩ := ihb hb₀ ⟨B₁, hB₁⟩ hb hdb
        rw [hnuma x rfl] at heva
        rw [hnumb y rfl] at hevb
        have hax := deps_table_ax H hk hdg
        obtain ⟨hv, hnum⟩ :=
          erasesM_res H hB (resExprA_of (c := c) (us := us) (xs := [x, y]) hres)
        exact ⟨_, hv, evalS_kernelOp2 hk har hax heva hevb, hnum⟩
    · cases he''
  · cases he'

/-- **A unary operation of the kernel table** (`SrcEvalM.kernelOp`, arity 1: `Nat.log2`). -/
theorem simM_kernelOp1 (H : MachineEnv E B lps σ lenv) (sr : SubjRedM E B lps σ) (hE : EnvWF E)
    (hB : BoolDecl σ) {c : Name} {us : List Level} {op : NatOp} {a v : Lean.Expr} {x : Nat}
    (hk : kernelOp? c = some op) (har : op.ar = 1)
    (hev : SrcEvalM σ (SrcConv E B lps) (.app (.const c us) a) v)
    (hres : resExpr (op.f ([x])) = some v)
    (iha : SimM E B lps σ lenv a (.lit (.natVal x))) :
    SimM E B lps σ lenv (.app (.const c us) a) v := by
  intro t tb he ⟨T, ht⟩ her hdeps
  have hok := SrcDefeq.nil_ok (E := E) (lps := lps)
  obtain ⟨c₀, a₀, -, ha₀, rfl, -, ⟨A₁, hA₁⟩⟩ :=
    TrM.wf_app hE hok (not_specialHead_table H hk rfl) he ht
  rcases ErasesM.plain_inv (H.table _ _ hk) rfl (findFix_nil (ζ := ζ) (lps := lps)) her with
    ⟨rfl, hbx⟩ | ⟨g, y', g', a', he'', rfl, hg, ha⟩ | ⟨_, he'', -⟩
  · exact simM_box H sr hev hbx
  · cases he''
    cases hdeps with
    | app hdg hda =>
    rcases ErasesM.plain_inv (H.table _ _ hk) rfl (findFix_nil (ζ := ζ) (lps := lps)) hg with
      ⟨rfl, hbx⟩ | ⟨_, _, _, _, he''', -⟩ | ⟨_, -, rfl⟩
    · exact absurd hbx (H.spineNE c us List.nil op hk (by simp [har]))
    · cases he'''
    · obtain ⟨va, -, heva, hnuma⟩ := iha ha₀ ⟨A₁, hA₁⟩ ha hda
      rw [hnuma x rfl] at heva
      have hax := deps_table_ax H hk hdg
      obtain ⟨hv, hnum⟩ := erasesM_res H hB (resExprA_of (c := c) (us := us) (xs := [x]) hres)
      exact ⟨_, hv, evalS_kernelOp1 hk har hax heva, hnum⟩
  · cases he''

/-- The head constant of a spine. -/
theorem mkAppN_head {c c' : Name} {us us' : List Level} {as : List Lean.Expr} {e : Lean.Expr}
    (hx : mkAppN (.const c us) as.toArray = e) (he : e.getAppFn = .const c' us') : c = c' := by
  have h := congrArg Lean.Expr.getAppFn hx
  rw [getAppFn_mkAppN_const', he] at h
  cases h; rfl

/-- The arguments of a spine. -/
theorem mkAppN_args {c : Name} {us : List Level} {as : List Lean.Expr} {e : Lean.Expr}
    (hx : mkAppN (.const c us) as.toArray = e) : as = spineArgs e := by
  rw [← hx, spineArgs_mkAppN]

/-- **`Nat.zero`** (`SrcEvalM.natZero`): it erases to `0` (`ErasesM.natZero`) or to `□`; as a
constructor of `Nat` (`NatDecl`) it has no other rule. -/
theorem simM_natZero (H : MachineEnv E B lps σ lenv) (sr : SubjRedM E B lps σ) {us : List Level} :
    SimM E B lps σ lenv (.const ``Nat.zero us) (.lit (.natVal 0)) := by
  intro t tb _ _ her _
  obtain ⟨⟨cv, hcv, -, hind, hp, hf⟩, -⟩ := H.natDecl
  have hsp : specialArity σ ``Nat.zero = some (cv.numParams + cv.numFields) := by
    simp [specialArity, hcv]
  have hfn : (Lean.Expr.const ``Nat.zero us).getAppFn = .const ``Nat.zero us := rfl
  generalize hx : Lean.Expr.const ``Nat.zero us = x at her
  cases her with
  | box hb => subst hx; exact simM_box H sr .natZero hb
  | natZero => exact ⟨enc 0, .litVal, evalS_lit_small (by decide), fun _ h => by cases h; rfl⟩
  | const _ har => cases hx; rw [hsp] at har; cases har
  | fixVar _ _ hF => rw [findFix_nil] at hF; cases hF
  | constFix hci hdef => cases hx; rw [hcv] at hci; cases hci; cases hdef
  | ctor hc hne =>
    obtain rfl := mkAppN_head hx.symm hfn
    rw [hcv] at hc; cases hc; exact absurd hind hne
  | eta heta =>
    obtain rfl := mkAppN_head hx.symm hfn
    have has := mkAppN_args hx.symm
    simp only [spineArgs] at has
    subst has
    unfold EvalEnv.etaSpine? at heta
    rw [hcv, hsp] at heta
    simp at heta
    exact absurd heta.1 (by omega)
  | cases hco | casesReduced hco | casesNat hco =>
    obtain rfl := mkAppN_head hx.symm hfn
    obtain ⟨d, hd⟩ := SrcDefeq.casesOn?_defn hco
    rw [hcv] at hd; cases hd
  | quotMk hq | quotLift hq | recLet hq | recFix hq | natRec hq =>
    obtain rfl := mkAppN_head hx.symm hfn
    rw [hcv] at hq; cases hq
  | bvar | fvar | lam | letE | app | proj | mdata | litSmall | litBig | litVal | natSucc => cases hx

/-- **`Nat.succ` on a literal** (`SrcEvalM.natSucc`): it erases to `Nat.add a 1`
(`ErasesM.natSucc`) or to `□`; the argument's translation is typed (the constructor spine,
`erases_correct_ctor`), the induction hypothesis gives `enc k`, and the realised `Nat.add` gives
`enc (k + 1)`. -/
theorem simM_natSucc (H : MachineEnv E B lps σ lenv) (sr : SubjRedM E B lps σ)
    (henv : ProgEnv P ζ E B) (hsub : SubEnv σ.decls P) {us : List Level} {a : Lean.Expr} {k : Nat}
    (hev : SrcEvalM σ (SrcConv E B lps) a (.lit (.natVal k)))
    (iha : SimM E B lps σ lenv a (.lit (.natVal k))) :
    SimM E B lps σ lenv (.app (.const ``Nat.succ us) a) (.lit (.natVal (k + 1))) := by
  intro t tb he ⟨T, ht⟩ her hdeps
  obtain ⟨-, ⟨cv, hcv, -, hind, hp, hf⟩⟩ := H.natDecl
  have hsp : specialArity σ ``Nat.succ = some (cv.numParams + cv.numFields) := by
    simp [specialArity, hcv]
  have hfn : (Lean.Expr.app (.const ``Nat.succ us) a).getAppFn = .const ``Nat.succ us := rfl
  generalize hx : Lean.Expr.app (.const ``Nat.succ us) a = x at her
  cases her with
  | box hb => subst hx; exact simM_box H sr (.natSucc hev) hb
  | natSucc ha' =>
    cases hx
    obtain ⟨ι, η, s, k', o, hB, -, -, -, hmo, -⟩ := henv.lookup_ctor (SrcDefeq.findDecl_sub hsub hcv)
    have he' : TrM E B lps .nil List.nil (mkAppN (.const ``Nat.succ us) ([a] : List Lean.Expr).toArray) t :=
      he
    obtain ⟨bs', hlb, hargs, hsat⟩ := TrM.special_inv hB rfl he'
    have htyped := SrcDefeq.satTr_ctor_typed hmo hsat ht
    obtain ⟨a₀, hbs⟩ : ∃ a₀, bs' = [a₀] := by
      match bs', hlb with
      | [a₀], _ => exact ⟨a₀, rfl⟩
    subst hbs
    obtain ⟨A, hA⟩ := htyped a₀ (List.mem_singleton_self _)
    cases hdeps with
    | app hd1 _ =>
    cases hd1 with
    | app _ hda =>
    obtain ⟨va, -, heva, hnuma⟩ := iha (hargs 0 a a₀ rfl rfl) ⟨A, hA⟩ ha' hda
    rw [hnuma k rfl] at heva
    have h2 := evalS_kernelOp2 kernelOp_add rfl H.add heva
      (evalS_lit_small (k := 1) (by decide))
    rw [natOp_add_toLB] at h2
    exact ⟨enc (k + 1), .litVal, h2, fun _ h => by cases h; rfl⟩
  | app hns =>
    cases hx
    exact absurd ⟨``Nat.succ, us, rfl, .inl ⟨cv, hcv⟩⟩ hns
  | ctor hc hne =>
    obtain rfl := mkAppN_head hx.symm hfn
    rw [hcv] at hc; cases hc; exact absurd hind hne
  | eta heta =>
    obtain rfl := mkAppN_head hx.symm hfn
    have has := mkAppN_args hx.symm
    simp only [spineArgs] at has
    subst has
    unfold EvalEnv.etaSpine? at heta
    rw [hcv, hsp] at heta
    simp at heta
    exact absurd heta.1 (by omega)
  | cases hco | casesReduced hco | casesNat hco =>
    obtain rfl := mkAppN_head hx.symm hfn
    obtain ⟨d, hd⟩ := SrcDefeq.casesOn?_defn hco
    rw [hcv] at hd; cases hd
  | quotMk hq | quotLift hq | recLet hq | recFix hq | natRec hq =>
    obtain rfl := mkAppN_head hx.symm hfn
    rw [hcv] at hq; cases hq
  | bvar | fvar | lam | letE | const | fixVar | constFix | proj | mdata | litSmall | litBig | litVal
    | natZero => cases hx

end EraseProof.Machine
