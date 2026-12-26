import EraseProof.Machine.AppCong

/-!
# A table constant is not the head of a special spine

`not_specialSpine_table`: under the hypotheses `MachineEnv` on the environment, a term whose head
is a constant of the kernel table (`kernelOp?`) is no `SpecialSpine`. That is, the constant is no
constructor, no recognized `casesOn`, no operation of `Quot` with an arity and no recursor.
-/

open Lean Erasure EraseProof AsmNat
open LcnfProof.PassB.N
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.Machine

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
  {lps : List Name} {σ : EvalEnv} {lenv : GlobalDeclarations}

/-- A term headed by a table constant is no special spine (`TablePlain`). -/
theorem not_specialSpine_table (H : MachineEnv E B lps σ lenv) {c : Name} {us : List Level}
    {op : NatOp} {e : Lean.Expr} (hk : kernelOp? c = some op) (hfn : e.getAppFn = .const c us) :
    ¬ SpecialSpine σ e := by
  rintro ⟨c', us', hfn', h⟩
  rw [hfn] at hfn'
  cases hfn'
  have har := (H.table _ _ hk).arity
  rcases h with ⟨cv, hcv⟩ | hcs | ⟨qv, hqv, hq⟩ | ⟨rv, hrv⟩
  · simp [specialArity, hcv] at har
  · obtain ⟨iv, hiv⟩ := Option.isSome_iff_exists.1 hcs
    rw [SimCases.specialArity_casesOn hiv] at har; cases har
  · obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 hq
    simp [specialArity, hqv, hn] at har
  · simp [specialArity, hrv] at har

/-- **An erasure of a partial table spine** is the λ□ axiom applied to as many erasures. -/
theorem erasesM_tableSpine (H : MachineEnv E B lps σ lenv) {c : Name} {us : List Level}
    {op : NatOp} (hk : kernelOp? c = some op) :
    ∀ (xs : List Lean.Expr) {vf : LBTerm},
      ErasesM E B lps σ .nil List.nil (mkAppN (.const c us) xs.toArray) vf → xs.length < op.ar →
      ∃ xs' : List LBTerm, vf = mkApps (.const (toKername c)) xs' ∧ xs'.length = xs.length := by
  intro xs
  induction xs using List.reverseRecOn with
  | nil =>
    intro vf h hlt
    rcases ErasesM.plain_inv (H.table _ _ hk) rfl (findFix_nil (ζ := ζ) (lps := lps)) h with
      ⟨rfl, hbx⟩ | ⟨_, _, _, _, he', -⟩ | ⟨_, -, rfl⟩
    · exact absurd hbx (H.spineNE c us List.nil op hk hlt)
    · cases he'
    · exact ⟨List.nil, rfl, rfl⟩
  | append_singleton xs x ih =>
    intro vf h hlt
    rw [SrcDefeq.mkAppN_snoc] at h
    rcases ErasesM.plain_inv (H.table _ _ hk)
      (by rw [← SrcDefeq.mkAppN_snoc]; exact SrcDefeq.getAppFn_mkAppN_const c us _)
      (findFix_nil (ζ := ζ) (lps := lps)) h with
      ⟨rfl, hbx⟩ | ⟨f, a, f', a', he', rfl, hf, -⟩ | ⟨_, he', -⟩
    · rw [← SrcDefeq.mkAppN_snoc] at hbx
      exact absurd hbx (H.spineNE c us (xs ++ [x]) op hk hlt)
    · cases he'
      obtain ⟨xs', rfl, hl⟩ := ih hf (by simp at hlt; omega)
      exact ⟨xs' ++ [a'], (RecEval.mkApps_snoc _ _ _).symm, by simp [hl]⟩
    · exact absurd he' (fun h' => by cases h')

/-- **`appCong` at a partial table spine** (`SrcEvalM.appCong`). -/
theorem simM_appCongPartial (H : MachineEnv E B lps σ lenv) (sr : SubjRedM E B lps σ)
    (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hsub : SubEnv σ.decls P)
    {f a f' a' : Lean.Expr} (hns : ¬ ShortSpine σ (.app f a)) (hnk : ¬ KernelFull (.app f a))
    (hf : SrcEvalM σ (SrcConv E B lps) f f') (hnb : ¬ BlocksCong σ f')
    (ha : SrcEvalM σ (SrcConv E B lps) a a')
    {c : Name} {us : List Level} {op : NatOp} (hfn : f'.getAppFn = .const c us)
    (hk : kernelOp? c = some op) (hpart : f'.getAppNumArgs + 1 < op.ar)
    (ihf : SimM E B lps σ lenv f f') (iha : SimM E B lps σ lenv a a') :
    SimM E B lps σ lenv (.app f a) (.app f' a') := by
  have hsat : ∀ {ι : Metalean.IndSig} (η : Metalean.Head ζ (.inductive ι)) (s : Fin ι.nsorts)
      {us : List Level} {as₁ as₂ : List (Metalean.Expr ζ lps.length 0)}
      {t₁ t T : Metalean.Expr ζ lps.length 0},
      SatTr E lps (.ind η s) us as₁ t₁ → SatTr E lps (.ind η s) us (as₁ ++ as₂) t →
      E[.nil] ⊢ t : T → ∃ T₁, E[.nil] ⊢ t₁ : T₁ :=
    fun η s _ _ _ _ _ _ h₁ h ht => SatTr.typed (b := .ind η s) hE SrcDefeq.nil_ok
      (fun _ _ _ _ h => nomatch h) (fun _ _ _ h => nomatch h) h₁ h ht
  have hsatq : ∀ (η : Metalean.Head ζ .quot) {us : List Level}
      {as₁ as₂ : List (Metalean.Expr ζ lps.length 0)} {t₁ t T : Metalean.Expr ζ lps.length 0},
      SatTr E lps (.quot η .type) us as₁ t₁ → SatTr E lps (.quot η .type) us (as₁ ++ as₂) t →
      E[.nil] ⊢ t : T → ∃ T₁, E[.nil] ⊢ t₁ : T₁ :=
    fun η _ _ _ _ _ _ h₁ h ht => SatTr.typed (b := .quot η .type) hE SrcDefeq.nil_ok
      (fun _ _ _ _ h => nomatch h) (fun _ _ _ h => nomatch h) h₁ h ht
  intro t tb he ⟨T, ht⟩ her hdeps
  have hok := SrcDefeq.nil_ok (E := E) (lps := lps)
  have hev : SrcEvalM σ (SrcConv E B lps) (.app f a) (.app f' a') := .appCong hns hnk hf hnb ha
  have hnc : ∀ c us cv, f.getAppFn = .const c us → findDecl σ.decls c ≠ some (.ctorInfo cv) := by
    intro c us cv hfn hc
    obtain ⟨bs, rfl⟩ := eq_mkAppN_of_getAppFn hfn
    obtain ⟨ι, η, s, k, o, hB', -⟩ := henv.lookup_ctor (SrcDefeq.findDecl_sub hsub hc)
    exact hnb (ctor_spine_blocks H henv hsub hf rfl hB' (SrcDefeq.spine_cond hns))
  obtain ⟨f₀, a₀, hf₀, ha₀, ⟨F, hF⟩, ⟨A₁, hA₁⟩⟩ : ∃ f₀ a₀, TrM E B lps .nil List.nil f f₀ ∧
      TrM E B lps .nil List.nil a a₀ ∧ (∃ F, E[.nil] ⊢ f₀ : F) ∧ ∃ A, E[.nil] ⊢ a₀ : A := by
    by_cases hsp : SpecialHead B f
    · obtain ⟨c, us, bb, hfn, hbb, hs⟩ := hsp
      obtain ⟨bs, rfl⟩ := eq_mkAppN_of_getAppFn hfn
      cases bb with
      | const η => cases hs
      | ctor η s k o =>
        exact absurd (ctor_spine_blocks H henv hsub hf rfl hbb (SrcDefeq.spine_cond hns)) hnb
      | recr η s os =>
        obtain ⟨f₀, a₀, hf₀, ha₀, -, hF, hA⟩ := rec_app_trM H henv hsub hbb hf hns he ht
        exact ⟨f₀, a₀, hf₀, ha₀, hF, hA⟩
      | ind η s =>
        have hB := hbb
        rw [← SrcDefeq.mkAppN_snoc] at he
        obtain ⟨as', hlen, hargs, hsat'⟩ := TrM.special_inv hB rfl he
        obtain ⟨bs', a₀, rfl⟩ : ∃ bs' a₀, as' = bs' ++ [a₀] := by
          rcases SimCases.eq_nil_or_snoc as' with rfl | h
          · simp at hlen
          · exact h
        simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at hlen
        obtain ⟨hargs', ha₀⟩ := SimCases.forall_snoc hlen hargs
        obtain ⟨t₁, hsat₁⟩ := SimCases.satTr_ind_init hsat'
        obtain ⟨T₁, ht₁⟩ := hsat η s hsat₁ hsat' ht
        exact ⟨t₁, a₀, .special hB rfl hlen hargs' hsat₁, ha₀, ⟨T₁, ht₁⟩,
          SrcDefeq.satTr_ind_typed hsat' ht a₀ (by simp)⟩
      | quot η k =>
        cases hk : k with
        | type =>
          subst hk
          have hB := hbb
          rw [← SrcDefeq.mkAppN_snoc] at he
          obtain ⟨as', hlen, hargs, hsat'⟩ := TrM.special_inv hB rfl he
          obtain ⟨bs', a₀, rfl⟩ : ∃ bs' a₀, as' = bs' ++ [a₀] := by
            rcases SimCases.eq_nil_or_snoc as' with rfl | h
            · simp at hlen
            · exact h
          simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at hlen
          obtain ⟨hargs', ha₀⟩ := SimCases.forall_snoc hlen hargs
          obtain ⟨t₁, hsat₁⟩ := SimCases.satTr_quotType_init hsat'
          obtain ⟨T₁, ht₁⟩ := hsatq η hsat₁ hsat' ht
          exact ⟨t₁, a₀, .special hB rfl hlen hargs' hsat₁, ha₀, ⟨T₁, ht₁⟩,
            SrcDefeq.satTr_quotType_typed hsat' ht a₀ (by simp)⟩
        | _ =>
          subst hk
          obtain ⟨f₀, a₀, hf₀, ha₀, -, hF, hA⟩ :=
            quot_app_trM H henv hsub hbb (by decide) hf hns he ht
          exact ⟨f₀, a₀, hf₀, ha₀, hF, hA⟩
    · obtain ⟨f₀, a₀, hf₀, ha₀, -, hF, hA⟩ := TrM.wf_app hE hok hsp he ht
      exact ⟨f₀, a₀, hf₀, ha₀, hF, hA⟩
  rcases app_invM H hns hnc her with
    ⟨rfl, hbx⟩ | ⟨tf, ta, rfl, herf, hera⟩
  · exact simM_box H sr hev hbx
  cases hdeps with
  | app hdf hda =>
  obtain ⟨vf, hvf, hevf, -⟩ := ihf hf₀ ⟨F, hF⟩ herf hdf
  obtain ⟨va, hva, heva, -⟩ := iha ha₀ ⟨A₁, hA₁⟩ hera hda
  obtain ⟨xs, rfl⟩ := eq_mkAppN_of_getAppFn hfn
  have hlt : xs.length + 1 < op.ar := by
    rwa [SrcDefeq.getAppNumArgs_mkAppN_const] at hpart
  obtain ⟨xs', rfl, hl'⟩ := erasesM_tableSpine H hk xs hvf (by omega)
  have hdvf := ErasesDepsM.eval H.resDeps hdf hevf
  have hax := deps_table_ax H hk (ErasesDepsM.mkApps_iff.1 hdvf).1
  obtain ⟨hm, hname⟩ := kernelOp?_spec hk
  have hR := rNatS_kernelOp op hm
  rw [hname] at hR
  refine ⟨mkApps (.const (toKername c)) (xs' ++ [va]), ?_, ?_, fun k hk => by cases hk⟩
  · rw [RecEval.mkApps_snoc]
    exact .app (not_specialSpine_table H hk (SrcDefeq.getAppFn_mkAppN_const _ _ _)) hvf hva
  · exact .axPartial hevf hax hR (by omega) heva

end EraseProof.Machine
