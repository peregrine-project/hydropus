import EraseProof.Machine.CasesNat

/-!
# Applications of the operations of the kernel table, at every arity

The kernel table (`kernelOp?`) has operations of any arity.

* `tableSpine_typed`: the arguments of a typed application of a table constant are typed.
* `tableSpine_eval`: an erasure of an application to fewer arguments than the arity evaluates to the
  λ□ axiom applied to the encodings of the arguments' numbers.
* `simM_tableApp`: an erasure of an application to as many arguments as the arity evaluates to an
  erasure of the operation's result.

The proofs are inductions on the list of arguments, so there is no case for each arity.
-/

open Lean Erasure EraseProof AsmNat
open LcnfProof.PassB.N
open Pipeline.Spec
open Metalean (Defeq TypeEq IsType CtxWF EnvWF)

namespace EraseProof.Machine

variable {ζ : Metalean.Sigs} {E : Metalean.Env ζ} {B : Binds ζ} {P : List ConstantInfo}
  {lps : List Name} {σ : EvalEnv} {lenv : GlobalDeclarations}

/-- The arguments of a typed table spine are typed. -/
theorem tableSpine_typed (H : MachineEnv E B lps σ lenv) (hE : EnvWF E) {c : Name} {us : List Level}
    {op : NatOp} (hk : kernelOp? c = some op) :
    ∀ (as : List Lean.Expr) {t T : Metalean.Expr ζ lps.length 0},
      TrM E B lps .nil List.nil (mkAppN (.const c us) as.toArray) t → E[.nil] ⊢ t : T →
      ∀ a ∈ as, ∃ a₀, TrM E B lps .nil List.nil a a₀ ∧ ∃ A, E[.nil] ⊢ a₀ : A := by
  intro as
  induction as using List.reverseRecOn with
  | nil => intro _ _ _ _ a ha; cases ha
  | append_singleton as a ih =>
    intro t T he ht b hb
    rw [SrcDefeq.mkAppN_snoc] at he
    obtain ⟨f₀, a₀, hf₀, ha₀, -, ⟨F, hF⟩, hA⟩ :=
      TrM.wf_app hE SrcDefeq.nil_ok
        (not_specialHead_table H hk (SrcDefeq.getAppFn_mkAppN_const c us as)) he ht
    rcases List.mem_append.1 hb with hb | hb
    · exact ih hf₀ hF b hb
    · cases List.mem_singleton.1 hb
      exact ⟨a₀, ha₀, hA⟩

/-- **An erasure of a table spine shorter than the arity** evaluates to the λ□ axiom applied to the
encodings, when the erasures of its arguments evaluate to them; the constant is an axiom of `lenv`. -/
theorem tableSpine_eval (H : MachineEnv E B lps σ lenv) {c : Name} {us : List Level} {op : NatOp}
    (hk : kernelOp? c = some op) :
    ∀ (as : List Lean.Expr) {xs : List Nat} {tb : LBTerm}, as.length = xs.length →
      as.length < op.ar →
      ErasesM E B lps σ .nil List.nil (mkAppN (.const c us) as.toArray) tb →
      ErasesDepsM E B σ lenv tb →
      (∀ (i : Nat) a x w, as[i]? = some a → xs[i]? = some x →
        ErasesM E B lps σ .nil List.nil a w → ErasesDepsM E B σ lenv w →
        LBEvalS RNatS defaultFlags lenv w (enc x)) →
      lookupConst lenv (toKername c) = some ⟨none⟩ ∧
        LBEvalS RNatS defaultFlags lenv tb (mkApps (.const (toKername c)) (xs.map enc)) := by
  intro as
  induction as using List.reverseRecOn with
  | nil =>
    intro xs tb hl hlt h hd _
    obtain rfl : xs = List.nil := List.length_eq_zero_iff.1 hl.symm
    rcases ErasesM.plain_inv (H.table _ _ hk) rfl (findFix_nil (ζ := ζ) (lps := lps)) h with
      ⟨rfl, hbx⟩ | ⟨_, _, _, _, he', -⟩ | ⟨_, -, rfl⟩
    · exact absurd hbx (H.spineNE c us List.nil op hk hlt)
    · cases he'
    · have hax := deps_table_ax H hk hd
      exact ⟨hax, evalS_kernelConst hk hax⟩
  | append_singleton as a ih =>
    intro xs tb hl hlt h hd hargs
    obtain ⟨xs, x, rfl⟩ : ∃ ys y, xs = ys ++ [y] := by
      rcases List.eq_nil_or_concat xs with rfl | ⟨ys, y, h⟩
      · simp at hl
      · exact ⟨ys, y, by simpa using h⟩
    simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at hl hlt
    rw [SrcDefeq.mkAppN_snoc] at h
    rcases ErasesM.plain_inv (H.table _ _ hk)
      (by rw [← SrcDefeq.mkAppN_snoc]; exact SrcDefeq.getAppFn_mkAppN_const c us _)
      (findFix_nil (ζ := ζ) (lps := lps)) h with
      ⟨rfl, hbx⟩ | ⟨f, a₁, f', a', he', rfl, hf, ha⟩ | ⟨_, he', -⟩
    · rw [← SrcDefeq.mkAppN_snoc] at hbx
      exact absurd hbx (H.spineNE c us (as ++ [a]) op hk (by simpa using hlt))
    · cases he'
      cases hd with
      | app hdf hda =>
      obtain ⟨hax, hev⟩ := ih hl (by omega) hf hdf fun i b y w hb hy =>
        hargs i b y w
          (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hb).1]; exact hb)
          (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hy).1]; exact hy)
      exact ⟨hax, evalS_kernelPart hk hax (by omega) hev
        (hargs as.length a x _ (by simp) (by simp [hl]) ha hda)⟩
    · cases he'

/-- **An operation of the kernel table, of any arity** (`kernelOp` of both source semantics): the
erasure of the saturated application evaluates to the erasure of the result. `hbox` is the case of
an erasure to `□`, from the subject reduction of the source semantics. -/
theorem simM_tableApp (H : MachineEnv E B lps σ lenv) (hE : EnvWF E) (hB : BoolDecl σ) {c : Name}
    {us : List Level} {op : NatOp} {as : List Lean.Expr} {xs : List Nat} {v : Lean.Expr}
    (hk : kernelOp? c = some op) (hlen : as.length = op.ar) (hlen' : as.length = xs.length)
    (hres : resExprA σ c us xs (op.f xs) = some v)
    (hbox : ErasableS E B lps .nil List.nil (mkAppN (.const c us) as.toArray) →
      ∃ vb, ErasesM E B lps σ .nil List.nil v vb ∧ LBEvalS RNatS defaultFlags lenv .box vb ∧
        ∀ x, v = .lit (.natVal x) → vb = enc x)
    (ih : ∀ (i : Nat) a x, as[i]? = some a → xs[i]? = some x →
      SimM E B lps σ lenv a (.lit (.natVal x))) :
    SimM E B lps σ lenv (mkAppN (.const c us) as.toArray) v := by
  intro t tb he ⟨T, ht⟩ her hdeps
  have hty := tableSpine_typed H hE hk as he ht
  have hargs : ∀ (i : Nat) a x w, as[i]? = some a → xs[i]? = some x →
      ErasesM E B lps σ .nil List.nil a w → ErasesDepsM E B σ lenv w →
      LBEvalS RNatS defaultFlags lenv w (enc x) := by
    intro i a x w ha hx hw hd
    obtain ⟨a₀, ha₀, hA⟩ := hty a (List.mem_of_getElem? ha)
    obtain ⟨vb, -, hev, hn⟩ := ih i a x ha hx ha₀ hA hw hd
    rwa [hn x rfl] at hev
  obtain ⟨hv, hnum⟩ := erasesM_res H hB hres
  have hpos := kernelOps_ar op (kernelOp?_spec hk).1
  obtain ⟨bs, a, rfl⟩ : ∃ bs a, as = bs ++ [a] := by
    rcases List.eq_nil_or_concat as with rfl | ⟨ys, y, h⟩
    · simp at hlen; omega
    · exact ⟨ys, y, by simpa using h⟩
  obtain ⟨ys, x, rfl⟩ : ∃ ys y, xs = ys ++ [y] := by
    rcases List.eq_nil_or_concat xs with rfl | ⟨ys, y, h⟩
    · simp at hlen'
    · exact ⟨ys, y, by simpa using h⟩
  simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at hlen hlen'
  rw [SrcDefeq.mkAppN_snoc] at her
  rcases ErasesM.plain_inv (H.table _ _ hk)
    (by rw [← SrcDefeq.mkAppN_snoc]; exact SrcDefeq.getAppFn_mkAppN_const c us _)
    (findFix_nil (ζ := ζ) (lps := lps)) her with
    ⟨rfl, hbx⟩ | ⟨f, a₁, f', a', he', rfl, hf, ha⟩ | ⟨_, he', -⟩
  · rw [← SrcDefeq.mkAppN_snoc] at hbx
    exact hbox hbx
  · cases he'
    cases hdeps with
    | app hdf hda =>
    obtain ⟨hax, hev⟩ := tableSpine_eval H hk bs hlen' (by omega) hf hdf fun i b y w hb hy =>
      hargs i b y w
        (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hb).1]; exact hb)
        (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hy).1]; exact hy)
    exact ⟨_, hv, evalS_kernelFull hk hax (by omega) hev
      (hargs bs.length a x _ (by simp) (by simp [hlen']) ha hda), hnum⟩
  · cases he'

end EraseProof.Machine
