import LM.Init.Observation
import EraseProof.BErase.EraseEq

/-!
# From a first-order value of `Nat` to the numeral

The source value of a program of type `Nat` is a constructor spine `Nat.succ (… Nat.zero)` whose
structural erasure is a unary λ□ numeral `numL iid n`, with `iid` the λ□ name of `Nat`. Here:

* `foErase_construct_inv`: a value whose erasure is a λ□ constructor spine is a constructor spine
  of the program, with the arguments erased.
* `IsNumeral ηN n t`: `t` is the numeral `n` at the head `ηN` up to the (empty) level, parameter
  and field arguments; `denC_isNumeral`: such a term denotes what `natLitM ηN n` denotes in every
  model.
* `isNumeral_of_foErase`: under `ProgEnv`, if the program's inductive whose λ□ name is `Nat`'s
  block is `Nat` (`NatKername`: λ□ names inductives by the concatenation of their block's names,
  which is not injective), every translation of a value that erases to `numL iid n` is the numeral
  `n`.
-/

noncomputable section

namespace LM.Init

open Lean Erasure EraseProof Metalean Metalean.StructSemantics

universe w

variable {ζ : Sigs}

/-! ## The inversion of the structural erasure -/

theorem foErase_construct_inv (σ : EvalEnv) :
    ∀ (u : Lean.Expr) (acc : List LBTerm) {iid : InductiveId} {k : Nat} {args : List LBTerm},
      foErase σ u acc = mkApps (.construct iid k List.nil) args →
      ∃ (c : Name) (us : List Level) (as : List Lean.Expr) (cv : ConstructorVal),
        u = mkAppN (.const c us) as.toArray ∧ findDecl σ.decls c = some (.ctorInfo cv) ∧
        σ.propInd cv.induct = false ∧ IndIdOf σ cv.induct = some iid ∧ cv.cidx = k ∧
        args = as.map (fun a => foErase σ a List.nil) ++ acc := by
  intro u
  induction u with
  | app f a ihf _ =>
    intro acc iid k args h
    obtain ⟨c, us, as, cv, rfl, hc, hp, hi, hk, hargs⟩ := ihf _ h
    refine ⟨c, us, as ++ [a], cv, ?_, hc, hp, hi, hk, ?_⟩
    · rw [mkAppN_toArray, mkAppN_toArray, List.foldl_append]
      rfl
    · rw [hargs, List.map_append, List.append_assoc]
      rfl
  | const c us =>
    intro acc iid k args h
    rw [foErase] at h
    split at h
    · rename_i cv hc
      split at h
      · exact absurd h.symm SimInd.mkApps_construct_ne_box
      · rename_i hp
        split at h
        · rename_i iid' hi
          have hh := congrArg headOf h
          rw [headOf_mkApps, headOf_mkApps] at hh
          cases hh
          refine ⟨c, us, List.nil, cv, rfl, hc, by simpa using hp, hi, rfl, ?_⟩
          exact (SimInd.mkApps_construct_inj h).symm
        · exact absurd h.symm SimInd.mkApps_construct_ne_box
    · exact absurd h.symm SimInd.mkApps_construct_ne_box
  | _ =>
    intro acc iid k args h
    simp only [foErase] at h
    exact absurd h.symm SimInd.mkApps_construct_ne_box

/-! ## Numeral terms -/

open EraseProof (natSig natLitM)

/-- `t` is the numeral `n` at the head `ηN`, up to its (empty) level, parameter and field
arguments. -/
inductive IsNumeral (ηN : Head ζ (.inductive natSig)) : Nat → Metalean.Expr ζ 0 0 → Prop
  | zero {ls : Fin natSig.nlevels → Level 0} {ps : Fin natSig.nparams → Metalean.Expr ζ 0 0}
      {fds : Fin (natSig.ctors 0 0).nfields → Metalean.Expr ζ 0 0}
      {rfs : Fin (natSig.ctors 0 0).nrecFields → Metalean.Expr ζ 0 0} :
      IsNumeral ηN 0 (.ctor ηN 0 0 ls ps fds rfs)
  | succ {n : Nat} {ls : Fin natSig.nlevels → Level 0} {ps : Fin natSig.nparams → Metalean.Expr ζ 0 0}
      {fds : Fin (natSig.ctors 0 1).nfields → Metalean.Expr ζ 0 0}
      {rfs : Fin (natSig.ctors 0 1).nrecFields → Metalean.Expr ζ 0 0} :
      IsNumeral ηN n (rfs ⟨0, by decide⟩) → IsNumeral ηN (n + 1) (.ctor ηN 0 1 ls ps fds rfs)

theorem isNumeral_natLitM (ηN : Head ζ (.inductive natSig)) :
    ∀ n, IsNumeral ηN n (natLitM ηN n)
  | 0 => .zero
  | n + 1 => .succ (isNumeral_natLitM ηN n)

/-- **A numeral term denotes the numeral** in every model. -/
theorem denC_isNumeral (M : LeanModel.{w}) (E : Env ζ) (H : HeadSem ζ M.tagged)
    {ηN : Head ζ (.inductive natSig)} {n : Nat} {t : Metalean.Expr ζ 0 0} (h : IsNumeral ηN n t) :
    denC M E H t = denC M E H (natLitM ηN n) := by
  induction h with
  | zero =>
    rw [natLitM, LM.SetInst.denC_ctor, LM.SetInst.denC_ctor]
    congr 1 <;> funext i <;> exact i.elim0
  | @succ n ls ps fds rfs _ ih =>
    rw [natLitM, LM.SetInst.denC_ctor, LM.SetInst.denC_ctor]
    congr 1
    · funext i; exact i.elim0
    · funext i; exact i.elim0
    · funext i; exact i.elim0
    · funext f
      obtain rfl : f = ⟨0, by decide⟩ := Subsingleton.elim (α := Fin 1) _ _
      exact ih

/-! ## From a constructor spine to the numeral -/

/-- The unary numerals of λ□ at the inductive `iid`. -/
def numL (iid : InductiveId) : Nat → LBTerm
  | 0 => .construct iid 0 List.nil
  | n + 1 => .app (.construct iid 1 List.nil) (numL iid n)

/-- **The program's inductive with λ□ name `iid` is `Nat`.** λ□ names an inductive by its block's
names concatenated (`mutualBlockKername`), which is not injective; this excludes another block
whose name collides with `Nat`'s. -/
def NatKername (σ : EvalEnv) (iid : InductiveId) : Prop :=
  ∀ T, IndIdOf σ T = some iid → T = ``Nat

theorem numL_mkApps (iid : InductiveId) :
    ∀ n, numL iid n = mkApps (.construct iid (if n = 0 then 0 else 1) List.nil)
      (match n with | 0 => List.nil | n + 1 => [numL iid n])
  | 0 => rfl
  | _ + 1 => rfl

/-- **The translation of a value that erases to the numeral `n` is the numeral `n`.** -/
theorem isNumeral_of_foErase {P : List ConstantInfo} {E : Env ζ} {B : Binds ζ} {σ : EvalEnv}
    (henv : ProgEnv P ζ E B) (hsub : SubEnv σ.decls P) {ηN : Head ζ (.inductive natSig)}
    (hB : B ``Nat = some (.ind ηN 0)) {iid : InductiveId} (hK : NatKername σ iid) :
    ∀ (n : Nat) (u : Lean.Expr) (tv : Metalean.Expr ζ 0 0), foErase σ u List.nil = numL iid n →
      TrM0 E B u tv → IsNumeral ηN n tv := by
  intro n
  induction n with
  | zero =>
    intro u tv h htr
    rw [numL_mkApps] at h
    obtain ⟨c, us, as, cv, rfl, hc, hp, hi, hk, hargs⟩ := foErase_construct_inv σ u _ h
    have hT := hK _ hi
    obtain ⟨ι, η, s, k, o, hBc, hcidx, hnp, hnf, hord, hI⟩ :=
      henv.lookup_ctor (SrcDefeq.findDecl_sub hsub hc)
    rw [hT, hB] at hI
    cases Option.some.inj hI
    have has : as = List.nil := by
      have := congrArg List.length hargs
      simp at this
      exact List.eq_nil_of_length_eq_zero this.symm
    subst has
    have hk0 : k = 0 := Fin.ext (by rw [← hcidx, hk]; rfl)
    subst hk0
    have hlen : (List.nil : List Lean.Expr).length = cv.numParams + cv.numFields := by
      rw [hnp, hnf]; rfl
    obtain ⟨ι', η', s', k', o', ls, ps, fds, rfs, hBc', hcidx', hI', -, -, -, htv, -, -⟩ :=
      ctor_decomp henv hsub hc hlen htr
    rw [hT, hB] at hI'
    cases Option.some.inj hI'
    have hk0 : k' = 0 := Fin.ext (by rw [← hcidx', hk]; rfl)
    subst hk0 htv
    exact .zero
  | succ n ih =>
    intro u tv h htr
    rw [numL_mkApps] at h
    obtain ⟨c, us, as, cv, rfl, hc, hp, hi, hk, hargs⟩ := foErase_construct_inv σ u _ h
    have hT := hK _ hi
    obtain ⟨ι, η, s, k, o, hBc, hcidx, hnp, hnf, hord, hI⟩ :=
      henv.lookup_ctor (SrcDefeq.findDecl_sub hsub hc)
    rw [hT, hB] at hI
    cases Option.some.inj hI
    obtain ⟨a, rfl, ha⟩ : ∃ a, as = [a] ∧ foErase σ a List.nil = numL iid n := by
      match as, hargs with
      | [a], h' =>
        refine ⟨a, rfl, ?_⟩
        simp only [List.map_cons, List.map_nil, List.append_nil, List.cons.injEq] at h'
        exact h'.1.symm
      | [], h' => simp at h'
      | _ :: _ :: _, h' => simp at h'
    have hk1 : k = 1 := Fin.ext (by rw [← hcidx, hk]; rfl)
    subst hk1
    have hlen : [a].length = cv.numParams + cv.numFields := by
      rw [hnp, hnf]; rfl
    obtain ⟨ι', η', s', k', o', ls, ps, fds, rfs, hBc', hcidx', hI', -, -, hord', htv, -, hfl⟩ :=
      ctor_decomp henv hsub hc hlen htr
    rw [hT, hB] at hI'
    cases Option.some.inj hI'
    have hk1 : k' = 1 := Fin.ext (by rw [← hcidx', hk]; rfl)
    subst hk1 htv
    refine .succ (ih a _ ha ?_)
    obtain ⟨j, hj, hta⟩ := hfl ⟨0, by decide⟩
    obtain ⟨ords, recs, -, -, -, -, -, hperm⟩ := hord'
    have ho : o' = [0] := List.perm_singleton.mp hperm
    subst ho
    obtain rfl : j = 0 := by simpa using hj.symm
    exact hta a rfl

/-! ## The observation of a program of type `Nat` -/

/-- A term equal in every model to the numeral `n` is read as `numW n`. -/
theorem natReading_of_eq (M : LeanModel.{w}) {E : Env ζ} {H : HeadSem ζ M.tagged}
    (hM : Models M.taggedQuot M.blocksT E H) (hE : EnvWF E) {ηN : Head ζ (.inductive natSig)}
    (hlev : NatAbove E ηN) {x : M.tagged.Obj} {n : Nat}
    (hx : x = denC M E H (natLitM ηN n)) : NatReading M E H ηN x n := by
  obtain ⟨k, A, e, hty, hn, hall⟩ := denC_natLitM_numW M hM hE ηN hlev
  exact ⟨k, A, e, hty, hn, hall, hx.trans (hn n)⟩

/-- **A program of type `Nat` in every `LeanModel`, from its source value.** Under the front's
hypotheses, a closed program whose source value `u` erases to the unary numeral `n` denotes
`numW n` in every model of `E` in every `LeanModel`, given that `Nat`'s λ□ name is not shared
(`NatKername`) and `Nat`'s block lies above `Prop` (`NatAbove`). -/
theorem source_nat_value_spine {P : List ConstantInfo} {E : Env ζ} {B : Binds ζ}
    {view : EnvView} {cfg : ErasureConfig} {e u : Lean.Expr} {t : Metalean.Expr ζ 0 0}
    (hp : Pipeline.FrontHyp ⟨P, ζ, E, B, view, cfg, List.nil, e, t⟩)
    (hev : SrcEval (evalEnvOf view cfg P) (SrcConv E B List.nil) e u)
    {iid : InductiveId} {n : Nat} (hfe : foErase (evalEnvOf view cfg P) u List.nil = numL iid n)
    (hK : NatKername (evalEnvOf view cfg P) iid) {ηN : Head ζ (.inductive natSig)}
    (hB : B ``Nat = some (.ind ηN 0)) (hlev : NatAbove E ηN) :
    ∀ (M : LeanModel.{w}) (H : HeadSem ζ M.tagged), Models M.taggedQuot M.blocksT E H →
      NatReading M E H ηN (denC M E H t) n := by
  obtain ⟨T, tv, htv, -, hR, -⟩ := source_value_interface.{0, w} hp hev
  have hnum := isNumeral_of_foErase hp.henv (fun _ => CollectSub.findDecl_of_view hp.hview) hB hK
    n u tv hfe htv
  exact fun M H hM => natReading_of_eq M hM hp.hwf hlev
    ((hR M H hM).1.trans (denC_isNumeral M E H hnum))

/-! ## `Nat`'s block lies above `Prop` -/

/-- Two universes containing the same value have the same level. -/
theorem level_eq_of_mem_univ {M : StructModel.{w}} {o : M.Obj} {a b : Nat}
    (ha : M.Mem o ⟨a + 1, M.univ a⟩) (hb : M.Mem o ⟨b + 1, M.univ b⟩) : a = b := by
  obtain ⟨x, rfl⟩ := ha
  obtain ⟨y, hy⟩ := hb
  rw [M.enc_ne_zero (Nat.succ_ne_zero _), M.enc_ne_zero (Nat.succ_ne_zero _)] at hy
  have := congrArg Sigma.fst (Option.some.inj hy)
  simp only at this
  omega

/-- **`NatAbove` from a typing.** In a model of a well-formed environment, if a closed term with
the denotation of `Nat`'s type former is typed at a sort above `Prop`, then `Nat`'s block lies
above `Prop`. -/
theorem natAbove_of_typed (M : LeanModel.{w}) {E : Env ζ} {H : HeadSem ζ M.tagged}
    (hM : Models M.taggedQuot M.blocksT E H) (hE : EnvWF E) {ηN : Head ζ (.inductive natSig)}
    {t : Metalean.Expr ζ 0 0} {l : Level 0} (ht : E[.nil] ⊢ t : .sort l)
    (hl : l.eval (fun _ => 0) ≠ 0) (hden : denC M E H t = denC M E H (natTyM ηN)) :
    NatAbove E ηN := by
  have hT : E[.nil] ⊢ natTyM ηN : .sort ((E.get ηN).block.level{(![] : Fin 0 → Level 0)}) :=
    .indDF (fun p => p.elim0) (fun i => i.elim0)
  have s1 := (soundness_tagged M M.blocksT hM hE (fun _ => 0) ht .nil Fin.elim0 trivial).2
  have s2 := (soundness_tagged M M.blocksT hM hE (fun _ => 0) hT .nil Fin.elim0 trivial).2
  rw [den_sort, sortVal, M.tagged.decode_tyVal] at s1 s2
  change M.tagged.Mem (denC M E H t) _ at s1
  change M.tagged.Mem (denC M E H (natTyM ηN)) _ at s2
  rw [hden] at s1
  have := level_eq_of_mem_univ s1 s2
  unfold NatAbove
  rw [show (![] : Fin 0 → Nat) = fun _ => 0 from funext fun i => i.elim0]
  exact fun h => hl (this.trans h)

theorem trM_sort_inv' {E : Env ζ} {B : Binds ζ} {lps : List Name} {u : Lean.Level}
    {w : Metalean.Expr ζ lps.length 0}
    (h : TrM E B lps .nil List.nil (.sort u) w) : ∃ l, TrLevel lps u = some l ∧ w = .sort l := by
  generalize hx : Lean.Expr.sort u = X at h
  cases h with
  | sort hl => cases hx; exact ⟨_, hl, rfl⟩
  | special => exact absurd hx (ne_mkAppN_const fun _ _ h => by cases h)
  | _ => cases hx

/-- **`NatAbove` from the program.** If the program declares `Nat` as an inductive type in
`Type` (no universe parameters), the block of its head lies above `Prop`. -/
theorem natAbove_of_progEnv {P : List ConstantInfo} {E : Env ζ} {B : Binds ζ}
    (henv : ProgEnv P ζ E B) (hE : EnvWF E) {ηN : Head ζ (.inductive natSig)}
    (hB : B ``Nat = some (.ind ηN 0)) {iv : InductiveVal}
    (hNat : findDecl P ``Nat = some (.inductInfo iv)) (hlp : iv.levelParams = List.nil)
    (hty : iv.type = .sort (.succ .zero)) (M : LeanModel.{w}) {H : HeadSem ζ M.tagged}
    (hM : Models M.taggedQuot M.blocksT E H) : NatAbove E ηN := by
  obtain ⟨b, -, T, t₀, hT, ht₀, htyp⟩ := henv.lookup hE hNat
  obtain ⟨-, hn⟩ := findDecl_eq_some hNat
  rcases iv with ⟨⟨nm, lps, ty⟩⟩
  simp only at hlp hty hn
  subst hlp hty hn
  obtain ⟨l, hl, rfl⟩ := trM_sort_inv' hT
  change TrM E B List.nil .nil List.nil (mkAppN (.const ``Nat List.nil) (List.nil : List Lean.Expr).toArray) t₀
    at ht₀
  obtain ⟨bs', hlen, -, hsat⟩ := TrM.special_inv (bs := List.nil) hB rfl ht₀
  obtain rfl : bs' = List.nil := List.eq_nil_of_length_eq_zero hlen.symm
  cases hsat with
  | indEta _ hlt => exact absurd hlt (Nat.lt_irrefl 0)
  | indSat ps is rest hls =>
    refine natAbove_of_typed M hM hE htyp ?_ ?_
    · simp [TrLevel] at hl
      subst hl
      exact Nat.succ_ne_zero _
    · show denC M E H (.ind ηN 0 _ ps is) = denC M E H (natTyM ηN)
      rw [denC, den, denC, den]
      congr 1 <;> funext i <;> exact i.elim0

/-- **A program of type `Nat` in every `LeanModel`, from facts about the program.** As
`source_nat_value_spine`, with `NatAbove` derived from the program's declaration of `Nat` in
`Type` (`natAbove_of_progEnv`). -/
theorem source_nat_value_prog {P : List ConstantInfo} {E : Env ζ} {B : Binds ζ}
    {view : EnvView} {cfg : ErasureConfig} {e u : Lean.Expr} {t : Metalean.Expr ζ 0 0}
    (hp : Pipeline.FrontHyp ⟨P, ζ, E, B, view, cfg, List.nil, e, t⟩)
    (hev : SrcEval (evalEnvOf view cfg P) (SrcConv E B List.nil) e u)
    {iid : InductiveId} {n : Nat} (hfe : foErase (evalEnvOf view cfg P) u List.nil = numL iid n)
    (hK : NatKername (evalEnvOf view cfg P) iid) {ηN : Head ζ (.inductive natSig)}
    (hB : B ``Nat = some (.ind ηN 0)) {iv : InductiveVal}
    (hNat : findDecl P ``Nat = some (.inductInfo iv)) (hlp : iv.levelParams = List.nil)
    (hty : iv.type = .sort (.succ .zero)) :
    ∀ (M : LeanModel.{w}) (H : HeadSem ζ M.tagged), Models M.taggedQuot M.blocksT E H →
      NatReading M E H ηN (denC M E H t) n := fun M H hM =>
  source_nat_value_spine hp hev hfe hK hB
    (natAbove_of_progEnv hp.henv hp.hwf hB hNat hlp hty M hM) M H hM

/-! ## Programs with Lean's axioms -/

/-- **Programs with Lean's axioms.** If the program's environment extends Metalean's
`ClassicalEnv.E` (which declares `propext`, `Classical.choice` and `Quot.sound`) by entries without
further axioms, every `LeanModel` has a model of it, and in each such model a program of type
`Nat` whose source value erases to the numeral `n` is read as `numW n`. The link from the axiom
entries of `ProgEnv` to those of `ClassicalEnv.E` (the hypothesis `pre`) is not derived here. -/
theorem source_nat_value_classical {P : List ConstantInfo} {E : Env ζ} {B : Binds ζ}
    {view : EnvView} {cfg : ErasureConfig} {e u : Lean.Expr} {t : Metalean.Expr ζ 0 0}
    (hp : Pipeline.FrontHyp ⟨P, ζ, E, B, view, cfg, List.nil, e, t⟩)
    (hev : SrcEval (evalEnvOf view cfg P) (SrcConv E B List.nil) e u)
    {iid : InductiveId} {n : Nat} (hfe : foErase (evalEnvOf view cfg P) u List.nil = numL iid n)
    (hK : NatKername (evalEnvOf view cfg P) iid) {ηN : Head ζ (.inductive natSig)}
    (hB : B ``Nat = some (.ind ηN 0)) {iv : InductiveVal}
    (hNat : findDecl P ``Nat = some (.inductInfo iv)) (hlp : iv.levelParams = List.nil)
    (hty : iv.type = .sort (.succ .zero))
    (pre : ClassicalEnv.E.as ⟶ E.as) (hax : pre.Forall fun entry => ¬ StructSemantics.IsAxiom entry) :
    ∀ M : LeanModel.{w}, ∃ H : HeadSem ζ M.tagged, Models M.taggedQuot M.blocksT E H ∧
      NatReading M E H ηN (denC M E H t) n := fun M => by
  obtain ⟨H, hM⟩ := models_of_classical_extension_tagged M pre hax hp.hwf
  exact ⟨H, hM, source_nat_value_prog hp hev hfe hK hB hNat hlp hty M H hM⟩

end LM.Init

end
