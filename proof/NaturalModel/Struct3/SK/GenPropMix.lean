import NaturalModel.Struct3.SK.GenPropU

/-!
# Propositional blocks whose sorts have at most one constructor

`propSigX`: a block of `genSigX` without recursive fields. When every sort has at most one
constructor and the ordinary fields are propositions, the block is a syntactic subsingleton with
large elimination; sorts without constructors may stand next to sorts with one (outside
`propSigN`). The recursor at the sort `s` is erased to the minor premise of its constructor (flat
number `fl s c`) applied to boxes: `real_recrPropX0` (at an assignment where the level is `0`),
`headOC_propX` (the certificate, for blocks of level `.zero`).

The large elimination needs one sort (`Inductive.Subsingleton` requires `ι.nsorts ≤ 1`, as Lean's
kernel, which eliminates a mutual block of propositions only into `Prop`). Instances:

* `PE : Prop | mk` next to `PF : Prop` without constructors (`OCPE`), the feature of this file
  (a sort with one constructor next to a sort without constructors, no fields): not a subsingleton
  (`peBlock_not_subsingleton`), so its recursors eliminate exactly into `Prop`
  (`peBlock_recAllowed_iff`), as in Lean;
* `PE : Prop | mk` alone (`OCPE1`), a one-sort block with large elimination
  (`pe1Block_subsingleton`).
-/

namespace NaturalModel.Struct3.SK

open Metalean Metalean.StructSemantics EraseProof
open NaturalModel.SetModel.Real (RParams ErParams substl_app substl_closed Ev final_box)
open NaturalModel.Struct3 (fields_none substl_appBoxes comp_appBoxes_none appBoxes)

universe u

variable {M : StructModel.{u}}

/-- A block of `genSigX` without recursive fields. -/
abbrev propSigX (nl np ns : Nat) (Ns ni : Fin ns → Nat) (N : Nat) (fl : (s : Fin ns) → Fin (Ns s) → Fin N)
    (k : Fin N → Nat) : IndSig :=
  GP.genSigX nl np ns Ns ni N fl k (fun _ => 0) (fun _ => ![]) (fun _ => ![])

variable {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ M} {ρ : RParams}
  {S' : AsmStruct M (kleene.{u} ρ)} {Ep : ErParams ζ} {pf : ProofOracle ζ} {Sm : SmallModelK M}

/-- **Large elimination from a propositional block whose sorts have at most one constructor**, at
an assignment where the level is `0`: `real_recrPropN0` for `propSigX` (sorts without
constructors allowed); the minor premise of the constructor `c` of sort `s` has the flat number
`fl s c`. -/
theorem real_recrPropX0 {nl np ns : Nat} {Ns ni : Fin ns → Nat} {N : Nat}
    {fl : (s : Fin ns) → Fin (Ns s) → Fin N} {k : Fin N → Nat} (law : GP.FlatLaw ns Ns N fl)
    {η : Head ζ (.inductive (propSigX nl np ns Ns ni N fl k))}
    (hE : EnvWF E) (HS : HeadSound E M H ν0) (hpf : OracleOK E pf)
    (hOK : BlockOK Sm (recrVal Sm) E H η)
    (hfl : ∀ s c f, (((E.get η).block.ctors s c).ordinary f).level = .zero)
    (hEp : ∀ (s : Fin ns) (c : Fin (Ns s)) (xs : List LBTerm) (t : LBTerm),
      Ep.recr η s xs t = appBoxes (k (fl s c)) (xs.getD (fl s c) .box))
    {n : Nat} {Γ : Ctx ζ 0 0 n} (hΓ : E[Γ] ⊢ ok) {s : Fin ns}
    {ls : Fin nl → Level 0} {l : Level 0}
    {ps : Fin np → Expr ζ 0 n} {ms : Fin ns → Expr ζ 0 n}
    {mins : (s : Fin ns) → Fin (Ns s) → Expr ζ 0 n}
    {is : Fin (ni s) → Expr ζ 0 n} {maj : Expr ζ 0 n}
    (hps : ∀ p, E[Γ] ⊢ ps p : (E.get η).block.paramType ls ps p)
    (hms : ∀ t, E[Γ] ⊢ ms t : (E.get η).block.motiveType η ls ps l t)
    (hmaj : E[Γ] ⊢ maj : .ind η s ls ps is)
    (hres : E[Γ] ⊢ Inductive.motiveResult (ms s) is maj : .sort l)
    (h0' : Level.eval (fun i => (ls i).eval ν0) (E.get η).block.level = 0)
    {ps' ms' mins' is' maj'}
    (hd' : E[Γ] ⊢ .recr η s ls l ps' ms' mins' is' maj' ≡ .recr η s ls l ps ms mins is maj :
      Inductive.motiveResult (ms s) is maj)
    (hmins' : ∀ s c, E[Γ] ⊢ mins' s c ≡ mins s c : (E.get η).block.caseFnType η ls ps ms s c)
    (ihmins : ∀ s c, Real E H S' Ep pf Γ (mins' s c)
      ((E.get η).block.caseFnType η ls ps ms s c)) :
    Real E H S' Ep pf Γ (.recr η s ls l ps' ms' mins' is' maj')
      (Inductive.motiveResult (ms s) is maj) := by
  by_cases hl : l.eval ν0 = 0
  · exact real_proof hE HS hpf hΓ hd'.left hres hl
  have hp : pf Γ (.recr η s ls l ps' ms' mins' is' maj') = false := by
    simpa using (hpf Γ _ _ l hΓ hd'.left hres).not.2 hl
  obtain ⟨ζ₀, E₀, H₀, I₀, pre, rfl, hX, hE₀, HS₀⟩ := hOK
  have hI₀ := inductiveWF_of_snoc hE₀
  have hE₀' := envWF_of_snoc hE₀
  have hblk : (E.get (Head.here.map pre.sigs)).block = (I₀.map stepP).map pre.sigs := by
    rw [Env.get_map]; rfl
  have hfl₀ : ∀ c f, ((I₀.ctors s c).ordinary f).level = .zero := fun c f => by
    have h := hfl s c f; rw [hblk] at h; exact h
  intro γ σ hσ
  have hγ := rctx_ctxVal hσ
  have hmem := (snd hE HS hΓ hmaj hγ).2
  rw [den_ind, hX.ind Head.here] at hmem
  change M.Mem _ (M.decode (Block.indVal E₀ M H₀ I₀ _ _ Sm s _)) at hmem
  have h0 : Level.eval (fun i => (ls i).eval ν0) I₀.level = 0 := by rw [hblk] at h0'; exact h0'
  simp only [Block.indVal, h0] at hmem
  rw [M.decode_tyVal, M.mem_zero, M.prop_nonempty_iff, Equiv.apply_symm_apply] at hmem
  obtain ⟨hnone, hne⟩ := hmem
  have hne : Nonempty (Block.Tree E₀ M H₀ I₀ (fun i => (ls i).eval ν0)
      (fun p => den E M H ν0 Γ (ps p) γ) ⟨s, fun i => den E M H ν0 Γ (is i) γ⟩) := hne
  -- the value of the recursor
  have hrec : den E M H ν0 Γ (.recr (Head.here.map pre.sigs) s ls l ps ms mins is maj) γ =
      recrVal Sm ζ₀ E₀ H₀ _ I₀ s (fun i => (ls i).eval ν0) (l.eval ν0)
        (fun p => den E M H ν0 Γ (ps p) γ) (fun t => den E M H ν0 Γ (ms t) γ)
        (fun t c => den E M H ν0 Γ (mins t c) γ) (fun i => den E M H ν0 Γ (is i) γ)
        (den E M H ν0 Γ maj γ) := by
    rw [den_recr, hX.recr Head.here]; rfl
  unfold recrVal at hrec
  simp only [h0, hne, ↓reduceDIte] at hrec
  revert hrec
  generalize Classical.choice hne = t
  intro hrec
  cases t with
  | sup x a ch =>
  obtain ⟨c, fv, hfv, htgt⟩ := a
  have hL : (List.flatten (List.ofFn fun s => List.ofFn fun c => erS Ep pf Γ (mins' s c))).getD
      (fl s c) .box = erS Ep pf Γ (mins' s c) := by
    rw [law.flatten]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, Fin.is_lt, ↓reduceDIte,
      Option.getD_some]
    rw [law.right]
  rw [erS, boxIf_of_not hp, hEp s c, hL]
  have CM := ihmins s c γ σ hσ
  erw [Block.recVal_sup] at hrec
  simp only [append_nil_right] at hrec
  have hv : den E M H ν0 Γ (.recr (Head.here.map pre.sigs) s ls l ps' ms' mins' is' maj') γ =
      appChain (den E M H ν0 Γ (mins' s c) γ) fv := by
    rw [(snd hE HS hΓ hd' hγ).1, hrec, (snd hE HS hΓ (hmins' s c) hγ).1]
  have hfn := fields_none hE₀' hI₀ (HS₀ _) (hfl₀ c) hfv
  have ihps : ∀ p, Sound E M H ν0 Γ (ps p) (ps p)
      ((E.get (Head.here.map pre.sigs)).block.paramType ls ps p) :=
    fun p γ hγ => soundness_env M H ν0 hE HS (hps p) hΓ γ hγ
  have hγf := (ctxVal_ordinaryFieldTele pre hX hE hE₀ hΓ hps ihps hγ fv).2 hfv
  have hB := (hE.entryWF (Head.here.map pre.sigs)).block
  have hΓcase := (hB.caseTele (s := s) (c := c) hΓ hps hms).appendCtxWF hΓ
  have hct := caseType_typed pre hX hE hE₀ hΓ (s := s) (c := c) hps hms
  have C := comp_appBoxes_none (S := S') hE HS _ hΓcase hct hl hfn (by exact hγf) (by exact CM)
  have hcty := den_caseType pre hX hE hE₀ hΓ (ν := ν0) (s := s) (c := c) hps hms γ fv Fin.elim0
    Fin.elim0
  simp only [append_nil_right] at hcty
  have hc0 : Block.ctorVal E₀ M H₀ I₀ (fun i => (ls i).eval ν0) (fun p => den E M H ν0 Γ (ps p) γ)
      Sm s c fv Fin.elim0 = none := by
    simp only [Block.ctorVal, h0]
  have htgt' : Block.tgt E₀ M H₀ I₀ (fun i => (ls i).eval ν0) (fun p => den E M H ν0 Γ (ps p) γ) s c
      fv = fun i => den E M H ν0 Γ (is i) γ := htgt
  have hbody : den E M H ν0 (Γ ++ (E.get (Head.here.map pre.sigs)).block.caseTele
      (Head.here.map pre.sigs) ls ps ms s c)
      ((E.get (Head.here.map pre.sigs)).block.caseType (Head.here.map pre.sigs) ls ps ms s c)
      (show Fin (n + k (fl s c)) → M.Obj from Fin.append γ fv) =
        den E M H ν0 Γ (Inductive.motiveResult (ms s) is maj) γ := by
    rw [hcty, hc0, htgt']
    simp only [Inductive.motiveResult, den_app, den_apps, hnone]
  rw [hbody] at C
  show CompR ρ _ _
  rw [hv, substl_appBoxes]
  exact C



/-! ## The certificate -/

section certX

variable {ρ : RParams} (S : AsmStruct M (kleene.{u} ρ)) (Sm : SmallModelK M)

/-- **The certificate of the head of a propositional block of `propSigX`** (no recursive fields,
propositional fields), whose recursor at the sort `s` is erased to the minor premise of its
constructor applied to boxes (`hEp`; satisfiable when every sort has at most one constructor). -/
theorem headOC_propX {nl np ns : Nat} {Ns ni : Fin ns → Nat} {N : Nat}
    {fl : (s : Fin ns) → Fin (Ns s) → Fin N} {k : Fin N → Nat} (law : GP.FlatLaw ns Ns N fl)
    {ζ₀ : Sigs} {E₀ : Env ζ₀} {H₀ : HeadSem ζ₀ M}
    (I : Inductive ζ₀ (propSigX nl np ns Ns ni N fl k)) (hlev : I.level = .zero)
    (hfl : ∀ s c f, ((I.ctors s c).ordinary f).level = .zero)
    (hE₀ : EnvWF (E₀.snoc (.inductive I))) (HS₀ : ∀ {ℓ : Nat} (ν : Param ℓ → Nat), HeadSound E₀ M H₀ ν)
    {Ep : ErParams (ζ₀.snoc (.inductive (propSigX nl np ns Ns ni N fl k)))}
    (hEp : ∀ (s : Fin ns) (c : Fin (Ns s)) (xs : List LBTerm) (t : LBTerm),
      Ep.recr Head.here s xs t = appBoxes (k (fl s c)) (xs.getD (fl s c) .box)) :
    NaturalModel.Struct3.HeadOC S (E₀.snoc (.inductive I))
      (H₀.snoc (sig := .inductive (propSigX nl np ns Ns ni N fl k)) (blockSem Sm (recrVal Sm) E₀ H₀ I))
      Ep Head.here := by
  intro ζ' E' H' Ep' A' pre hX hEp' hE' HS'
  have hOK : BlockOK Sm (recrVal Sm) E' H' (Head.here.map pre.sigs) :=
    ⟨_, E₀, H₀, I, pre, rfl, hX, hE₀, HS₀⟩
  have hlev' : (E'.get (Head.here.map pre.sigs)).block.level = .zero := by
    rw [block_of_pre pre]; exact hlev
  have hfl' : ∀ s c f, (((E'.get (Head.here.map pre.sigs)).block.ctors s c).ordinary f).level = .zero :=
    fun s c f => by rw [block_of_pre pre]; exact hfl s c f
  have hEpr : ∀ (s : Fin ns) (c : Fin (Ns s)) (xs : List LBTerm) (t : LBTerm),
      Ep'.recr (Head.here.map pre.sigs) s xs t = appBoxes (k (fl s c)) (xs.getD (fl s c) .box) :=
    fun s c xs t => (hEp'.recr _ s xs t).trans (hEp s c xs t)
  have h0 : ∀ ls : Fin nl → Level 0,
      Level.eval (fun i => (ls i).eval ν0) (E'.get (Head.here.map pre.sigs)).block.level = 0 :=
    fun ls => by rw [hlev']; rfl
  refine ⟨?_, ?_⟩
  · intro n Γ s c ls ps₁ ps₂ fds₁ fds₂ recFds₁ recFds₂ _ _ hd _ _ _ _ _ _ _ _ hΓ
    obtain ⟨l, hT⟩ := Defeq.regular hd
    obtain ⟨-, -, -, -, hTs⟩ := Defeq.ind_inv hT
    have hl : l.eval ν0 = 0 := by
      rw [TypeEq.sort_inj hE' hΓ hTs, hlev']; rfl
    exact ⟨fun _ => real_proof hE' HS' (canonPf_ok hE') hΓ hd.left hT hl,
      fun _ => real_proof hE' HS' (canonPf_ok hE') hΓ hd.right hT hl⟩
  · intro n Γ s ls l ps₁ ps₂ ms₁ ms₂ mins₁ mins₂ is₁ is₂ maj₁ maj₂ hal hps hms hmins his hmaj hres
      _ _ ihmins _ _ hΓ
    have hd := Defeq.recrDF hal hps hms hmins his hmaj hres
    refine ⟨fun hu => ?_, fun hu => ?_⟩ <;> rw [Uses] at hu <;>
      rcases hu with hp | ⟨-, humins, -⟩
    · exact real_pf hE' HS' (canonPf_ok hE') hΓ hd.left hp
    · exact real_recrPropX0 law hE' HS' (canonPf_ok hE') hOK hfl' hEpr hΓ
        (fun p => (hps p).left) (fun s => (hms s).left) hmaj.left hres.left (h0 ls) hd.left
        (fun s c => (hmins s c).left) (fun s c => (ihmins s c hΓ).1 (humins s c))
    · exact real_pf hE' HS' (canonPf_ok hE') hΓ hd.right hp
    · exact real_recrPropX0 law hE' HS' (canonPf_ok hE') hOK hfl' hEpr hΓ
        (fun p => (hps p).left) (fun s => (hms s).left) hmaj.left hres.left (h0 ls) hd.symm
        (fun s c => (hmins s c).symm) (fun s c => (ihmins s c hΓ).2 (humins s c))

end certX

/-! ## Instance: `PE : Prop | mk` next to `PF : Prop` without constructors -/

/-- Two sorts: `PE` with one constructor without fields, `PF` without constructors. -/
abbrev peSig : IndSig := propSigX 0 0 2 ![1, 0] (fun _ => 0) (GP.NT 2 ![1, 0]) (GP.flT ![1, 0]) (fun _ => 0)

/-- `mutual PE : Prop | mk : PE; PF : Prop end`. -/
@[reducible] def peBlock {ζ : Sigs} : Inductive ζ peSig where
  params := .nil
  indices _ := .nil
  level := .zero
  ctors _ _ := { ordinary := fun f => Fin.elim0 f, recursive := fun f => Fin.elim0 f,
                 targetIndices := fun i => Fin.elim0 i }

theorem peBlock_wf {ζ : Sigs} (E : Env ζ) : InductiveWF E (peBlock (ζ := ζ)) :=
  ⟨.nil, fun _ => .nil, fun s c => ⟨fun f => Fin.elim0 f, fun f => Fin.elim0 f, fun i => Fin.elim0 i⟩⟩

/-- `PE`, `PF` is not a syntactic subsingleton: it has two sorts. -/
theorem peBlock_not_subsingleton : ¬ (peBlock (ζ := Sigs.nil)).Subsingleton :=
  fun h => absurd h.single (by decide)

/-- **The recursors of `PE`, `PF` eliminate exactly into `Prop`**, as Lean's kernel allows for
`mutual PE : Prop | mk; PF : Prop end`. -/
theorem peBlock_recAllowed_iff {ℓ : Nat} (ls : Fin 0 → Level ℓ) (l : Level ℓ) :
    (peBlock (ζ := Sigs.nil)).RecAllowed l ↔ ∀ ν, l.eval ν = 0 := by
  constructor
  · rintro (h | rfl)
    · exfalso
      rcases h with h | h
      · exact peBlock_not_subsingleton h
      · have := h (fun _ => 0)
        simp [Level.one] at this
    · intro ν
      rfl
  · intro h
    exact .inr (Level.ext fun ν => by simpa using h ν)

/-- The erasure: `mk` to `□`, the recursor at `PE` to its minor premise. -/
def EpPE : ErParams (Sigs.nil.snoc (.inductive peSig)) where
  cst _ := .box
  ctor _ _ _ _ := .box
  recr _ _ ms _ := ms.getD 0 .box

section instX

variable {ρ : RParams} (S : AsmStruct M (kleene.{u} ρ)) (Sm : SmallModelK M)

/-- **`OpenCasesX` for `PE`, `PF`** (a sort without constructors next to one with a constructor),
every `A`. -/
theorem OCPE (A : Allow (Sigs.nil.snoc (.inductive peSig)))
    (HS : HeadSound (Env.nil.snoc (.inductive (peBlock (ζ := Sigs.nil)))) M
      ((HeadSem.trivial .nil M).snoc (sig := .inductive peSig)
        (blockSem Sm (recrVal Sm) Env.nil (HeadSem.trivial .nil M) peBlock)) ν0)
    (HS₀ : ∀ {ℓ : Nat} (ν : Param ℓ → Nat), HeadSound Env.nil M (HeadSem.trivial .nil M) ν) :
    OpenCasesX (Env.nil.snoc (.inductive (peBlock (ζ := Sigs.nil))))
      ((HeadSem.trivial .nil M).snoc (sig := .inductive peSig)
        (blockSem Sm (recrVal Sm) Env.nil (HeadSem.trivial .nil M) peBlock)) S EpPE
      (canonPf (Env.nil.snoc (.inductive (peBlock (ζ := Sigs.nil))))) A := by
  refine NaturalModel.Struct3.openCasesX_of_headOC S (.snoc .nil (.inductive (peBlock_wf _))) HS
    (fun θ => ?_) A
  cases θ with
  | here =>
    refine headOC_propX S Sm (GP.lawT 2 ![1, 0]) peBlock rfl (fun _ _ f => f.elim0)
      (.snoc .nil (.inductive (peBlock_wf _))) HS₀ (fun s c xs t => ?_)
    fin_cases s <;> fin_cases c
    rfl
  | there θ => exact nomatch θ

end instX

/-! ## Instance: `PE : Prop | mk` alone, with large elimination -/

/-- One sort, `PE`, with one constructor without fields. -/
abbrev pe1Sig : IndSig := propSigX 0 0 1 ![1] (fun _ => 0) (GP.NT 1 ![1]) (GP.flT ![1]) (fun _ => 0)

/-- `PE : Prop | mk`. -/
@[reducible] def pe1Block {ζ : Sigs} : Inductive ζ pe1Sig where
  params := .nil
  indices _ := .nil
  level := .zero
  ctors _ _ := { ordinary := fun f => Fin.elim0 f, recursive := fun f => Fin.elim0 f,
                 targetIndices := fun i => Fin.elim0 i }

theorem pe1Block_wf {ζ : Sigs} (E : Env ζ) : InductiveWF E (pe1Block (ζ := ζ)) :=
  ⟨.nil, fun _ => .nil, fun _ _ => ⟨fun f => Fin.elim0 f, fun f => Fin.elim0 f, fun i => Fin.elim0 i⟩⟩

/-- `PE : Prop | mk` is a syntactic subsingleton: its recursor eliminates into every universe. -/
theorem pe1Block_subsingleton : (pe1Block (ζ := Sigs.nil)).Subsingleton :=
  ⟨rfl, fun s c c' => by fin_cases s; fin_cases c; fin_cases c'; rfl, fun _ _ => rfl,
    fun _ _ => .inl rfl, fun _ _ f => Fin.elim0 f⟩

/-- The erasure: `mk` to `□`, the recursor to its minor premise. -/
def EpPE1 : ErParams (Sigs.nil.snoc (.inductive pe1Sig)) where
  cst _ := .box
  ctor _ _ _ _ := .box
  recr _ _ ms _ := ms.getD 0 .box

section instX1

variable {ρ : RParams} (S : AsmStruct M (kleene.{u} ρ)) (Sm : SmallModelK M)

/-- **`OpenCasesX` for `PE : Prop | mk`**, a subsingleton with large elimination, every `A`. -/
theorem OCPE1 (A : Allow (Sigs.nil.snoc (.inductive pe1Sig)))
    (HS : HeadSound (Env.nil.snoc (.inductive (pe1Block (ζ := Sigs.nil)))) M
      ((HeadSem.trivial .nil M).snoc (sig := .inductive pe1Sig)
        (blockSem Sm (recrVal Sm) Env.nil (HeadSem.trivial .nil M) pe1Block)) ν0)
    (HS₀ : ∀ {ℓ : Nat} (ν : Param ℓ → Nat), HeadSound Env.nil M (HeadSem.trivial .nil M) ν) :
    OpenCasesX (Env.nil.snoc (.inductive (pe1Block (ζ := Sigs.nil))))
      ((HeadSem.trivial .nil M).snoc (sig := .inductive pe1Sig)
        (blockSem Sm (recrVal Sm) Env.nil (HeadSem.trivial .nil M) pe1Block)) S EpPE1
      (canonPf (Env.nil.snoc (.inductive (pe1Block (ζ := Sigs.nil))))) A := by
  refine NaturalModel.Struct3.openCasesX_of_headOC S (.snoc .nil (.inductive (pe1Block_wf _))) HS
    (fun θ => ?_) A
  cases θ with
  | here =>
    refine headOC_propX S Sm (GP.lawT 1 ![1]) pe1Block rfl (fun _ _ f => f.elim0)
      (.snoc .nil (.inductive (pe1Block_wf _))) HS₀ (fun s c xs t => ?_)
    fin_cases s; fin_cases c
    rfl
  | there θ => exact nomatch θ

end instX1

section modelX

open NaturalModel.Struct3.BlockKB (MR SR)
open NaturalModel.Struct3.SK.GP (SKX)

variable {κ : ℕ → Cardinal.{u}} (hm : StrictMono κ) (hi : ∀ n, (κ n).IsInaccessible) (ρ : RParams)
  (W : TreeRelK (MR hm hi ρ) LBTerm)

/-- **`OpenCasesX` for `PE`, `PF` in the model `MR`**, every relation family and `A`. -/
theorem OCPEM (A : Allow (Sigs.nil.snoc (.inductive peSig))) :
    OpenCasesX (Env.nil.snoc (.inductive (peBlock (ζ := Sigs.nil))))
      ((HeadSem.trivial .nil (MR hm hi ρ)).snoc (sig := .inductive peSig)
        (blockSem (SKX hm hi W) (recrVal (SKX hm hi W)) Env.nil (HeadSem.trivial .nil _) peBlock))
      (SR hm hi ρ) EpPE (canonPf (Env.nil.snoc (.inductive (peBlock (ζ := Sigs.nil))))) A :=
  OCPE (SR hm hi ρ) (SKX hm hi W) A
    (headSound_of_ok (.snoc .nil (.inductive (peBlock_wf _)))
      ((Models.nil (Q := asmQuot hm hi (LBCount.lift_mk_LBTerm_lt (hi 0)) (kleene.{u} ρ))
        (Ind := structInterpK (SKX hm hi W))).ind.ok (.snoc .nil (.inductive (peBlock_wf _)))) ν0)
    (fun ν => headSound_of_ok .nil ((Models.nil (Q := asmQuot hm hi
      (LBCount.lift_mk_LBTerm_lt (hi 0)) (kleene.{u} ρ)) (Ind := structInterpK (SKX hm hi W))).ok .nil) ν)

end modelX

end NaturalModel.Struct3.SK
