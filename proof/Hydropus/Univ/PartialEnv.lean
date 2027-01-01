import Hydropus.Univ.PartialRules
import Hydropus.Univ.PartialTower

/-!
# Environments at finitely many levels

`EnvP G E W`: the environment `E` has derivations at good levels (`G`) for its entries, at the admissible instances (`W`) only. Then a model with
universes at the levels `G` interprets `E`, and each derivation at good levels and admissible instances is sound (`EnvP.sound`). So
`k + 1` universes of sets suffice for derivations below `k` (`EnvP.sound_chain`), and no such derivation proves `∀ p : Prop, p` (`EnvP.con`).
-/

set_option autoImplicit false
set_option Elab.async false

universe w

open Metalean

namespace Pm.Metalean.StructSemantics

/-! ## The condition on an environment -/

/-- Each entry of the telescope is a type, by a derivation with `P`. -/
def TeleP {ζ : Sigs} (E : Env ζ) {ℓ : ℕ} (P : {n : ℕ} → Expr ζ ℓ n → Prop) {a : ℕ} (Γ₀ : Ctx ζ ℓ 0 a) : {b : ℕ} → Ctx ζ ℓ a b → Prop
  | _, .nil => True
  | _, .snoc Δ t => TeleP E P Γ₀ Δ ∧ ∃ u, DefeqP E P (Γ₀ ++ Δ) t t (.sort u)

/-- The parameters and the target indices of a constructor. -/
abbrev tgtSubst {ζ : Sigs} {ι : IndSig} (I : Inductive ζ ι) (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) :
    Subst ζ ι.nlevels (ι.nparams + ι.nindices s) (ι.nparams + (ι.ctors s c).nfields) :=
  Fin.append (fun p => .var ⟨p.val, by omega⟩) fun i => (I.ctors s c).targetIndices i

/-- The parameters and the indices of a recursive field. -/
abbrev srcSubst {ζ : Sigs} {ι : IndSig} (I : Inductive ζ ι) (s : Fin ι.nsorts) (c : Fin (ι.nctors s)) (f : Fin (ι.ctors s c).nrecFields) :
    Subst ζ ι.nlevels (ι.nparams + ι.nindices ((ι.ctors s c).recursiveTarget f))
      (ι.nparams + (ι.ctors s c).nfields + (ι.ctors s c).recursiveArity f) :=
  Fin.append (fun p => .var ⟨p.val, by omega⟩) fun i => ((I.ctors s c).recursive f).indices i

/-- The parts of a block have derivations with `P`. -/
structure BlockP {ζ : Sigs} (E : Env ζ) {ι : IndSig} (I : Inductive ζ ι) (P : {n : ℕ} → Expr ζ ι.nlevels n → Prop) : Prop where
  indices : ∀ s, TeleP E P I.params (I.indices s)
  fields : ∀ s c count h, TeleP E P I.params ((I.ctors s c).ordinaryTeleAux count h)
  recs : ∀ s c f, TeleP E P (I.params ++ (I.ctors s c).ordinaryTele) ((I.ctors s c).recursive f).tele
  target : ∀ s c v, DefeqP E P (I.params ++ (I.ctors s c).ordinaryTele) (tgtSubst I s c v) (tgtSubst I s c v)
    (((I.params ++ I.indices s).get v).subst (tgtSubst I s c))
  source : ∀ s c f v, DefeqP E P (I.params ++ (I.ctors s c).ordinaryTele ++ ((I.ctors s c).recursive f).tele) (srcSubst I s c f v)
    (srcSubst I s c f v) (((I.params ++ I.indices ((ι.ctors s c).recursiveTarget f)).get v).subst (srcSubst I s c f))

/-- The admissible instances of the heads before the last one. -/
def Insts.prev {ζ : Sigs} {sig : Sig} (W : Insts (ζ.snoc sig)) : Insts ζ :=
  ⟨fun η => W.const η.there, fun η => W.ind η.there, fun η => W.quot η.there⟩

/-- **The environment has derivations at the levels `G`, at the instances `W`.** An axiom has no admissible instance here. -/
inductive EnvP (G : ℕ → Prop) : {ζ : Sigs} → Env ζ → Insts ζ → Prop
  | nil (W : Insts .nil) : EnvP G .nil W
  | defn {ζ : Sigs} {E : Env ζ} {nl : ℕ} {t e : Expr ζ nl 0} {W : Insts (ζ.snoc (.const .def nl))} : EnvP G E W.prev →
    (∀ us, W.const .here us → DefeqP E (TopOK G W.prev us) .nil e e t) → EnvP G (E.snoc (.def t e)) W
  | opaq {ζ : Sigs} {E : Env ζ} {nl : ℕ} {t : Expr ζ nl 0} {W : Insts (ζ.snoc (.const .opaque nl))} : EnvP G E W.prev →
    (∀ us, W.const .here us → ∃ e, DefeqP E (TopOK G W.prev us) .nil e e t) → EnvP G (E.snoc (.opaque t)) W
  | ax {ζ : Sigs} {E : Env ζ} {nl : ℕ} {t : Expr ζ nl 0} {W : Insts (ζ.snoc (.const .axiom nl))} : EnvP G E W.prev →
    (∀ us, ¬ W.const .here us) → EnvP G (E.snoc (.axiom t)) W
  | quot {ζ : Sigs} {E : Env ζ} {ηeq : Head ζ (.inductive Eq.sig)} {W : Insts (ζ.snoc .quot)} : EnvP G E W.prev →
    (∀ n, W.quot .here n → W.prev.ind ηeq fun _ => n) → EnvP G (E.snoc (.quot ηeq)) W
  | ind {ζ : Sigs} {E : Env ζ} {ι : IndSig} {I : Inductive ζ ι} {W : Insts (ζ.snoc (.inductive ι))} : EnvP G E W.prev →
    (∀ us, W.ind .here us → BlockP E I (TopOK G W.prev us)) → EnvP G (E.snoc (.inductive I)) W

/-! ## The parts of a block are sound -/

section block

variable {ζ : Sigs} {E : Env ζ} {M : StructModel.{w}} {H : HeadSem ζ M}

theorem TeleP.snd {ℓ : ℕ} {ν : Param ℓ → ℕ} {P : {n : ℕ} → Expr ζ ℓ n → Prop} (hE : EnvWF E) {a : ℕ} {Γ₀ : Ctx ζ ℓ 0 a} (hΓ₀ : E[Γ₀] ⊢ ok)
    (hs : ∀ {n : ℕ} {Γ : Ctx ζ ℓ 0 n} {a b t : Expr ζ ℓ n}, DefeqP E P Γ a b t → E[Γ] ⊢ ok → Sound E M H ν Γ a b t) :
    ∀ {b : ℕ} {Δ : Ctx ζ ℓ a b}, TeleP E P Γ₀ Δ → E[Γ₀ ++ Δ] ⊢ ok ∧ TeleSnd E M H ν Γ₀ Δ
  | _, .nil, _ => ⟨hΓ₀, trivial⟩
  | _, .snoc Δ t, h => by
    obtain ⟨h, u, ht⟩ := h
    obtain ⟨hok, hsnd⟩ := TeleP.snd hE hΓ₀ hs h
    refine ⟨hok.snoc ⟨u, ht.defeq⟩, hsnd, fun u' ht' => ?_⟩
    rw [Metalean.StructSemantics.level_uniq hE hok ht' ht.defeq]
    exact hs ht hok

theorem BlockP.snd {ι : IndSig} {I : Inductive ζ ι} {us : Fin ι.nlevels → ℕ} {P : {n : ℕ} → Expr ζ ι.nlevels n → Prop} (hE : EnvWF E)
    (hI : InductiveWF E I) (hB : BlockP E I P)
    (hs : ∀ {n : ℕ} {Γ : Ctx ζ ι.nlevels 0 n} {a b t : Expr ζ ι.nlevels n}, DefeqP E P Γ a b t → E[Γ] ⊢ ok → Sound E M H us Γ a b t) :
    BlockSnd E M H I us := by
  have hpar : E[I.params] ⊢ ok := by simpa using TeleWF.appendCtxWF (Γ := .nil) hI.params .nil
  have hctx : ∀ s c, E[I.params ++ (I.ctors s c).ordinaryTele] ⊢ ok := fun s c => ((hB.fields s c _ le_rfl).snd hE hpar hs).1
  have hctxt := fun s c f => ((hB.recs s c f).snd hE (hctx s c) hs).1
  have hΘ : ∀ s, E[I.params ++ I.indices s] ⊢ ok := fun s => ((hB.indices s).snd hE hpar hs).1
  refine ⟨fun s => ((hB.indices s).snd hE hpar hs).2, fun s c n h => ((hB.fields s c n h).snd hE hpar hs).2,
    fun s c f => ((hB.recs s c f).snd hE (hctx s c) hs).2, fun s c pv fv hF => ?_, fun s c pv fv f tv htv => ?_⟩
  · have h := ctxVal_subst hE (hctx s c) (Fin.append pv fv) (tgtSubst I s c) (hΘ s) (fun v => (hB.target s c v).defeq)
      fun v => (hs (hB.target s c v) (hctx s c) _ hF).2
    convert h using 1
    funext v
    cases v using Fin.addCases with
    | left p =>
      rw [Fin.append_left, tgtSubst, Fin.append_left, den_var]
      exact (Fin.append_left pv fv p).symm
    | right i =>
      rw [Fin.append_right, tgtSubst, Fin.append_right]
      rfl
  · have h := ctxVal_subst hE (hctxt s c f) (Fin.append (Fin.append pv fv) tv) (srcSubst I s c f) (hΘ _) (fun v => (hB.source s c f v).defeq)
      fun v => (hs (hB.source s c f v) (hctxt s c f) _ htv).2
    convert h using 1
    funext v
    cases v using Fin.addCases with
    | left p =>
      rw [Fin.append_left, srcSubst, Fin.append_left, den_var]
      exact ((Fin.append_left (Fin.append pv fv) tv (Fin.castAdd _ p)).trans (Fin.append_left pv fv p)).symm
    | right i =>
      rw [Fin.append_right, srcSubst, Fin.append_right]

end block

/-! ## Valid heads -/

end Pm.Metalean.StructSemantics

partial_transport Metalean.StructSemantics.QuotHeadOK.there

namespace Pm.Metalean.StructSemantics

section heads

variable {M : StructModel.{w}} (Q : QuotModel M) (S : SmallModel M)

/-- The validity of the heads of `E` at the admissible instances. -/
structure HeadOKP {ζ : Sigs} (E : Env ζ) (H : HeadSem ζ M) (W : Insts ζ) : Prop where
  const : ∀ {kind : ConstKind} {nl : ℕ} (η : Head ζ (.const kind nl)) us, W.const η us →
    M.Mem (H.const η us) (M.decode (den E M H us .nil (E.get η).constType Fin.elim0))
  defn : ∀ {nl : ℕ} (η : Head ζ (.const .def nl)), DefValid E M H η
  quot : ∀ η : Head ζ .quot, QuotHeadOK Q H η
  quotEq : ∀ (η : Head ζ .quot) n, W.quot η n → W.ind (E.get η).eqHead fun _ => n
  ind : ∀ {ι : IndSig} (η : Head ζ (.inductive ι)) us, W.ind η us → BlockOK S (recrVal S) E H η us

variable {Q S}

/-- **Valid heads give the head rules**, for conclusions at good levels and admissible instances. -/
theorem HeadOKP.rules {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ M} {W : Insts ζ} {G : ℕ → Prop} (hE : EnvWF E) (hok : HeadOKP Q S E H W)
    (hG : ∀ l, G l → M.Good l) {ℓ : ℕ} (ν : Param ℓ → ℕ) : HeadSoundP E M H ν (TopOK G W ν) := by
  constructor
  · intro _ _ _ _ η ls _ hΓ _ _ j γ _
    obtain ⟨u, hT⟩ := (hE.entryWF η).type
    refine ⟨rfl, ?_⟩
    rw [den_closed_inst hE hT ls hΓ γ, den_const]
    exact hok.const η _ j.1
  · exact fun _ _ _ ihps ihis j => (hok.ind _ _ j.1).sound_ind ihps ihis (hG _ j.2.2)
  · exact fun hΓ hps hfds hrec _ _ ihps ihfds ihrec _ j => BlockOK.sound_ctor hE (hok.ind _ _ j.1) hΓ hps hfds hrec ihps ihfds ihrec
  · exact fun hΓ _ hps hms hmins _ _ _ ihps ihms ihmins ihis ihmaj ihres j =>
      BlockOK.sound_recr S (caseRule S) hE (hok.ind _ _ j.1) hΓ hps hms hmins ihps ihms ihmins ihis ihmaj ihres
  · exact fun h hΓ hps _ _ ihps ihmaj ihreb j => BlockOK.sound_etaStruct S hE (hok.ind _ _ j.2.2) h hΓ hps ihps ihmaj ihreb
  · exact fun hΓ hRA hps hms hmins hfds hrecFds _ _ _ ihps ihms ihmins ihfds ihrecFds ihlhs _ j =>
      BlockOK.sound_iota S (recIndep S) hE (hok.ind _ _ j.1) hΓ hRA hps hms hmins hfds hrecFds ihps ihms ihmins ihfds ihrecFds ihlhs
  · exact fun _ _ _ ihα ihr j => sound_quot (hok.quot _) ihα ihr (hG _ j.2.2)
  · exact fun _ _ _ _ ihα ihr iha _ => sound_quotMk (hok.quot _) ihα ihr iha
  · exact fun hΓ hα _ hβ _ _ _ ihα ihr ihβ ihf ihh iha _ => sound_quotLift hE hΓ (hok.quot _) hα hβ ihα ihr ihβ ihf ihh iha
  · exact fun hΓ hα hr hβ _ _ _ ihα ihr ihβ ihf iha _ _ => sound_quotInd hE hΓ (hok.quot _) hα hr hβ ihα ihr ihβ ihf iha
  · intro _ _ η l₁ l₂ _ _ _ _ _ _ hΓ hα hr hβ hf _ _ ihα ihr ihβ ihf ihh iha _ ihfa j
    have hq : (fun i => (![l₂] i).eval ν) = fun _ : Fin 1 => l₂.eval ν := funext fun i => by rw [Subsingleton.elim i 0]; rfl
    exact sound_quotIota hE hΓ (hok.quot _) (hq ▸ eqValid_of_blockOK S _ hE (hok.ind _ _ (hok.quotEq _ _ j.1)) (hE.eqBlock _)) hα hr hβ hf
      ihα ihr ihβ ihf ihh iha ihfa
  · exact fun hΓ _ _ _ ihv _ => sound_delta hE (hok.defn _) hΓ _ ihv

/-- Soundness at good levels and admissible instances, from valid heads. -/
theorem HeadOKP.sound {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ M} {W : Insts ζ} {G : ℕ → Prop} (hE : EnvWF E) (hok : HeadOKP Q S E H W)
    (hG : ∀ l, G l → M.Good l) {ℓ : ℕ} (ν : Param ℓ → ℕ) {n : ℕ} {Γ : Ctx ζ ℓ 0 n} {a b t : Expr ζ ℓ n} (h : DefeqP E (TopOK G W ν) Γ a b t)
    (hΓ : E[Γ] ⊢ ok) : Sound E M H ν Γ a b t :=
  sound_of_defeqP hE (fun _ => hG _) (hok.rules hE hG ν) h hΓ

/-- The value of an old constant is in its type in the extended environment. -/
theorem constMem_there {ζ : Sigs} {sig : Sig} {E : Env ζ} {entry : Entry ζ sig} {H : HeadSem ζ M} {H₂ : HeadSem (ζ.snoc sig) M}
    (hE₂ : EnvWF (E.snoc entry)) (hX : H.Extends H₂) {kind : ConstKind} {nl : ℕ} (η : Head ζ (.const kind nl)) {us : Fin nl → ℕ}
    (hv : M.Mem (H.const η us) (M.decode (den E M H us .nil (E.get η).constType Fin.elim0))) :
    M.Mem (H₂.const η.there us) (M.decode (den (E.snoc entry) M H₂ us .nil ((E.snoc entry).get η.there).constType Fin.elim0)) := by
  obtain ⟨u, hT⟩ := ((Metalean.StructSemantics.envWF_of_snoc hE₂).entryWF η).type
  change M.Mem (H₂.const η.there us) (M.decode (den (E.snoc entry) M H₂ us .nil ((E.get η).map _).constType Fin.elim0))
  rw [Metalean.StructSemantics.Entry.constType_map', den_snoc_closed hE₂ hX hT, hX.const]
  exact hv

/-- The value of a new constant is in its type, if it is in the type in the environment before. -/
theorem constMem_here {ζ : Sigs} {E : Env ζ} {H : HeadSem ζ M} {kind : ConstKind} {nl : ℕ} {entry : Entry ζ (.const kind nl)}
    (hE₂ : EnvWF (E.snoc entry)) (val : SigSem M (.const kind nl)) {us : Fin nl → ℕ}
    (hv : M.Mem (val us) (M.decode (den E M H us .nil entry.constType Fin.elim0))) :
    M.Mem ((H.snoc val).const .here us) (M.decode (den (E.snoc entry) M (H.snoc val) us .nil ((E.snoc entry).get .here).constType Fin.elim0)) := by
  obtain ⟨u, ht⟩ := (Metalean.StructSemantics.entryWF_of_snoc hE₂).type
  change M.Mem (val us) (M.decode (den (E.snoc entry) M (H.snoc val) us .nil (entry.map _).constType Fin.elim0))
  rw [Metalean.StructSemantics.Entry.constType_map', den_snoc_closed hE₂ (H.extends_snoc _) ht]
  exact hv

theorem quotEq_there {ζ : Sigs} {sig : Sig} {E : Env ζ} {entry : Entry ζ sig} {W : Insts (ζ.snoc sig)} {η : Head ζ .quot} {n : ℕ}
    (h : W.prev.ind (E.get η).eqHead fun _ => n) : W.ind ((E.snoc entry).get η.there).eqHead fun _ => n := by
  change W.ind ((E.get η).map _).eqHead _
  generalize E.get η = q at h ⊢
  cases q
  exact h

set_option hygiene false in
/-- Proves the validity of the heads before the last one. The goals for the last one are left, with the names `us` and `hu`. -/
local macro "old_heads" : tactic => `(tactic|
  (refine ⟨fun η us hu => ?_, fun η => ?_, fun η => ?_, fun η us hu => ?_, fun η us hu => ?_⟩ <;> cases η <;>
    first
    | exact constMem_there hE (H.extends_snoc _) _ (hok.const _ us hu)
    | exact defValid_there hE (H.extends_snoc _) (hok.defn _)
    | exact (hok.quot _).there (H.extends_snoc _)
    | exact quotEq_there (hok.quotEq _ us hu)
    | exact (hok.ind _ us hu).there S _ (H.extends_snoc _)
    | skip))

/-- **An environment with derivations at good levels has a model** with universes at these levels. -/
theorem EnvP.exists_model {G : ℕ → Prop} (hG : ∀ l, G l → M.Good l) {ζ : Sigs} {E : Env ζ} {W : Insts ζ} (h : EnvP G E W) (hE : EnvWF E) :
    ∃ H, HeadOKP Q S E H W := by
  induction h with
  | nil W => exact ⟨HeadSem.trivial .nil M, (nomatch ·), (nomatch ·), (nomatch ·), (nomatch ·), (nomatch ·)⟩
  | @defn ζ E nl t e W _ he ih =>
    have hE₀ := Metalean.StructSemantics.envWF_of_snoc hE
    obtain ⟨H, hok⟩ := ih hE₀
    refine ⟨H.snoc (defSem E M H e), ?_⟩
    old_heads
    · exact constMem_here hE _ (hok.sound hE₀ hG us (he us hu) .nil _ trivial).2
    · exact defValid_here hE
  | @opaq ζ E nl t W _ he ih =>
    have hE₀ := Metalean.StructSemantics.envWF_of_snoc hE
    obtain ⟨H, hok⟩ := ih hE₀
    classical
    let v : SigSem M (.const .opaque nl) := fun us => if hu : W.const .here us then den E M H us .nil (he us hu).choose Fin.elim0 else none
    refine ⟨H.snoc v, ?_⟩
    old_heads
    refine constMem_here hE v ?_
    rw [show v us = _ from dite_eq_left hu]
    exact (hok.sound hE₀ hG us (he us hu).choose_spec .nil Fin.elim0 trivial).2
  | @ax ζ E nl t W _ hn ih =>
    obtain ⟨H, hok⟩ := ih (Metalean.StructSemantics.envWF_of_snoc hE)
    refine ⟨H.snoc (sig := .const .axiom nl) fun _ => none, ?_⟩
    old_heads
    exact (hn us hu).elim
  | @quot ζ E ηeq W _ hq ih =>
    obtain ⟨H, hok⟩ := ih (Metalean.StructSemantics.envWF_of_snoc hE)
    refine ⟨H.snoc Q.quotSem, ?_⟩
    old_heads
    · exact ⟨rfl, rfl, rfl, rfl⟩
    · exact hq us hu
  | @ind ζ E ι I W _ hI ih =>
    have hE₀ := Metalean.StructSemantics.envWF_of_snoc hE
    obtain ⟨H, hok⟩ := ih hE₀
    refine ⟨H.snoc (sig := .inductive ι) (blockSem S (recrVal S) E H I), ?_⟩
    old_heads
    exact BlockOK.here S _ hE ((hI us hu).snd hE₀ (Metalean.StructSemantics.inductiveWF_of_snoc hE) (hok.sound hE₀ hG us))

end heads

/-! ## The theorems -/

/-- **Soundness from `k + 1` universes of sets**: they give one model in which each derivation at levels `≤ k` and admissible instances is
sound, if the environment has such derivations. -/
theorem EnvP.sound_chain {k : ℕ} {U : ℕ → ZFSet.{w}} (hU : SetUniverses.SetChain (k + 1) U) {ζ : Sigs} {E : Env ζ} {W : Insts ζ}
    (h : EnvP (· ≤ k) E W) (hE : EnvWF E) :
    ∃ (M : StructModel.{w}) (H : HeadSem ζ M), ∀ {ℓ : ℕ} (ν : Param ℓ → ℕ) {n : ℕ} {Γ : Ctx ζ ℓ 0 n} {a b t : Expr ζ ℓ n},
      DefeqP E (TopOK (· ≤ k) W ν) Γ a b t → E[Γ] ⊢ ok → Sound E M H ν Γ a b t := by
  obtain ⟨M, ⟨Q⟩, ⟨S⟩, hG⟩ := exists_chainModel hU
  obtain ⟨H, hok⟩ := h.exists_model (Q := Q) (S := S) hG hE
  exact ⟨M, H, fun ν _ _ _ _ _ d hΓ => hok.sound hE hG ν d hΓ⟩

/-- The value of `∀ p : Prop, p` has no member. -/
theorem falseTy_not_mem {ζ : Sigs} {E : Env ζ} (hE : EnvWF E) {M : StructModel.{w}} (H : HeadSem ζ M) {ℓ : ℕ} (ν : Param ℓ → ℕ) (o : M.Obj) :
    ¬ M.Mem o (M.decode (den E M H ν .nil (.falseTy : Expr ζ ℓ 0) Fin.elim0)) := by
  intro ho
  have hok : E[(Ctx.nil : Ctx ζ ℓ 0 0).snoc .prop] ⊢ ok := .snoc .nil ⟨_, .sortDF⟩
  have hvar : E[(Ctx.nil : Ctx ζ ℓ 0 0).snoc .prop] ⊢ .var (Fin.last 0) : .sort .zero := .var .sortDF
  let c : M.U 0 := M.propEquiv.symm ⟨False⟩
  obtain ⟨x, hx⟩ := M.tyVal_mem_univ M.good_zero c
  have hB : M.decode (den E M H ν .nil (.prop : Expr ζ ℓ 0) Fin.elim0) = ⟨1, M.univ 0⟩ := by
    rw [Expr.prop, den_sort]; exact M.decode_tyVal _
  have h := mem_app_forallE hE hok hvar ho hB x
  rw [hx, den_var, Fin.snoc_last] at h
  have h2 : M.Mem (M.app o (M.tyVal ⟨0, c⟩)) ⟨0, M.decodeAt 0 (M.tyVal ⟨0, c⟩)⟩ := h
  rw [M.decodeAt_tyVal'] at h2
  obtain ⟨y, -⟩ := h2
  have := (M.prop_nonempty_iff c).1 ⟨y⟩
  simp [c] at this

/-- **No derivation at levels `≤ k` and admissible instances proves `∀ p : Prop, p`**, from `k + 1` universes of sets. -/
theorem EnvP.con {k : ℕ} (hU : ∃ U : ℕ → ZFSet.{w}, SetUniverses.SetChain (k + 1) U) {ζ : Sigs} {E : Env ζ} {W : Insts ζ}
    (h : EnvP (· ≤ k) E W) (hE : EnvWF E) {ℓ : ℕ} (ν : Param ℓ → ℕ) (e : Expr ζ ℓ 0) :
    ¬ DefeqP E (TopOK (· ≤ k) W ν) .nil e e .falseTy := by
  intro he
  obtain ⟨U, hU⟩ := hU
  obtain ⟨M, H, hs⟩ := h.sound_chain hU hE
  exact falseTy_not_mem hE H ν _ (hs ν he .nil _ trivial).2

/-- The same for levels `≤ 7`, with no assumption: Lean's own universes give the chain. -/
theorem EnvP.con_seven {ζ : Sigs} {E : Env ζ} {W : Insts ζ} (h : EnvP (· ≤ 7) E W) (hE : EnvWF E) {ℓ : ℕ} (ν : Param ℓ → ℕ) (e : Expr ζ ℓ 0) :
    ¬ DefeqP E (TopOK (· ≤ 7) W ν) .nil e e .falseTy :=
  h.con SetUniverses.eightChain hE ν e

/-- info: 'Pm.Metalean.StructSemantics.EnvP.con_seven' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms EnvP.con_seven

end Pm.Metalean.StructSemantics
