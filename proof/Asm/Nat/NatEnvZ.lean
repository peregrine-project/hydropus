import Asm.Nat.NatZ
import Asm.Nat.RecrR
import Asm.Nat.Laws

open Metalean.OldSet

/-!
# The `Nat` block at Metalean's syntax, every law proved

The environment `EN` declares Metalean's `Nat` block alone (`natBlock`). Its interpretation in
`asmZR ρ RNat`: the atoms `natEps hN enc` (`Nat` is `natZ`: `numeral n` realised by
`enc n`), and the erasure parameters `EpN` that encode the constructors and the recursor as the
eraser does under `nat := .machine` (`natCtorEnc`: `Nat.zero ↦ primN 0`, `Nat.succ w ↦ Nat.add w
1`; `natRecrEnc`: the constant `Nat.rec` applied to `□`, the minors and the major).

* `zrules_EN`: the environment's rules hold in `asmZR ρ R` (`zindRules_natR`).
* `actorD_EN`, `arecrD_EN`: the laws `ACtor` and `ARecr` of the block over `LBEvalD RNat`
  (from the laws of `natCtorEnc` and `natRecrEnc` in `Laws.lean`, `natZero_Z`, `natSucc_Z`, `recT_Z`).
* `natEnv_realises`: every closed typed term of `EN` is realised by its erasure in
  `asmZR ρ RNat`, for every `ρ` whose environment declares the axioms and `Bool`/`Decidable` as
  the eraser does and links `Nat.rec` to `recT`.
-/

namespace AsmNat

open Metalean ZFSet NaturalModel.SetModel EraseProof NaturalModel.ZSem NaturalModel.Asm
open NaturalModel.SetModel.Real
open LcnfProof.Sim (Realizer)

attribute [local instance 2000] Classical.allZFSetDefinable

universe u

/-- The signature of `EN`. -/
abbrev ζN : Sigs := Sigs.nil.snoc (.inductive Nat.sig)

/-- The environment with Metalean's `Nat` block alone. -/
abbrev EN : Env ζN := Env.nil.snoc (.inductive natBlock)

/-- The head of `Nat`. -/
abbrev hN : Head ζN (.inductive Nat.sig) := .here

/-- The atoms: `Nat` atoms with the realizers `enc n`. -/
noncomputable abbrev εN : Atom ζN 0 → ZFSet.{u} := natEps hN enc

/-- The erasure parameters: the eraser's encodings under `nat := .machine`. -/
def EpN : ErParams ζN where
  cst _ := .box
  ctor _ _ c args := natCtorEnc c args
  recr _ _ ms m := natRecrEnc ms m

theorem natBlock_wf : InductiveWF (Env.nil : Env Sigs.nil) (natBlock (ζ := Sigs.nil)) :=
  ⟨.nil, fun _ => .nil, fun _ c => match c with
    | ⟨0, _⟩ => ⟨fun f => f.elim0, fun f => f.elim0, fun i => i.elim0⟩
    | ⟨1, _⟩ => ⟨fun f => f.elim0, fun ⟨0, _⟩ => ⟨.nil, fun i => i.elim0⟩, fun i => i.elim0⟩⟩

theorem natBlock_map {ζ₁ ζ₂ : Sigs} (pre : ζ₁ ⟶ ζ₂) :
    (natBlock (ζ := ζ₁)).map pre = natBlock (ζ := ζ₂) := by
  dsimp [Inductive.map]
  congr
  funext s c
  match c with
  | ⟨0, _⟩ =>
    dsimp [Ctor.map, natZeroCtor]
    congr <;> exact Subsingleton.elim _ _
  | ⟨1, _⟩ =>
    dsimp [Ctor.map, natSuccCtor]
    congr
    · exact Subsingleton.elim _ _
    · funext f
      match f with
      | ⟨0, _⟩ =>
        dsimp only [RecField.map]
        congr
        exact Subsingleton.elim _ _
    · exact Subsingleton.elim _ _

theorem block_EN : (EN.get hN).block = natBlock := by
  show ((Entry.inductive _).map _).block = _
  rw [Entry.block_map]
  simp [Entry.block, natBlock_map]

theorem envWF_EN : EnvWF EN := .snoc .nil (.inductive natBlock_wf)

theorem noQuot_EN : NoQuot EN := fun η => by cases η with | there η => cases η

variable {ρ : RParams} {R : Realizer}

/-- **The rules of `EN`** hold in `asmZR ρ R`. -/
theorem zrules_EN : ZRules (asmZR ρ R) EN εN.{u} ![] where
  decls η _ := by cases η with | there η => cases η
  inductiveRules _ := fun {ι} η ls => by
    cases η with
    | here =>
      rw [block_EN]
      exact zindRules_natR (natEps_atoms hN enc) ls
    | there η => cases η
  quotientRules _ η := by cases η with | there η => cases η
  delta := fun {_ _ _ η _} _ => by cases η with | there η => cases η

theorem closedn_mkApps' : ∀ (h : LBTerm) (args : List LBTerm) (k : Nat), closedn k h = true →
    (∀ a ∈ args, closedn k a = true) → closedn k (mkApps h args) = true
  | _, [], _, hh, _ => hh
  | h, a :: as, k, hh, ha => closedn_mkApps' (.app h a) as k
      (by simp [closedn, hh, ha a List.mem_cons_self]) (fun b hb => ha b (List.mem_cons_of_mem _ hb))

theorem epN_closed : EpN.Closed where
  cst _ := rfl
  ctor _ s c k args hargs := by
    show closedn k (natCtorEnc c args) = true
    match c, args with
    | 0, [] => rfl
    | 1, [w] => simp [natCtorEnc, app2, closedn, primN, hargs w List.mem_cons_self]
    | 0, _ :: _ => rfl
    | 1, [] => rfl
    | 1, _ :: _ :: _ => rfl
    | _ + 2, _ => rfl
  recr _ s k ms m hms hm := by
    show closedn k (natRecrEnc ms m) = true
    refine closedn_mkApps' _ _ k rfl fun a ha => ?_
    simp only [List.cons_append, List.mem_cons, List.mem_append] at ha
    rcases ha with rfl | ha | ha
    · rfl
    · exact hms a ha
    · rcases ha with rfl | h
      · exact hm
      · cases h

theorem aopenKD_EN : AOpenKD ρ R εN.{u} EpN EN where
  const := fun {_ _ _ _ η} => by cases η with | there η => cases η

/-! ## The constructor laws -/

theorem adenR_ind_N {n : Nat} (γ : Fin n → ZFSet.{u}) (s : Fin 1) (ls : Fin 0 → Level 0)
    (ps : Fin 0 → Expr ζN 0 n) (is : Fin (Nat.sig.nindices s) → Expr ζN 0 n) :
    adenR ρ RNat εN γ (.ind hN s ls ps is) = natZ := by
  simp only [adenR, zden]
  exact ((natEps_atoms hN enc).ind _ _ _ _).trans natCode_enc

/-- **`ACtor` for `EN`**: strictness and substitution of `natCtorEnc`, and its value at the
numerals. -/
theorem actorD_EN (hR : RGood RNat ρ.fl ρ.lenv) (hadd : IsAx ρ.lenv ``Nat.add) :
    ACtorD ρ RNat εN.{u} EpN EN where
  subst _ _ c args σ := natCtorEnc_subst c args σ
  eval η s c args r hlen := by
    cases η with
    | here =>
      have hc : c.val ≤ 1 := by have := c.isLt; simp at this; omega
      have hl : args.length = c.val := by
        rw [hlen]
        match c with
        | ⟨0, _⟩ => rfl
        | ⟨1, _⟩ => rfl
      exact natCtorEnc_eval hR hadd RNat_add c.val args hl hc r
    | there η => cases η
  value := by
    intro n γ ι η s c ls ps fds recFds ws ws' hps hfd hrf hws hws'
    cases η with
    | there η => cases η
    | here =>
      obtain rfl := Fin.eq_zero s
      match c with
      | ⟨0, _⟩ =>
        have e : adenR ρ RNat εN γ (.ctor hN 0 ⟨0, by decide⟩ ls ps fds recFds) = nm 0 := by
          simp only [adenR, zden]
          exact (natEps_atoms hN enc).zero _ _ _ _ _
        rw [adenR_ind_N, e]
        have hl : (List.ofFn ws ++ List.ofFn ws') = List.nil := by
          rfl
        show CompFR ρ RNat natZ (nm 0) (natCtorEnc 0 (List.ofFn ws ++ List.ofFn ws'))
        rw [hl]
        exact natZero_Z
      | ⟨1, _⟩ =>
        obtain ⟨_, _, hw⟩ := hws' ⟨0, Nat.zero_lt_one⟩
        have hT : adenR ρ RNat εN γ ((((EN.get hN).block.ctors 0 ⟨1, by decide⟩).recursive
            ⟨0, Nat.zero_lt_one⟩).instantiatedType hN ls ps (Fin.append ps fds)) = natZ := by
          rw [block_EN]
          simp! [RecField.instantiatedType, RecField.instantiatedIndices,
            RecField.instantiatedTelescope, Ctx.pi, natSuccCtor]
          exact adenR_ind_N γ 0 ls _ _
        rw [hT] at hw
        obtain ⟨k, hk, hwk⟩ := relZ_natZ.mp hw
        have e : adenR ρ RNat εN γ (.ctor hN 0 ⟨1, by decide⟩ ls ps fds recFds) = nm (k + 1) := by
          simp only [adenR, zden]
          refine ((natEps_atoms hN enc).succ _ _ _ _ _).trans ?_
          show succZ (adenR ρ RNat εN γ (recFds ⟨0, Nat.zero_lt_one⟩)) = _
          rw [succZ, hk, natOf_numeral]
        rw [adenR_ind_N, e]
        have hl : (List.ofFn ws ++ List.ofFn ws') = [enc k] := by
          rw [← hwk]
          rfl
        show CompFR ρ RNat natZ (nm (k + 1)) (natCtorEnc 1 (List.ofFn ws ++ List.ofFn ws'))
        rw [hl]
        have := natSucc_Z (ρ := ρ) hadd (relZ_natZ.mpr ⟨k, rfl, rfl⟩)
        rwa [decZ_nm] at this

/-! ## The recursor laws -/

theorem recSet_eq_natRecZ (z f : ZFSet.{u}) : ∀ m, recSet z f m = natRecZ z f m
  | 0 => rfl
  | m + 1 => by
    show Aczel.app (Aczel.app f (nm m)) (recSet z f m) = _
    rw [recSet_eq_natRecZ z f m]
    rfl

/-- The constant `Nat.rec` and the fixpoint `recT` evaluate alike at the head of a spine. -/
theorem evR_const_spine_iff (hR : RGood RNat ρ.fl ρ.lenv) (hlink : RecLinked ρ)
    (args : List LBTerm) (r : LBTerm) :
    EvR ρ RNat (mkApps (LBTerm.const (kNat ``Nat.rec)) args) r ↔ EvR ρ RNat (mkApps recT args) r := by
  have hT : EvR ρ RNat recT recT := .atom (by simp [recT, lbAtom])
  have hc : EvR ρ RNat (LBTerm.const (kNat ``Nat.rec)) recT := .delta hlink rfl hT
  exact (LBEvalD.mkApps_split hR hc args r).trans (LBEvalD.mkApps_split hR hT args r).symm

/-- **`ARecr` for `EN`**: strictness and substitution of `natRecrEnc`, and the value of the
recursor at the numerals (`recT_Z`). -/
theorem arecrD_EN (H : NatEnv ρ) (hR : RGood RNat ρ.fl ρ.lenv) (hlink : RecLinked ρ) :
    ARecrD ρ RNat εN.{u} EpN EN where
  subst _ _ ms m σ _ := natRecrEnc_subst ms m σ
  eval _ _ ms m r _ _ := natRecrEnc_eval hR
    (.delta hlink rfl (.atom (by simp [recT, lbAtom]))) ms m r
  value := by
    intro n γ ι η s ls l ps ms mins is maj wm v hall hps hms hmins his hmaj hwm hv
    cases η with
    | there η => cases η
    | here =>
      obtain rfl := Fin.eq_zero s
      obtain ⟨hvf, hvc, hvr⟩ := hv
      rw [adenR_ind_N] at hvr
      obtain ⟨m, hm, hvm⟩ := relZ_natZ.mp hvr
      obtain ⟨hzf, hzc, hzr⟩ := hwm 0 0
      obtain ⟨hsf, hsc, hsr⟩ := hwm 0 1
      have hmt := (hms 0).mem
      rw [block_EN] at hzr hsr hmt
      natsimp at hzr hsr
      simp! [Inductive.motiveType, Inductive.motiveTele, Inductive.indexTele, Ctx.pi, Tele.foldr,
        zden] at hmt
      have hind : ∀ vps vis, εN.{u} (Atom.ind hN 0 ls vps vis) = natZ := fun vps vis =>
        ((natEps_atoms hN enc).ind _ _ _ _).trans natCode_enc
      rw [hind] at hmt hsr
      have hMo : ∀ k, Aczel.app (adenR ρ RNat εN γ (ms 0)) (nm k) ∈ NaturalModel.Asm.V.{u} (Level.eval ![] l) := by
        intro k
        change _ ∈ fst (zpiR ρ RNat natZ _) at hmt
        rw [zpiR, fst_mkCode] at hmt
        have := aczel_app_mem_pi' hmt (x := nm k) (by rw [fst_natZ]; exact nm_mem_snat k)
        change _ ∈ fst (zsort _) at this
        rwa [zsort, fst_mkCode] at this
      have hzr' : RelZ (Aczel.app (adenR ρ RNat εN γ (ms 0)) (nm 0)) (adenR ρ RNat εN γ (mins 0 0))
          (wm 0 0) := by
        have e : εN.{u} (Atom.ctor hN 0 0 ls (fun x => zden (asmZR ρ RNat) εN ![] γ (ps x))
            (fun x => γ (Fin.natAdd n x)) fun x => γ (Fin.natAdd n x)) = nm 0 :=
          (natEps_atoms hN enc).zero _ _ _ _ _
        rw [e] at hzr
        exact hzr
      have hsr' : RelZ (zpiR ρ RNat natZ fun x => zpiR ρ RNat
          (Aczel.app (adenR ρ RNat εN γ (ms 0)) x)
            fun _ => Aczel.app (adenR ρ RNat εN γ (ms 0)) (nm (decZ x + 1)))
          (adenR ρ RNat εN γ (mins 0 1)) (wm 0 1) := by
        have e : (asmZR ρ RNat).pi natZ (fun x => (asmZR ρ RNat).pi
            (Aczel.app (zden (asmZR ρ RNat) εN ![] γ (ms 0)) x) fun _ =>
              Aczel.app (zden (asmZR ρ RNat) εN ![] γ (ms 0))
                (εN (Atom.ctor hN 0 1 ls (fun x => zden (asmZR ρ RNat) εN ![] γ (ps x))
                  (fun _ => x) fun _ => x))) =
            zpiR ρ RNat natZ fun x => zpiR ρ RNat (Aczel.app (adenR ρ RNat εN γ (ms 0)) x)
              fun _ => Aczel.app (adenR ρ RNat εN γ (ms 0)) (nm (decZ x + 1)) := by
          refine (asmZR ρ RNat).pi_congr _ _ _ fun x hx => ?_
          change x ∈ fst natZ at hx
          rw [fst_natZ] at hx
          obtain ⟨k, rfl⟩ := mem_natSet.mp hx
          show zpiR ρ RNat _ _ = zpiR ρ RNat _ _
          congr 2
          funext _
          congr 1
          refine ((natEps_atoms hN enc).succ _ _ _ _ _).trans ?_
          show succZ (nm k) = nm (decZ (nm k) + 1)
          rw [succZ, decZ_nm, natOf_numeral]
        rw [← e]
        exact hsr
      have hrec := recT_Z H hMo hzf hzc hzr' hsf hsc hsr' m
      have hm' : zden (asmZR ρ RNat) εN ![] γ maj = nm m := hm
      have e1 : adenR ρ RNat εN γ (Inductive.motiveResult (ms 0) is maj) =
          Aczel.app (adenR ρ RNat εN γ (ms 0)) (nm m) := by
        simp! [Inductive.motiveResult, Expr.apps_last, zden]
        rw [hm']
      have e2 : adenR ρ RNat εN γ (Expr.recr hN 0 ls l ps ms mins is maj) =
          recSet (adenR ρ RNat εN γ (mins 0 0)) (adenR ρ RNat εN γ (mins 0 1)) m := by
        simp only [adenR, zden]
        rw [hm', recSet_eq_natRecZ]
        exact (natEps_atoms hN enc).recr _ _ _ _ _ _ _ m
      rw [e1, e2]
      subst hvm
      show CompFR ρ RNat _ _ (mkApps (LBTerm.const (kNat ``Nat.rec)) ([.box, wm 0 0, wm 0 1, enc m]))
      obtain ⟨⟨w, hw⟩, hall'⟩ := hrec
      refine ⟨⟨w, (evR_const_spine_iff hR hlink _ _).mpr hw⟩, fun w' hw' => ?_⟩
      exact hall' w' ((evR_const_spine_iff hR hlink _ _).mp hw')

/-! ## The fundamental lemma for `EN` -/

/-- **Every judgement of `EN` is realised in `asmZR ρ RNat`**, both sides, with the erasure
parameters of the eraser under `nat := .machine`: no open case. -/
theorem natEnv_fundamental (H : NatEnv ρ) (hB : BoolDecEnv ρ.lenv) (hlink : RecLinked ρ)
    {n : Nat} {Γ : Ctx ζN 0 0 n} {e₁ e₂ T : Expr ζN 0 n} (h : EN[Γ] ⊢ e₁ ≡ e₂ : T) :
    MotR ρ RNat εN.{u} EpN Γ e₁ e₂ T :=
  have hR := rgood_RNat H.block hB
  asm_fundamentalRK zrules_EN envWF_EN hR epN_closed aopenKD_EN noQuot_EN
    (actorD_EN hR H.add) (arecrD_EN H hR hlink) h

/-- **Closed terms of `EN`**: the erasure realises the denotation at the denotation of the type. -/
theorem natEnv_realises (H : NatEnv ρ) (hB : BoolDecEnv ρ.lenv) (hlink : RecLinked ρ)
    {t A : Expr ζN 0 0} (h : EN[.nil] ⊢ t : A) :
    CompFR ρ RNat (adenR ρ RNat εN.{u} ![] A) (adenR ρ RNat εN ![] t) (er EpN t) := by
  have := (natEnv_fundamental H hB hlink h).1 ![] (fun v => v.elim0) List.nil ⟨rfl, by simp,
    fun v => v.elim0⟩
  simpa [substl] using this

end AsmNat
