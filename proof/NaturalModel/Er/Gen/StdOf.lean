import NaturalModel.Er.Gen.AxCheck
import EraseProof.Core.RegisterInd

/-!
# The conditions of `StdEnv` that every well-typed environment has

`StdEnv P E B ηN` asks that the blocks `Eq` and `Nat` of the environment are literally those of the kernel model. Both hold in every
well-typed environment of `P`:

* `nat_block`: the signature fixes the block of `Nat` except its level, and the declared type of `Nat` fixes the level;
* `eqOK_of_quot`: a well-formed quotient entry needs the literal block `Eq`, and `ProgEnv` binds the name `Eq` to it.

`stdEnv_of` has the rest: an environment is standard if its axioms are justified (`AxOK`) and its operations on `Nat` compute
(`OpsSound`). `stdShapeB` checks the declarations only, not an environment.
-/

set_option autoImplicit false

namespace NaturalModel.E4.Gen.Mach

open Lean Erasure EraseProof
open Metalean (EnvWF Env Sigs Sig Ctx Head Entry Defeq Inductive IndSig ConstKind)
open Metalean.StructSemantics (envWF_of_snoc entryWF_of_snoc)
open EraseProof.Test.NVL (nSig nBlock mN)
open NaturalModel.E4 NaturalModel.E4.Gen
open NaturalModel.Tower.Cmp (AxOK)

variable {ζ : Sigs}

/-! ## `Nat` -/

/-- A block of the signature of `Nat` is the block of `Nat` if its level is `1`. -/
theorem block_eq_nBlock (I : Inductive ζ nSig) (h : I.level = .succ .zero) : I = nBlock := by
  obtain ⟨ps, is, l, cs⟩ := I
  subst h
  have h1 : ps = .nil := by cases ps; rfl
  have h2 : is = fun _ => .nil := by funext s; generalize is s = t; cases t; rfl
  subst h1 h2
  dsimp only [nBlock]
  congr
  funext s c
  fin_cases s
  fin_cases c
  · dsimp
    generalize cs _ _ = x
    obtain ⟨a, b, d⟩ := x
    congr <;> funext i <;> exact Fin.elim0 i
  · dsimp
    generalize cs _ _ = x
    obtain ⟨a, b, d⟩ := x
    congr
    · funext i; exact Fin.elim0 i
    · funext f
      match f with
      | ⟨0, _⟩ =>
        generalize b _ = y
        obtain ⟨t, z⟩ := y
        cases t
        congr
        funext i; exact Fin.elim0 i
      | ⟨k + 1, h⟩ => exact absurd (show k + 1 < 1 from h) (by omega)
    · funext i; exact Fin.elim0 i

/-- The declared type of `Nat` is `Type`. -/
def natSortB (P : List ConstantInfo) : Bool :=
  match findDecl P ``Nat with
  | some (.inductInfo iv) => match arityShape iv.type with
    | some (0, .succ .zero) => true
    | _ => false
  | _ => false

/-- **The block of `Nat` is the literal one in every well-typed environment.** -/
theorem nat_block {P : List ConstantInfo} {E : Env ζ} {B : Binds ζ} {ηN : Head ζ (.inductive nSig)} (h : ProgEnv P ζ E B)
    (hE : EnvWF E) (hN : B ``Nat = some (.ind ηN 0)) (hb : natSortB P = true) : (E.get ηN).block = nBlock := by
  unfold natSortB at hb
  split at hb
  · rename_i iv hc
    split at hb
    case h_2 => cases hb
    rename_i ha
    obtain ⟨ι, η, s, ls, hb', -, hl⟩ := RegisterInd.ProgEnv.ind_level h hE hc ha
    rw [hN] at hb'
    cases hb'
    refine block_eq_nBlock _ (Metalean.Level.ext fun ν => ?_)
    have hl' := congrArg (Metalean.Level.eval (fun _ => 0)) (Option.some.inj hl)
    rw [Metalean.Level.eval_inst] at hl'
    rw [show ν = Metalean.Level.eval (fun _ => 0) ∘ ls from funext fun i => i.elim0]
    exact hl'.symm
  · cases hb

/-! ## `Eq` -/

/-- The literal `Eq` stays the literal `Eq` after a new entry. -/
theorem eqBlock_there {E : Env ζ} {sig : Sig} {ent : Entry ζ sig} {B' : Binds (ζ.snoc sig)} {B : Binds ζ}
    (hB : ∀ c b, B c = some b → B' c = some b.wk)
    (h : ∃ η : Head ζ (.inductive Metalean.Eq.sig), B ``Eq = some (.ind η 0) ∧ (E.get η).block = Metalean.Eq.block) :
    ∃ η : Head (ζ.snoc sig) (.inductive Metalean.Eq.sig), B' ``Eq = some (.ind η 0) ∧
      ((E.snoc ent).get η).block = Metalean.Eq.block := by
  obtain ⟨η, h1, h2⟩ := h
  refine ⟨η.map wkS, hB _ _ h1, ?_⟩
  rw [get_there_block, h2, Metalean.Eq.block_map]

/-- **If the program declares `Quot`, then `Eq` is the literal block in every well-typed environment.** -/
theorem eqOK_of_quot {P : List ConstantInfo} {E : Env ζ} {B : Binds ζ} (h : ProgEnv P ζ E B) (hE : EnvWF E)
    {η : Head ζ .quot} {k : Metalean.Export.QuotKind} (hq : B ``Quot = some (.quot η k)) :
    ∃ η : Head ζ (.inductive Metalean.Eq.sig), B ``Eq = some (.ind η 0) ∧ (E.get η).block = Metalean.Eq.block := by
  induction h with
  | nil => simp at hq
  | @«axiom» _ _ _ _ v _ hP hfr _ _ _ ih | @defn _ _ _ _ v _ _ hP hfr _ _ _ _ _ ih
  | @thm _ _ _ _ v _ hP hfr _ _ _ _ _ ih | @«opaque» _ _ _ _ v _ _ hP hfr _ _ _ _ _ _ ih =>
    refine eqBlock_there (hP.set_ext hfr _) ?_
    by_cases hn : ``Quot = v.name
    · simp [Binds.set, hn] at hq
    · rw [set_wk_ne hn] at hq
      obtain ⟨η₀, hb₀, -⟩ := Binds.wk_quot_inv hq
      exact ih (envWF_of_snoc hE) hb₀
  | @induct _ _ _ _ ι _ B' _ Is Cs Rs _ hP _ hfr _ hext hblk _ ih =>
    refine eqBlock_there (hP.ext_ext hfr hext) ?_
    by_cases hn : ``Quot ∈ (IndBlock.decls Is Cs Rs).map (·.name)
    · obtain ⟨ci, hci, he⟩ := List.mem_map.mp hn
      rw [← he] at hq
      rcases IndBlock.mem_decls hci with ⟨s, rfl⟩ | ⟨s, j, rfl⟩ | ⟨s, rfl⟩
      · have h1 : B' (ConstantInfo.recInfo (Rs s)).name = _ := (hblk.recr s).2.1
        rw [h1] at hq; cases hq
      · have h1 : B' (ConstantInfo.ctorInfo (Cs s j)).name = _ := (hblk.ctor s j).1
        rw [h1] at hq; cases hq
      · have h1 : B' (ConstantInfo.inductInfo (Is s)).name = _ := (hblk.ind s).1
        rw [h1] at hq; cases hq
    · rw [hext _ hn, Binds.wk] at hq
      obtain ⟨η₀, hb₀, -⟩ := Binds.wk_quot_inv hq
      exact ih (envWF_of_snoc hE) hb₀
  | @quot _ _ _ _ ηEq qs B' hP hEq _ hfr _ hext _ _ =>
    refine eqBlock_there (hP.ext_ext (decls := qs.map .quotInfo)
      (fun ci hci => by obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hci; exact hfr q hq)
      (by rw [List.map_map]; exact hext)) ⟨ηEq, hEq, ?_⟩
    cases entryWF_of_snoc hE with | quot h => exact h

/-- The program declares `Quot`. -/
def quotDeclB (P : List ConstantInfo) : Bool :=
  match findDecl P ``Quot with
  | some (.quotInfo _) => true
  | _ => false

theorem eqOK_of_declB {P : List ConstantInfo} {E : Env ζ} {B : Binds ζ} (h : ProgEnv P ζ E B) (hE : EnvWF E)
    (hb : quotDeclB P = true) : EqOK E B := by
  unfold quotDeclB at hb
  split at hb
  · rename_i q hc
    obtain ⟨η, hq⟩ := h.lookup_quot hc
    exact fun _ => eqOK_of_quot h hE hq
  · cases hb

/-! ## Standard environments -/

/-- The check on the declarations: the type of `Nat` is `Type`, and `Quot` is declared. Both are true of every program that imports the
prelude of Lean and keeps `Quot`. -/
def stdShapeB (P : List ConstantInfo) : Bool := natSortB P && quotDeclB P

/-- **An environment of `P` is standard if its axioms are justified and its operations on `Nat` compute.** The conditions `eq` and
`block` of `StdEnv` hold in every well-typed environment. -/
theorem stdEnv_of {P : List ConstantInfo} (hP : stdShapeB P = true) {E : Env ζ} {B : Binds ζ} {ηN : Head ζ (.inductive nSig)}
    (h : ProgEnv P ζ E B) (hE : EnvWF E) (hN : B ``Nat = some (.ind ηN 0)) (hax : AxOK E) (hops : OpsSound E B) :
    StdEnv P E B ηN := by
  simp only [stdShapeB, Bool.and_eq_true] at hP
  exact ⟨h, hE, eqOK_of_declB h hE hP.2, hax, hN, nat_block h hE hN hP.1, hops⟩

end NaturalModel.E4.Gen.Mach
