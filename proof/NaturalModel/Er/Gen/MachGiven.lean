import NaturalModel.Er.Gen.MachOps
import NaturalModel.Er.Gen.WalkProg

/-!
# The kept operations are given constants of the model

`OpFacts E B c op`: the kernel computes the operation `c` on literals, and what the results are. It is a property of the
environment. `opsCk`: the checks on the declarations of λ□ for the operations that a program declares. `given_ops`: with both,
the kept operations are realised (`GivenRealG`), so the certificate of the class holds for a program that keeps them.
-/

set_option autoImplicit false

namespace NaturalModel.E4.Gen.Mach

open Lean Erasure EraseProof
open Metalean (EnvWF Defeq TypeEq Env Sigs Ctx Head IndSig ConstKind Subst)
open Metalean.StructSemantics
open EraseProof.Test.NVL (nSig nBlock mN)
open NaturalModel.SetModel.Real (RParams Ev)
open NaturalModel.Struct3 NaturalModel.E4 NaturalModel.E4.Gen
open NaturalModel.Struct3.Anon (an an_mkApps mapLenvA)
open NaturalModel.Tower (StrictGood)
open AsmNat (NatOp NatRes boolInd decInd boolT decT natOps opAdd opSub opMul opDiv opMod opPow opGcd opLand opLor opXor
  opShiftLeft opShiftRight opLog2 opBeq opBle opDecEq opDecLt opDecLe)
open LcnfProof.PassB.N (natOpOf)
open Pipeline.Spec (kernelOps kernelOp?)

universe u

/-! ## The table -/

theorem kernelOp_mem {c : Name} {op : NatOp} (h : kernelOp? c = some op) : op ∈ kernelOps ∧ op.name = c :=
  ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

/-- An operation of the kernel is the one that the evaluation finds at its name, and it has arguments. -/
theorem kernelOp_run : ∀ op ∈ kernelOps, natOpOf (toKername op.name) = some op ∧ 0 < op.ar := by
  intro op h
  simp only [kernelOps, AsmNat.natOpsK, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨rfl, by decide⟩

/-- The operations with a result in `Bool`. -/
def boolOps : List Name := ``Nat.beq :: ``Nat.ble :: .nil
/-- The operations with a result in `Decidable`. -/
def decOps' : List Name := ``Nat.decEq :: ``Nat.decLt :: ``Nat.decLe :: .nil

/-- The kind of the result is that of the table. -/
def ResIn (c : Name) : NatRes → Prop
  | .nat _ => True
  | .bool _ => c ∈ boolOps
  | .dec _ => c ∈ decOps'

theorem kernelOp_res : ∀ op ∈ kernelOps, ∀ xs : List Nat, xs.length = op.ar → ResIn op.name (op.f xs) := by
  intro op h xs hx
  simp only [kernelOps, List.mem_append] at h
  -- a linked kernel gives a number
  rcases h with h | h
  case inr => obtain ⟨n, ar, f, rfl⟩ := AsmNat.natOpsK_shape h; exact True.intro
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases xs with _ | ⟨x, _ | ⟨y, _ | ⟨z, xs⟩⟩⟩ <;>
    first
    | exact True.intro
    | (show _ ∈ _; decide)
    | (exfalso
       simp [opAdd, opSub, opMul, opDiv, opMod, opPow, opGcd, opLand, opLor, opXor, opShiftLeft, opShiftRight, opLog2, opBeq,
         opBle, opDecEq, opDecLt, opDecLe, AsmNat.op2, AsmNat.op1] at hx
       done)

/-! ## The facts on the environment -/

variable {ζ : Sigs}

/-- `t` is a translation of the result `r` of an operation. The two arguments of `Decidable.intro` beside the `Bool` are erased. -/
def ResTr (E : Env ζ) (B : Binds ζ) (t : Metalean.Expr ζ 0 0) : NatRes → Prop
  | .nat n => TrM E B .nil .nil .nil (.lit (.natVal n)) t
  | .bool b => TrM E B .nil .nil .nil (.const (if b then ``Bool.true else ``Bool.false) .nil) t
  | .dec b => ∃ p h : Lean.Expr, TrM E B .nil .nil .nil (mkAppN (.const ``Decidable.intro .nil)
      (p :: .const (if b then ``Bool.true else ``Bool.false) .nil :: h :: .nil : List Lean.Expr).toArray) t ∧
      ErasableS E B .nil .nil .nil p ∧ ErasableS E B .nil .nil .nil h

/-- **The kernel computes the operation `c` on literals.** -/
def OpFacts (E : Env ζ) (B : Binds ζ) (c : Name) (op : NatOp) : Prop :=
  ∀ {kind : ConstKind} {nl : Nat} (η : Head ζ (.const kind nl)) (ls : Fin nl → Metalean.Level 0), B c = some (.const η) →
    ∀ ηN : Head ζ (.inductive nSig), B ``Nat = some (.ind ηN 0) → ∀ xs : List Nat, xs.length = op.ar →
      ∃ U t, E[.nil] ⊢ (Metalean.Expr.const η ls).appList (xs.map (natLitM ηN)) ≡ t : U ∧ ResTr E B t (op.f xs)

/-! ## The checks on the declarations -/

/-- The constructor `c` is declared as the constructor `t` of `i`, with `np` parameters and `nf` fields. -/
def ctorCk (w : WCtx) (c : Name) (i : InductiveId) (t np nf : Nat) : Bool :=
  match findConst w.decls c with
  | some (.ctorInfo cv) => cv.cidx == t && cv.numParams == np && cv.numFields == nf &&
    match findConst w.decls cv.induct with
    | some (.inductInfo iv) => iidB (WCtx.iid iv) i && w.declB iv true
    | _ => false
  | _ => false

def boolCk (w : WCtx) : Bool := ctorCk w ``Bool.false boolInd 0 0 0 && ctorCk w ``Bool.true boolInd 1 0 0

/-- The check of one operation. -/
def opCk (w : WCtx) (c : Name) : Bool :=
  (kernelOp? c).isSome && w.isData .nil (.const c .nil) &&
    (!(boolOps.contains c || decOps'.contains c) || boolCk w) &&
    (!decOps'.contains c || ctorCk w ``Decidable.intro decInd 0 1 2)

/-- **The check of the operations that the program declares.** -/
def opsCk (decls : List ConstantInfo) (lenv : GlobalDeclarations) : Bool :=
  (opsAt lenv).all fun a => opCk ⟨decls, lenv, .nil, .nil, .nil, none⟩ a.1

/-- The type `Nat` is declared as the decoding writes it. -/
def natCk (decls : List ConstantInfo) (lenv : GlobalDeclarations) : Bool :=
  match findConst decls ``Nat with
  | some (.inductInfo iv) => iidB (WCtx.iid iv) natIndP && (WCtx.mk decls lenv .nil .nil .nil none).declB iv false &&
    (WCtx.mk decls lenv .nil .nil .nil none).declB iv true
  | _ => false

/-! ## A constructor, with the erasures of the arguments given one by one -/

section ctor

variable {R : Option (Rc ζ)} {E : Env ζ} {P : List ConstantInfo} {B : Binds ζ} {N : Names ζ} {A : AllowG ζ} {ρ : RParams} {w : WCtx}
  {us : Fin w.lps.length → Metalean.Level 0} {Old : Name → Prop}
  {m n₀ n : Nat} {Γ₀ : Ctx ζ w.lps.length 0 n₀} {Δ₀ : MLCtx ζ w.lps.length n₀} {τ : Subst ζ 0 n₀ n}
  {C : Cx ζ (Lab ζ) m n} {ls : List Local} {xs : List Slot} {k : Nat}

/-- `ctor_snd` with a premise for each argument in place of a sound walk. The proof is that of `ctor_snd`. -/
theorem ctor_args (W : WEnv E P B R N A w us Old)
    (h : Node E B R us Γ₀ Δ₀ τ C ls xs k) {c : Name} {vs : List Level} {as : List Lean.Expr}
    {t : Metalean.Expr ζ w.lps.length n₀}
    (he : TrM E B w.lps Γ₀ Δ₀ (mkAppN (.const c vs) as.toArray) t) (ht : ∃ T, E[Γ₀] ⊢ t : T)
    {cv : ConstructorVal} {iv : InductiveVal} (hcv : findDecl P c = some (.ctorInfo cv))
    (hiv : findDecl P cv.induct = some (.inductInfo iv)) (hl : as.length = cv.numParams + cv.numFields)
    {ts : List LBTerm} (hd : w.declB iv true = true) (hlt : as.length = ts.length)
    (hw : ∀ (i : Nat) a b (a' : Metalean.Expr ζ w.lps.length n₀), as[i]? = some a → ts[i]? = some b →
      TrM E B w.lps Γ₀ Δ₀ a a' → (∃ T, E[Γ₀] ⊢ a' : T) → ErV E (genSys E ρ N A) C (tm us τ a') (an b)) :
    ErV E (genSys E ρ N A) C (tm us τ t)
      (an (mkApps (.construct (WCtx.iid iv) cv.cidx .nil) ts)) := by
  obtain ⟨ι, η, s, c', o, hB, hci, hnp, hnf, hmo, hBi⟩ := W.prog.lookup_ctor hcv
  obtain ⟨as', hlen, hargs, hsat⟩ := TrM.special_inv hB rfl he
  have hty := Steps.ctor_args_typed hmo hsat ht
  have hN := W.names.ctor hB hcv hiv
  have hdecl := declB_snd W hiv hBi hd
  have garg : ∀ (i : Nat) a', as'[i]? = some a' →
      ErV E (genSys E ρ N A) C (tm us τ a') ((ts.map an).getD i .box) := by
    intro i a' ha'
    have hi := (List.getElem?_eq_some_iff.1 ha').1
    have h₁ : as[i]? = some as[i] := List.getElem?_eq_getElem (by omega)
    have h₂ : ts[i]? = some ts[i] := List.getElem?_eq_getElem (by omega)
    have := hw i _ _ _ h₁ h₂ (hargs i _ _ h₁ ha') (hty a' (List.mem_of_getElem? ha'))
    rwa [List.getD_eq_getElem?_getD, List.getElem?_map, h₂]
  generalize hx : as' = bs at hsat
  cases hsat with
  | ctorEta _ hlt' => have := congrArg List.length hx; omega
  | ctorSat ps fs rest fds recFds hls hfs hord hperm =>
    rename_i lvls
    have hlx := congrArg List.length hx
    simp only [List.length_append, List.length_ofFn] at hlx
    obtain rfl : rest = [] := List.length_eq_zero_iff.1 (by omega)
    rw [List.append_nil] at hx
    subst hx
    have hq : ∀ (q : Nat) (hq : q < (ι.ctors s c').nfields + (ι.ctors s c').nrecFields),
        (List.ofFn ps ++ fs)[ι.nparams + o.getD q 0]? = some (Fin.append fds recFds ⟨q, hq⟩) := by
      intro q hq
      obtain ⟨j, a, h1, h2, h3⟩ := hperm ⟨q, hq⟩
      rw [List.getD_eq_getElem?_getD, h1, Option.getD_some, List.getElem?_append_right (by simp)]
      simp [h2, h3]
    have key := ErV.ctor (E := E) (X := genSys E ρ N A) (C := C) (η := η) (si := s) (c := c') (ls := fun i => (lvls i){us})
      (ps := fun p => tm us τ (ps p)) (fds := fun f => tm us τ (fds f)) (recFds := fun f => tm us τ (recFds f))
      (tf := fun f => (ts.map an).getD (ι.nparams + o.getD f.val 0) .box)
      (tr := fun f => (ts.map an).getD (ι.nparams + o.getD ((ι.ctors s c').nfields + f.val) 0) .box)
      (qs := fun p => tm us τ ((List.ofFn ps ++ fs).getD p.val (.sort .zero)))
      (tq := fun p => (ts.map an).getD p.val .box) h.cover (W.ctor hdecl) ?_ ?_ ?_ ?_
    · have hterm := ctor_perm (ts := ts.map an) (np := ι.nparams) hmo (by simp; omega)
        (show (N.ctor η s.val c'.val).npars = ι.nparams by rw [hN]; exact hnp)
      have e : ctorTerm (N.ctor η s.val c'.val)
          (List.ofFn fun p : Fin (N.ctor η s.val c'.val).npars => (ts.map an).getD p.val .box)
          (List.ofFn (fun f : Fin (ι.ctors s c').nfields => (ts.map an).getD (ι.nparams + o.getD f.val 0) .box) ++
            List.ofFn (fun f : Fin (ι.ctors s c').nrecFields =>
              (ts.map an).getD (ι.nparams + o.getD ((ι.ctors s c').nfields + f.val) 0) .box)) =
          an (mkApps (.construct (WCtx.iid iv) cv.cidx .nil) ts) := by
        rw [an_mkApps]
        unfold ctorTerm
        rw [show (N.ctor η s.val c'.val).order = (List.range o.length).map o.idxOf by rw [hN],
          show (N.ctor η s.val c'.val).ind = WCtx.iid iv by rw [hN],
          show (N.ctor η s.val c'.val).tag = cv.cidx by rw [hN], hterm]
        rfl
      rw [← e]
      exact key
    · intro p
      have hp : p.val < (List.ofFn ps ++ fs).length := by
        have := Nat.lt_of_lt_of_eq p.isLt (congrArg CtorName.npars hN)
        simp at this ⊢; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp]
      exact h.typed (hty _ (List.getElem_mem _))
    · intro p
      have hp : p.val < (List.ofFn ps ++ fs).length := by
        have := Nat.lt_of_lt_of_eq p.isLt (congrArg CtorName.npars hN)
        simp at this ⊢; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp]
      exact garg _ _ (List.getElem?_eq_getElem hp)
    · intro f
      have := garg _ _ (hq f.val (by omega))
      rwa [show (⟨f.val, _⟩ : Fin ((ι.ctors s c').nfields + (ι.ctors s c').nrecFields)) = Fin.castAdd _ f from rfl,
        Fin.append_left] at this
    · intro f
      have := garg _ _ (hq ((ι.ctors s c').nfields + f.val) (by omega))
      rwa [show (⟨_ + f.val, _⟩ : Fin ((ι.ctors s c').nfields + (ι.ctors s c').nrecFields)) = Fin.natAdd _ f from rfl,
        Fin.append_right] at this

end ctor

/-! ## The results -/

theorem iidB_refl (i : InductiveId) : iidB i i = true := by simp [iidB]

theorem isNum_numP : ∀ n : Nat, isNum natIndP n (numP n) = true
  | 0 => by simp [isNum, numP, iidB_refl]
  | n + 1 => by simp [isNum, numP, iidB_refl, isNum_numP n]

section results

variable {E : Env ζ} {P : List ConstantInfo} {B : Binds ζ} {N : Names ζ} {A : AllowG ζ} {ρ : RParams}
  {decls : List ConstantInfo} {lenv : GlobalDeclarations} {S : List At} {Old : Name → Prop}

/-- An erasure at the empty node is one of the closed term. -/
theorem erG_close {t : Metalean.Expr ζ 0 0} {tb : LBTerm} (ht : ∃ T, E[.nil] ⊢ t : T)
    (h : ErV E (genSys E ρ N A) (Cx.nil : Cx ζ (Lab ζ) 0 0) (tm (Fin.elim0 : Fin 0 → Metalean.Level 0) Subst.id t) tb) :
    ErG E (genSys E ρ N A) Cx.nil t tb := by
  have e : tm (Fin.elim0 : Fin 0 → Metalean.Level 0) Subst.id t = t := by
    have h1 : t{(Fin.elim0 : Fin 0 → Metalean.Level 0)} = t := by
      conv_rhs => rw [← Metalean.Expr.instL_param t]
      congr 1
      funext i; exact i.elim0
    exact (Metalean.Expr.subst_id _).trans h1
  rw [e] at h
  exact h.all cvIn_gen ht (Metalean.Expr.subst_id _)

variable (W : WEnv E P B none N A ⟨decls, lenv, S, .nil, .nil, none⟩ Fin.elim0 Old)
include W

/-- The constructor that `ctorCk` accepts. -/
theorem ctorCk_snd {c : Name} {i : InductiveId} {t np nf : Nat}
    (h : ctorCk ⟨decls, lenv, S, .nil, .nil, none⟩ c i t np nf = true) :
    ∃ cv iv, findDecl P c = some (.ctorInfo cv) ∧ findDecl P cv.induct = some (.inductInfo iv) ∧ cv.cidx = t ∧
      cv.numParams = np ∧ cv.numFields = nf ∧ WCtx.iid iv = i ∧
      (WCtx.mk decls lenv S .nil .nil none).declB iv true = true := by
  unfold ctorCk at h
  split at h
  · rename_i cv hcv
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h⟩ := h
    split at h
    · rename_i iv hiv
      rw [Bool.and_eq_true] at h
      exact ⟨cv, iv, OracleWhnf.findConst_sub W.sub hcv, OracleWhnf.findConst_sub W.sub hiv, h1, h2, h3, iidB_eq h.1, h.2⟩
    · cases h
  · cases h

theorem bool_erV (h : boolCk ⟨decls, lenv, S, .nil, .nil, none⟩ = true) (b : Bool) {t : Metalean.Expr ζ 0 0}
    (he : TrM E B .nil .nil .nil (.const (if b then ``Bool.true else ``Bool.false) .nil) t) (ht : ∃ T, E[.nil] ⊢ t : T) :
    ErV E (genSys E ρ N A) (Cx.nil : Cx ζ (Lab ζ) 0 0) (tm (Fin.elim0 : Fin 0 → Metalean.Level 0) Subst.id t) (boolT b) := by
  rw [boolCk, Bool.and_eq_true] at h
  have key : ∀ (c : Name) (j : Nat), ctorCk ⟨decls, lenv, S, .nil, .nil, none⟩ c boolInd j 0 0 = true →
      TrM E B .nil .nil .nil (.const c .nil) t →
      ErV E (genSys E ρ N A) (Cx.nil : Cx ζ (Lab ζ) 0 0) (tm (Fin.elim0 : Fin 0 → Metalean.Level 0) Subst.id t)
        (.construct boolInd j .nil) := by
    intro c j hck he
    obtain ⟨cv, iv, hcv, hiv, rfl, h2, h3, h4, h5⟩ := ctorCk_snd W hck
    have := ctor_args (w := ⟨decls, lenv, S, .nil, .nil, none⟩) (ρ := ρ) (as := .nil) (ts := .nil) W
      (node_nil (lps := .nil) Fin.elim0) he ht hcv hiv
      (by simp [h2, h3]) h5 rfl (fun i a b a' h => by simp at h)
    rw [h4] at this
    exact this
  cases b with
  | false => exact key _ 0 h.1 he
  | true => exact key _ 1 h.2 he

/-- An erasable argument. -/
theorem box_erV {e : Lean.Expr} {t : Metalean.Expr ζ 0 0} (he : TrM E B .nil .nil .nil e t) (ht : ∃ T, E[.nil] ⊢ t : T)
    (h : ErasableS E B .nil .nil .nil e) :
    ErV E (genSys E ρ N A) (Cx.nil : Cx ζ (Lab ζ) 0 0) (tm (Fin.elim0 : Fin 0 → Metalean.Level 0) Subst.id t) .box := by
  have hn := node_nil (E := E) (B := B) (lps := .nil) (Fin.elim0 : Fin 0 → Metalean.Level 0)
  refine ErV.box Cx.Cover.nil ?_
  obtain ⟨t', he', T, hT, hA⟩ := h
  obtain ⟨U, hU⟩ := ht
  have hT' := OracleInfer.trM_retype W.wf .nil he he' hU hT
  rw [Bool.or_eq_true]
  rcases hA with hA | hA
  · exact .inr (canonTy_iff.2 ⟨.nil, _, hn.defeq hT', IsArity.inst hn.sub hA⟩)
  · exact .inl ((pfL2_ok W.wf _ _ _ .zero .nil (hn.defeq hT') (hn.defeq hA)).2 (by simp))

/-- **The result of an operation has the translated result as its source.** -/
theorem res_erG {c : Name} {r : NatRes} (hr : ResIn c r)
    (hb : c ∈ boolOps ∨ c ∈ decOps' → boolCk ⟨decls, lenv, S, .nil, .nil, none⟩ = true)
    (hd : c ∈ decOps' → ctorCk ⟨decls, lenv, S, .nil, .nil, none⟩ ``Decidable.intro decInd 0 1 2 = true)
    {iv : InductiveVal} (hiv : findDecl P ``Nat = some (.inductInfo iv)) (hid : WCtx.iid iv = natIndP)
    (hdn : (WCtx.mk decls lenv S .nil .nil none).declB iv true = true)
    {t : Metalean.Expr ζ 0 0} (ht : ∃ T, E[.nil] ⊢ t : T) (h : ResTr E B t r) :
    ErG E (genSys E ρ N A) Cx.nil t (resU r) := by
  refine erG_close ht ?_
  cases r with
  | nat n =>
    have := lit_snd (ρ := ρ) (tb := numP n) W (node_nil (lps := .nil) Fin.elim0) h hiv hdn (by rw [hid]; exact isNum_numP n)
    rwa [an_numP] at this
  | bool b => exact bool_erV W (hb (.inl hr)) b h ht
  | dec b =>
    obtain ⟨p, q, he, hp, hq⟩ := h
    obtain ⟨cv, iv', hcv, hiv', h1, h2, h3, h4, h5⟩ := ctorCk_snd W (hd hr)
    have := ctor_args (w := ⟨decls, lenv, S, .nil, .nil, none⟩) (ρ := ρ) (ts := .box :: boolT b :: .box :: .nil) W
      (node_nil (lps := .nil) Fin.elim0) he ht hcv hiv' (by simp [h2, h3]) h5 rfl (fun i a tb a' ha hb' hea hta => by
        match i with
        | 0 => simp at ha hb'; subst ha hb'; exact box_erV W hea hta hp
        | 1 => simp at ha hb'; subst ha hb'; exact bool_erV W (hb (.inr hr)) b hea hta
        | 2 => simp at ha hb'; subst ha hb'; exact box_erV W hea hta hq
        | i + 3 => simp at ha)
    rw [h1, h4] at this
    exact this

end results

/-! ## The operations are realised -/

theorem opsAt_mem {lenv : GlobalDeclarations} {a : At} (h : a ∈ opsAt lenv) :
    a.2 = .nil ∧ lookupConst lenv (toKername a.1) = some ⟨none⟩ := by
  unfold opsAt at h
  obtain ⟨op, -, h⟩ := List.mem_filterMap.1 h
  split at h
  · rename_i hl
    cases h
    exact ⟨rfl, hl⟩
  · cases h

/-- **The kept operations are realised by their constants of λ□.** `C₀` is the certificate of the program without
constants, in the same model. -/
theorem given_ops {T : Prop} {LU L : GlobalDeclarations} (EU : EnvUR T LU L) {E : Env ζ} {P : List ConstantInfo} {B : Binds ζ}
    {N : Names ζ} {M : StructModel.{u}} {H : HeadSem ζ M} {S : AsmStruct M (kleene.{u} (ρU (mapLenvA LU) (strictGood_RU EU.mapA)))}
    {R : Measure M (Lab ζ)} {G₀ : GivenSet ζ}
    (C₀ : CertG E H S R (genSys E (ρU (mapLenvA LU) (strictGood_RU EU.mapA)) N
      (declAllow (mapLenvA LU) N (KeptBy B .nil))) G₀)
    (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hQ : EqOK E B) (hN : NamesOfG P B N) {decls : List ConstantInfo}
    (hsub : SubEnv decls P) {ηN : Head ζ (.inductive nSig)} (hNat : B ``Nat = some (.ind ηN 0))
    (hn : (E.get ηN).block = nBlock) (hNN : NatNames N ηN) (hnum : ∀ k, numG N ηN k = numP k)
    (hcas : DeclaredBlock (mapLenvA LU) N ηN false) (hnat : natCk decls LU = true) (hck : opsCk decls LU = true)
    (hF : ∀ a ∈ opsAt LU, ∀ op, kernelOp? a.1 = some op → OpFacts E B a.1 op) :
    GivenRealG E H S N (KeptBy B (opsAt LU)) := by
  intro kind nl η ls hG
  obtain ⟨c, hB, hc⟩ := hG
  obtain ⟨hnil, hl⟩ := opsAt_mem hc
  have h1 := List.all_eq_true.1 hck _ hc
  simp only [opCk, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h1
  obtain ⟨⟨⟨hk, hdat⟩, hb⟩, hd⟩ := h1
  obtain ⟨op, hop⟩ := Option.isSome_iff_exists.1 hk
  obtain ⟨hmem, hname⟩ := kernelOp_mem hop
  obtain ⟨hrun, har⟩ := kernelOp_run op hmem
  simp only at hname hl
  rw [hname] at hrun
  obtain rfl : nl = 0 := by simpa using congrArg List.length hnil
  have W := wenv_main henv hE hQ hN hsub (lenv := LU) (S := (.nil : List At))
  rw [hN.cst hB]
  -- the constant is no proof
  have hls : ls = Fin.elim0 := funext fun i => i.elim0
  obtain ⟨u, hT⟩ := (hE.entryWF η).type
  have hTls : E[.nil] ⊢ (E.get η).constType{ls} : .sort (u{ls}) := by simpa using hT.instLevel ls
  have hty : E[.nil] ⊢ .const η ls : (E.get η).constType{ls}.wkClosed :=
    .constDF (by simpa using hTls.wkClosed (Γ := .nil))
  have htr : TrM E B .nil .nil .nil (.const c .nil) (.const η ls) := by
    obtain ⟨ls₀, hls₀⟩ : ∃ ls₀, TrLevels (.nil : List Name) .nil 0 = some ls₀ := ⟨_, rfl⟩
    obtain rfl : ls₀ = ls := funext fun i => i.elim0
    exact .const hB hls₀
  have hpf := isData_snd W (node_nil (lps := .nil) Fin.elim0) htr ⟨_, hty⟩ hdat
  have hpf' : pfL2 E .nil (.const η ls) = false := by
    have e : tm (Fin.elim0 : Fin 0 → Metalean.Level 0) Subst.id (.const η ls : Metalean.Expr ζ 0 0) = .const η ls := by
      simp only [tm, Metalean.Expr.inst_const, Metalean.Expr.subst]
      congr 1
      funext i; exact i.elim0
    rwa [e] at hpf
  have hopv := opValU EU.mapA (strictGood_RU EU.mapA) hrun (by
    rw [NaturalModel.Struct3.Anon.lookupConst_mapA, hl]; rfl) har
  -- `Nat`
  unfold natCk at hnat
  split at hnat
  case h_2 => cases hnat
  rename_i iv hiv
  simp only [Bool.and_eq_true] at hnat
  have HB := C₀.blocks
  have key := comp_lits C₀.wf C₀.sound HB hn hcas hNN hnum hopv op.ar (.const η ls) _ .nil (by simp) hty hpf'
    (fun ys hys => by
      obtain ⟨U, t, hcv, hres⟩ := hF _ hc op hop η ls hB ηN hNat ys hys
      refine ⟨U, hcv.left, ?_⟩
      rw [(snd C₀.wf C₀.sound .nil hcv (γ := Fin.elim0) trivial).1]
      refine erG_closed S C₀.wf C₀.sound C₀.sys (headLaws_of_src C₀.wf C₀.sound C₀.sys C₀.blocks C₀.given C₀.src)
        (res_erG (c := c) W (hname ▸ kernelOp_res op hmem ys hys) (fun h => ?_) (fun h => ?_)
          (OracleWhnf.findConst_sub hsub hiv) (iidB_eq hnat.1.1) hnat.2 ⟨_, hcv.right⟩ hres) hcv.right
      · rcases hb with hb | hb
        · rw [Bool.or_eq_false_iff] at hb
          rcases h with h | h
          · rw [← List.contains_iff_mem] at h; exact absurd (h.symm.trans hb.1) (by simp)
          · rw [← List.contains_iff_mem] at h; exact absurd (h.symm.trans hb.2) (by simp)
        · exact hb
      · rcases hd with hd | hd
        · rw [← List.contains_iff_mem] at h; exact absurd (h.symm.trans hd) (by simp)
        · exact hd)
  rw [den_wkClosed hE hTls .nil Fin.elim0] at key
  exact key

end NaturalModel.E4.Gen.Mach
