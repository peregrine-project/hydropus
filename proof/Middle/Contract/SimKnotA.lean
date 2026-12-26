import Middle.Contract.SimKnot
import PureVeir.Proof.SimCfgCases.KnotAlloc

/-!
# The main simulation for every allocator meeting the clause

CertiRocq's main simulation has the collector `gc` (the allocation of the generated code) as a
variable of its section, constrained by CertiRocq's hypothesis `Hgc` (`LLVM_sim_exp.v:61`). The knot of
`SimStmt.lean` runs VeIR's `pgAlloc` at the symbol `pg_alloc` (`knotCall2CE`). Here the
knot's oracle has the allocator as a parameter (`knotCall2CEA … A …`, pure-veir
`PureVeir/Proof/SimCfgCases/KnotAlloc.lean`):

* `SimDeclAtA`, `SimAtA`, `SimKnotStatementA`: `SimDeclAt`, `SimAt`, `SimKnotStatement` for every
  allocator `A` meeting the clause `AllocSpecN`;
* the three cases `sim_case_applyA`, `sim_case_declA_of SIMC`, `sim_case_cloA` (the cases of
  `SimCase{Apply,Decl,Clo}.lean` with `A` at `pg_alloc`; the declaration case passes the clause to
  the declaration theorems `compileDecl_{loop,cfg}_correctT_of_sim SIMC`), the induction
  `sim_knotA_of SIMC`, and `sim_knotA_of_cfg SIMC : SimKnotStatementA`;
* `simKnot_of_A : SimKnotStatementA → SimKnotStatement`: VeIR's allocation meets the clause
  (`pgAlloc_specN`) and the oracle at `pgAlloc` is `knotCall2CE` (`knotCall2CEA_pgAlloc`).
  `main_correct_of_cfg` (`TopLink.lean`) goes through it.
-/

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof Lean Lean.Compiler.LCNF

namespace Middle.Contract

/-- An allocator: the runtime function at `pg_alloc`. -/
abbrev Allocator := Array RuntimeValue → MemoryState → Interp (MemoryState × Array RuntimeValue)

/-- `SimDeclAt` with the allocator `A` at `pg_alloc`. -/
def SimDeclAtA (T : MTy → TypeAttr) (R : RtCtx) (Pg : IProg) (fns : List MFunc) (E : CallOracle)
    (A : Allocator) (n : Nat) : Prop :=
  ∀ k g d ps rt, SigT Pg g d ps rt → CallSpecT R Pg (knotCall2CEA T R Pg E A fns k) g ps rt n

/-- **The simulation at fuel `n` with the allocator `A`** (CertiRocq's `sim_stmt`). -/
def SimAtA (T : MTy → TypeAttr) (R : RtCtx) (Pg : IProg) (fns : List MFunc) (E : CallOracle)
    (A : Allocator) (n : Nat) : Prop :=
  SimDeclAtA T R Pg fns E A n ∧ ∀ k f, CloSpecT R Pg (knotCall2CEA T R Pg E A fns k) f n

/-- **The statement of the main simulation for every allocator meeting the clause**
(CertiRocq's `sim_exp_statement`, with its `gc` and `Hgc` among the section's variables and
hypotheses). -/
def SimKnotStatementA : Prop :=
  ∀ (T : MTy → TypeAttr) (R : RtCtx) (Pg : IProg) (fns : List MFunc) (E : CallOracle)
    (A : Allocator), KnotHyp T R Pg fns E → AllocSpecN A → ∀ n, SimAtA T R Pg fns E A n

variable {T : MTy → TypeAttr} {R : RtCtx} {Pg : IProg} {fns : List MFunc} {E : CallOracle}
  {A : Allocator}

/-- **`pg_apply_1`** (`sim_case_apply` with the allocator `A` at `pg_alloc`). -/
theorem sim_case_applyA (H : KnotHyp T R Pg fns E) {n : Nat}
    (ih : ∀ j, j < n → SimAtA T R Pg fns E A j) :
    ∀ k j, j < n → ApplySpec R Pg (knotCall2CEA T R Pg E A fns k) j := by
  obtain ⟨pa, hT⟩ := H.ptr
  obtain ⟨sg16, hT16⟩ := H.int 16
  intro k j hj m f us v w c x hinv hc hx hlt hP hsrc
  have hne : sym "pg_apply_1" ≠ sym "pg_alloc" := fun h => by
    have := sym_inj h; simp at this
  cases k with
  | zero => exact .inl ⟨none, by simp [knotCall2CEA, hne]⟩
  | succ k =>
    simp only [knotCall2CEA, hne, ite_false, ite_true]
    have har : R.arity f < 2 ^ 16 := H.ar16 f _ hP
    refine OkOrFail.check ((pg_apply_1_total hT16 hT hinv hc hx hlt har hP ((ih j hj).2 k f) hsrc).mono
      fun r ⟨he, hi, q, hq, hr⟩ => ⟨he, hi, .addr (.val q), hq, hr⟩) ?_
    rintro ⟨m', rs⟩ ⟨-, -, rv, hrs, hrv⟩
    simp only at hrs; subst hrs
    obtain ⟨p, rfl⟩ := rv_obj_addr hrv
    exact rsConform_addr hT p

/-- **A declaration** (`sim_case_decl_of` with the allocator `A`, meeting the clause, at
`pg_alloc`). -/
theorem sim_case_declA_of (SIMC : SimCfgStatement) (H : KnotHyp T R Pg fns E) (hAl : AllocSpecN A) {n : Nat}
    (ih : ∀ j, j < n → SimAtA T R Pg fns E A j) : SimDeclAtA T R Pg fns E A n := by
  obtain ⟨pa, hT⟩ := H.ptr
  obtain ⟨sg, hT8⟩ := H.int 8
  obtain ⟨sg16, hT16⟩ := H.int 16
  obtain ⟨sg32, hT32⟩ := H.int 32
  obtain ⟨sg64, hT64⟩ := H.int 64
  have hL := H.linked
  have har16 : ∀ f d, ObjSig Pg f d → R.arity f < 2 ^ 16 := fun f d hs => by
    have hp : Pg.arity? f = some d.params.size := by simp [IProg.arity?, hs.1]
    rw [H.arity f _ hp]; exact H.ar16 f _ hp
  have hap := sim_case_applyA H ih
  intro k g d ps rt hsig m vs args w hinv hrl hcd
  obtain ⟨hd, ⟨b0, hb0⟩, hps, hrt⟩ := hsig
  have hne : sym (mangle (nameStr g)) ≠ sym "pg_alloc" := fun h =>
    (hL.notAlloc g d hd).1 (sym_inj h)
  have hne2 : sym (mangle (nameStr g)) ≠ sym "pg_apply_1" := fun h =>
    (hL.notAlloc g d hd).2 (sym_inj h)
  cases k with
  | zero => exact .inl ⟨none, by simp [knotCall2CEA, hne]⟩
  | succ k =>
    simp only [knotCall2CEA, hne, hne2, ite_false]
    split
    · rename_i fn hfn
      obtain ⟨hname, ⟨body, tys, rt', hbody, htys, hrt', Γ, Δ, hΓp, hcode⟩, ms, ms', hc⟩ :=
        hL.find g d fn hd hfn
      split
      · rename_i hg
        obtain ⟨hgl, -, hsrcok⟩ := hg
        have htp : tys = ps := by rw [hps] at htys; cases htys; rfl
        have hrr : rt' = rt := by rw [hrt] at hrt'; cases hrt'; rfl
        subst htp hrr
        have hret : fn.ret = rt'.mty := compileDecl_ret hrt' hc
        refine OkOrFail.check ?_ (fun r hq => ?_)
        rotate_left
        · obtain ⟨m', rs⟩ := r
          obtain ⟨-, -, rv, hrs, hrv⟩ := hq
          simp only at hrs; subst hrs
          intro x hx; simp at hx; subst hx
          rw [hret]; exact rv_conforms hT H.int hrv
        have hsok : ∀ n', callDecl Pg n' g vs = .ok w →
            SrcOK R Pg d.name n' (bindParams [] (declParams d) vs) body := fun n' h => by
          rw [hname]
          exact hsrcok g d body tys rt' n' vs w ⟨hd, ⟨b0, hb0⟩, hps, hrt⟩ rfl hbody
            (by simpa using hrl) h
        have hpm : PapMem R Pg m := papMem_of_globalsOK hgl
        have hlen : vs.length = d.params.size := by
          obtain ⟨j', hj', hl, -⟩ := callDecl_inv' hd hbody hcd; exact hl
        have hargs : args.length = d.params.size := by rw [← hrl.1]; exact hlen
        have hcall := knotCall2CEA_allocSpecN (T := T) (R := R) (Pg := Pg) (E := E) (fns := fns) hAl k
        have hcsT : ∀ g' d' ps' rt'', FSig Pg g' d' ps' rt'' → ∀ j, j < n →
            CallSpecT R Pg (knotCall2CEA T R Pg E A fns k) g' ps' rt'' j :=
          fun g' d' ps' rt'' hs j hj => hs.elim (fun hs => (ih j hj).1 k g' d' ps' rt'' hs)
            (fun hp => knotCall2CEA_prim hT H.int hL H.names H.models hp j k)
        have hcs : ∀ g' d', ObjSig Pg g' d' → ∀ j, j < n →
            CallSpec R Pg (knotCall2CEA T R Pg E A fns k) g' j :=
          fun g' d' hs j hj => callSpec_of_T hs ((ih j hj).1 k g' d' _ _ (SigT.of_obj hs))
        rcases hcode with ⟨hself, hC⟩ | ⟨hself, hC⟩
        · have hd' : Pg.decl? d.name = some d := by rw [hname]; exact hd
          have hsrc : callDecl Pg n d.name vs = .ok w := by rw [hname]; exact hcd
          exact compileDecl_loop_correctT_of_sim SIMC hT hcall hT8 hT64 hT16 hT32 hbody hC hΓp hself hd'
            htys hrt' hc hlen hargs (fun j h1 h2 h3 => hrl.2.2 j h1 h2 h3) hinv hsrc
            (hsok _ hcd) hcs hcsT (fun j hj => hap k j hj) H.arity H.clo har16 hpm k
        · obtain ⟨n', hn', -, hsrc⟩ := callDecl_inv' hd hbody hcd
          have hsok' := SrcOK.anti _ _ _ n' (hsok _ hcd) (by omega)
          exact compileDecl_cfg_correctT_of_sim SIMC hT hcall hT8 hT64 hT16 hT32 hbody hC hΓp hself htys
            hrt' hc hlen hargs (fun j h1 h2 h3 => hrl.2.2 j h1 h2 h3) hinv hsrc hsok'
            (fun g' d' hs j hj => hcs g' d' hs j (by omega))
            (fun g' d' ps' rt'' hs j hj => hcsT g' d' ps' rt'' hs j (by omega))
            (fun j hj => hap k j (by omega)) H.arity H.clo har16 hpm k
      · exact .inl ⟨none, rfl⟩
    · exact .inl ⟨none, rtCall_none (rtTy_sym (H.names.decl g d hd))⟩

/-- **A companion** (`sim_case_clo` with the allocator `A` at `pg_alloc`). -/
theorem sim_case_cloA (H : KnotHyp T R Pg fns E) {n : Nat} (hA : SimDeclAtA T R Pg fns E A n) :
    ∀ k f, CloSpecT R Pg (knotCall2CEA T R Pg E A fns k) f n := by
  obtain ⟨pa, hT⟩ := H.ptr
  intro k f m₀ arr vs w hinv hl hargs hcd
  have hdp := callDecl_decl_or_prim hcd
  have ⟨hn1, hn2⟩ := H.linked.cloNot f hdp
  suffices h : OkOrFail (knotCall2CEA T R Pg E A fns k (R.cloSym f) #[.addr (.val arr)] m₀)
      fun r => Extends m₀ r.1 ∧ HeapInv r.1 ∧ ∃ p, r.2 = #[.addr (.val p)] ∧
        RObj R r.1 w p.address.toNat by
    refine ⟨h.noUB, fun m₁ rs hr => ?_⟩
    rcases h with ⟨op, hf⟩ | ⟨a, ha, hq⟩
    · rw [hr] at hf; cases hf
    · rw [hr] at ha; cases ha; exact hq
  cases k with
  | zero => exact .inl ⟨none, by simp [knotCall2CEA, hn1]⟩
  | succ k =>
    simp only [knotCall2CEA, hn1, hn2, ite_false]
    split
    · rename_i fn hfn
      obtain ⟨d, hd, hsig, ms, ms', hc⟩ := H.linked.clo f fn hdp hfn
      split
      · have hp : Pg.arity? f = some d.params.size := by simp [IProg.arity?, hd]
        have hlen : vs.length = d.params.size := by rw [hl, H.arity f _ hp]
        have hcs : CallSpec R Pg (knotCall2CEA T R Pg E A fns k) f n :=
          callSpec_of_T hsig (hA k f d _ _ (SigT.of_obj hsig))
        refine OkOrFail.check (clo_run hT hsig hc hinv hlen hargs hcs hcd k) ?_
        rintro ⟨m', rs⟩ ⟨-, -, p, hrs, -⟩
        simp only at hrs; subst hrs
        rw [compileClo_ret hc]; exact rsConform_addr hT p
      · exact .inl ⟨none, rfl⟩
    · exact .inl ⟨none, rtCall_none (H.cloNames f hdp)⟩

/-- **The main simulation for every allocator meeting the clause**, from the code-level
simulation, by strong induction on the fuel. -/
theorem sim_knotA_of (SIMC : SimCfgStatement) (H : KnotHyp T R Pg fns E) (hAl : AllocSpecN A) :
    ∀ n, SimAtA T R Pg fns E A n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have hA := sim_case_declA_of SIMC H hAl ih
    exact ⟨hA, sim_case_cloA H hA⟩

theorem sim_knotA_of_cfg (SIMC : SimCfgStatement) : SimKnotStatementA :=
  fun _ _ _ _ _ _ H hAl => sim_knotA_of SIMC H hAl

/-- **The main simulation at VeIR's allocation** from the statement for every allocator. -/
theorem simKnot_of_A (SA : SimKnotStatementA) : SimKnotStatement := by
  intro T R Pg fns E H n
  have h := SA T R Pg fns E pgAlloc H pgAlloc_specN n
  simp only [SimAtA, SimDeclAtA, knotCall2CEA_pgAlloc] at h
  exact h

/-- **The closed statement for every allocator**, from the split code-level simulation. -/
theorem sim_knotA_proof : SimKnotStatementA := sim_knotA_of_cfg sim_cfg_split

end Middle.Contract
