import Hydropus.IO.ReturnsStub
import PureVeir.Proof.RcFrontRT.Knot

/-!
# The primitives return within a price that is a parameter

pure-veir's rules for a primitive (`RcFrontRT/Prim.lean`) have the price `RcRet.primB`, which is `2^64` for a primitive on arrays. The proofs use it only as a
number of bytes. Here they are for any price.

* `PrimSpecA A`: the specification of a primitive that takes `A vs` bytes; at `primB f` it is `PrimSpecC`. `sim_primOA`, `sim_primSA`: the rules.
* `primSpecA_of`: the specification from the run of the emitted function.
* **`primSpec_arr`**: over the ideal kernels with those on arrays, each primitive meets it at the price `arrPrimCost`.
-/

set_option autoImplicit false
set_option linter.concreteInstances false

open Lean Lean.Compiler.LCNF

namespace Hydropus.IO
open PureVeir PureVeir.Impure PureVeir.Proof PureVeir.Proof.RcMain

/-- **The price over the kernels for numbers and for arrays**: a primitive on arrays takes what its stub takes (`RcRet.Arr.arrCost`). -/
@[reducible] def arrPrimCost : PrimCost where
  b f vs := match arrCalls.find? (fun A => A.name == f) with
    | some A => RcRet.Arr.arrCost A
    | none => RcRet.primB f vs
  none {f} h vs := by
    split
    · rename_i A e
      have h1 : ∀ A ∈ arrCalls, A.name ∈ natPrimsC := by decide
      have h2 : A.name = f := by simpa using List.find?_some e
      exact absurd (h2 ▸ h1 A (List.mem_of_find?_eq_some e)) h
    · exact RcRlink.primB_none h vs

end Hydropus.IO

namespace PureVeir.Proof.RcRet.Tok

open PureVeir.Proof.RcBig (enterF)
open PureVeir.Proof.RcBig.RcMain (rvList_nums numTag tagAt_numG regs_mapM_mem)
open PureVeir.Proof.RcMain (natPrimsC primRes_num primRes_all_num primRes_shape)
open PureVeir.Proof.RcMain.Free
open PureVeir.Proof.RcLink (TOK)
open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof

attribute [local instance] rankAny

/-- The lemmas about `Held` carry an argument that they do not use. -/
local instance livePrimA : PureVeir.Proof.RcMain.Live.LiveB := ⟨False, 0⟩

section
variable {ctx : FnCtx} {T : MTy → TypeAttr} {call : CallOracle} {Φ : List MBlock → Prop} [NumM] [LiveB] [LimB]

/-- **The specification of a primitive that takes `A vs` bytes at the arguments `vs`.** -/
def PrimSpecA (A : List IVal → Nat) (R : RtCtx) (Pg : IProg) (call : CallOracle) (f : Name) (ps : List RTy) (rt : RTy) : Prop :=
  ∀ (K U G : List CEnt) (Tk D : List Nat) (m m₀ : MemoryState) (vs : List IVal) (args : List RuntimeValue)
    (w : IVal) (c : Nat), CountViewD (U.map CEnt.a) D m₀ m → HeapInv m₀ → CHeap K U m G Tk → CClosed G Tk →
    (rt = .obj → total G Tk + 1 < 2 ^ 32) → Room LimB.lim (A vs + c) m → Arena LimB.base m →
    RvListT R m₀ ps vs args →
    (∀ p : Pointer, .addr (.val p) ∈ args →
      p.address.toNat % 2 = 1 ∨ p.address.toNat ∈ Tk ++ G.flatMap CEnt.ws) →
    (∃ n, callDecl Pg n f vs = .ok w) →
    OkOrFail (call (sym (mangle (nameStr f))) args.toArray m)
      fun r => ∃ U' D' m₀' G' rv, r.2 = #[rv] ∧ CountViewD (U'.map CEnt.a) D' m₀' r.1 ∧ HeapInv m₀' ∧
        Extends m₀ m₀' ∧ Rv R m₀' rt w rv ∧ (∀ g ∈ G, g ∈ G') ∧ ResHeap K U' r.1 G' Tk (total G Tk) rt rv ∧
        Room LimB.lim c r.1 ∧ Arena LimB.base r.1

theorem primSpecA_primB {R : RtCtx} {Pg : IProg} {f : Name} {ps : List RTy} {rt : RTy} :
    PrimSpecA (primB f) R Pg call f ps rt ↔ PrimSpecC R Pg call f ps rt := Iff.rfl

variable [BorB]

/-- **The code of a builtin call under the counted heap**, at the price `A`. -/
theorem genLet_primA_spec {A : List IVal → Nat} {R : RtCtx} [NoKinds R] {Pg : IProg} {M : MemoryState} {U : List CEnt}
    {env : Compiler.Env} {ρ : IEnv} {O V : List FVarId} {W : List (FVarId × Nat)} {Tx : List Nat} {B : Bud} {f : Name}
    {args : Array (Arg .impure)} {xs : List FVarId} {vs : List IVal} {ps : List RTy} {rt : RTy}
    {w : IVal} (hprog : ctx.prog = Pg) (hargs : args.toList = xs.map Arg.fvar)
    (hxt : ListRel (fun x t => ∃ q, env.vars[x]? = some (q, t)) xs ps)
    (hxv : ListRel (fun x v => ρ.find? x = some v ∧ IVal.FirstClass v) xs vs)
    (hacc : ∀ x ∈ xs, Acc (O ++ V) env x) (hTx : ∀ a ∈ BorB.T0, a ∈ Tx)
    (hsig : PrimSig Pg f ps rt) (hspec : PrimSpecA A R Pg call f ps rt) (hB : rt = .obj → 1 ≤ B.r)
    (hA : A vs ≤ B.b)
    (hcall : ∃ n, callDecl Pg n f vs = .ok w) (n₀ : Nat) (regs₀ : Regs) (m₁ : MemoryState) :
    Triple ctx T call (genLet env (.fap f args) rt)
      (fun n r m => (n = n₀ ∧ r = regs₀ ∧ m = m₁) ∧ CntPre R M U env ρ O V W Tx B List.nil n₀ regs₀ m₁)
      (PrimMid R M env ρ O V W Tx B (A vs) rt w n₀ regs₀) := by
  have hxl : xs.length = ps.length := listRel_length hxt
  have hasz : args.size = ps.length := by
    rw [← Array.length_toList, hargs, List.length_map, hxl]
  simp only [genLet]
  refine Triple.bind_det (sigOf_runF (d := default) hprog (.inr hsig)) ?_
  have hlen' : (ps.length != args.size) = false := by simp [hasz]
  simp only [hlen', Bool.false_eq_true, ite_false, coerce_self]
  rw [hargs]
  refine Triple.conseq (Triple.bind (Triple.frame (CntPre R M U env ρ O V W Tx B List.nil n₀ regs₀ m₁)
      (argsVar_spec (n₀ := n₀) (regs₀ := regs₀) (m₁ := m₁) xs ps hxt)) fun names => ?_)
    (fun n r m h => h) (fun _ _ _ _ h => h)
  have hadd : ∀ Q : Unit → Nat → Regs → MemoryState → Prop,
      Triple ctx T call (addRef f) (Q ()) Q := fun Q => by
    unfold addRef; exact Triple.modifyMod _ Q
  refine Triple.conseq (Triple.bind (hadd _) fun _ => Triple.bind (Triple.fresh _) fun x =>
    Triple.bind (Triple.emit _ _) fun _ => Triple.pure x _) ?_ (fun _ _ _ _ h => h)
  rintro n regs m ⟨⟨rfl, rfl, rfl, hqs⟩, hnb, L, Bw, hL, hV, m₀, D, G, K, hv, hinv, hvs, hch, hcl, hbud, hBw⟩
  obtain ⟨rvs, hm, hrl⟩ := regs_mapM_varA hvs.1 hacc hxl hqs hxv
  have hrefs : ∀ p : Pointer, .addr (.val p) ∈ rvs →
      p.address.toNat % 2 = 1 ∨ p.address.toNat ∈ (L ++ Tx) ++ G.flatMap CEnt.ws := by
    intro p hp
    obtain ⟨x, hx, q, t, v, hq, hr, hfv, hfc⟩ := regs_mapM_mem hxl hqs hxv hm _ hp
    obtain ⟨s, t', rv, hs, hrv, hrel⟩ := hvs.1 x v (hacc x hx) hfv hfc
    rw [hq] at hs; cases hs
    rw [hr] at hrv; cases hrv
    cases t with
    | u k => simp [Rv] at hrel
    | obj =>
      have hget : ∀ a, VarAddr env regs x a → p.address.toNat = a := by
        rintro a ⟨q', hq', hr', hlt⟩
        rw [hq] at hq'; cases hq'
        rw [hr] at hr'; cases hr'
        exact UInt64.toNat_ofNat_of_lt hlt
      rcases hacc x hx with hxa | hxa | ⟨q', t', hq', ht'⟩
      · rcases List.mem_append.mp hxa with hxa | hxa
        · obtain ⟨a, ha, hr'⟩ := forall₂_mem hL hxa
          rw [hget a hr']
          exact .inr (List.mem_append_left _ (List.mem_append_left _ ha))
        · obtain ⟨a, ha, hr'⟩ := forall₂_mem hV hxa
          rw [hget a hr']
          exact hBw a ha
      · have hpv : VarAddr env regs x p.address.toNat := ⟨q, hq, by rw [hr]; simp, p.address.toNat_lt⟩
        exact Held.ref_or (hvs.heldY (fun b hb => List.mem_append_right _ (hTx b hb)) hxa hpv)
      · rw [hq] at hq'; cases hq'; exact absurd rfl ht'
  simp only [execOp, hm]
  refine (hspec K U G (L ++ Tx) D m m₀ vs rvs w (B.b - A vs) hv hinv hch hcl
    (fun h => by have := hB h; have := hbud.refs; omega) (hbud.room.sub (by omega)) hbud.arena hrl hrefs
    hcall).bind fun res ⟨U', D', m₀', G', rv, hr2, hv', hinv', hext, hrel, hGG, hres, hrm, har⟩ => ?_
  obtain ⟨m', rs⟩ := res
  simp only at hr2
  subst hr2
  have hvs' := hvs.ext hv (fun e he => ⟨_, hch.obj e he⟩) hnb hext
  exact OkOrFail.ok ⟨by omega, oldName_new digitFree_v, AgreeBelow.set digitFree_v (Nat.le_refl _) _,
    hnb, L, Bw, m₀', D', U', G', K, rv, _, hL, hV, hv', hinv', ⟨hvs'.1, hvs'.2.1.mono hGG, hvs'.2.2⟩, hres,
    ⟨hbud.refs, hrm, har⟩,
    fun p hp => (hBw p hp).imp id fun h => (List.mem_append.mp h).elim (List.mem_append_left _) fun h => by
      obtain ⟨g, hg, hgp⟩ := List.mem_flatMap.mp h
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨g, hGG g hg, hgp⟩),
    Regs.set_same _ _ _, hrel⟩

/-- **A builtin call with an object result**, at the price `A` (as `sim_primO_cntJ`). -/
theorem sim_primOA {A : List IVal → Nat} {R : RtCtx} [NoKinds R] {Pg : IProg} {M : MemoryState} {U : List CEnt}
    {env : Compiler.Env} {ρ : IEnv} {O V : List FVarId} {W : List (FVarId × Nat)} {Tx : List Nat} {B : Bud}
    {d : LetDecl .impure} {k : Code .impure} {f : Name} {args : Array (Arg .impure)}
    {xs : List FVarId} {vs : List IVal} {ps : List RTy} {w : IVal}
    (hprog : ctx.prog = Pg) (hloop : ctx.loop = none) (hval : d.value = .fap f args)
    (hty : rtyOf d.type = .ok .obj) (hargs : args.toList = xs.map Arg.fvar)
    (hxt : ListRel (fun x t => ∃ q, env.vars[x]? = some (q, t)) xs ps)
    (hxv : ListRel (fun x v => ρ.find? x = some v ∧ IVal.FirstClass v) xs vs)
    (hacc : ∀ x ∈ xs, Acc (O ++ V) env x) (hTx : ∀ a ∈ BorB.T0, a ∈ Tx)
    (hsig : PrimSig Pg f ps .obj) (hspec : PrimSpecA A R Pg call f ps .obj)
    (hcall : ∃ n, callDecl Pg n f vs = .ok w)
    (hyO : d.fvarId ∉ O) (hyV : d.fvarId ∉ V) (hyY : d.fvarId ∉ BorB.Y) (hyW : d.fvarId ∉ W.map Prod.fst)
    (hB : (⟨1, A vs⟩ : Bud) ≤ B)
    {Q : RuntimeValue → MemoryState → Prop}
    (ihk : ∀ r, CTripleJ ctx T call Φ (genCode { env with vars := env.vars.insert d.fvarId (r, .obj) } k)
      (CntPreE R M { env with vars := env.vars.insert d.fvarId (r, .obj) } ((d.fvarId, w) :: ρ)
        (d.fvarId :: O) V W Tx (B - (⟨1, A vs⟩ : Bud))) Q) :
    CTripleJ ctx T call Φ (genCode env (.let d k)) (CntPre R M U env ρ O V W Tx B) Q := by
  have hyO' : ∀ z ∈ O, z ≠ d.fvarId := fun z hz h => hyO (h ▸ hz)
  have hyV' : ∀ z ∈ V, z ≠ d.fvarId := fun z hz h => hyV (h ▸ hz)
  rw [genCode]
  refine CTripleJ.bind_read ?_
  dsimp only
  split
  · rename_i f' args' hfa x' loop heq
    simp only [Prod.mk.injEq] at heq
    rw [hloop] at heq; exact absurd heq.2.2 (by simp)
  · simp only [rty, hty, pure_bind]
    refine CTripleJ.of_forall (ι := Nat × Regs × MemoryState)
      (Pi := fun i bs n r m => n = i.1 ∧ r = i.2.1 ∧ m = i.2.2 ∧ CntPre R M U env ρ O V W Tx B bs n r m)
      (Q := fun _ => Q) (fun i => ?_)
      (fun bs n r m h => ⟨(n, r, m), ⟨rfl, rfl, rfl, h⟩, fun _ _ h => h⟩)
    obtain ⟨n₀, regs₀, m₁⟩ := i
    refine CTripleJ.bind (Q' := fun _ => PrimMid R M env ρ O V W Tx B (A vs) .obj w n₀ regs₀) (fun bs => ?_)
      fun r => ?_
    · rw [hval]
      exact Triple.conseq (genLet_primA_spec (M := M) (U := U) (O := O) (V := V) (W := W) (Tx := Tx) (B := B)
        hprog hargs hxt hxv hacc hTx hsig hspec (fun _ => hB.1) hB.2 hcall n₀ regs₀ m₁)
        (fun n r m ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h2, h3⟩, by subst h1 h2 h3; exact h4⟩) (fun _ _ _ _ h => h)
    · rw [hval]
      refine CTripleJ.conseq (ihk r) ?_ (fun _ _ h => h)
      rintro bs n regs m ⟨hle, hold, hag, hnb, L, Bw, m₀', D, U', G, K, rv, B₀, hO, hV, hv, hinv, hvs,
        ⟨p, hbl, rfl, hch, hcl, htot⟩, hbud, hBw, hr, hrel⟩
      refine ⟨U', namesBelow_let hnb hle hold, p :: L, Bw,
        .cons ⟨r, by simp, hr, hbl⟩ (listRel_imp_mem hO fun z hz q h => h.let (hyO' z hz) hnb hag),
        listRel_imp_mem hV fun z hz q h => h.let (hyV' z hz) hnb hag, m₀', D, G, K, hv, hinv,
        hvs.let hv (fun e he => ⟨_, hch.obj e he⟩) hnb (Extends.refl _) hag hr hrel hyY hyW (fun _ h => h),
        hch, hcl, ⟨?_, hbud.2.1, hbud.2.2⟩, ?_⟩
      · have h1 := hbud.1
        have h2 : 1 ≤ B.r := hB.1
        change total G (p :: (L ++ Tx)) + (B.r - 1) < 2 ^ 32
        rw [htot]; omega
      · intro q hq
        rcases hBw q hq with h1 | h1
        · exact .inl h1
        · rcases List.mem_append.mp h1 with h2 | h2
          · exact .inr (List.mem_append_left _ (List.mem_cons_of_mem _ h2))
          · exact .inr (List.mem_append_right _ h2)

/-- **A builtin call with a scalar result**, at the price `A` (as `sim_primS_cntJ`). -/
theorem sim_primSA {A : List IVal → Nat} {R : RtCtx} [NoKinds R] {Pg : IProg} {M : MemoryState} {U : List CEnt}
    {env : Compiler.Env} {ρ : IEnv} {O V : List FVarId} {W : List (FVarId × Nat)} {Tx : List Nat} {B : Bud} {wd : Nat}
    {d : LetDecl .impure} {k : Code .impure} {f : Name} {args : Array (Arg .impure)}
    {xs : List FVarId} {vs : List IVal} {ps : List RTy} {w : IVal}
    (hprog : ctx.prog = Pg) (hloop : ctx.loop = none) (hval : d.value = .fap f args)
    (hty : rtyOf d.type = .ok (.u wd)) (hargs : args.toList = xs.map Arg.fvar)
    (hxt : ListRel (fun x t => ∃ q, env.vars[x]? = some (q, t)) xs ps)
    (hxv : ListRel (fun x v => ρ.find? x = some v ∧ IVal.FirstClass v) xs vs)
    (hacc : ∀ x ∈ xs, Acc (O ++ V) env x) (hTx : ∀ a ∈ BorB.T0, a ∈ Tx)
    (hsig : PrimSig Pg f ps (.u wd)) (hspec : PrimSpecA A R Pg call f ps (.u wd))
    (hcall : ∃ n, callDecl Pg n f vs = .ok w)
    (hyO : d.fvarId ∉ O) (hyV : d.fvarId ∉ V) (hyY : d.fvarId ∉ BorB.Y) (hyW : d.fvarId ∉ W.map Prod.fst)
    (hB : A vs ≤ B.b)
    {Q : RuntimeValue → MemoryState → Prop}
    (ihk : ∀ r, CTripleJ ctx T call Φ (genCode { env with vars := env.vars.insert d.fvarId (r, .u wd) } k)
      (CntPreE R M { env with vars := env.vars.insert d.fvarId (r, .u wd) } ((d.fvarId, w) :: ρ)
        O V W Tx (B - (⟨0, A vs⟩ : Bud))) Q) :
    CTripleJ ctx T call Φ (genCode env (.let d k)) (CntPre R M U env ρ O V W Tx B) Q := by
  have hyO' : ∀ z ∈ O, z ≠ d.fvarId := fun z hz h => hyO (h ▸ hz)
  have hyV' : ∀ z ∈ V, z ≠ d.fvarId := fun z hz h => hyV (h ▸ hz)
  rw [genCode]
  refine CTripleJ.bind_read ?_
  dsimp only
  split
  · rename_i f' args' hfa x' loop heq
    simp only [Prod.mk.injEq] at heq
    rw [hloop] at heq; exact absurd heq.2.2 (by simp)
  · simp only [rty, hty, pure_bind]
    refine CTripleJ.of_forall (ι := Nat × Regs × MemoryState)
      (Pi := fun i bs n r m => n = i.1 ∧ r = i.2.1 ∧ m = i.2.2 ∧ CntPre R M U env ρ O V W Tx B bs n r m)
      (Q := fun _ => Q) (fun i => ?_)
      (fun bs n r m h => ⟨(n, r, m), ⟨rfl, rfl, rfl, h⟩, fun _ _ h => h⟩)
    obtain ⟨n₀, regs₀, m₁⟩ := i
    refine CTripleJ.bind (Q' := fun _ => PrimMid R M env ρ O V W Tx B (A vs) (.u wd) w n₀ regs₀) (fun bs => ?_)
      fun r => ?_
    · rw [hval]
      exact Triple.conseq (genLet_primA_spec (M := M) (U := U) (O := O) (V := V) (W := W) (Tx := Tx) (B := B)
        hprog hargs hxt hxv hacc hTx hsig hspec (fun h => by cases h) hB hcall n₀ regs₀ m₁)
        (fun n r m ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h2, h3⟩, by subst h1 h2 h3; exact h4⟩) (fun _ _ _ _ h => h)
    · rw [hval]
      refine CTripleJ.conseq (ihk r) ?_ (fun _ _ h => h)
      rintro bs n regs m ⟨hle, hold, hag, hnb, L, Bw, m₀', D, U', G, K, rv, B₀, hO, hV, hv, hinv, hvs,
        ⟨hch, hcl, htot⟩, hbud, hBw, hr, hrel⟩
      exact ⟨U', namesBelow_let hnb hle hold, L, Bw,
        listRel_imp_mem hO fun z hz q h => h.let (hyO' z hz) hnb hag,
        listRel_imp_mem hV fun z hz q h => h.let (hyV' z hz) hnb hag, m₀', D, G, K, hv, hinv,
        (hvs.let hv (fun e he => ⟨_, hch.obj e he⟩) hnb (Extends.refl _) hag hr hrel hyY hyW
          (fun _ h => h)).dropO, hch, hcl, ⟨by rw [htot]; exact hbud.1, hbud.2.1, hbud.2.2⟩, hBw⟩
end

/-! ## The specification from the run of the emitted function -/

section
variable [NumM] [LiveB] [LimB]

/-- **A primitive whose emitted function returns within `A` bytes meets `PrimSpecA A`** (as `primSpecC_of`). -/
theorem primSpecA_of {A : List IVal → Nat} {R : RtCtx} (hR : R.nat = cntRep) {T : MTy → TypeAttr} (hT : TOK T) {call : CallOracle}
    {Pg : IProg} {f : Name} (hf : f ∈ natPrimsC) (hp : Pg.prim? f = impurePrims false f) {ps : List RTy} {rt : RTy} {fn : MFunc}
    (hfn : Passes T (ps.map RTy.mty) rt.mty (runFuncCFG T call 0 fn) (call (sym (mangle (nameStr f)))))
    (hspec : ∀ (c : Nat) (m : MemoryState) (vs : List IVal) (args : List RuntimeValue) (w : IVal), HeapInv m → NLA m →
      Room LimB.lim (A vs + c) m → RvListT R m ps vs args → (∀ p : Pointer, .addr (.val p) ∈ args → rt = .obj → NumArg True m p) →
      primRes f vs = some w → OkOrFail (runFuncCFG T call 0 fn args.toArray m) (BuiltinPost R rt w args.toArray c m))
    (hs : PrimSig Pg f ps rt) : PrimSpecA A R Pg call f ps rt := by
  intro K U G Tk D m m₀ vs args w c hv hinv hch hcl hbd hrm har hrl href hcall
  obtain ⟨k, hcall⟩ := hcall
  have hres := callDecl_prim hs.1 hp hcall
  have hty := PureVeir.Proof.Word.argsTy_of_rv (primRes_all_num hf hres) hrl
  obtain ⟨ns, rfl⟩ := primRes_shape hf hres
  obtain ⟨hnum', hmv⟩ := rvList_nums hrl
  rw [hR] at hnum' hmv
  have hG : ∀ x : Nat, (x % 2 = 1 ∨ x ∈ Tk ++ G.flatMap CEnt.ws) → x % 2 = 1 ∨ x ∈ G.map CEnt.a :=
    fun x hx => hx.elim .inl (hcl x)
  have hrl' := hmv m fun p a hp h => hch.toCHeapX.natObj hv (hG _ (href p hp)) h
  have hrun := hspec c m _ _ w (hv.heapInv hinv) har.nla hrm hrl' (fun x hx hrt => by
    obtain ⟨a, ha⟩ := hnum' x hx
    exact (hch.toCHeapX.numArg hcl hv hbd (href x hx) ha).imp fun _ => hrt) hres
  have hconf : ∀ r, BuiltinPost R rt w args.toArray c m r →
      Res1 T rt.mty r.2 := by
    rintro r ⟨m', -, -, rv, h1, h2⟩
    refine ⟨rv, h1, ?_⟩
    obtain ⟨n, rfl⟩ := primRes_num hf hres
    cases rt with
    | obj => match rv, h2 with
      | .addr p, _ => exact tokP hT _
    | u wd => match rv, h2 with
      | .int bw (.val x), h2 => obtain ⟨rfl, -⟩ := h2; exact tokI hT _ _
  refine (hfn args.toArray m _ (confL_args hT _ args hty) hconf hrun).mono ?_
  rintro r ⟨m', hr1, ⟨hcm, hrm', hnf⟩, rv, hr2, hrv⟩
  have hroom : Room LimB.lim c r.1 := by rw [hr1]; exact hrm'.popFrame _
  have harena : Arena LimB.base r.1 := by rw [hr1]; exact har.call hnf
  have hchE : CHeap K U (enterF m) G Tk := hch.frame (F := []) (DFrame.depth [] m _).base (by simp) (by simp)
  have hvE : CountViewD (U.map CEnt.a) D m₀ (enterF m) := hv.depth _
  have hpop : ∀ {U' G' : List CEnt} {T' : List Nat}, CHeap K U' m' G' T' → CHeap K U' r.1 G' T' := fun h => by
    rw [hr1]; exact h.frame (F := []) (DFrame.popFrame [] m' _).base (by simp) (by simp)
  obtain ⟨n, rfl⟩ := primRes_num hf hres
  cases rt with
  | obj =>
    match rv, hrv with
    | .addr (.val x), hrv =>
      have hrv' : NatObj cntRep m' x.address.toNat n := by
        rw [← hR]; simpa only [Rv, RObj] using hrv
      obtain ⟨U', D', m₀', G', hv', hinv₀', hext, hch', hcl', htot, hGG, hn'⟩ :=
        hchE.rtResult hcl hvE hinv hcm hr2 hrv' fun y hy => by
          have hy' : .addr (.val y) ∈ args := by simpa using hy
          exact ⟨href y hy', hnum' y hy'⟩
      refine ⟨U', D', m₀'.popFrame m.depth, G', _, hr2, by rw [hr1]; exact hv'.popFrame _,
        heapInv_popFrame hinv₀' _, hext.trans (extends_popFrame _ _), ?_, hGG,
        ⟨x.address.toNat, x.address.toNat_lt, by simp, hpop hch', hcl', htot⟩, hroom, harena⟩
      simp only [Rv, RObj]
      rw [hR]
      exact hn'.mono (extends_popFrame _ _)
  | u wd =>
    match rv, hrv with
    | .int bw (.val z), hrv =>
      obtain ⟨hinv', hq | ⟨y, hy, -⟩ | ⟨y, e, hy, -⟩⟩ := hcm
      · obtain ⟨hq, -⟩ := hq
        obtain ⟨m₀', D', hv', hinv₀', hext⟩ :=
          hvE.grow hinv hinv' (hchE.toCHeapX.ulim (hvE.heapInv hinv)) hq.grow
        exact ⟨U, D', m₀'.popFrame m.depth, G, _, hr2, by rw [hr1]; exact hv'.popFrame _,
          heapInv_popFrame hinv₀' _, hext.trans (extends_popFrame _ _), hrv, fun _ h => h,
          ⟨hpop (hchE.quiet hq), hcl, rfl⟩, hroom, harena⟩
      · rw [hr2] at hy; simp at hy
      · rw [hr2] at hy; simp at hy

omit [LiveB] in
/-- **The emitted function of a primitive on arrays returns** within `bd` bytes, if its stub does (as `linked_run`). -/
theorem arr_run (T : MTy → TypeAttr) {R : RtCtx} {call : CallOracle} {A : ArrCall} (hA : A ∈ arrCalls) {bd : Nat}
    (hC : CFnN R.nat (call (sym A.sym)) A.args.length (fun _ => bd) A.natF) (k c : Nat) (m : MemoryState) (vs : List IVal)
    (args : List RuntimeValue) (w : IVal) (hinv : HeapInv m) (hnla : NLA m) (hrm : Room LimB.lim (bd + c) m)
    (hrl : RvListT R m (linkedPs A.entry) vs args) (hna : ∀ p : Pointer, .addr (.val p) ∈ args → RTy.obj = .obj → NumArg True m p)
    (hres : primRes A.name vs = some w) :
    OkOrFail (runFuncCFG T call k (linkedFn A.entry) args.toArray m) (BuiltinPost R .obj w args.toArray c m) := by
  obtain ⟨ns, hl0, rfl, rfl⟩ := primRes_call (arrCalls_mem A hA) hres
  obtain ⟨xs, rfl, rfl, hx⟩ := rvList_link hrl
  have hl : xs.length = A.args.length := by simpa [ArrCall.entry] using hl0
  have hm : ∀ x ∈ xs, RuntimeValue.addr (.val x.1) ∈ linkArgs xs := fun x h =>
    mem_linkArgs.mpr (List.mem_map_of_mem h)
  exact call_run (run_linked T call 0 A.entry m xs hl) (fun p hp => by simpa using mem_linkArgs.mpr hp)
    (rvNum (hC c _ xs (heapInv_depth hinv _) hnla.depth_succ hrm.enter hl
      (fun x h => (hx x h).mono (extends_depth m _)) fun x h =>
        (hna _ (hm x (List.mem_of_mem_head? h)) rfl).enter)) k
end

/-! ## Over the ideal kernels -/

section
open PureVeir.Proof.RcMain (fueled)
open Hydropus.IO (limIA limIA_cnt arrPrimCost)

attribute [local instance] PureVeir.Proof.Mpn.Cnt.cntStart cntMode

variable [LiveB] [Lm : LimB]

/-- **Each primitive meets its specification at the price `arrPrimCost`**, over the ideal kernels with those on arrays. -/
theorem primSpec_arr {R : RtCtx} (hR : R.nat = cntRep) {T : MTy → TypeAttr} (hT : TOK T) {B : Nat} (hB : Lm.lim ≤ B) {t : List (ByteArray × MFunc)}
    (hf0 : ∀ s ∈ "pg_free_big" :: cntNames, ∀ n, (fueled n t).find? (fun q => q.1 == sym s) = none)
    (hf1 : ∀ A ∈ arrCalls, ∀ n, (fueled n t).find? (fun q => q.1 == sym A.sym) = none) {Pg : IProg} {f : Name}
    (hf : f ∈ natPrimsC) (hp : Pg.prim? f = impurePrims false f) {ps : List RTy} {rt : RTy}
    (hfn : ∀ fn, primLit f = some fn →
      Passes T (ps.map RTy.mty) rt.mty (runFuncCFG T (limIA T B t) 0 fn) (limIA T B t (sym (mangle (nameStr f)))))
    (hs : PrimSig Pg f ps rt) : PrimSpecA (arrPrimCost.b f) R Pg (limIA T B t) f ps rt := by
  have hb : ∀ vs, arrPrimCost.b f vs = match arrCalls.find? (fun A => A.name == f) with
    | some A => Arr.arrCost A
    | none => primB f vs := fun _ => rfl
  cases e : arrCalls.find? (fun A => A.name == f) with
  | none =>
    have h1 : arrPrimCost.b f = primB f := by funext vs; rw [hb, e]
    rw [h1]
    exact primSpecC_of hR hT (limIA_cnt hT hB hf0) hf hp hfn hs
  | some A =>
    have h1 : arrPrimCost.b f = fun _ => Arr.arrCost A := by funext vs; rw [hb, e]
    have hA : A ∈ arrCalls := List.mem_of_find?_eq_some e
    obtain rfl : A.name = f := by simpa using List.find?_some e
    rw [h1]
    have h2 := hs.2.2
    rw [show builtinSig A.name = _ from builtinSig_call A.entry (arrCalls_mem A hA)] at h2
    cases h2
    have h3 : primLit A.name = some (linkedFn A.entry) := (show ∀ A ∈ arrCalls, primLit A.name = some (linkedFn A.entry) by
      intro A hA
      simp only [arrCalls, List.mem_singleton] at hA
      subst hA
      rfl) A hA
    refine primSpecA_of hR hT hf hp (hfn _ h3) (fun c m vs args w h4 h5 h6 h7 h8 h9 => ?_) hs
    refine arr_run T hA (bd := Arr.arrCost A) ?_ 0 c m vs args w h4 h5 h6 h7 h8 h9
    rw [hR]
    intro c m xs g1 g2 g3 g4 g5 _
    exact (Arr.limIA_stub hT hB hA (hf1 A hA) c m xs g1 g2 g3 g4 g5).mono fun _ => retN_after
end

end PureVeir.Proof.RcRet.Tok
