import NaturalModel.Er.Gen.MachSnd
import NaturalModel.Er.Gen.WalkFix

/-!
# The accepted constants of a decoded program are tied to their kernel values

The theorems of `WalkFix.lean` and `WalkProg.lean` on `checkAt` for `checkAtM`: the model is the one over the operations on unary
numerals (`ρU`), and the walk has the arm for the successor (`walkY`). The operations are constants without a body.
-/

set_option autoImplicit false

namespace NaturalModel.E4.Gen.Mach

open Lean Erasure EraseProof
open Metalean (EnvWF Defeq TypeEq SubstWF Env Sigs Ctx Head IndSig ConstKind Subst)
open EraseProof.Test.NVL (nSig nBlock mN)
open NaturalModel.SetModel.Real (RParams)
open NaturalModel.Struct3 NaturalModel.E4 NaturalModel.E4.Gen
open NaturalModel.Struct3.SK.GP (lams)
open NaturalModel.Struct3.Anon (an mapLenvA)

variable {ζ : Sigs} {E : Env ζ} {P : List ConstantInfo} {B : Binds ζ} {T : Prop} {LU L : GlobalDeclarations}

/-! ## The premises of the arm for the successor -/

/-- What the program has to satisfy for the arm for the successor: `Nat` as the kernel has it, declared as the decoding writes
it, and, if `Nat.add` is kept, `a + 1 ≡ Nat.succ a`. -/
structure SuccP (E : Env ζ) (P : List ConstantInfo) (B : Binds ζ) (decls : List ConstantInfo) (lenv : GlobalDeclarations)
    (S : List At) : Prop where
  ex : ∃ (ηN : Head ζ (.inductive nSig)) (o₀ o₁ : List Nat) (iv : InductiveVal), B ``Nat = some (.ind ηN 0) ∧
    (E.get ηN).block = nBlock ∧ B ``Nat.zero = some (.ctor ηN 0 0 o₀) ∧ B ``Nat.succ = some (.ctor ηN 0 1 o₁) ∧
    findDecl P ``Nat = some (.inductInfo iv) ∧ WCtx.iid iv = natIndP ∧
    (WCtx.mk decls lenv S .nil .nil none).declB iv true = true ∧
    ((``Nat.add, .nil) ∈ S → ∃ (kind : ConstKind) (η : Head ζ (.const kind 0)), B ``Nat.add = some (.const η) ∧ AddFact E ηN η)

/-- The premises of the arm for a constant that is younger than `Nat.add`. -/
theorem SuccP.below {decls : List ConstantInfo} {lenv : GlobalDeclarations} {S : List At} (h : SuccP E P B decls lenv S)
    {N : Names ζ} {kind : ConstKind} {nl : Nat} {η : Head ζ (.const kind nl)} (ho : OlderB B η ``Nat.add) {lps : List Name}
    {p : List Bool} {sf : Option SelfW} :
    SuccOK E P B ((declAllow (mapLenvA lenv) N (KeptBy B S)).below η) ⟨decls, lenv, S, lps, p, sf⟩ := by
  obtain ⟨ηN, o₀, o₁, iv, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h.ex
  refine ⟨ηN, o₀, o₁, iv, h1, h2, h3, h4, h5, h6, h7, fun hm => ?_⟩
  obtain ⟨k, θ, hB, hF⟩ := h8 hm
  exact ⟨k, θ, hB, ⟨⟨_, hB, by simpa using hm⟩, ho.2 _ hB⟩, hF⟩

/-- The premises of the arm for the main term. -/
theorem SuccP.main {decls : List ConstantInfo} {lenv : GlobalDeclarations} {S : List At} (h : SuccP E P B decls lenv S)
    {N : Names ζ} {lps : List Name} {p : List Bool} {sf : Option SelfW} :
    SuccOK E P B (declAllow (mapLenvA lenv) N (KeptBy B S)) ⟨decls, lenv, S, lps, p, sf⟩ := by
  obtain ⟨ηN, o₀, o₁, iv, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h.ex
  refine ⟨ηN, o₀, o₁, iv, h1, h2, h3, h4, h5, h6, h7, fun hm => ?_⟩
  obtain ⟨k, θ, hB, hF⟩ := h8 hm
  exact ⟨k, θ, hB, ⟨_, hB, by simpa using hm⟩, hF⟩

/-! ## The system -/

/-- The system of a decoded program. -/
noncomputable abbrev sysU (EU : EnvUR T LU L) (E : Env ζ) (B : Binds ζ) (N : Names ζ) (S : List At) : Sys ζ (Lab ζ) :=
  genSys E (ρU (mapLenvA LU) (strictGood_RU EU.mapA)) N (declAllow (mapLenvA LU) N (KeptBy B S))

/-- **The constant `a.1` is a definition, and its declared body is tied to its kernel value** at the pattern `a.2`. -/
def BodyTiedU (EU : EnvUR T LU L) (E : Env ζ) (B : Binds ζ) (N : Names ζ) (S : List At) (a : At) : Prop :=
  ∃ (nl : Nat) (η : Head ζ (.const .def nl)) (b : LBTerm), B a.1 = some (.const η) ∧
    bodyOf? LU (toKername a.1) = some b ∧ ∀ us : Fin nl → Metalean.Level 0, a.2 = List.ofFn (zpat us) →
      ErG E ((sysU EU E B N S).below η) Cx.nil ((E.get η).defValue{us}) (an b)

/-- `erG_of_walk` for `walkY`. -/
theorem erG_of_walkY {N : Names ζ} {A : AllowG ζ} {ρ : RParams} {w : WCtx} {us : Fin w.lps.length → Metalean.Level 0}
    {Old : Name → Prop} (W : WEnv E P B none N A w us Old) (hL : LEnvOK ρ w.lenv) {y : Bool}
    (hS : y = true → SuccOK E P B A w) {fuel : Nat} {e : Lean.Expr}
    {t : Metalean.Expr ζ w.lps.length 0} {tb : LBTerm} (ho : ConstsIn Old e) (he : TrM E B w.lps .nil .nil e t)
    (ht : ∃ T, E[.nil] ⊢ t : T) (hw : walkY y w fuel .nil .nil 0 e tb = true) :
    ErG E (genSys E ρ N A) Cx.nil (t{us}) (an tb) := by
  have h := walkY_snd W hL hS fuel (node_nil us) ho he ht hw
  have e : tm us Subst.id t = t{us} := Metalean.Expr.subst_id _
  rw [e] at h
  obtain ⟨T, ht⟩ := ht
  exact h.all cvIn_gen ⟨_, ht.instLevel us⟩ (Metalean.Expr.subst_id _)

/-! ## Definitions that are not recursive -/

/-- **A body that `checkValAtM` accepts is tied to the kernel value.** -/
theorem tiedM_of_val (EU : EnvUR T LU L) (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hQ : EqOK E B) {N : Names ζ}
    (hN : NamesOfG P B N) {decls : List ConstantInfo} (hsub : SubEnv decls P) {S : List At} (hS : SuccP E P B decls LU S)
    {a : At} {y : Bool} (hy : y = true → ∀ {nl : Nat} (η : Head ζ (.const .def nl)), B a.1 = some (.const η) →
      OlderB B η ``Nat.add) (h : checkValAtM walkY y decls LU S a = true) : BodyTiedU EU E B N S a := by
  unfold checkValAtM at h
  split at h
  · rename_i d b hd hb
    have hdP := OracleWhnf.findConst_sub hsub hd
    obtain ⟨η, hB, htr⟩ := henv.lookup_def hdP
    have hold := value_old henv hdP hB
    rw [Bool.and_eq_true] at h
    refine ⟨_, η, b, hB, hb, fun us hp => erG_of_walkY (w := ⟨decls, LU, S, d.levelParams, a.2, none⟩)
      (Old := OlderB B η) (N := N) (A := (declAllow (mapLenvA LU) N (KeptBy B S)).below η) (us := us)
      ⟨henv, hE, hsub, hN, fun i => ?_, fun hB' ho _ hS' => ⟨⟨_, hB', hS'⟩, ho.2 _ hB'⟩, declaredBlock_mapA,
        declaredBlock_mapA, trivial, nofun, fun ho _ hd => older_value henv ho (OracleWhnf.findConst_sub hsub hd), hQ⟩
      (lenvOK_U EU) (fun h => hS.below (hy h η hB)) hold htr ⟨_, (hE.entryWF η).value⟩ h.2⟩
    simp [hp, List.getD_eq_getElem?_getD]
  · cases h

/-! ## Recursive definitions -/

/-- **What the check of the member `m` says**, with the walk through its body. -/
structure MemStM (y : Bool) (E : Env ζ) (B : Binds ζ) (w : WCtx) (Old : Name → Prop) (Ns : Nat) (m : SelfM) (ra : Nat)
    (tb₀ : LBTerm) {ι : IndSig} (ηi : Head ζ (.inductive ι)) (lsi : Fin ι.nlevels → Metalean.Level w.lps.length)
    (x : MemD ζ w.lps.length ι) : Prop where
  head : B m.f = some (.const x.η)
  k : x.K = m.k
  j : x.j.val = m.j
  ra : ra < x.K
  ctx : E[x.Θ] ⊢ ok
  type : E[.nil] ⊢ .const x.η .param : x.Θ.pi x.T
  arg : E[x.Θ] ⊢ .var (Fin.natAdd 0 x.j) : .ind ηi x.s lsi x.ps x.ix
  eqn : ∀ us : Fin w.lps.length → Metalean.Level 0,
    CvG E (x.Θ{us}) List.nil ((Metalean.Expr.const x.η us).applyBound x.K) (x.b{us})
  walk : ∃ (Δ : MLCtx ζ w.lps.length (0 + x.K)) (ls : List Local) (lhs rhs : Lean.Expr) (a' : Metalean.Expr ζ w.lps.length (0 + x.K))
    (tb : LBTerm), LocalsOK E B w.lps x.Θ Δ ls ∧ (∀ i, Δ.findB i = none) ∧ (∀ j, x.K ≤ j → Δ.findF (fv j) = none) ∧
      (∀ a : Fin x.K, Δ.findF (fv a.val) = some (.var (Fin.natAdd 0 a))) ∧
      TrM E B w.lps x.Θ Δ lhs a' ∧ (∃ U, E[x.Θ] ⊢ a' : U) ∧ w.isData ls lhs = true ∧
      (∀ us : Fin w.lps.length → Metalean.Level 0, a'{us} = (Metalean.Expr.const x.η us).applyBound x.K) ∧
      TrM E B w.lps x.Θ Δ rhs x.b ∧ (∃ U, E[x.Θ] ⊢ x.b : U) ∧ ConstsIn Old rhs ∧ stripLams m.k tb₀ = some tb ∧
      walkY y w travFuel ls (selfScope Ns m) m.k rhs tb = true

/-- **The check of a member.** -/
theorem memM_static (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hQ : EqOK E B) {w : WCtx} (hsub : SubEnv w.decls P) {y : Bool}
    {v₀ : Lean.Expr} {nl₀ : Nat} {η₀ : Head ζ (.const .def nl₀)} (hv₀ : ConstsIn (OlderB B η₀) v₀) {all : List Name}
    {vs₀ : List Level} {sw : SelfW} {m : SelfM} {ra : Nat} {tb₀ : LBTerm}
    (h : checkMemM walkY y w v₀ all vs₀ sw m ra tb₀ = true) :
    ∃ (ι : IndSig) (ηi : Head ζ (.inductive ι)) (lsi : Fin ι.nlevels → Metalean.Level w.lps.length)
      (x : MemD ζ w.lps.length ι), BlkAt P B w.lps all vs₀ ηi lsi ∧
        MemStM y E B w (OldR w sw B η₀) sw.length m ra tb₀ ηi lsi x := by
  unfold checkMemM at h
  split at h
  case h_2 => cases h
  rename_i d th hd hth
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hlpd, hlph⟩, hra⟩, hj⟩, hpis⟩, h⟩ := h
  split at h
  case h_2 => cases h
  rename_i ls t tb ho hst
  split at h
  case h_2 => cases h
  rename_i rhs heqn
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨hdat, harg⟩, hold⟩, hw⟩ := h
  have hdP := OracleWhnf.findConst_sub hsub hd
  have hnd : w.lps.Nodup := hlpd ▸ henv.levelParams_nodup (findDecl_eq_some hdP).1
  -- the constant and its type
  obtain ⟨η, hB, hls, T₁, hT₁, hfT⟩ : ∃ η : Head ζ (.const .def w.lps.length), B m.f = some (.const η) ∧
      TrLevels w.lps (w.lps.map .param) w.lps.length = some .param ∧
      ∃ T₁, TrM E B w.lps .nil .nil d.type T₁ ∧ E[.nil] ⊢ .const η .param : T₁ := by
    rw [← hlpd]
    obtain ⟨η, hB, -⟩ := henv.lookup_def hdP
    refine ⟨η, hB, ?_⟩
    obtain ⟨b, hb, T₁, f₀, hT₁, hf₀, hfT⟩ := henv.lookup hE hdP
    rw [hB] at hb
    cases hb
    obtain ⟨l₀, rfl, hl₀⟩ := SrcDefeq.trM_const_inv' hB (show TrM E B d.levelParams .nil .nil (.const m.f _) f₀ from by
      rw [← (findDecl_eq_some hdP).2]; exact hf₀)
    obtain ⟨hk, hlp⟩ := SrcDefeq.trLevels_params_nodup (hlpd ▸ hnd) hl₀
    obtain rfl : l₀ = .param := funext fun i => by rw [hlp i]; rfl
    exact ⟨hl₀, T₁, hT₁, hfT⟩
  obtain ⟨H, t₀, hH, hpr⟩ : ∃ H t₀ : Metalean.Expr ζ w.lps.length 0, TrM E B w.lps .nil .nil th.type H ∧
      E[.nil] ⊢ t₀ : H := by
    rw [← hlph]
    obtain ⟨_, -, H, t₀, hH, -, hpr⟩ := henv.lookup hE (OracleWhnf.findConst_sub hsub hth)
    exact ⟨H, t₀, hH, hpr⟩
  -- the telescope
  obtain ⟨Θ, Δ, S', T, hfp, hok, hloc, hnb, hfr, hvar, hS, hap, hat, hdom⟩ := rec_static hE hT₁ hfT hH hpr hpis ho
  have ha' := selfApp_snd (E := E) (Θ := Θ) hB hls hvar
  generalize hae : (Metalean.Expr.const η .param).applyBound m.k = a' at ha' hat
  rw [← vapp_applyBound] at hae
  obtain ⟨b', hb', hbt, hcv⟩ := eqnAt_snd hE hQ hnd hB m.n (j := 0) (by omega) (by omega) hok
    (fun a ha => ⟨Fin.natAdd 0 ⟨a, ha⟩, by simp, hvar ⟨a, ha⟩⟩) (fun _ h => absurd h (Nat.not_lt_zero _)) heqn hS hap hdom
    (hae ▸ hat)
  rw [hae] at hcv
  obtain ⟨ι, ηi, s, lsi, ps, ix, hblk, hargt⟩ := recArg_snd henv hE hsub hok hloc hnb (hvar ⟨m.j, hj⟩) harg
  have hlam : ∀ us : Fin w.lps.length → Metalean.Level 0, a'{us} = (Metalean.Expr.const η us).applyBound m.k := by
    intro us
    rw [← hae, vapp_applyBound, Metalean.Expr.applyBound_eq_apps, Metalean.Expr.applyBound_eq_apps, ← appList_ofFn,
      ← appList_ofFn, ML.Expr.instL_appList, Metalean.Expr.wkN_eq_subst, Metalean.Expr.wkN_eq_subst]
    refine congrArg _ ?_
    show List.map _ (List.ofFn _) = _
    rw [List.map_ofFn]
    rfl
  refine ⟨ι, ηi, lsi, ⟨m.k, η, Θ, T, s, ps, ix, ⟨m.j, hj⟩, b'⟩, hblk, hB, rfl, rfl, hra, hok, hfp, hargt, fun us => ?_,
    Δ, ls, selfApp m.f w.lps m.k, rhs, a', tb, hloc, hnb, hfr, hvar, ha', ⟨_, hat⟩, hdat, hlam, hb', ⟨_, hbt⟩, ?_, hst, hw⟩
  · dsimp only
    rw [← hlam us]
    exact hcv us
  · refine constsB_snd (fun c hc => ?_) hold
    simp only [Bool.or_eq_true, List.contains_iff_mem] at hc
    rcases hc with ((hc | hc) | hc) | hc
    · refine .inl (.inl ?_)
      by_contra hne
      have : sw.mem? c = none := mem?_none.2 fun m hm he => hne ⟨m, hm, he⟩
      rw [this] at hc; cases hc
    · exact .inl (.inr (notConst_snd henv hsub hc))
    · exact .inr (skipB_snd hc)
    · exact .inl <| .inr (olderThan_snd henv hsub _ _ _ (constsOf_snd hv₀ (by simp)) (by simp) c hc)

/-- **A fixpoint whose bodies are erasures of the right sides of the unfolding equations is tied to the kernel values.** -/
theorem recM_core (EU : EnvUR T LU L) (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hQ : EqOK E B) {N : Names ζ}
    (hN : NamesOfG P B N) {w : WCtx} (hnd : w.lps.Nodup) (hsub : SubEnv w.decls P) (hlu : w.lenv = LU) {sw : SelfW}
    (hsw : w.self = some sw) {us : Fin w.lps.length → Metalean.Level 0} (hp : w.p = List.ofFn (zpat us)) {y : Bool}
    {η : Head ζ (.const .def w.lps.length)}
    (hS : y = true → SuccOK E P B ((declAllow (mapLenvA w.lenv) N (KeptBy B w.S)).below η) w)
    {ds : List (@FixDef LBTerm)} (hlen : sw.length = ds.length) {ι : IndSig}
    {ηi : Head ζ (.inductive ι)} {lsi : Fin ι.nlevels → Metalean.Level w.lps.length} (xs : Nat → MemD ζ w.lps.length ι)
    (hxs : ∀ i m d, sw[i]? = some m → ds[i]? = some d →
      MemStM y E B w (OldR w sw B η) sw.length m d.principalArgIdx d.body ηi lsi (xs i))
    {wl : Option (WfLab ζ)} (hwl : ∀ (i : Nat) (m : SelfM), sw[i]? = some m → MeasOK E B us sw.length m.k m wl)
    {i₀ : Nat} (hi₀ : i₀ < sw.length) (hη : (xs i₀).η = η) :
    ErG E ((sysU EU E B N w.S).below η) Cx.nil ((E.get η).defValue{us}) (an (.fix ds i₀)) := by
  subst hlu
  let r : Nat → Rc ζ := fun o =>
    { Ns := sw.length, o := o, η := fun i => (xs i).η, lsf := us, K := fun i => (xs i).K, Δ := fun i => (xs i).Θ{us},
      ηi := ηi, s := fun i => (xs i).s, ls := fun i => (lsi i){us}, par := fun i p => ((xs i).ps p){us},
      ix := fun i k => ((xs i).ix k){us}, j := fun i => (xs i).j, wf := wl }
  have st : ∀ i : Fin sw.length, MemStM y E B w (OldR w sw B η) sw.length sw[i]
      (ds[i.val]'(hlen ▸ i.isLt)).principalArgIdx (ds[i.val]'(hlen ▸ i.isLt)).body ηi lsi (xs i.val) := fun i =>
    hxs i.val _ _ (List.getElem?_eq_getElem i.isLt) (List.getElem?_eq_getElem (hlen ▸ i.isLt))
  have hty : ∀ i : Fin sw.length, E[.nil] ⊢ .const (xs i.val).η us : ((xs i.val).Θ{us}).pi ((xs i.val).T{us}) := by
    intro i
    have := (st i).type.instLevel us
    rw [Metalean.Ctx.pi_instL] at this
    exact this
  have hr : ∀ o : Fin sw.length, (r o.val).OK E := fun o => ⟨o.isLt, fun i hi =>
    ⟨(st ⟨i, hi⟩).ctx.instLevel us, ⟨_, hty ⟨i, hi⟩⟩, (st ⟨i, hi⟩).arg.instLevel us⟩⟩
  have W : ∀ o : Fin sw.length, WEnv E P B (some (r o.val)) N ((declAllow (mapLenvA w.lenv) N (KeptBy B w.S)).below η)
      w us (OldR w sw B η) := fun o =>
    ⟨henv, hE, hsub, hN, fun i => by simp [hp, List.getD_eq_getElem?_getD],
      fun hB' ho hne hS' => ⟨⟨_, hB', hS'⟩,
        ((ho.resolve_right fun h => h.1 _ hS').resolve_left fun h => hne ⟨sw, hsw, h⟩).2 _ hB'⟩, declaredBlock_mapA,
      declaredBlock_mapA, trivial, fun sw' h => by
        obtain rfl := Option.some.inj (hsw.symm.trans h)
        refine ⟨r o.val, rfl, hr o, fun vs l hvs hl => ?_, fun i m hm => ?_, fun i m hm => ?_⟩
        · rw [isParams_eq hvs] at hl
          obtain ⟨_, h⟩ := SrcDefeq.trLevels_params_nodup hnd hl
          funext i; rw [h i]; rfl
        · obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hm
          exact ⟨hi, (st ⟨i, hi⟩).head, (st ⟨i, hi⟩).k, (st ⟨i, hi⟩).j⟩
        · have h := hwl i m hm
          obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hm
          have e : (xs i).K = sw[i].k := (st ⟨i, hi⟩).k
          rw [← e] at h
          exact h,
      fun ho hne hd => NonRec.ConstsIn_mono (fun _ h => .inl (.inr h))
        (older_value henv ((ho.resolve_right fun h => h.2 _ hd).resolve_left fun h => hne ⟨sw, hsw, h⟩)
          (OracleWhnf.findConst_sub hsub hd)), hQ⟩
  have hidt : ∀ {K : Nat} (t : Metalean.Expr ζ w.lps.length (0 + K)), tm us Subst.id t = t{us} := fun t =>
    Metalean.Expr.subst_id _
  -- the bodies
  have key : ∀ o : Fin sw.length, ∃ (q : Metalean.Expr ζ 0 (0 + sw.length + (xs o.val).K)) (tb : LBTerm),
      q.subst ((r o.val).cx (hr o).cur).s = (xs o.val).b{us} ∧
      an (ds[o.val]'(hlen ▸ o.isLt)).body = lams (xs o.val).K tb ∧
      pfL2 E ((xs o.val).Θ{us}) ((Metalean.Expr.const (xs o.val).η us).applyBound (xs o.val).K) = false ∧
      ErG E ((sysU EU E B N w.S).below η) ((r o.val).cx (hr o).cur) q tb := by
    intro o
    obtain ⟨Δ, ls, lhs, rhs, a', tb, hloc, hnb, hfr, hvar, ha', hat, hdat, hlam, hb', hbt, hold, hst, hw⟩ := (st o).walk
    have hnode := node_fix (B := B) (us := us) (sw := sw[o]) (r := r o.val) hE (hr o) (st o).k (st o).j rfl (st o).ctx
      hloc hnb hfr hvar
    obtain ⟨q, hq', hbody⟩ := walkY_snd (W o) (lenvOK_U EU) hS travFuel hnode hold hb' hbt hw
    have hpf := isData_snd (W o) hnode ha' hat hdat
    rw [hidt] at hq' hpf
    rw [hlam us, show ((r o.val).cx (hr o).cur).Γ = (xs o.val).Θ{us} from Tele.nil_append _] at hpf
    exact ⟨q, an tb, hq', by rw [an_stripLams hst, (st o).k], hpf, hbody⟩
  choose q tb hq htb hpf hbody using key
  let D : RecDef E sw.length w.lps.length :=
    { η := fun i => (xs i.val).η, ls := us, k := fun i => (xs i.val).K, Δ := fun i => (xs i.val).Θ{us}
      B := fun i => (xs i.val).T{us}, p := q, type := hty
      eqn := fun i => by
        rw [Tele.nil_append]
        have e : (q i).subst (recSubst (fun i : Fin sw.length => (xs i.val).η) us (xs i.val).K) = (xs i.val).b{us} := hq i
        rw [e]
        exact (st i).eqn us }
  have := erG_rec (X := (sysU EU E B N w.S).below η) hE (fun h => h) D ⟨i₀, hi₀⟩ (r i₀).lab
    (fun i => (ds[i.val]'(hlen ▸ i.isLt)).principalArgIdx) (fun i => (st i).ra)
    (fun i => by rw [Tele.nil_append]; exact hpf i) tb hbody
  rw [show D.η ⟨i₀, hi₀⟩ = η from hη] at this
  have e : an (.fix ds i₀) = .fix (List.ofFn fun i : Fin sw.length =>
      ⟨.anon, lams (D.k i) (tb i), (ds[i.val]'(hlen ▸ i.isLt)).principalArgIdx⟩) i₀ := by
    show LBTerm.fix (NaturalModel.Struct3.Anon.anD ds) i₀ = _
    rw [NaturalModel.Struct3.Anon.anD_eq]
    congr 1
    refine List.ext_getElem (by simp [hlen]) fun i h₁ h₂ => ?_
    simp only [List.getElem_map, List.getElem_ofFn]
    congr 1
    exact htb ⟨i, by simpa using h₂⟩
  rw [e]
  exact this

/-- **An accepted recursive definition is tied to its kernel value.** -/
theorem tiedM_of_rec (EU : EnvUR T LU L) (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hQ : EqOK E B) {N : Names ζ}
    (hN : NamesOfG P B N) {decls : List ConstantInfo} (hsub : SubEnv decls P) {S : List At}
    (hS : SuccP E P B decls LU S) {sw : SelfW} {a : At} {y : Bool} (hy : y = true → ∀ {nl : Nat} (η : Head ζ (.const .def nl)),
      B a.1 = some (.const η) → OlderB B η ``Nat.add)
    (h : checkRecAtM walkY y decls LU S sw a = true) : BodyTiedU EU E B N S a := by
  unfold checkRecAtM at h
  split at h
  case h_2 => cases h
  rename_i d ds i₀ all vs hd hbo _
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨-, hf⟩, hwf⟩, hms⟩ := h
  split at hf
  case h_2 => cases hf
  rename_i m₀ hm₀
  rw [decide_eq_true_eq] at hf
  obtain ⟨hlen, hget⟩ := checkMems_get hms
  obtain ⟨hi₀, hm₀'⟩ := List.getElem?_eq_some_iff.1 hm₀
  have hdP := OracleWhnf.findConst_sub hsub hd
  obtain ⟨η, hB, -⟩ := henv.lookup_def hdP
  have hnd := henv.levelParams_nodup (findDecl_eq_some hdP).1
  have hstat := fun (i : Nat) (m : SelfM) (d' : @FixDef LBTerm) (hm : sw[i]? = some m) (hd' : ds[i]? = some d') =>
    memM_static henv hE hQ hsub (value_old henv hdP hB) (hget i m d' hm hd')
  obtain ⟨ι, ηi, lsi, x₀, hblk, -⟩ := hstat i₀ m₀ _ hm₀ (List.getElem?_eq_getElem (hlen ▸ hi₀))
  have hall : ∀ i : Nat, ∃ x : MemD ζ d.levelParams.length ι, ∀ m d', sw[i]? = some m → ds[i]? = some d' →
      MemStM y E B ⟨decls, LU, S, d.levelParams, a.2, some sw⟩ (OldR ⟨decls, LU, S, d.levelParams, a.2, some sw⟩ sw B η)
        sw.length m d'.principalArgIdx d'.body ηi lsi x := by
    intro i
    by_cases hi : i < sw.length
    · obtain ⟨ι', ηi', lsi', x, hblk', hst⟩ := hstat i _ _ (List.getElem?_eq_getElem hi)
        (List.getElem?_eq_getElem (hlen ▸ hi))
      obtain ⟨rfl, rfl, rfl⟩ := hblk.unique henv hblk'
      refine ⟨x, fun m d' hm hd' => ?_⟩
      rw [List.getElem?_eq_getElem hi] at hm
      rw [List.getElem?_eq_getElem (hlen ▸ hi)] at hd'
      cases hm; cases hd'
      exact hst
    · exact ⟨x₀, fun m d' hm => by rw [List.getElem?_eq_none (by omega)] at hm; cases hm⟩
  choose xs hxs using hall
  refine ⟨_, η, _, hB, hbo, fun us hp => ?_⟩
  obtain ⟨wl, hwl⟩ := wfOK_snd henv hE hsub hwf us
  refine recM_core (w := ⟨decls, LU, S, d.levelParams, a.2, some sw⟩) EU henv hE hQ hN hnd hsub rfl rfl hp
    (fun h => hS.below (hy h η hB)) hlen xs hxs hwl hi₀ ?_
  have := (hxs i₀ m₀ _ hm₀ (List.getElem?_eq_getElem (hlen ▸ hi₀))).head
  rw [hf, hB] at this
  cases this
  rfl

/-- **An accepted constant is tied to its kernel value.** -/
theorem tiedM_of_check (EU : EnvUR T LU L) (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hQ : EqOK E B) {N : Names ζ}
    (hN : NamesOfG P B N) {decls : List ConstantInfo} (hsub : SubEnv decls P) {S : List At}
    (hS : SuccP E P B decls LU S) {sws : List SelfW} {a : At} {y : Bool}
    (hy : y = true → ∀ {nl : Nat} (η : Head ζ (.const .def nl)), B a.1 = some (.const η) → OlderB B η ``Nat.add)
    (h : checkAtM walkY y decls LU S sws a = true) : BodyTiedU EU E B N S a := by
  unfold checkAtM at h
  split at h
  · rw [Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨sw, -, h⟩ := List.any_eq_true.1 h
      rw [Bool.and_eq_true] at h
      exact tiedM_of_rec EU henv hE hQ hN hsub hS hy h.2
    · exact tiedM_of_val EU henv hE hQ hN hsub hS hy h
  · exact tiedM_of_val EU henv hE hQ hN hsub hS hy h

/-- **The declarations are tied to the kernel values**: the constants of `S₀` by the check, the operations are given. -/
theorem srcTiedU_of_tied (EU : EnvUR T LU L) {N : Names ζ} (hN : NamesOfG P B N) {S₀ : List At}
    (hS : ∀ a ∈ S₀, BodyTiedU EU E B N (S₀ ++ opsAt LU) a) :
    SrcTiedG E (mapLenvA LU) (sysU EU E B N (S₀ ++ opsAt LU)) (KeptBy B (opsAt LU)) where
  kinds {kind nl} η p hA := by
    obtain ⟨c, hB, hc⟩ := hA
    rcases List.mem_append.1 hc with hc | hc
    · obtain ⟨_, _, _, hB', -⟩ := hS _ hc
      cases hB.symm.trans hB'
      exact .inl rfl
    · exact .inr ⟨c, hB, hc⟩
  bodies {nl} η us hA hG := by
    obtain ⟨c, hB, hc⟩ := hA
    rcases List.mem_append.1 hc with hc | hc
    · obtain ⟨_, _, b, hB', hb, he⟩ := hS _ hc
      cases hB.symm.trans hB'
      refine ⟨_, _, ?_, rfl, he us rfl⟩
      rw [show (sysU EU E B N (S₀ ++ opsAt LU)).N.cst η (zpat us) = toKername c from hN.cst hB _]
      exact lookupConst_of_bodyOf hb
    · exact (hG ⟨c, hB, hc⟩).elim

/-- **The main term that the check accepts.** -/
theorem mainM_of_check (EU : EnvUR T LU L) (henv : ProgEnv P ζ E B) (hE : EnvWF E) (hQ : EqOK E B) {N : Names ζ}
    (hN : NamesOfG P B N) {decls : List ConstantInfo} (hsub : SubEnv decls P) {S : List At}
    (hS : SuccP E P B decls LU S) {fuel : Nat} {e : Lean.Expr} {tb : LBTerm}
    (hw : walkM ⟨decls, LU, S, .nil, .nil, none⟩ fuel .nil .nil 0 e tb = true) {t : Metalean.Expr ζ 0 0}
    (he : TrM E B .nil .nil .nil e t) (ht : ∃ T, E[.nil] ⊢ t : T) :
    ErG E (sysU EU E B N S) Cx.nil t (an tb) := by
  have h := erG_of_walkY (w := ⟨decls, LU, S, .nil, .nil, none⟩) (Old := fun c => B c ≠ none) (N := N) (y := true)
    (A := declAllow (mapLenvA LU) N (KeptBy B S)) (us := Fin.elim0) (wenv_main henv hE hQ hN hsub) (lenvOK_U EU)
    (fun _ => hS.main) (NonRec.TrM.consts he) he ht hw
  have e : t{(Fin.elim0 : Fin 0 → Metalean.Level 0)} = t := by
    conv_rhs => rw [← Metalean.Expr.instL_param t]
    congr 1
    funext i; exact i.elim0
  rwa [e] at h

end NaturalModel.E4.Gen.Mach
