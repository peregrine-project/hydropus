import Middle.Inline.Hyd.Fast.Gate
import Middle.Inline.Hyd.Fast.Uniq

/-!
# The checks of the source and of the counted program with tables

* `ownB` asks at each join point which owned variables are free in its body, with `RC.fv`. That list repeats the free variables of a join point at
  each jump, so it doubles at each nested join point. `ownBF` is the same check with `RC.fvD`, the list without repetitions: `ownB_csimp`.
* `rcFragR_csimp`, `cntGate_csimp`: the gate of the counted program, with the program, the names and the ownership flags computed once.
* `fwdB_csimp`: the comparison of the source with the counted program, with the checked reset and reuse functions computed once.
* `rcFragB_csimp`, `rcCheckB_csimp`, `srcRC_csimp`: the check of the source. (`altTail` has its fast form in `RouteRR/Rc0/FastRc.lean`.)
-/

open Lean Lean.Compiler.LCNF
open PureVeir.Impure PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcMain
open PureVeir.Proof.RcMain.Live.Reu PureVeir.Proof.RcRlink PureVeir.Proof.Ren
open PureVeir.Proof.RcMain.Live.Bor (takeL rdB pfT stepO lbC)
open RC (memoP memoP_eq fvD mem_fvD contains_congr)

namespace Middle.Inline.Hyd.Fast

/-! ## The ownership check -/

theorem fvD_contains (J : FVarId → List FVarId) (c : Code .impure) (x : FVarId) : (fvD J c).contains x = (RC.fv J c).contains x :=
  contains_congr (fun _ => mem_fvD c fun _ _ => Iff.rfl) x

/-- `ownB` with `fvD`. -/
def ownBF (Pg : IProg) (F : Name → List Bool) (Cs Bs : List Name) (sp : Name → Option Sp) (Y : List FVarId) :
    JCtx → TEnv → List FVarId → List FVarId → List (FVarId × Nat) → List (FVarId × FVarId × Nat) →
      Nat → Nat → Code .impure → Bool
  | _, Γ, O, _, W, _, _, _, .return x => decide (Γ.find x = some .obj) && O == List.cons x List.nil && decide (W = List.nil)
  | K, Γ, O, V, W, _, σ, δ, .inc x N cc pp k _ =>
    decide (Γ.find x = some .obj) && rdB Y O V x && !(!cc && pp) && decide (N + δ ≤ σ + lbC k) &&
      ownBF Pg F Cs Bs sp Y K Γ (List.replicate N x ++ O) V W List.nil σ (δ + N) k
  | K, Γ, O, _, W, _, σ, δ, .dec x N _ _ _ k _ =>
    decide (Γ.find x = some .obj) && match W.find? (·.1 == x) with
      | some w => decide (N = 1) && ownBF Pg F Cs Bs sp Y K Γ O List.nil (W.erase w) List.nil σ δ k
      | none => match takeL (List.replicate N x) O with
        | some O' => ownBF Pg F Cs Bs sp Y K Γ O' List.nil W List.nil (σ + N) δ k
        | none => false
  | K, Γ, O, V, W, Z, σ, δ, .let d k =>
    match spOf sp d.value with
    | some (.reset n M) =>
      isObjTy d.type && match resetO Pg Y Γ O V W Z σ δ n M d.fvarId d.value with
        | some (O', zs) => ownBF Pg F Cs Bs sp Y K ((d.fvarId, .obj) :: Γ) (zs ++ O') List.nil
            ((d.fvarId, n) :: W) List.nil (σ + 1 - zs.length) δ k
        | none => false
    | some (.reuse _ n) =>
      isObjTy d.type && match reuseO Pg Y Γ O V W σ δ n d.fvarId d.value with
        | some (O', W') => ownBF Pg F Cs Bs sp Y K ((d.fvarId, .obj) :: Γ) (d.fvarId :: O') V W' List.nil
            (σ + n) δ k
        | none => false
    | none =>
    match letT Pg (pfT Pg) Cs Bs Γ d.value, rtyOf d.type with
    | some t, .ok t' =>
      decide (t = t') && decide (Γ.find d.fvarId = none) && !O.contains d.fvarId &&
      !V.contains d.fvarId && !(W.map Prod.fst).contains d.fvarId && rdV Pg Γ Y O V d.value &&
      match stepO Pg F Y O V d.fvarId d.value t with
        | some (O', V', a) => decide (δ ≤ σ + a) && match RC.initHdr d.value with
          | some w => match hk : k with
            | .inc x N cc pp k' _ => x == d.fvarId && decide (N = w) && !cc && pp &&
                ownBF Pg F Cs Bs sp Y K ((d.fvarId, t) :: Γ) O' V' W (stepZ Y O Z d.fvarId d.value) (σ + a) δ k'
            | _ => false
          | none =>
            ownBF Pg F Cs Bs sp Y K ((d.fvarId, t) :: Γ) O' V' W (stepZ Y O Z d.fvarId d.value) (σ + a) δ k
        | none => false
    | _, _ => false
  | K, Γ, O, V, W, _, σ, δ, .cases cs =>
    (match Γ.find cs.discr with
      | some .obj => rdB Y O V cs.discr && tagsB (2 ^ 64) cs.alts.toList
      | some (.u w) => tagsB (2 ^ w) cs.alts.toList
      | none => false) &&
    cs.alts.attach.toList.all fun ⟨a, _⟩ => ownBF Pg F Cs Bs sp Y K Γ O V W List.nil σ δ a.getCode
  | K, Γ, O, V, W, _, σ, δ, .jp d k =>
    let L := fvD (ctxK K).jpFV d.value
    let own := O.filter fun x => L.contains x && !(jpParams d).contains x
    let Wj := W.filter fun w => L.contains w.1 && !(jpParams d).contains w.1
    (match d.params.toList.mapM (fun p => rtyOf p.type) with
      | .ok ps => ps.all (fun t => decide (t = .obj))
      | .error _ => false) &&
    RcMain.nodupB (jpParams d) && (jpParams d).all (fun p => decide (Γ.find p = none)) &&
    decide (Γ.find d.fvarId = none) && RcMain.nodupB own && own.all (fun z => decide (Γ.find z = some .obj)) &&
    Wj.all (fun w => decide (Γ.find w.1 = some .obj)) && Y.all (fun y => !(jpParams d).contains y) &&
    ownBF Pg F Cs Bs sp Y K (tParams Γ (jpParams d)) (jpParams d ++ own) List.nil Wj List.nil (min 1 (σ - δ)) 0 d.value &&
    ownBF Pg F Cs Bs sp Y ((d.fvarId, List.replicate (min 1 (σ - δ)) true, own, Wj) :: K) Γ O V W List.nil σ δ k
  | K, Γ, O, _, W, _, σ, δ, .jmp j args =>
    match argsF args.toList with
    | some xs => xs.all (fun x => decide (Γ.find x = some .obj)) &&
        takeL (xs ++ ownJ K j) O == some List.nil &&
        decide ((crJ K j).length + δ ≤ σ + args.size) && W.isPerm (tokJ K j)
    | none => false
  | _, _, _, _, _, _, _, _, _ => false
termination_by _ _ _ _ _ _ _ _ c => sizeOf c
decreasing_by
  · simp_wf <;> omega
  · simp_wf <;> omega
  · simp_wf <;> omega
  · simp_wf <;> omega
  · simp_wf <;> omega
  · subst hk; simp_wf <;> omega
  · simp_wf <;> omega
  · rename_i hm
    have := Array.sizeOf_lt_of_mem hm; have := Alt.sizeOf_getCode_lt a
    have := Cases.sizeOf_alts_lt cs; simp_wf; omega
  · simp_wf; cases d; simp [FunDecl.value]; omega
  · simp_wf <;> omega

/-- **`ownBF` is `ownB`.** -/
theorem ownBF_eq (Pg : IProg) (F : Name → List Bool) (Cs Bs : List Name) (sp : Name → Option Sp) (Y : List FVarId)
    (K : JCtx) (Γ : TEnv) (O V : List FVarId) (W : List (FVarId × Nat)) (Z : List (FVarId × FVarId × Nat)) (σ δ : Nat)
    (c : Code .impure) : ownBF Pg F Cs Bs sp Y K Γ O V W Z σ δ c = ownB Pg F Cs Bs sp Y K Γ O V W Z σ δ c := by
  induction hn : sizeOf c using Nat.strongRecOn generalizing K Γ O V W Z σ δ c with
  | ind n ih =>
  subst hn
  replace ih : ∀ c' : Code .impure, sizeOf c' < sizeOf c → ∀ K Γ O V W Z σ δ,
      ownBF Pg F Cs Bs sp Y K Γ O V W Z σ δ c' = ownB Pg F Cs Bs sp Y K Γ O V W Z σ δ c' :=
    fun c' h K Γ O V W Z σ δ => ih _ h K Γ O V W Z σ δ c' rfl
  cases c with
  | «let» d k =>
    have hk := ih k (by simp <;> omega)
    rw [ownBF, ownB]
    simp only [hk]
    cases k with
    | inc x N cc pp k' h =>
      have hk' := ih k' (by simp <;> omega)
      simp only [hk']
      rfl
    | _ => rfl
  | inc x N cc pp k h => rw [ownBF, ownB]; simp only [ih k (by simp <;> omega)]
  | dec x N cc pp o k h => rw [ownBF, ownB]; simp only [ih k (by simp <;> omega)]; rfl
  | jp d k =>
    have hd := ih d.value (by cases d; simp [FunDecl.value]; omega)
    rw [ownBF, ownB]; simp only [ih k (by simp <;> omega), hd, fvD_contains]; rfl
  | jmp j args => rw [ownBF, ownB]; rfl
  | cases cs =>
    rw [ownBF, ownB]
    refine congrArg (_ && ·) (congrArg (List.all _) (funext fun ⟨a, hm⟩ => ?_))
    refine ih _ ?_ _ _ _ _ _ _ _ _
    have := Array.sizeOf_lt_of_mem hm; have := Alt.sizeOf_getCode_lt a
    have := Cases.sizeOf_alts_lt cs; simp; omega
  | _ => rw [ownBF, ownB] <;> simp

@[csimp] theorem ownB_csimp : @ownB = @ownBF := by
  funext Pg F Cs Bs sp Y K Γ O V W Z σ δ c; exact (ownBF_eq Pg F Cs Bs sp Y K Γ O V W Z σ δ c).symm

/-! ## The gate of the counted program -/

/-- `declR` for the program `P`. -/
def declRF (P : IProg) (ss : List Sk) (F : Name → List Bool) (Yv : Name → List FVarId) (Cs Bs : List Name) (d : Decl .impure) : Bool :=
  match d.value, d.params.toList.mapM (fun p => rtyOf p.type) with
  | .code b, .ok tys =>
    tys.all (fun t => decide (t = .obj)) && isObjTy d.type && RcMain.nodupB (declParams d) &&
    !hasSelfTail d.name b && decide ((F d.name).length = d.params.size) &&
    (Yv d.name).all (fun y => !(declParams d).contains y || (selF (F d.name) (declParams d)).contains y) &&
    decide (spR ss d.name = none) &&
    ownB P F Cs Bs (spR ss) (Yv d.name) List.nil (tParams List.nil (declParams d))
      (selT (F d.name) (declParams d)) List.nil List.nil List.nil 0 0 b
  | _, _ => false

theorem hsMem {α : Type} [BEq α] [Hashable α] [LawfulBEq α] [LawfulHashable α] [DecidableEq α] (l : List α) (a : α) :
    (Std.HashSet.ofList l).contains a = decide (a ∈ l) := by
  rw [Std.HashSet.contains_ofList, List.contains_eq_mem]

/-- `rcFragR` with the program and the names computed once. -/
def rcFragRF (dr : List (Decl .impure)) (ss : List Sk) (F : Name → List Bool) (Yv : Name → List FVarId) (Cs Bs : List Name) : Bool :=
  let P := progR dr ss
  let N := namesR dr ss Cs Bs
  let D := Std.HashSet.ofList (dr.map (·.name))
  dr.all (fun d => match P.decl? d.name with
    | some d' => decide (d'.name = d.name) && declRF P ss F Yv Cs Bs d'
    | none => false) &&
  ss.all (fun s => semOK dr ss s && skOK F s) &&
  Cs.all (fun g => D.contains g && decide (0 < (P.arity? g).getD 0) && decide ((P.arity? g).getD 0 < 8190) &&
    decide (F g = List.replicate ((P.arity? g).getD 0) true)) &&
  Bs.all (fun f => decide (f ∈ natPrimsC)) &&
  nodupS N && N.all (fun s => decide (s ∉ rcNames) && decide (s ∉ rtNames))

@[csimp] theorem rcFragR_csimp : @rcFragR = @rcFragRF := by
  funext dr ss F Yv Cs Bs
  simp only [rcFragRF, hsMem]
  rfl

/-- `cntGate` with the reached names, the flags and the symbols computed once. -/
def cntGateF (root : Name) (X : Cnt) : Bool :=
  let all := X.dr ++ X.rd
  let R := reachD root all
  let S := Std.HashSet.ofList R
  let Cs := csOf R all
  let Bs := bsOf R all
  let Tf := assocTab X.fl
  let Ty := assocTab X.ys
  let Nd := Std.HashSet.ofList (namesR X.dr List.nil Cs Bs)
  closedB root R all && decide (R.length ≤ maxNames) && all.all codeOK &&
  all.all (fun d => S.contains d.name) &&
  rcFragR X.dr X.ss (fun f => (Tf[f]?).getD List.nil) (fun f => (Ty[f]?).getD List.nil) Cs Bs &&
  decide (root ∈ X.dr.map (·.name)) && decide (arR X.dr X.ss root = 0) &&
  (namesR X.dr X.ss Cs Bs).all (fun s => decide (s ∉ RcBlink.auxNamesB)) &&
  Bs.all (X.no.contains ·) && all2 rdOK X.rd X.ss &&
  X.mok && X.ss.all (fun s => decide (s ∈ X.sk)) &&
  X.sk.all (fun s => !Nd.contains (mangle (nameStr (skName s)))) &&
  nodupS (X.sk.map fun s => mangle (nameStr (skName s)))

@[csimp] theorem cntGate_csimp : @cntGate = @cntGateF := by
  funext root X
  simp only [cntGateF, Std.HashSet.contains_ofList, assocTab_get]
  simp only [cntGate, decide_not, ← List.contains_eq_mem]
  rfl

/-! ## The source against the counted program -/

/-- `lfB` for the checks `nm` of a called name, `pn` of a name in a partial application, `so` of a reuse function. -/
def lfBF (nm pn : Name → Bool) (so : Sk → Bool) (Γ : Szs) (T : List FVarId) : LetValue .impure → LetValue .impure → Bool
  | .oproj i x _, .oproj j y _ => i == j && x == y && !isTok x
  | .erased, .erased => true
  | .lit l, .lit l' => litEq l l'
  | .ctor ci as _, .ctor ci' as' _ => RcMain.Live.Reu.ciEq ci ci' && argsEq as.toList as'.toList && as.toList.all argNT
  | .ctor ci as _, .fap g as' _ => as.toList.all argNT &&
      (match as'.toList with
        | .fvar w :: bs => argsEq bs as.toList &&
          ((decide (skName (.reuse ci.cidx ci.size) = g) && decide (w ∈ T) && so (.reuse ci.cidx ci.size)) ||
            (decide (skName (.reuseD ci.cidx ci.size) = g) && decide ((w, 0) ∈ Γ) && so (.reuseD ci.cidx ci.size)))
        | _ => false)
  | .fap f as _, .fap f' as' _ => decide (f = f') && argsEq as.toList as'.toList && as.toList.all argNT && nm f
  | .pap f as _, .pap f' as' _ => decide (f = f') && argsEq as.toList as'.toList && as.toList.all argNT && pn f
  | .fvar h as, .fvar h' as' => h == h' && !isTok h && argsEq as.toList as'.toList && as.toList.all argNT
  | _, _ => false

theorem lfBF_eq (ds dr : List (Decl .impure)) (ss : List Sk) (Γ : Szs) (T : List FVarId) (v v' : LetValue .impure) :
    lfBF (nameOKB ds dr ss) (fun f => decide (f ∈ ds.map (·.name))) (semOK dr ss) Γ T v v' = lfB ds dr ss Γ T v v' := by
  cases v <;> cases v' <;> rfl

/-- `rstB` for the check `so` of a reset function. -/
def rstBF (ss : List Sk) (so : Sk → Bool) (Γ : Szs) : LetValue .impure → Bool
  | .fap g as _ => match as.toList with
    | [.fvar x] => ss.any fun s => match s with
      | .reset n M => decide (skName (.reset n M) = g) && (decide ((x, 0) ∈ Γ) &&
          (List.range n).all fun i => !M.testBit i || decide ((x, i + 1) ∈ Γ)) && so (.reset n M)
      | .reuse _ _ => false
      | .reuseD _ _ => false
    | _ => false
  | _ => false

theorem rstBF_eq (dr : List (Decl .impure)) (ss : List Sk) (Γ : Szs) (v : LetValue .impure) : rstBF ss (semOK dr ss) Γ v = rstB dr ss Γ v := rfl

/-! ### The credits of the join points in a list

`cfB` has the resets that the body of each join point needs (`crN`, the resets of pure-veir for join points) as a function; here they are a list, which has
no entry for a value. -/

/-- The resets that the join point `x` needs. -/
def crL (A : List (FVarId × Nat)) (x : FVarId) : Nat := (A.lookup x).getD 0

theorem crL_cons (A : List (FVarId × Nat)) (y : FVarId) (m : Nat) : crL ((y, m) :: A) = upC (crL A) y m := by
  funext x
  simp only [crL, upC, List.lookup_cons]
  split <;> simp_all

theorem crL_filter (A : List (FVarId × Nat)) (p : FVarId → Bool) (x : FVarId) :
    crL (A.filter fun q => !p q.1) x = if p x then 0 else crL A x := by
  induction A with
  | nil => simp [crL]
  | cons q A ih =>
    obtain ⟨y, m⟩ := q
    by_cases hx : x = y
    · subst hx
      cases hp : p x <;> simp_all [crL]
    · have hb : (x == y) = false := by simpa using hx
      simp only [crL] at ih
      cases hp : p y <;> simp [crL, List.lookup_cons, hb, hp, ih]

theorem crL_drop (A : List (FVarId × Nat)) (y : FVarId) : crL (A.filter fun q => !q.1 == y) = upC (crL A) y 0 :=
  funext fun x => crL_filter A (· == y) x

theorem crL_zp (A : List (FVarId × Nat)) (ps : List FVarId) : crL (A.filter fun q => !ps.contains q.1) = zpC (crL A) ps :=
  funext fun x => crL_filter A ps.contains x

/-- No join point is in scope. -/
theorem crL_nil : crL List.nil = noC := rfl

/-- `crN` with the list. -/
def crNF : Nat → List (FVarId × Nat) → Code .impure → Nat
  | 0, _, _ => 0
  | n + 1, A, .let d k => if isTok d.fvarId then crNF n A k + 1 else crNF n (A.filter fun q => !q.1 == d.fvarId) k
  | n + 1, A, .inc _ _ _ _ k _ => crNF n A k
  | n + 1, A, .dec _ _ _ _ _ k _ => crNF n A k
  | n + 1, A, .jp d k => crNF n ((d.fvarId, crNF n (A.filter fun q => !(jpParams d).contains q.1) d.value) :: A) k
  | n + 1, A, .cases cs =>
      (cs.alts.toList.map fun a => crNF n A a.getCode - (if altSz a = 0 then 0 else 1)).foldr max 0
  | _ + 1, A, .jmp j _ => crL A j
  | _ + 1, _, _ => 0

theorem crNF_eq : ∀ (n : Nat) (A : List (FVarId × Nat)) (c : Code .impure), crNF n A c = crN n (crL A) c := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih => intro A c; cases c <;> simp only [crNF, crN, ih, crL_drop, crL_cons, crL_zp]

/-- `cfB` for the checks `lf` of a value and `rs` of a reset, with the credits `A` in a list. -/
def cfBF (lf : Szs → List FVarId → LetValue .impure → LetValue .impure → Bool) (rs : Szs → LetValue .impure → Bool) :
    Nat → List (FVarId × Nat) → Szs → List FVarId → Nat → Code .impure → Code .impure → Bool
  | 0, _, _, _, _, _, _ => false
  | n + 1, A, Γ, T, cr, c, .inc _ _ _ _ k' _ => cfBF lf rs n A Γ T cr c k'
  | n + 1, A, Γ, T, cr, c, .dec _ _ _ _ _ k' _ => cfBF lf rs n A Γ T cr c k'
  | n + 1, A, Γ, T, cr, c, .let d' k' =>
    if isTok d'.fvarId then
      match cr with
      | 0 => false
      | cr + 1 => rs Γ d'.value && cfBF lf rs n A (Γ.filter fun q => q.1 != d'.fvarId) (d'.fvarId :: T) cr c k'
    else match c with
      | .let d k => d'.fvarId == d.fvarId && lf Γ T d.value d'.value && ((RC.letVars d.value).all fun x => crL A x == 0) &&
          cfBF lf rs n (A.filter fun q => !q.1 == d.fvarId) ((szsL Γ d.value).filter fun q => q.1 != d.fvarId) T cr k k'
      | _ => false
  | n + 1, A, Γ, T, cr, .jp d k, .jp d' k' =>
      let B := A.filter fun q => !(jpParams d).contains q.1
      let m := crNF n B d'.value
      d'.fvarId == d.fvarId && jpParams d' == jpParams d &&
      cfBF lf rs n B (Γ.filter fun q => !(jpParams d).contains q.1) T m d.value d'.value &&
      cfBF lf rs n ((d.fvarId, m) :: A) (Γ.filter fun q => q.1 != d.fvarId) T cr k k'
  | n + 1, A, Γ, T, cr, .cases cs, .cases cs' => cs'.discr == cs.discr && !isTok cs.discr && crL A cs.discr == 0 &&
      decide (cs'.alts.toList.map altKS = cs.alts.toList.map altKS) &&
      (cs.alts.toList.zip cs'.alts.toList).all fun q => cfBF lf rs n A (szsA Γ cs.discr q.1) T (crA cr q.1) q.1.getCode q.2.getCode
  | _ + 1, A, _, _, cr, .jmp j as, .jmp j' as' => j == j' && !isTok j && argsEq as.toList as'.toList && as.toList.all argNT &&
      ((RC.argsVars as).all fun x => crL A x == 0) && decide (crL A j ≤ cr)
  | _ + 1, A, _, _, _, .return x, .return x' => x == x' && !isTok x && crL A x == 0
  | _, _, _, _, _, _, _ => false

theorem cfBF_eq (ds dr : List (Decl .impure)) (ss : List Sk) : ∀ (n : Nat) (A : List (FVarId × Nat)) (Γ : Szs) (T : List FVarId)
    (cr : Nat) (c c' : Code .impure), cfBF (lfB ds dr ss) (rstB dr ss) n A Γ T cr c c' = cfB ds dr ss n (crL A) Γ T cr c c' := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro A Γ T cr c c'
    cases c' with
    | «let» d' k' => simp only [cfBF, cfB, ih]; cases c <;> first | rfl | (simp only [crL_drop]; rfl)
    | inc => simp only [cfBF, cfB, ih]
    | dec => simp only [cfBF, cfB, ih]
    | _ => cases c <;> simp only [cfBF, cfB, ih, crNF_eq, crL_cons, crL_zp]

/-- The functions of `ss` that pass `semOK`. -/
theorem semOK_filter (dr : List (Decl .impure)) (ss : List Sk) (s : Sk) : (ss.filter (semOK dr ss)).contains s = semOK dr ss s := by
  rw [Bool.eq_iff_iff, List.contains_iff_mem, List.mem_filter]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  have h1 := h
  simp only [semOK, Bool.and_eq_true, decide_eq_true_eq] at h1
  exact List.mem_of_find?_eq_some h1.1.1.2

/-- `fwdB` with the programs, the names and the checked functions computed once. -/
def fwdBF (fuel : Nat) (ds dr : List (Decl .impure)) (ss : List Sk) : Bool :=
  let P := progC ds
  let Q := progR dr ss
  let N := Std.HashSet.ofList (ds.map (·.name))
  let L := ss.filter (semOK dr ss)
  let nm := fun f => N.contains f || (decide (f ∈ natPrimsC) && (P.decl? f).isNone && (Q.decl? f).isNone)
  ds.all fun d₀ => match P.decl? d₀.name, Q.decl? d₀.name with
    | some d, some d' => match d.value, d'.value with
      | .code b, .code b' => declParams d' == declParams d && decide (d'.params.size = d.params.size) &&
          cfBF (lfBF nm (fun f => N.contains f) fun s => L.contains s) (rstBF ss fun s => L.contains s) fuel List.nil List.nil List.nil 0 b b'
      | _, _ => false
    | _, _ => false

@[csimp] theorem fwdB_csimp : @fwdB = @fwdBF := by
  funext fuel ds dr ss
  have h1 : lfBF (nameOKB ds dr ss) (fun f => decide (f ∈ ds.map (·.name))) (semOK dr ss) = lfB ds dr ss := by
    funext Γ T v v'; exact lfBF_eq ds dr ss Γ T v v'
  have h2 : rstBF ss (semOK dr ss) = rstB dr ss := rfl
  have h3 : (fun f => decide (f ∈ ds.map (·.name)) || (decide (f ∈ natPrimsC) && ((progC ds).decl? f).isNone && ((progR dr ss).decl? f).isNone)) =
    nameOKB ds dr ss := rfl
  simp only [fwdBF, semOK_filter, hsMem, h3, h1, h2, cfBF_eq, crL_nil]
  rfl

def rcCheckRF : Nat → FVarId → Name → List (Decl .impure) → Cnt → Bool := unfolded% rcCheckR [srcD]
@[csimp] theorem rcCheckR_csimp : @rcCheckR = @rcCheckRF := rfl

/-! ## The check of the source -/

/-- `letT` reads only the signatures of a program, which the pass keeps. -/
theorem letT_rcProg (P : IProg) (pf : Name → Option (List Bool)) (Cs Bs : List Name) (Γ : TEnv) (v : LetValue .impure) :
    letT (RC.rcProg P true) pf Cs Bs Γ v = letT P pf Cs Bs Γ v := by
  have hd : ∀ f, (RC.rcProg P true).decl? f = (P.decl? f).map (RC.rcDecl P · true) := fun _ => rfl
  have h : ∀ f, sigO (RC.rcProg P true) f = sigO P f := by
    intro f
    unfold sigO
    rw [hd]
    cases P.decl? f with
    | none => rfl
    | some d =>
      simp only [Option.map_some]
      unfold RC.rcDecl
      cases hv : d.value with
      | extern _ => simp [hv]
      | code b =>
        simp only
        generalize d.params.toList.mapM (fun p => rtyOf p.type) = A
        generalize rtyOf d.type = B
        rcases A with _ | _ <;> rcases B with _ | (_ | _) <;> rfl
  unfold letT
  simp only [h, hd]
  cases v with
  | fap f as _ => dsimp only; cases P.decl? f <;> rfl
  | _ => rfl

theorem dsynB_rcProg (P : IProg) (io : FVarId → Bool) (pf : Name → Option (List Bool)) (Cs Bs : List Name) (c : Code .impure) :
    ∀ Γ, dsynB (RC.rcProg P true) io pf Cs Bs Γ c = dsynB P io pf Cs Bs Γ c := by
  induction hn : sizeOf c using Nat.strongRecOn generalizing c with
  | ind n ih =>
  subst hn
  intro Γ
  cases c with
  | «let» d k => rw [dsynB, dsynB]; simp only [letT_rcProg, ih (sizeOf k) (by simp <;> omega) k rfl]
  | jp d k =>
    rw [dsynB, dsynB]
    simp only [ih (sizeOf d.value) (by have := sizeOf_value d; simp; omega) _ rfl, ih (sizeOf k) (by simp <;> omega) k rfl]
  | cases cs =>
    rw [dsynB, dsynB]
    refine congrArg (_ && ·) (congrArg (List.all _) (funext fun ⟨a, hm⟩ => ?_))
    exact ih _ (by have := sizeOf_alt hm; simp; omega) a.getCode rfl Γ
  | _ => first | rfl | (rw [dsynB, dsynB] <;> simp)

/-- The variables of a declaration that hold objects. -/
def objL (d : Decl .impure) (b : Code .impure) : List FVarId :=
  (d.params.toList.filterMap fun p => match rtyOf p.type with | .ok .obj => some p.fvarId | _ => none) ++ RC.objVarsCode b

theorem objL_eq (P : IProg) {d : Decl .impure} {b : Code .impure} (hb : d.value = .code b) :
    (fun x => (insL {} (objL d b)).contains x) = (RC.declCtx P d true).isObj := by
  rw [insL_contains]; simp only [RC.declCtx, hb]; rfl

/-- `declC` for the program `P`. The counted code is computed only if the code without the counts has a tail call of the function itself. -/
def declCF (P : IProg) (Cs Bs : List Name) (d : Decl .impure) : Bool :=
  match d.value, d.params.toList.mapM (fun p => rtyOf p.type), rtyOf d.type with
  | .code b, .ok tys, .ok .obj =>
    let H := insL {} (objL d b)
    let io := fun x => H.contains x
    tys.all (fun t => decide (t = .obj)) && RcMain.nodupB (declParams d) && (declParams d).all io &&
    (!hasSelfTail d.name (RC.eraseRC b) || !hasSelfTail d.name (altTail (RC.declCtx P d true) (declParams d) b)) &&
    dsynB P io (RC.paramFlags P) Cs Bs (tParams List.nil (declParams d)) b
  | _, _, _ => false

theorem declCF_eq (P : IProg) (Cs Bs : List Name) (d : Decl .impure) : declCF P Cs Bs d = declC P Cs Bs d := by
  unfold declCF declC
  cases hb : d.value with
  | extern _ => rfl
  | code b =>
    have h1 := objL_eq P hb
    have h2 : (!hasSelfTail d.name (RC.eraseRC b) || !hasSelfTail d.name (altTail (RC.declCtx P d true) (declParams d) b)) =
        !hasSelfTail d.name (altTail (RC.declCtx P d true) (declParams d) b) := by
      cases h : hasSelfTail d.name (RC.eraseRC b) with
      | true => rfl
      | false => rw [altTail_noTail h]; rfl
    generalize d.params.toList.mapM (fun p => rtyOf p.type) = A
    generalize rtyOf d.type = B
    rcases A with _ | tys <;> rcases B with _ | (_ | _) <;> first | rfl | (simp only [h1, h2, dsynB_rcProg]; done) | (simp only [h1, h2, dsynB_rcProg]; rfl)

/-- `rcFragB` with the programs and the names computed once. -/
def rcFragBF (ds : List (Decl .impure)) (Cs Bs : List Name) : Bool :=
  let P := progC ds
  let N := namesC ds Cs Bs
  let D := Std.HashSet.ofList (ds.map (·.name))
  ds.all (fun d => match P.decl? d.name with
    | some d' => declCF P Cs Bs d'
    | none => false) &&
  Cs.all (fun g => D.contains g && decide (0 < (P.arity? g).getD 0) && decide ((P.arity? g).getD 0 < 8190)) &&
  Bs.all (fun f => decide (f ∈ natPrimsC)) &&
  nodupS N && N.all (fun s => decide (s ∉ rcNames) && decide (s ∉ rtNames))

@[csimp] theorem rcFragB_csimp : @rcFragB = @rcFragBF := by
  funext ds Cs Bs
  simp only [rcFragBF, declCF_eq, hsMem]
  rfl

/-- `gateR` with the declarations and the names computed once. -/
def gateRF (e : FVarId) (root : Name) (ds : List (Decl .impure)) (R : List Name) : Bool :=
  let K := keep R ds
  let D := K.map (subD e)
  let Cs := csOf R ds
  let Bs := bsOf R ds
  closedB root R ds && decide (R.length ≤ maxNames) && K.all (fun d => okD e d && distD d) && rcFragB D Cs Bs &&
  (namesC D Cs Bs).all (fun s => decide (s ∉ auxNames)) && decide (root ∈ D.map (·.name)) && decide (arC D root = 0)

@[csimp] theorem gateR_csimp : @gateR = @gateRF := rfl

def rcCheckBF : FVarId → Name → List (Decl .impure) → Bool := unfolded% rcCheckB []
@[csimp] theorem rcCheckB_csimp : @rcCheckB = @rcCheckBF := rfl

open Middle.RouteRR.Rc0 in
def srcRCF : FVarId → Name → List (Decl .impure) → List (Decl .impure) := unfolded% srcRC [renP, refsB]
@[csimp] theorem srcRC_csimp : @Middle.RouteRR.Rc0.srcRC = @srcRCF := rfl

open Middle.RouteRR.Rc0 in
def srcDsF : Array (Decl .impure) → List (Decl .impure) := unfolded% srcDs []
@[csimp] theorem srcDs_csimp : @Middle.RouteRR.Rc0.srcDs = @srcDsF := rfl

open Middle.RouteRR.RcR in
def srcDsRF : Array (Decl .impure) → List (Decl .impure) := unfolded% srcDs []
@[csimp] theorem srcDsR_csimp : @Middle.RouteRR.RcR.srcDs = @srcDsRF := rfl

end Middle.Inline.Hyd.Fast
