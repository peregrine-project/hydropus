import Middle.Inline.Hyd.Fast.Scope
import Middle.Uncurry.WfSelf3
import Middle.Uncurry.WfSpecDecl

/-!
# Uncurrying and its checks in the depth of a term

`Uncurry.trC` and the two `badHitC` keep the known partial applications in a list, and filter it at each binder: quadratic in the length of a body
with many of them, such as the elements of a list literal. `trCF` and `hitCF` keep them in the map with an index of `Scope.lean` (`KF`, `KRel`).
The equations are for the functions on a declaration, which start with no known value.
-/

open Lean Lean.Compiler.LCNF

namespace Middle.Inline.Hyd.Fast.UncH

open LcnfProof.Impure
open Middle.Known (argsMention)
open Middle.Uncurry
open Middle.Known.Wf (tailOnlyC)
open PureVeir.Proof PureVeir.Compiler E2E.NatW

/-- The function, the arguments and the specialization of a known value. -/
abbrev UV := Name × Array (Arg .impure) × Option (Nat × Name)

instance : Ment UV := ⟨fun x v => argsMention x v.2.1, fun v => argVs v.2.1, fun _ _ h => argVs_ok h⟩

abbrev UF := KF UV

def toV (e : KE) : UV := (e.f, e.zs, e.sp)

def toL (K : Uncurry.KEnv) : List (FVarId × UV) := K.map fun e => (e.y, toV e)

abbrev Look := FVarId → Option UV

def lookV (K : Uncurry.KEnv) : Look := fun y => (Uncurry.lookupK K y).map toV

theorem lookup_toL (y : FVarId) : ∀ K : Uncurry.KEnv, (toL K).lookup y = lookV K y
  | [] => rfl
  | e :: K => by
    have ih := lookup_toL y K
    unfold toL lookV Uncurry.lookupK at ih ⊢
    rw [List.map_cons, List.lookup_cons, List.find?_cons]
    by_cases h : e.y = y
    · simp [h]
    · simp only [beq_eq_false_iff_ne.2 h, beq_eq_false_iff_ne.2 (Ne.symm h)]
      exact ih

theorem look_eq {K : Uncurry.KEnv} {F : UF} (h : KRel (toL K) F) : F.T.get = lookV K := by
  funext y; rw [h.get, lookup_toL]

theorem toL_kill (x : FVarId) (K : Uncurry.KEnv) : toL (Uncurry.kill x K) = killL x (toL K) := by
  unfold toL Uncurry.kill killL
  rw [List.filter_map]; rfl

theorem kill_rel {K : Uncurry.KEnv} {F : UF} (h : KRel (toL K) F) (x : FVarId) : KRel (toL (Uncurry.kill x K)) (F.kill x) := by
  rw [toL_kill]; exact h.kill x

theorem killAll_rel : ∀ (ps : List FVarId) {K : Uncurry.KEnv} {F : UF}, KRel (toL K) F → KRel (toL (Uncurry.killAll ps K)) (F.killAll ps)
  | [], _, _, h => h
  | p :: ps, _, _, h => killAll_rel ps (kill_rel h p)

/-! ## Entries -/

/-- `entryOf` with a function for the known values. -/
def entryL (P : IProg) (S : STab) (L : Look) : LetValue .impure → Option UV
  | .pap f zs _ => some (f, zs, none)
  | .fap g zs _ =>
    match wrapOf P S g with
    | some w =>
      if zs.size == w.ps.length then some (w.g₂, w.zs.map (substArg w.ps zs.toList), w.sp)
      else none
    | none => none
  | .fvar x args =>
    match L x with
    | some (f, zs, none) =>
      if 0 < args.size && P.arity? f == some (zs.size + args.size) then
        match wrapOf P S f with
        | some w =>
          if (zs ++ args).size == w.ps.length then
            some (w.g₂, w.zs.map (substArg w.ps (zs ++ args).toList), w.sp)
          else none
        | none => none
      else none
    | some (f, zs, some (i, h)) =>
      if 0 < args.size && P.arity? f == some (zs.size + args.size) then
        match wrapOf P S f with
        | some ⟨ps, g₂, zs₂, none⟩ =>
          match propIdx ps i zs₂ with
          | some i' =>
            let zs₂' := zs₂.set! i' .erased
            if (zs ++ args).size == ps.length && !argsMention ((ps[i]?).getD ⟨.anonymous⟩) zs₂' &&
                S.find? (·.1 == g₂) == some (g₂, i', h) then
              some (g₂, zs₂'.map (substArg ps (zs ++ args).toList), some (i', h))
            else none
          | none => none
        | _ => none
      else none
    | none => none
  | _ => none

theorem entryL_eq (P : IProg) (S : STab) (K : Uncurry.KEnv) (v : LetValue .impure) : entryL P S (lookV K) v = entryOf P S K v := by
  cases v <;> try rfl
  rename_i x args
  unfold entryL entryOf
  dsimp only [lookV]
  cases Uncurry.lookupK K x with
  | none => rfl
  | some e =>
    obtain ⟨y, f, zs, sp⟩ := e
    cases sp with
    | none => rfl
    | some q => rfl

def extendF (P : IProg) (S : STab) (F : UF) (x : FVarId) (v : LetValue .impure) : UF :=
  match entryL P S F.T.get v with
  | some e => if argsMention x e.2.1 then F.kill x else (F.kill x).add x e
  | none => F.kill x

theorem extendF_rel (P : IProg) (S : STab) {K : Uncurry.KEnv} {F : UF} (h : KRel (toL K) F) (x : FVarId) (v : LetValue .impure) :
    KRel (toL (Uncurry.extendK P S K x v)) (extendF P S F x v) := by
  unfold extendF Uncurry.extendK
  rw [look_eq h, entryL_eq]
  cases entryOf P S K v with
  | none => exact kill_rel h x
  | some e =>
    obtain ⟨f, zs, sp⟩ := e
    dsimp only
    split
    · exact kill_rel h x
    · have := (h.kill x).add (not_mem_killL x (toL K)) (f, zs, sp)
      rw [← toL_kill] at this
      exact this

/-! ## The translation -/

def trLVL (P : IProg) (L : Look) : LetValue .impure → LetValue .impure
  | .fvar y args =>
    match L y with
    | some (f, zs, sp) =>
      if 0 < args.size && P.arity? f == some (zs.size + args.size) then .fap (callee f sp) (zs ++ args)
      else .fvar y args
    | none => .fvar y args
  | v => v

theorem trLVL_eq (P : IProg) (K : Uncurry.KEnv) (v : LetValue .impure) : trLVL P (lookV K) v = trLV P K v := by
  cases v <;> try rfl
  rename_i x args
  unfold trLVL trLV
  dsimp only [lookV]
  cases Uncurry.lookupK K x <;> rfl

mutual
def trCF (P : IProg) (S : STab) (F : UF) : Code .impure → Code .impure
  | .let d k => .let { d with value := trLVL P F.T.get d.value } (trCF P S (extendF P S F d.fvarId d.value) k)
  | .jp (.mk x n ps t v) k => .jp (.mk x n ps t (trCF P S (F.killAll (ps.toList.map (·.fvarId))) v)) (trCF P S (F.kill x) k)
  | .cases (.mk tn rt d alts) => .cases (.mk tn rt d (trAsF P S F alts))
  | .uset x i y k h => .uset x i y (trCF P S (F.kill x) k) h
  | .sset x i off y ty k h => .sset x i off y ty (trCF P S (F.kill x) k) h
  | c => c

def trAsF (P : IProg) (S : STab) (F : UF) : Array (Alt .impure) → Array (Alt .impure)
  | ⟨l⟩ => ⟨trAlF P S F l⟩

def trAlF (P : IProg) (S : STab) (F : UF) : List (Alt .impure) → List (Alt .impure)
  | [] => List.nil
  | a :: l => trAF P S F a :: trAlF P S F l

def trAF (P : IProg) (S : STab) (F : UF) : Alt .impure → Alt .impure
  | .alt n ps c h => .alt n ps (trCF P S F c) h
  | .ctorAlt i c h => .ctorAlt i (trCF P S F c) h
  | .default c => .default (trCF P S F c)
end

mutual
theorem trCF_eq (P : IProg) (S : STab) : ∀ (c : Code .impure) {K : Uncurry.KEnv} {F : UF}, KRel (toL K) F → trCF P S F c = trC P S K c
  | .let d k, K, F, h => by
    rw [trCF, trC, look_eq h, trLVL_eq, trCF_eq P S k (extendF_rel P S h d.fvarId d.value)]
  | .jp (.mk x n ps t v) k, K, F, h => by
    rw [trCF, trC, trCF_eq P S v (killAll_rel _ h), trCF_eq P S k (kill_rel h x)]
  | .cases (.mk tn rt d alts), K, F, h => by rw [trCF, trC, trAsF_eq P S alts h]
  | .uset x i y k _, K, F, h => by rw [trCF, trC, trCF_eq P S k (kill_rel h x)]
  | .sset x i off y ty k _, K, F, h => by rw [trCF, trC, trCF_eq P S k (kill_rel h x)]
  | .jmp .., _, _, _ => by simp only [trCF, trC]
  | .return _, _, _, _ => by simp only [trCF, trC]
  | .unreach _, _, _, _ => by simp only [trCF, trC]
  | .oset .., _, _, _ => by simp only [trCF, trC]
  | .setTag .., _, _, _ => by simp only [trCF, trC]
  | .inc .., _, _, _ => by simp only [trCF, trC]
  | .dec .., _, _, _ => by simp only [trCF, trC]
  | .del .., _, _, _ => by simp only [trCF, trC]

theorem trAsF_eq (P : IProg) (S : STab) : ∀ (a : Array (Alt .impure)) {K : Uncurry.KEnv} {F : UF}, KRel (toL K) F → trAsF P S F a = trAs P S K a
  | ⟨l⟩, _, _, h => by rw [trAsF, trAs, trAlF_eq P S l h]

theorem trAlF_eq (P : IProg) (S : STab) : ∀ (l : List (Alt .impure)) {K : Uncurry.KEnv} {F : UF}, KRel (toL K) F → trAlF P S F l = trAl P S K l
  | [], _, _, _ => by rw [trAlF, trAl]
  | a :: l, _, _, h => by rw [trAlF, trAl, trAF_eq P S a h, trAlF_eq P S l h]

theorem trAF_eq (P : IProg) (S : STab) : ∀ (a : Alt .impure) {K : Uncurry.KEnv} {F : UF}, KRel (toL K) F → trAF P S F a = trA P S K a
  | .alt _ _ _ hp, _, _, _ => by cases hp
  | .ctorAlt i c _, _, _, h => by rw [trAF, trA, trCF_eq P S c h]
  | .default c, _, _, h => by rw [trAF, trA, trCF_eq P S c h]
end

def trDeclF (P : IProg) (S : STab) (d : Decl .impure) : Decl .impure :=
  { d with value := match d.value with
    | .code b => .code (trCF P S {} b)
    | e => e }

theorem trCF_nil (P : IProg) (S : STab) (b : Code .impure) : trCF P S {} b = trC P S List.nil b := trCF_eq P S b KRel.empty

@[csimp] theorem trDecl_csimp : @trDecl = @trDeclF := by
  funext P S d; unfold trDecl trDeclF; simp only [trCF_nil]; rfl

/-! ## The checks -/

mutual
/-- A value of the code has the property `q`, which knows the partial applications. -/
def hitCF (P : IProg) (S : STab) (q : Look → LetValue .impure → Bool) (F : UF) : Code .impure → Bool
  | .let d k => q F.T.get d.value || hitCF P S q (extendF P S F d.fvarId d.value) k
  | .jp (.mk x _ ps _ v) k => hitCF P S q (F.killAll (ps.toList.map (·.fvarId))) v || hitCF P S q (F.kill x) k
  | .cases (.mk _ _ _ alts) => hitAsF P S q F alts
  | .uset x _ _ k _ => hitCF P S q (F.kill x) k
  | .sset x _ _ _ _ k _ => hitCF P S q (F.kill x) k
  | _ => false

def hitAsF (P : IProg) (S : STab) (q : Look → LetValue .impure → Bool) (F : UF) : Array (Alt .impure) → Bool
  | ⟨l⟩ => hitAlF P S q F l

def hitAlF (P : IProg) (S : STab) (q : Look → LetValue .impure → Bool) (F : UF) : List (Alt .impure) → Bool
  | [] => false
  | a :: l => hitAF P S q F a || hitAlF P S q F l

def hitAF (P : IProg) (S : STab) (q : Look → LetValue .impure → Bool) (F : UF) : Alt .impure → Bool
  | .alt _ _ c _ => hitCF P S q F c
  | .ctorAlt _ c _ => hitCF P S q F c
  | .default c => hitCF P S q F c
end

/-- `Wf.badHitLV`. -/
def badU (P : IProg) (self : Name) (L : Look) : LetValue .impure → Bool
  | .fvar y args =>
    match L y with
    | some (f, zs, _) => 0 < args.size && P.arity? f == some (zs.size + args.size) && (f == self || (P.decl? f).isNone)
    | none => false
  | .fap g _ _ => g == self && (wrapOf P List.nil g).isSome
  | _ => false

theorem badU_eq (P : IProg) (self : Name) (K : Uncurry.KEnv) (v : LetValue .impure) : badU P self (lookV K) v = Wf.badHitLV P self K v := by
  cases v <;> try rfl
  rename_i x args
  unfold badU Wf.badHitLV
  dsimp only [lookV]
  cases Uncurry.lookupK K x <;> rfl

/-- `WfC.badHitLV`. -/
def badS (P : IProg) (S : STab) (self : Name) (L : Look) : LetValue .impure → Bool
  | .fvar y args =>
    match L y with
    | some (f, zs, sp) => 0 < args.size && P.arity? f == some (zs.size + args.size) &&
        (callee f sp == self || (sp.isNone && (P.decl? f).isNone))
    | none => false
  | .fap g _ _ => g == self && (wrapOf P S g).isSome
  | _ => false

theorem badS_eq (P : IProg) (S : STab) (self : Name) (K : Uncurry.KEnv) (v : LetValue .impure) :
    badS P S self (lookV K) v = WfC.badHitLV P S self K v := by
  cases v <;> try rfl
  rename_i x args
  unfold badS WfC.badHitLV
  dsimp only [lookV]
  cases Uncurry.lookupK K x <;> rfl

mutual
theorem hitU_eq (P : IProg) (s : Name) : ∀ (c : Code .impure) {K : Uncurry.KEnv} {F : UF}, KRel (toL K) F →
    hitCF P List.nil (badU P s) F c = Wf.badHitC P s K c
  | .let d k, K, F, h => by
    rw [hitCF, Wf.badHitC, look_eq h, badU_eq, hitU_eq P s k (extendF_rel P List.nil h d.fvarId d.value)]
  | .jp (.mk x n ps t v) k, K, F, h => by
    rw [hitCF, Wf.badHitC, hitU_eq P s v (killAll_rel _ h), hitU_eq P s k (kill_rel h x)]
  | .cases (.mk tn rt d ⟨l⟩), K, F, h => by rw [hitCF, Wf.badHitC, hitAsF, Wf.badHitAs, hitUl_eq P s l h]
  | .uset x i y k _, K, F, h => by rw [hitCF, Wf.badHitC, hitU_eq P s k (kill_rel h x)]
  | .sset x i off y ty k _, K, F, h => by rw [hitCF, Wf.badHitC, hitU_eq P s k (kill_rel h x)]
  | .jmp .., _, _, _ => by simp only [hitCF, Wf.badHitC]
  | .return _, _, _, _ => by simp only [hitCF, Wf.badHitC]
  | .unreach _, _, _, _ => by simp only [hitCF, Wf.badHitC]
  | .oset .., _, _, _ => by simp only [hitCF, Wf.badHitC]
  | .setTag .., _, _, _ => by simp only [hitCF, Wf.badHitC]
  | .inc .., _, _, _ => by simp only [hitCF, Wf.badHitC]
  | .dec .., _, _, _ => by simp only [hitCF, Wf.badHitC]
  | .del .., _, _, _ => by simp only [hitCF, Wf.badHitC]

theorem hitUl_eq (P : IProg) (s : Name) : ∀ (l : List (Alt .impure)) {K : Uncurry.KEnv} {F : UF}, KRel (toL K) F →
    hitAlF P List.nil (badU P s) F l = Wf.badHitAl P s K l
  | [], _, _, _ => by rw [hitAlF, Wf.badHitAl]
  | a :: l, _, _, h => by rw [hitAlF, Wf.badHitAl, hitUa_eq P s a h, hitUl_eq P s l h]

theorem hitUa_eq (P : IProg) (s : Name) : ∀ (a : Alt .impure) {K : Uncurry.KEnv} {F : UF}, KRel (toL K) F →
    hitAF P List.nil (badU P s) F a = Wf.badHitA P s K a
  | .alt _ _ _ hp, _, _, _ => by cases hp
  | .ctorAlt i c _, _, _, h => by rw [hitAF, Wf.badHitA, hitU_eq P s c h]
  | .default c, _, _, h => by rw [hitAF, Wf.badHitA, hitU_eq P s c h]
end

mutual
theorem hitS_eq (P : IProg) (S : STab) (s : Name) : ∀ (c : Code .impure) {K : Uncurry.KEnv} {F : UF}, KRel (toL K) F →
    hitCF P S (badS P S s) F c = WfC.badHitC P S s K c
  | .let d k, K, F, h => by
    rw [hitCF, WfC.badHitC, look_eq h, badS_eq, hitS_eq P S s k (extendF_rel P S h d.fvarId d.value)]
  | .jp (.mk x n ps t v) k, K, F, h => by
    rw [hitCF, WfC.badHitC, hitS_eq P S s v (killAll_rel _ h), hitS_eq P S s k (kill_rel h x)]
  | .cases (.mk tn rt d ⟨l⟩), K, F, h => by rw [hitCF, WfC.badHitC, hitAsF, WfC.badHitAs, hitSl_eq P S s l h]
  | .uset x i y k _, K, F, h => by rw [hitCF, WfC.badHitC, hitS_eq P S s k (kill_rel h x)]
  | .sset x i off y ty k _, K, F, h => by rw [hitCF, WfC.badHitC, hitS_eq P S s k (kill_rel h x)]
  | .jmp .., _, _, _ => by simp only [hitCF, WfC.badHitC]
  | .return _, _, _, _ => by simp only [hitCF, WfC.badHitC]
  | .unreach _, _, _, _ => by simp only [hitCF, WfC.badHitC]
  | .oset .., _, _, _ => by simp only [hitCF, WfC.badHitC]
  | .setTag .., _, _, _ => by simp only [hitCF, WfC.badHitC]
  | .inc .., _, _, _ => by simp only [hitCF, WfC.badHitC]
  | .dec .., _, _, _ => by simp only [hitCF, WfC.badHitC]
  | .del .., _, _, _ => by simp only [hitCF, WfC.badHitC]

theorem hitSl_eq (P : IProg) (S : STab) (s : Name) : ∀ (l : List (Alt .impure)) {K : Uncurry.KEnv} {F : UF}, KRel (toL K) F →
    hitAlF P S (badS P S s) F l = WfC.badHitAl P S s K l
  | [], _, _, _ => by rw [hitAlF, WfC.badHitAl]
  | a :: l, _, _, h => by rw [hitAlF, WfC.badHitAl, hitSa_eq P S s a h, hitSl_eq P S s l h]

theorem hitSa_eq (P : IProg) (S : STab) (s : Name) : ∀ (a : Alt .impure) {K : Uncurry.KEnv} {F : UF}, KRel (toL K) F →
    hitAF P S (badS P S s) F a = WfC.badHitA P S s K a
  | .alt _ _ _ hp, _, _, _ => by cases hp
  | .ctorAlt i c _, _, _, h => by rw [hitAF, WfC.badHitA, hitS_eq P S s c h]
  | .default c, _, _, h => by rw [hitAF, WfC.badHitA, hitS_eq P S s c h]
end

theorem hitU_nil (P : IProg) (s : Name) (b : Code .impure) : hitCF P List.nil (badU P s) {} b = Wf.badHitC P s List.nil b :=
  hitU_eq P s b KRel.empty

theorem hitS_nil (P : IProg) (S : STab) (s : Name) (b : Code .impure) : hitCF P S (badS P S s) {} b = WfC.badHitC P S s List.nil b :=
  hitS_eq P S s b KRel.empty

def selfOKUF (P : IProg) (d : Decl .impure) : Bool :=
  match d.value with
  | .code b => !hitCF P List.nil (badU P d.name) {} b
  | .extern _ => true

@[csimp] theorem selfOKU_csimp : @Wf.selfOKU = @selfOKUF := by
  funext P d; unfold Wf.selfOKU selfOKUF; simp only [hitU_nil]; rfl

def selfOKU3F (P : IProg) (d : Decl .impure) : Bool :=
  Wf.selfOKU P d ||
    match d.value with
    | .code b => !hitCF P List.nil (badU P Name.anonymous) {} b && !hasSelfTail d.name (wrapC b) &&
        let b' := wrapC (trCF P List.nil {} b)
        (!hasSelfTail d.name b' || tailOnlyC d.name b')
    | .extern _ => true

@[csimp] theorem selfOKU3_csimp : @Wf.selfOKU3 = @selfOKU3F := by
  funext P d; unfold Wf.selfOKU3 selfOKU3F; simp only [hitU_nil, trCF_nil]; rfl

def selfOKSF (P : IProg) (S : STab) (d : Decl .impure) : Bool :=
  match d.value with
  | .code b => !hitCF P S (badS P S d.name) {} b
  | .extern _ => true

@[csimp] theorem selfOKS_csimp : @WfC.selfOKS = @selfOKSF := by
  funext P S d; unfold WfC.selfOKS selfOKSF; simp only [hitS_nil]; rfl

def selfOKS2F (P : IProg) (S : STab) (d : Decl .impure) : Bool :=
  WfC.selfOKS P S d ||
    match d.value with
    | .code b => !hitCF P S (badS P S Name.anonymous) {} b && !hasSelfTail d.name (wrapC (trCF P S {} b))
    | .extern _ => true

@[csimp] theorem selfOKS2_csimp : @WfC.selfOKS2 = @selfOKS2F := by
  funext P S d; unfold WfC.selfOKS2 selfOKS2F; simp only [hitS_nil, trCF_nil]; rfl

end Middle.Inline.Hyd.Fast.UncH
