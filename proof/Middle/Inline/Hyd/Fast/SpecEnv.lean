import Middle.Inline.Hyd.Fast.Scope
import Middle.Inline.Spec.Defs

/-!
# The rewriting for function arguments in the depth of a term

`Spec.specC` filters the list of all known values at each binder (`Spec.kill`), which is quadratic in the length of a body. Here the known values are
in the persistent map of `Scope.lean` (`KF`), and the functions that only look values up take the lookup function `L` in the place of the list.

`specDecl_csimp` lets the compiler use the rewriting. `Spec/Table.lean`, which computes the table of copies, is written with the functions of this file.
-/

open Lean Lean.Compiler.LCNF

namespace Middle.Inline.Hyd.Fast.SpecH

open LcnfProof.Impure
open Middle.Inline.Spec

/-! ## The variables of a tree -/

mutual
def ktVars : KT → List FVarId
  | .var a => match a with
    | .fvar y => [y]
    | _ => .nil
  | .pap _ ts => ktVarsL ts
  | .ctor _ ts => ktVarsL ts
def ktVarsL : List KT → List FVarId
  | [] => .nil
  | t :: ts => ktVars t ++ ktVarsL ts
end

mutual
theorem ktVars_ok (x : FVarId) : ∀ t : KT, t.has x = true → x ∈ ktVars t
  | .var a, h => by
    cases a <;> simp_all [KT.has, ktVars]
  | .pap _ ts, h => by rw [KT.has] at h; rw [ktVars]; exact ktVarsL_ok x ts h
  | .ctor _ ts, h => by rw [KT.has] at h; rw [ktVars]; exact ktVarsL_ok x ts h
theorem ktVarsL_ok (x : FVarId) : ∀ ts : List KT, hasL x ts = true → x ∈ ktVarsL ts
  | [], h => by simp [hasL] at h
  | t :: ts, h => by
    rw [hasL, Bool.or_eq_true] at h
    rw [ktVarsL, List.mem_append]
    exact h.imp (ktVars_ok x t) (ktVarsL_ok x ts)
end

instance : Ment KT where
  ment x t := t.has x
  vars := ktVars
  ok := ktVars_ok

abbrev KtF := KF KT

/- The names of `Spec`, and not those of `KcDefs`. -/
abbrev KEnv := Spec.KEnv
local notation "lookupK" => Spec.lookupK

/-! ## The functions that look values up -/

abbrev Look := FVarId → Option KT

def resL (L : Look) (t : KT) : KT := match t with
  | .var (.fvar x) => (L x).getD t
  | _ => t

theorem resL_eq (K : KEnv) (t : KT) : resL (lookupK K) t = res K t := rfl

def callOfL (P : IProg) (L : Look) : LV → Option (Name × List KT)
  | .fap f as => some (f, vars as)
  | .fvar y as => match L y with
    | some (.pap f ts) =>
      if as.isEmpty then none
      else if P.arity? f == some (ts.length + as.size) then some (f, ts ++ vars as) else none
    | _ => none
  | _ => none

theorem callOfL_eq (P : IProg) (K : KEnv) (v : LV) : callOfL P (lookupK K) v = callOf P K v := by
  cases v <;> rfl

def papOfL (P : IProg) (L : Look) : LV → Option (Name × List KT)
  | .pap f as => some (f, vars as)
  | .fvar y as => match L y with
    | some (.pap f ts) => match P.arity? f with
      | some n => if as.isEmpty then none else if ts.length + as.size < n then some (f, ts ++ vars as) else none
      | none => none
    | _ => none
  | _ => none

theorem papOfL_eq (P : IProg) (K : KEnv) (v : LV) : papOfL P (lookupK K) v = papOf P K v := by
  cases v <;> rfl

def kvOfL (P : IProg) (L : Look) (v : LV) : Option KT :=
  match callOfL P L v with
  | some (g, ts) => symCall P g ts
  | none => match papOfL P L v with
    | some (f, ts) => some (.pap f ts)
    | none => match v with
      | .ctor i zs => some (.ctor i (vars zs))
      | .fvar y args => if args.isEmpty then L y else none
      | .oproj i y => match L y with
        | some (.ctor _ ts) => match ts[i]? with
          | some t => match resL L t with
            | .var _ => none
            | t => some t
          | none => none
        | _ => none
      | _ => none

theorem kvOfL_eq (P : IProg) (K : KEnv) (v : LV) : kvOfL P (lookupK K) v = kvOf P K v := by
  unfold kvOfL kvOf
  rw [callOfL_eq, papOfL_eq]
  rfl

mutual
def matchPL (L : Look) : Pat → KT → Option (List Ar)
  | .any, t => match t with
    | .var a => some [a]
    | _ => none
  | .pap f ps, t => match resL L t with
    | .pap g ts => if f == g then matchPsL L ps ts else none
    | _ => none
  | .ctor i ps, t => match resL L t with
    | .ctor j ts => if ciEq i j then matchPsL L ps ts else none
    | _ => none
def matchPsL (L : Look) : List Pat → List KT → Option (List Ar)
  | [], [] => some .nil
  | p :: ps, t :: ts => match matchPL L p t, matchPsL L ps ts with
    | some l, some l' => some (l ++ l')
    | _, _ => none
  | _, _ => none
end

mutual
theorem matchPL_eq (K : KEnv) : ∀ (p : Pat) (t : KT), matchPL (lookupK K) p t = matchP K p t
  | .any, t => by cases t <;> simp [matchPL, matchP]
  | .pap f ps, t => by
    rw [matchPL, matchP, resL_eq]
    simp only [matchPsL_eq K ps]
    rfl
  | .ctor i ps, t => by
    rw [matchPL, matchP, resL_eq]
    simp only [matchPsL_eq K ps]
    rfl
theorem matchPsL_eq (K : KEnv) : ∀ (ps : List Pat) (ts : List KT), matchPsL (lookupK K) ps ts = matchPs K ps ts
  | [], [] => by rw [matchPsL, matchPs]
  | p :: ps, t :: ts => by rw [matchPsL, matchPs, matchPL_eq K p t, matchPsL_eq K ps ts]; rfl
  | [], _ :: _ => by simp [matchPsL, matchPs]
  | _ :: _, [] => by simp [matchPsL, matchPs]
end

def findCopyL (L : Look) (f : Name) (ts : List KT) : Table → Option (Name × List Ar)
  | [] => none
  | e :: T => if e.fn == f then match matchPsL L e.pats ts with
      | some bs => some (e.name, bs)
      | none => findCopyL L f ts T
    else findCopyL L f ts T

theorem findCopyL_eq (K : KEnv) (f : Name) (ts : List KT) : ∀ T, findCopyL (lookupK K) f ts T = findCopy K f ts T
  | [] => rfl
  | e :: T => by rw [findCopyL, findCopy, matchPsL_eq, findCopyL_eq K f ts T]; rfl

def findCopyPL (L : Look) (f : Name) (ts : List KT) : Table → Option (Name × List Ar)
  | [] => none
  | e :: T => if e.fn == f && decide (ts.length < e.pats.length) && (e.pats.drop ts.length).all Pat.isAny then
      match matchPsL L (e.pats.take ts.length) ts with
      | some bs => some (e.name, bs)
      | none => findCopyPL L f ts T
    else findCopyPL L f ts T

theorem findCopyPL_eq (K : KEnv) (f : Name) (ts : List KT) : ∀ T, findCopyPL (lookupK K) f ts T = findCopyP K f ts T
  | [] => rfl
  | e :: T => by rw [findCopyPL, findCopyP, matchPsL_eq, findCopyPL_eq K f ts T]; rfl

def specLVL (T : Table) (P : IProg) (L : Look) (v : LV) : LV :=
  match callOfL P L v with
  | some (f, ts) => match findCopyL L f ts T with
    | some (g, bs) => .fap g bs.toArray
    | none => match argsOf ts with
      | some as => .fap f as.toArray
      | none => v
  | none => match papOfL P L v with
    | some (f, ts) => match findCopyPL L f ts T with
      | some (g, bs) => .pap g bs.toArray
      | none => match argsOf ts with
        | some as => .pap f as.toArray
        | none => v
    | none => v

theorem specLVL_eq (T : Table) (P : IProg) (K : KEnv) (v : LV) : specLVL T P (lookupK K) v = specLV T P K v := by
  unfold specLVL specLV
  rw [callOfL_eq, papOfL_eq]
  simp only [findCopyL_eq, findCopyPL_eq]
  rfl

/-! ## The known values in the map -/

theorem look_eq {K : KEnv} {F : KtF} (h : KRel K F) : F.T.get = lookupK K := by
  funext y; rw [h.get]; exact (find?_lookup' y K).symm

def bindF (P : IProg) (F : KtF) (x : FVarId) (v : LV) : KtF :=
  match kvOfL P F.T.get v with
  | some t => if t.has x then F.kill x else (F.kill x).add x t
  | none => F.kill x

theorem kill_eq (x : FVarId) (K : KEnv) : Spec.kill x K = killL x K := rfl

theorem bindF_rel (P : IProg) {K : KEnv} {F : KtF} (h : KRel K F) (x : FVarId) (v : LV) : KRel (bindK P K x v) (bindF P F x v) := by
  unfold bindK bindF
  rw [look_eq h, kvOfL_eq, kill_eq]
  cases kvOf P K v with
  | none => exact h.kill x
  | some t =>
    cases ht : t.has x
    · simpa [ht] using (h.kill x).add (not_mem_killL x K) t
    · simpa [ht] using h.kill x

theorem killAll_rel : ∀ (ps : List FVarId) {K : KEnv} {F : KtF}, KRel K F → KRel (Spec.killAll ps K) (F.killAll ps)
  | [], _, _, h => h
  | p :: ps, _, _, h => killAll_rel ps (h.kill p)

/-! ## The rewriting -/

mutual
/-- `specC` with a persistent map. -/
def specCF (T : Table) (P : IProg) (F : KtF) : Cd → Cd
  | .let d k => .let { d with value := specLVL T P F.T.get d.value } (specCF T P (bindF P F d.fvarId d.value) k)
  | .jp (.mk x n ps t v) k =>
    .jp (.mk x n ps t (specCF T P (F.killAll (ps.toList.map (·.fvarId))) v)) (specCF T P (F.kill x) k)
  | .cases (.mk tn rt d alts) => .cases (.mk tn rt d (specAsF T P F alts))
  | .uset x i y k h => .uset x i y (specCF T P (F.kill x) k) h
  | .sset x i off y ty k h => .sset x i off y ty (specCF T P (F.kill x) k) h
  | c => c

def specAsF (T : Table) (P : IProg) (F : KtF) : Array (Alt .impure) → Array (Alt .impure)
  | ⟨l⟩ => ⟨specAlF T P F l⟩

def specAlF (T : Table) (P : IProg) (F : KtF) : List (Alt .impure) → List (Alt .impure)
  | [] => .nil
  | a :: l => specAF T P F a :: specAlF T P F l

def specAF (T : Table) (P : IProg) (F : KtF) : Alt .impure → Alt .impure
  | .alt n ps c h => .alt n ps (specCF T P F c) h
  | .ctorAlt i c h => .ctorAlt i (specCF T P F c) h
  | .default c => .default (specCF T P F c)
end

mutual
theorem specCF_eq (T : Table) (P : IProg) : ∀ (c : Cd) {K : KEnv} {F : KtF}, KRel K F → specCF T P F c = specC true T P K c
  | .let d k, _, _, h => by rw [specCF, specC, specCF_eq T P k (bindF_rel P h _ _), look_eq h, specLVL_eq, ite_eq_left rfl]
  | .jp (.mk x n ps t v) k, _, _, h => by
    rw [specCF, specC, specCF_eq T P v (killAll_rel _ h), specCF_eq T P k (h.kill x)]; rfl
  | .cases (.mk tn rt d alts), _, _, h => by rw [specCF, specC, specAsF_eq T P alts h]
  | .uset x i y k _, _, _, h => by rw [specCF, specC, specCF_eq T P k (h.kill x)]; rfl
  | .sset x i off y ty k _, _, _, h => by rw [specCF, specC, specCF_eq T P k (h.kill x)]; rfl
  | .jmp .., _, _, _ => by simp [specCF, specC]
  | .return .., _, _, _ => by simp [specCF, specC]
  | .unreach .., _, _, _ => by simp [specCF, specC]
  | .oset .., _, _, _ => by simp [specCF, specC]
  | .setTag .., _, _, _ => by simp [specCF, specC]
  | .inc .., _, _, _ => by simp [specCF, specC]
  | .dec .., _, _, _ => by simp [specCF, specC]
  | .del .., _, _, _ => by simp [specCF, specC]

theorem specAsF_eq (T : Table) (P : IProg) : ∀ (a : Array (Alt .impure)) {K : KEnv} {F : KtF}, KRel K F → specAsF T P F a = specAs true T P K a
  | ⟨l⟩, _, _, h => by rw [specAsF, specAs, specAlF_eq T P l h]

theorem specAlF_eq (T : Table) (P : IProg) : ∀ (l : List (Alt .impure)) {K : KEnv} {F : KtF}, KRel K F → specAlF T P F l = specAl true T P K l
  | [], _, _, _ => by rw [specAlF, specAl]
  | a :: l, _, _, h => by rw [specAlF, specAl, specAF_eq T P a h, specAlF_eq T P l h]

theorem specAF_eq (T : Table) (P : IProg) : ∀ (a : Alt .impure) {K : KEnv} {F : KtF}, KRel K F → specAF T P F a = specA true T P K a
  | .alt _ _ _ e, _, _, _ => by cases e
  | .ctorAlt i c _, _, _, h => by rw [specAF, specA, specCF_eq T P c h]
  | .default c, _, _, h => by rw [specAF, specA, specCF_eq T P c h]
end

/-- `specDecl` in almost linear time. A function of `S` is not walked over. -/
def specDeclF (S : Std.HashSet Name) (T : Table) (P : IProg) (d : Decl .impure) : Decl .impure :=
  if S.contains d.name then d else
  { d with value := match d.value with
    | .code b => .code (specCF T P {} b)
    | e => e }

@[csimp] theorem specDecl_csimp : @Spec.specDecl = @specDeclF := by
  funext S T P d
  unfold specDeclF
  split
  · rename_i h; exact Spec.specDecl_keep h
  · rename_i h
    unfold Spec.specDecl
    simp only [specCF_eq T P _ KRel.empty, Bool.eq_false_iff.2 h, Bool.not_false]
    rfl

end Middle.Inline.Hyd.Fast.SpecH
