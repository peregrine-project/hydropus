import Middle.Inline.Hyd.Fast.Scope
import Middle.Inline.Hyd.Fast.Tab
import Middle.RouteRR.RcR.Defs

/-!
# The pass that binds each variable once

`Uniq.uqC` of pure-veir keeps the renaming in a list and looks up each variable in it: quadratic in the length of a body. `uqCT` keeps it in a map.
`uqCT_eq`: it is `uqC`. `uqP_csimp`, `nmP_csimp`: the pass of a program.
-/

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Compiler.Uniq

namespace Middle.Inline.Hyd.Fast

/-- The renaming of a map. -/
def apT (m : PM FVarId FVarId) (x : FVarId) : FVarId := match m.get x with
  | some y => y
  | none => x

/-- The map `m` is the renaming `σ`. -/
def SameRn (m : PM FVarId FVarId) (σ : Rn) : Prop := ∀ x, apT m x = σ.ap x

theorem SameRn.insert {m : PM FVarId FVarId} {σ : Rn} (h : SameRn m σ) (x y : FVarId) : SameRn (m.insert x y) ((x, y) :: σ) := by
  intro z
  unfold apT Rn.ap
  rw [PM.get_insert, List.find?_cons]
  by_cases e : x = z
  · simp [e]
  · rw [ite_eq_right e, beq_eq_false_iff_ne.2 e]
    exact h z

/-- `rnB` on a map. -/
def rnBT (m : PM FVarId FVarId) : List FVarId → Nat → PM FVarId FVarId
  | [], _ => m
  | x :: xs, n => rnBT (m.insert x (uN n)) xs (n + 1)

theorem SameRn.params : ∀ (xs : List FVarId) (n : Nat) {m : PM FVarId FVarId} {σ : Rn}, SameRn m σ → SameRn (rnBT m xs n) (rnB σ xs n)
  | [], _, _, _, h => by rw [rnBT, rnB]; exact h
  | x :: xs, n, _, _, h => by rw [rnBT, rnB]; exact (h.insert x (uN n)).params xs (n + 1)

/-- `rnA` for a function. -/
def rnAT (f : FVarId → FVarId) : Arg .impure → Arg .impure
  | .fvar x => .fvar (f x)
  | _ => .erased

/-- `rnL` for a function. -/
def rnLT (f : FVarId → FVarId) : LetValue .impure → LetValue .impure
  | .fap g as h => .fap g (as.map (rnAT f)) h
  | .pap g as h => .pap g (as.map (rnAT f)) h
  | .ctor c as h => .ctor c (as.map (rnAT f)) h
  | .fvar g as => .fvar (f g) (as.map (rnAT f))
  | .oproj i x h => .oproj i (f x) h
  | .uproj i x h => .uproj i (f x) h
  | .sproj n o x h => .sproj n o (f x) h
  | v => v

theorem rnAT_eq {m : PM FVarId FVarId} {σ : Rn} (h : SameRn m σ) : rnAT (apT m) = rnA σ := by
  funext a
  cases a <;> simp only [rnAT, rnA, h _]

theorem rnLT_eq {m : PM FVarId FVarId} {σ : Rn} (h : SameRn m σ) (v : LetValue .impure) : rnLT (apT m) v = rnL σ v := by
  cases v <;> simp only [rnLT, rnL, rnAT_eq h, h _]

mutual
/-- `uqC` with a map. -/
def uqCT (m : PM FVarId FVarId) (n : Nat) : Code .impure → Code .impure × Nat
  | .let d k =>
    let r := uqCT (m.insert d.fvarId (uN n)) (n + 1) k
    (.let { d with fvarId := uN n, value := rnLT (apT m) d.value } r.1, r.2)
  | .jp (.mk j b ps t v) k =>
    let r := uqCT (rnBT m (ps.toList.map (·.fvarId)) (n + 1)) (n + 1 + ps.size) v
    let s := uqCT (m.insert j (uN n)) r.2 k
    (if occC (uN n) s.1 then .jp (.mk (uN n) b (rnPl ps.toList (n + 1)).toArray t r.1) s.1 else s.1, s.2)
  | .jmp j as => (.jmp (apT m j) (as.map (rnAT (apT m))), n)
  | .cases (.mk tn t x alts) => let r := uqAsT m n alts; (.cases (.mk tn t (apT m x) r.1), r.2)
  | .return x => (.return (apT m x), n)
  | .uset x i y k h => let r := uqCT m n k; (.uset (apT m x) i (apT m y) r.1 h, r.2)
  | .sset x i o y t k h => let r := uqCT m n k; (.sset (apT m x) i o (apT m y) t r.1 h, r.2)
  | .inc x c b p k h => let r := uqCT m n k; (.inc (apT m x) c b p r.1 h, r.2)
  | .dec x c b p o k h => let r := uqCT m n k; (.dec (apT m x) c b p o r.1 h, r.2)
  | .unreach _ => (.let (erasedU n) (.return (uN n)), n + 1)
  | c => (c, n)

def uqAsT (m : PM FVarId FVarId) (n : Nat) : Array (Alt .impure) → Array (Alt .impure) × Nat
  | ⟨l⟩ => let r := uqAlT m n l; (⟨r.1⟩, r.2)

def uqAlT (m : PM FVarId FVarId) (n : Nat) : List (Alt .impure) → List (Alt .impure) × Nat
  | [] => ([], n)
  | a :: l => let r := uqAT m n a; let s := uqAlT m r.2 l; (r.1 :: s.1, s.2)

def uqAT (m : PM FVarId FVarId) (n : Nat) : Alt .impure → Alt .impure × Nat
  | .ctorAlt i c h => let r := uqCT m n c; (.ctorAlt i r.1 h, r.2)
  | .default c => let r := uqCT m n c; (.default r.1, r.2)
  | .alt x ps c h => (.alt x ps c h, n)
end

mutual
/-- **The pass with a map is `uqC`.** -/
theorem uqCT_eq : ∀ (c : Code .impure) {m : PM FVarId FVarId} {σ : Rn} (n : Nat), SameRn m σ → uqCT m n c = uqC σ n c
  | .let d k, m, σ, n, h => by rw [uqCT, uqC, rnLT_eq h, uqCT_eq k _ (h.insert _ _)]
  | .jp (.mk j b ps t v) k, m, σ, n, h => by rw [uqCT, uqC, uqCT_eq v _ (h.params _ _)]; simp only [uqCT_eq k _ (h.insert _ _)]
  | .jmp j as, m, σ, n, h => by rw [uqCT, uqC, rnAT_eq h, h]
  | .cases (.mk tn t x alts), m, σ, n, h => by rw [uqCT, uqC, uqAsT_eq alts _ h, h]
  | .return x, m, σ, n, h => by rw [uqCT, uqC, h]
  | .uset x i y k _, m, σ, n, h => by rw [uqCT, uqC, uqCT_eq k _ h, h, h]
  | .sset x i o y t k _, m, σ, n, h => by rw [uqCT, uqC, uqCT_eq k _ h, h, h]
  | .inc x c b p k _, m, σ, n, h => by rw [uqCT, uqC, uqCT_eq k _ h, h]
  | .dec x c b p o k _, m, σ, n, h => by rw [uqCT, uqC, uqCT_eq k _ h, h]
  | .unreach _, _, _, _, _ => by rw [uqCT, uqC]
  | .oset .., _, _, _, _ => by simp only [uqCT, uqC]
  | .setTag .., _, _, _, _ => by simp only [uqCT, uqC]
  | .del .., _, _, _, _ => by simp only [uqCT, uqC]

theorem uqAsT_eq : ∀ (l : Array (Alt .impure)) {m : PM FVarId FVarId} {σ : Rn} (n : Nat), SameRn m σ → uqAsT m n l = uqAs σ n l
  | ⟨l⟩, m, σ, n, h => by rw [uqAsT, uqAs, uqAlT_eq l _ h]

theorem uqAlT_eq : ∀ (l : List (Alt .impure)) {m : PM FVarId FVarId} {σ : Rn} (n : Nat), SameRn m σ → uqAlT m n l = uqAl σ n l
  | [], _, _, _, _ => by rw [uqAlT, uqAl]
  | a :: l, m, σ, n, h => by rw [uqAlT, uqAl, uqAT_eq a _ h]; simp only [uqAlT_eq l _ h]

theorem uqAT_eq : ∀ (a : Alt .impure) {m : PM FVarId FVarId} {σ : Rn} (n : Nat), SameRn m σ → uqAT m n a = uqA σ n a
  | .ctorAlt i c _, m, σ, n, h => by rw [uqAT, uqA, uqCT_eq c _ h]
  | .default c, m, σ, n, h => by rw [uqAT, uqA, uqCT_eq c _ h]
  | .alt x ps c _, _, _, _, _ => by rw [uqAT.eq_def, uqA.eq_def]
end

theorem sameR_empty : SameRn .empty List.nil := fun x => by unfold apT; rw [PM.get_empty]; rfl

/-- `uqD` with a map. -/
def uqDT (d : Decl .impure) : Decl .impure := match d.value with
  | .code b => { d with
      params := (rnPl d.params.toList 0).toArray
      value := .code (uqCT (rnBT .empty (declParams d) 0) d.params.size b).1 }
  | .extern _ => d

@[csimp] theorem uqD_csimp : @uqD = @uqDT := by
  funext d
  unfold uqD uqDT
  split
  · rename_i b hb
    rw [hb]
    dsimp only
    rw [uqCT_eq b _ (sameR_empty.params _ _)]
  · rename_i h; rw [h]

def uqPT : List (Decl .impure) → List (Decl .impure) := unfolded% uqP []
@[csimp] theorem uqP_csimp : @uqP = @uqPT := rfl

def nmPT : List (Decl .impure) → List (Decl .impure) := unfolded% nmP []
@[csimp] theorem nmP_csimp : @nmP = @nmPT := rfl

end Middle.Inline.Hyd.Fast
