import Middle.ComposeK.Iface18.Repl

/-!
# The benchmark `rbmap_beans`

The text of `benchmarks/FromLeanCommon/rbmap_beans.lean`, unchanged, compiled by Lean with
`backward.match.sparseCases false` (see `ProgsCF.lean`). As in `Iface18/ReplCF.lean`, theorems behind the
comparisons and behind `Nat.mod` have other proofs of the same statements.

Counterpart: none (a test program).
-/

open Lean Erasure EraseProof Middle.FrontProg.Inst Middle.FrontProg.Closed
  Middle.FrontProg.Closed.Inst
open EraseProof.Machine EraseProof.MachineEnv EraseProof.Machine.NV EraseProof.MachineEnv.DivRepl

namespace Middle.ComposeK.Iface19

/-! ## The text of the benchmark -/

namespace RB

set_option backward.match.sparseCases false
-- Lean's default, which this library switches off: the benchmark binds `σ` implicitly.
set_option autoImplicit true

namespace RBMapBeans

inductive Color
  | red | black

inductive Tree where
  | leaf
  | node : Color → Tree → Nat → Bool → Tree → Tree

def fold (f : Nat → Bool → σ → σ) : Tree → σ → σ
  | .leaf,           b => b
  | .node _ l k v r, b => fold f r (f k v (fold f l b))

@[inline]
def balance1 : Nat → Bool → Tree → Tree → Tree
  | kv, vv, t, .node _ (.node .red l kx vx r₁) ky vy r₂   => .node .red (.node .black l kx vx r₁) ky vy (.node .black r₂ kv vv t)
  | kv, vv, t, .node _ l₁ ky vy (.node .red l₂ kx vx r)   => .node .red (.node .black l₁ ky vy l₂) kx vx (.node .black r kv vv t)
  | kv, vv, t, .node _ l  ky vy r                         => .node .black (.node .red l ky vy r) kv vv t
  | _,  _,  _, _                                          => .leaf

@[inline]
def balance2 : Tree → Nat → Bool → Tree → Tree
  | t, kv, vv, .node _ (.node .red l kx₁ vx₁ r₁) ky vy r₂  => .node .red (.node .black t kv vv l) kx₁ vx₁ (.node .black r₁ ky vy r₂)
  | t, kv, vv, .node _ l₁ ky vy (.node .red l₂ kx₂ vx₂ r₂) => .node .red (.node .black t kv vv l₁) ky vy (.node .black l₂ kx₂ vx₂ r₂)
  | t, kv, vv, .node _ l ky vy r                           => .node .black t kv vv (.node .red l ky vy r)
  | _, _,  _,  _                                           => .leaf

def isRed : Tree → Bool
  | .node .red .. => true
  | _             => false

def ins (kx : Nat) (vx : Bool) : Tree → Tree
  | .leaf => .node .red .leaf kx vx .leaf
  | .node .red a ky vy b =>
    (if kx < ky then .node .red (ins kx vx a) ky vy b
     else if kx = ky then .node .red a kx vx b
     else .node .red a ky vy (ins kx vx b))
  | .node .black a ky vy b =>
      if kx < ky then
        (if isRed a then balance1 ky vy b (ins kx vx a)
         else .node .black (ins kx vx a) ky vy b)
      else if kx = ky then .node .black a kx vx b
      else if isRed b then balance2 a ky vy (ins kx vx b)
      else .node .black a ky vy (ins kx vx b)

def setBlack : Tree → Tree
  | .node _ l k v r   => .node .black l k v r
  | e                 => e

def insert (k : Nat) (v : Bool) (t : Tree) : Tree :=
  if isRed t then setBlack (ins k v t)
  else ins k v t

def mkMapAux : Nat → Tree → Tree
  | 0,   m => m
  | n+1, m => mkMapAux n (insert n (n % 10 = 0) m)

def mkMap (n : Nat) :=
  mkMapAux n .leaf

end RBMapBeans

def rbmap_beans (n: Nat): Nat :=
  let m := RBMapBeans.mkMap n
  let v := RBMapBeans.fold (fun _ v r => if v then r + 1 else r) m 0
  v

end RB

/-! ## The source -/

open Middle.ComposeK.Iface16 Middle.ComposeK.Iface18

/-- The benchmark. -/
def rbBeansB (n : Nat) : Nat := RB.rbmap_beans n

set_option maxRecDepth 40000 in
#k16 rbBeansB 2

set_option maxRecDepth 40000 in
#repl_prog rsT := Middle.ComposeK.Iface19.rbBeansBRoot
  (Nat.zero_le EraseProof.MachineEnv.DivRepl.zero_le)
  (Nat.succ_le_succ EraseProof.MachineEnv.DivRepl.succ_le_succ)
  (Nat.le_of_ble_eq_true EraseProof.MachineEnv.DivRepl.le_of_ble_eq_true)
  (Nat.ble_self_eq_true EraseProof.MachineEnv.DivRepl.ble_self_eq_true)
  (Nat.ble_succ_eq_true EraseProof.MachineEnv.DivRepl.ble_succ_eq_true)
  (Nat.ble_eq_true_of_le EraseProof.MachineEnv.DivRepl.ble_eq_true_of_le)
  (noConfusion_of_Nat.aux EraseProof.MachineEnv.DivRepl.noConfusion_aux)
  (Nat.eq_of_beq_eq_true Middle.ComposeK.Iface18.eqOfBeq)
  (Nat.ne_of_beq_eq_false Middle.ComposeK.Iface18.neOfBeq)
  (Nat.le_trans EraseProof.MachineEnv.DivRepl.le_trans)
  (Nat.pred_le_pred EraseProof.MachineEnv.DivRepl.pred_le_pred)
  (Nat.pred_le EraseProof.MachineEnv.DivRepl.pred_le)
  (Nat.not_succ_le_self EraseProof.MachineEnv.DivRepl.not_succ_le_self)
  (Nat.sub_lt EraseProof.MachineEnv.DivRepl.sub_lt)
  (Nat.div_rec_lemma EraseProof.MachineEnv.DivRepl.div_rec_lemma)

/-- The declarations of the view of `rbBeansB`. -/
def rsD : List ConstantInfo := replDecls rsT_R rsT_drop rbBeansBP_decls

/-- `rbBeansB 2`. -/
def rsP : FrontSrc :=
  ⟨rbBeansBP_names.filter fun n => !rsT_drop.contains n,
    viewOf rsD rbBeansBP_ext rbBeansBP_inl, cfgK, atN ``rbBeansB 2⟩

end Middle.ComposeK.Iface19
