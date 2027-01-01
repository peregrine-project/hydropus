import LcnfProof.PassBN.WAr

/-!
# The bound on the size of a definition before pass B

`sizeEB` (`LcnfProof/PassBN/WfBC.lean`) refused every definition of `2 ^ 15` nodes or more. The bound came from a proof only: the number of nodes bounds
the free variables of a lifted function, hence its parameters. `sizeOK` also accepts a definition of any number of nodes with fewer than `2 ^ 16` nested binders
(`arB_passBOut` is the theorem).

* `sizeOK_of_size`: everything accepted before is accepted.
* `sizeOK_table`: a list of terms without binders, of any length, is accepted; `size_table`: such a list has more nodes than elements.
-/

open Lean EraseProof
open LcnfProof.PassB.N.WfB

namespace Middle.Inline.Accept

/-- The old bound implies the new one. -/
theorem sizeOK_of_size {t : LBTerm} (h : Middle.size t < 2 ^ 15) : sizeOK t = true := by
  simp only [sizeOK, h, decide_true, Bool.true_or]

/-- The list of `ts` built by the constructor `cons` with one parameter `□`, ended by `nil`. -/
def table (cons nil : LBTerm) (ts : List LBTerm) : LBTerm := ts.foldr (fun t r => .app (.app (.app cons .box) t) r) nil

theorem depth_table {cons nil : LBTerm} (hc : depth cons = 0) (hn : depth nil = 0) :
    ∀ {ts : List LBTerm}, (∀ t ∈ ts, depth t = 0) → depth (table cons nil ts) = 0
  | [], _ => hn
  | t :: ts, h => by
    have h1 := h t (by simp)
    have h2 := depth_table hc hn (ts := ts) fun u hu => h u (by simp [hu])
    simp only [table, List.foldr_cons, depth, hc, h1] at h2 ⊢
    omega

theorem size_table {cons nil : LBTerm} : ∀ {ts : List LBTerm}, ts.length ≤ Middle.size (table cons nil ts)
  | [] => by simp
  | t :: ts => by
    have := size_table (cons := cons) (nil := nil) (ts := ts)
    simp only [table, List.foldr_cons, Middle.size, List.length_cons] at this ⊢
    omega

/-- **A table of literals of any length passes the bound**, for any constructors and any elements without binders. -/
theorem sizeOK_table {cons nil : LBTerm} (hc : depth cons = 0) (hn : depth nil = 0) {ts : List LBTerm} (h : ∀ t ∈ ts, depth t = 0) :
    sizeOK (table cons nil ts) = true := by
  simp only [sizeOK, depth_table hc hn h, Nat.two_pow_pos, decide_true, Bool.or_true]

/-- The old bound refused the tables of `2 ^ 15` elements and more. -/
theorem table_refused_before {cons nil : LBTerm} {ts : List LBTerm} (h : 2 ^ 15 ≤ ts.length) : ¬ Middle.size (table cons nil ts) < 2 ^ 15 := by
  have := size_table (cons := cons) (nil := nil) (ts := ts)
  omega

end Middle.Inline.Accept
