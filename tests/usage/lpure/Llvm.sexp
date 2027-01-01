; by hand: a function with a name that LLVM keeps for its own functions; the value is 26
(impure_program "main"
 (decls
  (decl "llvm.foo" ((1 tobj)) tobj
   (let 3 tobj (fap "Nat.mul" ((var 1) (var 1))) (let 4 tobj (lit_nat 1) (let 5 tobj (fap "Nat.add" ((var 3) (var 4))) (ret 5)))))
  (decl "main" () tobj (let 1 tobj (lit_nat 5) (let 2 tobj (fap "llvm.foo" ((var 1))) (ret 2)))))
 (externs)
 (inductives)
 (expected erased))
