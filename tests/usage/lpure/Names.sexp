; by hand: functions with the names of functions of C. The calls have the types that LLVM knows for `strstr` and `strcpy`, at one variable twice, which it would
; replace by the variable; a second `main` does not link, and `exit` and `free` are functions that the run-time system calls. The value is 26 + 26 + 25 + 1 = 78
(impure_program "start"
 (decls
  (decl "main" ((1 tobj)) tobj
   (let 3 tobj (fap "Nat.mul" ((var 1) (var 1))) (let 4 tobj (lit_nat 1) (let 5 tobj (fap "Nat.add" ((var 3) (var 4))) (ret 5)))))
  (decl "strstr" ((1 tobj) (2 tobj)) tobj
   (let 3 tobj (fap "Nat.mul" ((var 1) (var 2))) (let 4 tobj (lit_nat 1) (let 5 tobj (fap "Nat.add" ((var 3) (var 4))) (ret 5)))))
  (decl "strcpy" ((1 tobj) (2 tobj)) tobj (let 3 tobj (fap "Nat.mul" ((var 1) (var 2))) (ret 3)))
  (decl "exit" ((1 tobj)) tobj (let 4 tobj (lit_nat 1) (let 5 tobj (fap "Nat.add" ((var 1) (var 4))) (ret 5))))
  (decl "free" ((1 tobj) (2 tobj)) tobj (let 3 tobj (fap "Nat.add" ((var 1) (var 2))) (ret 3)))
  (decl "start" () tobj
   (let 1 tobj (lit_nat 5)
   (let 2 tobj (fap "main" ((var 1)))
   (let 3 tobj (fap "strstr" ((var 1) (var 1)))
   (let 4 tobj (fap "strcpy" ((var 1) (var 1)))
   (let 5 tobj (fap "exit" ((var 4)))
   (let 6 tobj (fap "free" ((var 2) (var 3)))
   (let 7 tobj (fap "free" ((var 6) (var 5)))
   (ret 7))))))))))
 (externs)
 (inductives)
 (expected erased))
