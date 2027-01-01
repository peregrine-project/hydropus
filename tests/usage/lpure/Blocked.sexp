; by hand: the program calls the builtin `Prim.subShift` in a loop, so that the optimiser does not compute it, and has a function with a name that the pass
; `kernels` needs. The loop goes from 100000 to 12499, 1562 and 195 with the subtraction of 3, 2 and 1 and the shift by 3; the value is 196
(impure_program "start"
 (decls
  (decl "hyd.kern.subShift" ((1 tobj)) tobj (let 4 tobj (lit_nat 1) (let 5 tobj (fap "Nat.add" ((var 1) (var 4))) (ret 5))))
  (decl "go" ((1 tobj) (2 tobj)) tobj
   (let 3 tobj (lit_nat 0)
   (let 4 u8 (fap "Nat.beq" ((var 1) (var 3)))
   (cases 4 ((alt (ctor_info "Bool.false" 0 0 0 0)
     (let 5 tobj (lit_nat 3)
     (let 6 tobj (fap "Prim.subShift" ((var 2) (var 1) (var 5)))
     (let 7 tobj (lit_nat 1)
     (let 8 tobj (fap "Nat.sub" ((var 1) (var 7)))
     (let 9 tobj (fap "go" ((var 8) (var 6)))
     (ret 9)))))))
    (alt (ctor_info "Bool.true" 1 0 0 0) (ret 2)))))))
  (decl "start" () tobj
   (let 1 tobj (lit_nat 3) (let 2 tobj (lit_nat 100000)
   (let 3 tobj (fap "go" ((var 1) (var 2))) (let 4 tobj (fap "hyd.kern.subShift" ((var 3))) (ret 4)))))))
 (externs)
 (inductives)
 (expected erased))
