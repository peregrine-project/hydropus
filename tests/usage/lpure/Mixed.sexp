; by hand: the program returns the number 7, and its function can return an object too, so the compiler cannot tell whether the result is a number. The loop keeps the
; optimiser from computing the call
(impure_program "start"
 (decls
  (decl "go" ((1 tobj) (2 tobj)) tobj
   (let 3 tobj (lit_nat 0)
   (let 4 u8 (fap "Nat.beq" ((var 1) (var 3)))
   (cases 4 ((alt (ctor_info "Bool.false" 0 0 0 0)
     (let 5 tobj (lit_nat 1)
     (let 6 tobj (fap "Nat.sub" ((var 1) (var 5)))
     (let 7 tobj (fap "go" ((var 6) (var 2)))
     (ret 7)))))
    (alt (ctor_info "Bool.true" 1 0 0 0)
     (let 8 u8 (fap "Nat.beq" ((var 2) (var 3)))
     (cases 8 ((alt (ctor_info "Bool.false" 0 0 0 0) (let 9 tobj (ctor (ctor_info "S" 1 1 0 0) ((var 2))) (ret 9)))
      (alt (ctor_info "Bool.true" 1 0 0 0) (let 10 tobj (lit_nat 7) (ret 10))))))))))))
  (decl "start" () tobj
   (let 1 tobj (lit_nat 3) (let 2 tobj (lit_nat 0)
   (let 3 tobj (fap "go" ((var 1) (var 2))) (ret 3))))))
 (externs)
 (inductives)
 (expected erased))
