; by hand: a closure record as lean-ir writes a function; pg_main_apply n = n * n + 1
(impure_program "pg_main_apply"
 (decls
  (decl "sq" ((1 tobj) (2 tobj)) tobj
   (let 3 tobj (fap "Nat.mul" ((var 2) (var 2))) (let 4 tobj (lit_nat 1) (let 5 tobj (fap "Nat.add" ((var 3) (var 4))) (ret 5)))))
  (decl "pg_main" () tobj (let 1 obj (pap "sq" ()) (let 2 tobj (ctor (ctor_info "clo" 0 2 0 0) ((var 1) erased)) (ret 2))))
  (decl "pg_main_apply" ((1 tobj)) tobj (let 2 tobj (fap "pg_main" ()) (let 3 tobj (oproj 0 2) (let 4 tobj (oproj 1 2) (let 5 tobj (ap 3 ((var 4) (var 1))) (ret 5)))))))
 (externs)
 (inductives)
 (expected erased))
