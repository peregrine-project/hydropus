(impure_program "pg_main_apply"
 (decls
  (decl "PG.quot_id" ((1 tobj) (2 tobj) (3 tobj)) tobj (ret 3))
  (decl "PG.f101" ((103 tobj) (104 tobj)) tobj (cases 104 ((alt (ctor_info "O" 0 0 0 0) (ret 103)) (alt (ctor_info "S" 1 1 0 0) (let 105 tobj (oproj 0 104) (let 106 tobj (fap "PG.f101" ((var 103) (var 105))) (let 107 tobj (ctor (ctor_info "S" 1 1 0 0) ((var 106))) (ret 107))))))))
  (decl "PG.f101.clo" () obj (let 0 obj (pap "PG.f101" ()) (ret 0)))
  (decl "pg_main" () tobj (let 109 tobj (ctor (ctor_info "O" 0 0 0 0) ()) (let 110 tobj (ctor (ctor_info "S" 1 1 0 0) ((var 109))) (let 111 tobj (ctor (ctor_info "S" 1 1 0 0) ((var 110))) (let 112 tobj (ctor (ctor_info "O" 0 0 0 0) ()) (let 113 tobj (ctor (ctor_info "S" 1 1 0 0) ((var 112))) (let 0 tobj (fap "PG.f101" ((var 111) (var 113))) (ret 0))))))))
  (decl "pg_main_apply" ((1 tobj)) tobj (let 2 tobj (fap "pg_main" ()) (let 3 tobj (oproj 0 2) (let 4 tobj (oproj 1 2) (let 5 tobj (ap 3 ((var 4) (var 1))) (ret 5)))))))
 (externs)
 (inductives)
 (expected erased))
