(impure_program "pg_main_apply"
 (decls
  (decl "PG.quot_id" ((1 tobj) (2 tobj) (3 tobj)) tobj (ret 3))
  (decl "PG.f101" ((104 tobj)) tobj (cases 104 ((alt (ctor_info "O" 0 0 0 0) (let 105 tobj (ctor (ctor_info "false" 0 0 0 0) ()) (ret 105))) (alt (ctor_info "S" 1 1 0 0) (let 106 tobj (oproj 0 104) (let 0 tobj (fap "PG.f102" ((var 106))) (ret 0)))))))
  (decl "PG.f101.clo" () obj (let 0 obj (pap "PG.f101" ()) (ret 0)))
  (decl "PG.f102" ((108 tobj)) tobj (cases 108 ((alt (ctor_info "O" 0 0 0 0) (let 109 tobj (ctor (ctor_info "true" 1 0 0 0) ()) (ret 109))) (alt (ctor_info "S" 1 1 0 0) (let 110 tobj (oproj 0 108) (let 0 tobj (fap "PG.f101" ((var 110))) (ret 0)))))))
  (decl "PG.f102.clo" () obj (let 0 obj (pap "PG.f102" ()) (ret 0)))
  (decl "pg_main" () tobj (let 112 tobj (ctor (ctor_info "O" 0 0 0 0) ()) (let 113 tobj (ctor (ctor_info "S" 1 1 0 0) ((var 112))) (let 114 tobj (ctor (ctor_info "S" 1 1 0 0) ((var 113))) (let 0 tobj (fap "PG.f101" ((var 114))) (ret 0))))))
  (decl "pg_main_apply" ((1 tobj)) tobj (let 2 tobj (fap "pg_main" ()) (let 3 tobj (oproj 0 2) (let 4 tobj (oproj 1 2) (let 5 tobj (ap 3 ((var 4) (var 1))) (ret 5)))))))
 (externs)
 (inductives)
 (expected erased))
