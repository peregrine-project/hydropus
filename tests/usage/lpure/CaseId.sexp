(impure_program "pg_main_apply"
 (decls
  (decl "PG.quot_id" ((1 tobj) (2 tobj) (3 tobj)) tobj (ret 3))
  (decl "PG.f101" ((103 tobj)) tobj (cases 103 ((alt (ctor_info "Some" 1 1 0 0) (let 104 tobj (ctor (ctor_info "_" 0 0 0 0) ()) (let 105 tobj (ctor (ctor_info "Some" 1 1 0 0) ((var 104))) (ret 105)))) (alt (ctor_info "None" 0 0 0 0) (let 106 tobj (ctor (ctor_info "None" 0 0 0 0) ()) (ret 106))))))
  (decl "PG.f101.clo" () obj (let 0 obj (pap "PG.f101" ()) (ret 0)))
  (decl "pg_main" () tobj (let 107 tobj (ctor (ctor_info "O" 0 0 0 0) ()) (let 108 tobj (ctor (ctor_info "S" 1 1 0 0) ((var 107))) (let 109 tobj (ctor (ctor_info "O" 0 0 0 0) ()) (let 110 tobj (ctor (ctor_info "S" 1 1 0 0) ((var 109))) (let 111 tobj (ctor (ctor_info "S" 1 1 0 0) ((var 110))) (let 112 tobj (ctor (ctor_info "S" 1 1 0 0) ((var 111))) (let 113 tobj (ctor (ctor_info "S" 1 1 0 0) ((var 112))) (let 114 tobj (ctor (ctor_info "S" 1 1 0 0) ((var 113))) (let 115 tobj (ctor (ctor_info "Some" 1 1 0 0) ((var 114))) (let 117 tobj (fap "PG.f101" ((var 115))) (cases 117 ((alt (ctor_info "Some" 1 1 0 0) (ret 108)) (alt (ctor_info "None" 0 0 0 0) (let 118 tobj (ctor (ctor_info "O" 0 0 0 0) ()) (ret 118))))))))))))))))
  (decl "pg_main_apply" ((1 tobj)) tobj (let 2 tobj (fap "pg_main" ()) (let 3 tobj (oproj 0 2) (let 4 tobj (oproj 1 2) (let 5 tobj (ap 3 ((var 4) (var 1))) (ret 5)))))))
 (externs)
 (inductives)
 (expected erased))
