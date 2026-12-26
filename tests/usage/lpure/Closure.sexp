(impure_program "pg_main_apply"
 (decls
  (decl "PG.quot_id" ((1 tobj) (2 tobj) (3 tobj)) tobj (ret 3))
  (decl "PG.f101" ((104 tobj) (105 tobj)) tobj (cases 104 ((alt (ctor_info "O" 0 0 0 0) (ret 105)) (alt (ctor_info "S" 1 1 0 0) (let 107 tobj (oproj 0 104) (let 108 tobj (fap "PG.f102" ((var 107) (var 105))) (let 109 tobj (ctor (ctor_info "S" 1 1 0 0) ((var 108))) (ret 109))))))))
  (decl "PG.f101.clo" () obj (let 0 obj (pap "PG.f101" ()) (ret 0)))
  (decl "PG.f102" ((112 tobj) (113 tobj)) tobj (cases 112 ((alt (ctor_info "O" 0 0 0 0) (let 115 tobj (ctor (ctor_info "S" 1 1 0 0) ((var 113))) (ret 115))) (alt (ctor_info "S" 1 1 0 0) (let 116 tobj (oproj 0 112) (let 0 tobj (fap "PG.f101" ((var 116) (var 113))) (ret 0)))))))
  (decl "PG.f102.clo" () obj (let 0 obj (pap "PG.f102" ()) (ret 0)))
  (decl "pg_main" () tobj (let 117 tobj (ctor (ctor_info "O" 0 0 0 0) ()) (let 118 tobj (ctor (ctor_info "S" 1 1 0 0) ((var 117))) (let 119 tobj (ctor (ctor_info "S" 1 1 0 0) ((var 118))) (let 120 tobj (ctor (ctor_info "S" 1 1 0 0) ((var 119))) (let 121 tobj (ctor (ctor_info "O" 0 0 0 0) ()) (let 122 tobj (ctor (ctor_info "S" 1 1 0 0) ((var 121))) (let 123 tobj (ctor (ctor_info "S" 1 1 0 0) ((var 122))) (let 0 tobj (fap "PG.f101" ((var 120) (var 123))) (ret 0))))))))))
  (decl "pg_main_apply" ((1 tobj)) tobj (let 2 tobj (fap "pg_main" ()) (let 3 tobj (oproj 0 2) (let 4 tobj (oproj 1 2) (let 5 tobj (ap 3 ((var 4) (var 1))) (ret 5)))))))
 (externs)
 (inductives)
 (expected erased))
