import Middle.E2E.NbeLits
namespace KleeneReal.Nbe
theorem run.out : (match Erasure.erasePureD nfU.src.view nfU.src.cfg run.decls nfU.src.e with | .ok (.untyped lenv (some tb), _) => some (lenv, tb) | _ => none) =
    some (run.lenv, run.tb) := by krfl
end KleeneReal.Nbe
