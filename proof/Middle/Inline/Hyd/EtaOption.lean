import Lean

/-!
# The option `hydropus.eta`

It has a module of its own, which imports only Lean, so that `Hydropus/Config.lean` can import it: then `set_option hydropus.eta false` is known in
a file with the command `#hydropus`. The compiler reads the option by its name (`etaOn`), not through the constant `hydropus.eta`: the command loads
the compiler into an environment in which no `initialize` has run (`Hydropus/Load.lean`).
-/

register_option hydropus.eta : Bool := {
  defValue := true
  descr := "a recursive function that is used with too few arguments is η-expanded there, and keeps its recursive body"
}

/-- The value of the option `hydropus.eta`, by its name. `PrepTest.lean` compares the name and the default with those of the option. -/
def RCBDriver.etaOn (o : Lean.Options) : Bool := o.get `hydropus.eta true
