/-!
# The C sources of the run-time system, as texts

The directory `runtime` is an input of this library in the lakefile, so a change of a C file rebuilds this module and what imports it.
-/

namespace Hydropus

/-- The source of the run-time system. -/
def runtimeSource : String := include_str "../runtime/hydropus_rt.c"

/-- The driver for input and output, which `runtimeSource` includes with `HYDROPUS_IO` not 0. -/
def ioSource : String := include_str "../runtime/hydropus_io.c"

/-- The operations of a program with first-order types, which `ioSource` includes with `HYDROPUS_IO` 3 or 4. -/
def entrySource : String := include_str "../runtime/hydropus_entry.c"

/-- The functions of a library, which `runtimeSource` includes with `HYDROPUS_IO=4`. -/
def libSource : String := include_str "../runtime/hydropus_lib.c"

end Hydropus
