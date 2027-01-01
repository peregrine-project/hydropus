import Hydropus.Write

/-!
# The executable of a fold

`foldDriver` is the C driver for the observation `foldObs ws` (`FoldWord.lean`): it reads the words `ws` from standard input and prints the number. It makes
the calls of `runObs` in the same order. **No theorem says that this C code implements `runObs`**: it is trusted, with the run-time system, `clang`, the linker
and the machine. `writeFold` links it with a module.
-/

set_option autoImplicit false

namespace Hydropus.IO.Fold
open Hydropus

/-- The file that `runtimeSource` includes with `HYDROPUS_IO=1`, for a fold. -/
def foldDriver : String := "#include <ctype.h>
extern void *pg_apply_1(void *c, void *x) __asm__(\"pg_apply_1\");
extern void *pg_dec(void *v) __asm__(\"pg_dec\");
static inline void *io_box(uint64_t n) { return (void *)(uintptr_t)(2 * n + 1); } /* n < 2^63 */
static uint64_t *io_words;
static size_t io_count;

/* The words are decimal numbers below 2^63, with one white space after each. */
static int io_arguments(int argc, char **argv) {
  (void)argc; (void)argv;
  size_t room = 1024;
  io_words = malloc(room * sizeof *io_words);
  uint64_t n = 0;
  int some = 0;
  for (int c; io_words && (c = getchar()) != EOF;) {
    if (isdigit(c)) {
      uint64_t d = (uint64_t)(c - '0');
      if (n > ((((uint64_t)1 << 63) - 1) - d) / 10) { fprintf(stderr, \"hydropus: a word is 2^63 or more\\n\"); return 7; }
      n = 10 * n + d;
      some = 1;
    } else if (isspace(c) && some) {
      if (io_count == room) { room *= 2; io_words = realloc(io_words, room * sizeof *io_words); if (!io_words) break; }
      io_words[io_count++] = n;
      n = 0;
      some = 0;
    } else { fprintf(stderr, \"hydropus: the input is no list of numbers\\n\"); return 7; }
  }
  if (!io_words || some || ferror(stdin)) { fprintf(stderr, \"hydropus: the input cannot be read\\n\"); return 7; }
  return 0;
}

/* `runObs` at `foldObs ws`: `main 2`, then `main 1` for each word, the last one first, then the first state, then the words. */
static void io_run(void) {
  void *read = pg_apply_1(program_main(), io_box(2));
  void **step = malloc((io_count + 1) * sizeof *step);
  if (!step) { fprintf(stderr, \"hydropus: no memory\\n\"); exit(5); }
  for (size_t i = io_count; i-- > 0;) step[i] = pg_apply_1(program_main(), io_box(1));
  void *s = pg_apply_1(program_main(), io_box(0));
  for (size_t i = 0; i < io_count; i++) s = pg_apply_1(pg_apply_1(step[i], s), io_box(io_words[i]));
  result = pg_apply_1(read, s);
}

static int io_end(void) {
  int code = print_result(result);
  pg_dec(result);
  return !code && fflush(stdout) ? 10 : code;
}
"

/-- The executable of the module `o` with `foldDriver`, written to `file`. -/
def writeFold (o : Output) (file : System.FilePath) : M Unit := do
  let c : Config := { io := .function }
  unless o.whole do throw (.refused ⟨"fold", "not a whole module"⟩)
  let names : List String := ["clang-21", "clang-20", "clang-19", "clang-18", "/usr/bin/clang", "/usr/local/bin/clang", "clang"]
  let some clang ← findTool "HYDROPUS_CLANG" names | throw (.missing "clang" "Version 18 or later is needed.")
  ExceptT.mk <| IO.FS.withTempDir fun dir => ExceptT.run (m := _root_.IO) do
    let f := fun (n : String) => (dir / n).toString
    writeLlvm c (t := .llvm) (by decide) (← acceptOutput c .llvm o) (f "prog.ll")
    IO.FS.writeFile (f "rt.c") runtimeSource
    IO.FS.writeFile (f "hydropus_io.c") foldDriver
    discard <| call clang #["-O2", "-Wno-override-module", "-fverify-intermediate-code", "-c", f "prog.ll", "-o", f "prog.o"]
    discard <| call clang #["-O2", "-DHYDROPUS_OWN_NUMBERS=1", "-DHYDROPUS_KERNELS=1", "-DHYDROPUS_IO=1", "-c", f "rt.c", "-o", f "rt.o"]
    discard <| call clang #["-o", file.toString, f "prog.o", f "rt.o", "-lpthread"]

/-- Runs the executable at the words `ws`. -/
def runFold (exe : System.FilePath) (ws : List Nat) : _root_.IO (Option Nat) := do
  let input := ws.foldl (fun s w => (s ++ toString w).push '\n') ""
  let r ← _root_.IO.Process.output { cmd := exe.toString } (some input)
  unless r.exitCode == 0 do throw <| _root_.IO.userError s!"the compiled checker: exit code {r.exitCode}: {r.stderr}"
  return r.stdout.trimAscii.toString.toNat?

end Hydropus.IO.Fold
