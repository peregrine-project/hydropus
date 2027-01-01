/* The driver for programs with input and output. `hydropus_rt.c` includes this file when HYDROPUS_IO is not 0.
 *
 *   HYDROPUS_IO=1  `passB.main` is a function on numbers. The program is run as `prog N` and prints its value at N.
 *   HYDROPUS_IO=2  `passB.main` is `kit t` for a tree `t` (proof/Hydropus/IO/Tree.lean). The driver performs the operations of the tree
 *                  and prints its result.
 *   HYDROPUS_IO=3  as 2, for a program with arguments and a result of first-order types: `hydropus_entry.c` has the operations.
 *   HYDROPUS_IO=4  as 3, for an object file with functions: `hydropus_lib.c` has the functions.
 *
 * The calls are those of `runObs` and `drive` in proof/Hydropus/IO/Run.lean, in the same order, through `pg_apply_1`, `pg_inc` and
 * `pg_dec`. The driver reads no object: it applies closures and looks at numbers, which are words. A call of `pg_apply_1` takes a
 * reference to the closure and one to the argument, and gives one to the result. The theorems about `runObs` and
 * `drive` are in proof/Hydropus/IO/Open.lean. No theorem says that this C code implements them.
 *
 * Operations, by their code; the names are those of Tree.lean. Each gets a response, which is a number below 2^63:
 *   0  opPut: print the argument on a line; the response is 0.
 *   1  opGet: read a number from standard input; it is the response. At the end of the input there is no response, and the program stops.
 *   2  opGetEnd: read a number n or find the end of the input: the response is n + 1, and 0 at the end.
 * Any other code stops the program. A number is a sequence of decimal digits, and white space separates numbers. The argument of an
 * operation 1 or 2 is not used.
 *
 * Exit codes beside those of `hydropus_rt.c`: 6 a number of the program for the driver is 2^63 or more; 7 a response or the argument is
 * 2^63 or more or no number; 8 there is no response (end of input); 9 the operation is not supported; 10 the output cannot be written.
 * When the driver stops, it first gives back what it holds. */
#include <ctype.h>

#if !HYDROPUS_OWN_NUMBERS
#error "a program with input and output needs the module with its own number functions"
#endif

extern void *pg_apply_1(void *c, void *x) __asm__("pg_apply_1");
extern void *pg_inc(void *v) __asm__("pg_inc");
extern void *pg_dec(void *v) __asm__("pg_dec");

#define IO_LIMIT ((uint64_t)1 << 63)

static int io_code; /* the exit code of the driver */

static inline void *io_box(uint64_t n) { return (void *)(uintptr_t)(2 * n + 1); } /* n < 2^63 */

static void io_stop(int code, const char *why) {
  fflush(stdout);
  fprintf(stderr, "hydropus: %s\n", why);
  io_code = code;
}

/* A decimal number below 2^63, digit by digit. `io_digit` is false if the number is too large or `c` is no digit. */
static int io_digit(uint64_t *n, int c, const char *what) {
  if (!isdigit(c)) { fflush(stdout); fprintf(stderr, "hydropus: %s is no number\n", what); io_code = 7; return 0; }
  uint64_t d = (uint64_t)(c - '0');
  if (*n > (IO_LIMIT - 1 - d) / 10) { fflush(stdout); fprintf(stderr, "hydropus: %s is 2^63 or more\n", what); io_code = 7; return 0; }
  *n = 10 * *n + d;
  return 1;
}

#if HYDROPUS_IO == 1

static uint64_t io_argument;

static int io_arguments(int argc, char **argv) {
  if (argc != 2 || !argv[1][0]) {
    fprintf(stderr, "hydropus: this program takes one argument, a number\n");
    return 7;
  }
  for (const char *s = argv[1]; *s; s++)
    if (!io_digit(&io_argument, (unsigned char)*s, "the argument")) return io_code;
  return 0;
}

static void io_run(void) {
  void *main_closure = program_main();
  result = pg_apply_1(main_closure, io_box(io_argument));
}

/* The value is printed and given back. */
static int io_end(void) {
  int code = print_result(result);
  pg_dec(result);
  if (!code && (fflush(stdout) || ferror(stdout))) { fprintf(stderr, "hydropus: the output cannot be written\n"); code = 10; }
  return code;
}

#else

/* `io_operation`, and what happens before the program starts (`io_begin`: 0 if it does not start), with its result, and after it. */
#if HYDROPUS_IO >= 3
#include "hydropus_entry.c"
#else

static int io_begin(void) { return 1; }
static void io_finish(void) {}
static void io_result(uint64_t a) {
  if (printf("%" PRIu64 "\n", a) < 0) io_stop(10, "the output cannot be written");
}

static int io_arguments(int argc, char **argv) {
  (void)argv;
  if (argc == 1) return 0;
  fprintf(stderr, "hydropus: this program takes no argument; it reads numbers from standard input\n");
  return 7;
}

/* The next number of the input: 1 with the number in `*n`, 0 at the end of the input, -1 if it is refused. */
static int io_read(uint64_t *n) {
  fflush(stdout); /* what the program has printed is visible before it waits */
  int c;
  do c = getchar(); while (c != EOF && isspace(c));
  if (c == EOF) {
    if (!ferror(stdin)) return 0;
    io_stop(7, "the input cannot be read");
    return -1;
  }
  *n = 0;
  do {
    if (!io_digit(n, c, "a response")) return -1;
    c = getchar();
  } while (c != EOF && !isspace(c));
  return 1;
}

/* The operation `code` at `arg`: 1 with its response in `*r`, or 0 if the driver stops. */
static int io_operation(uint64_t code, uint64_t arg, uint64_t *r) {
  uint64_t n;
  int got;
  switch (code) {
  case 0:
    if (printf("%" PRIu64 "\n", arg) < 0) { io_stop(10, "the output cannot be written"); return 0; }
    *r = 0;
    return 1;
  case 1:
    got = io_read(&n);
    if (got == 0) io_stop(8, "there is no response: the input has ended");
    if (got != 1) return 0;
    *r = n;
    return 1;
  case 2:
    got = io_read(&n);
    if (got < 0) return 0;
    if (got && n == IO_LIMIT - 1) { io_stop(7, "a response is 2^63 or more"); return 0; } /* n + 1 is the response */
    *r = got ? n + 1 : 0;
    return 1;
  default:
    io_stop(9, "the program asks for an operation that is not supported");
    return 0;
  }
}

#endif

/* `Tree.ask t i`, where `ask` and `t` keep their references. 0 if the answer is no word, which is given back. */
static int io_ask(void *ask, void *t, uint64_t i, uint64_t *n) {
  pg_inc(ask);
  pg_inc(t);
  void *g = pg_apply_1(ask, t);
  void *v = pg_apply_1(g, io_box(i));
  if ((uintptr_t)v & 1) {
    *n = (uint64_t)((uintptr_t)v >> 1);
    return 1;
  }
  pg_dec(v);
  io_stop(6, "a number of the program is 2^63 or more");
  return 0;
}

/* `drive`. The loop has the reference to the tree `t`, and keeps those to the closure `k` of `main` and to `ask`. */
static void io_run(void) {
  if (!io_begin()) return;
  void *k = program_main();
  pg_inc(k);
  pg_inc(k);
  void *t = pg_apply_1(k, io_box(0));
  void *ask = pg_apply_1(k, io_box(1));
  for (;;) {
    uint64_t kind, a, r;
    if (!io_ask(ask, t, 0, &kind) || !io_ask(ask, t, 1, &a)) break;
    if (kind == 0) {
      io_result(a);
      break;
    }
    if (!io_operation(kind - 1, a, &r)) break;
    pg_inc(k);
    void *next = pg_apply_1(k, io_box(2));
    void *g = pg_apply_1(next, t);
    g = pg_apply_1(g, io_box(r));
    t = pg_apply_1(g, io_box(0));
  }
  pg_dec(t);
  pg_dec(ask);
  pg_dec(k);
  io_finish();
}

static int io_end(void) {
  if (!io_code && (fflush(stdout) || ferror(stdout))) io_stop(10, "the output cannot be written");
  return io_code;
}

#endif
