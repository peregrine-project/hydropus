/* The run-time system of Hydropus, for one compiled program (Linux, x86-64 and AArch64).
 *
 * A program is a module with the entry point `passB.main`, a function without arguments that returns a Lean object. The
 * module calls the functions below, and the arithmetic of Lean's own run-time system (libleanrt, with GMP) for numbers of
 * 2^63 or more.
 *
 * Functions that the correctness theorems specify:
 *
 *   pg_alloc        returns fresh memory. Model: `pgAlloc` (`RcRt.alloc`, proof/Middle/RouteRR/Rc0/Emit.lean).
 *   pg_free         takes back an object. Model: `pgFreeModel` (`RcRt.free`, same file).
 *   pg_unsupported  is a failure of the run-time system: the theorems say "or the run-time system fails".
 *   pg_free_big     takes back a large number. It is a function of the linked side (`RcRt.ext`).
 *   lean_nat_big_*, lean_nat_overflow_mul and the other lean_* functions belong to Lean's run-time system. Their models are
 *                   in `RuntimeSpec` (proof/Middle/Contract/Bump.lean: `RuntimeContract.numbers`).
 *
 * The models are assumptions: no theorem says that this C code implements them. The function `main`, the size of the stack
 * and the printing of the result are not part of any theorem.
 *
 * An object starts with Lean's header of 8 bytes: the reference count (4 bytes), the size (2), the number of fields (1) and
 * the tag (1). The word 2n+1 stands for the small number n.
 *
 * Environment variables: HYDROPUS_HEAP_MB (default 12288) and HYDROPUS_STACK_MB (default 8192) are address space, of which
 * only the used part takes memory. HYDROPUS_STATS=1 prints the counts of allocated and freed objects to stderr.
 *
 * Exit codes: 0; 3 for `pg_unsupported`; 4 when the heap is full; 5 when the program cannot start; 6 when the
 * result is not a number. When the stack is full
 * the program is stopped by a segmentation fault. */
#include <inttypes.h>
#include <lean/lean.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/mman.h>

extern void lean_initialize_runtime_module(void);
extern void *program_main(void) __asm__("passB.main");

/* ---- Memory ---------------------------------------------------------------------------------------------------------- */

/* Freed objects are kept in lists, one for each size in words. A new object comes from the list of its size, or from the
 * unused rest of one large region. */
#define CLASSES 8192
static void *free_list[CLASSES];
static uint8_t *heap_start, *heap_next, *heap_end;
static uint64_t allocated, freed, freed_big;

void *pg_alloc(uint64_t bytes) {
  uint64_t words = (bytes >> 3) + ((bytes & 7) != 0); /* does not overflow */
  allocated++;
  if (words < CLASSES && free_list[words]) {
    void *o = free_list[words];
    free_list[words] = *(void **)o;
    return o;
  }
  if ((uint64_t)(heap_end - heap_next) >> 3 < words) {
    fprintf(stderr, "hydropus: the heap is full after %" PRIu64 " objects (HYDROPUS_HEAP_MB sets its size)\n", allocated);
    exit(4);
  }
  void *o = heap_next;
  heap_next += words << 3;
  return o;
}

/* The size is in the header. An object of size 0 has no known size and is kept. */
void *pg_free(void *o) {
  uint64_t words = ((uint64_t)((uint16_t *)o)[2] + 7) >> 3;
  if (words == 0) return o;
  *(void **)o = free_list[words];
  free_list[words] = o;
  freed++;
  return o;
}

/* A large number is an object of Lean's run-time system, with the count 1 when it comes here. */
void *pg_free_big(void *o) {
  freed_big++;
  lean_dec_ref((lean_object *)o);
  return o;
}

void *pg_unsupported(void) {
  fprintf(stderr, "hydropus: the program reached an operation that the run-time system does not support\n");
  exit(3);
}

/* Compiled programs call `lean_nat_shiftl`, which is an inline function in Lean's header and no symbol of its library. The
 * symbol is defined here, as a * 2^b; it cannot call the inline function, which would have the same symbol. */
lean_obj_res shiftl_symbol(b_lean_obj_arg a, b_lean_obj_arg b) __asm__("lean_nat_shiftl");
lean_obj_res shiftl_symbol(b_lean_obj_arg a, b_lean_obj_arg b) {
  lean_object *power = lean_nat_pow(lean_box(2), b);
  lean_object *product = lean_nat_mul(a, power);
  lean_dec(power);
  return product;
}

/* ---- The result ------------------------------------------------------------------------------------------------------ */

#define DIGITS 18 /* 10^18 is a small number for Lean */

static void print_big(lean_object *n) {
  uint64_t base = 1;
  for (int i = 0; i < DIGITS; i++) base *= 10;
  lean_object *b = lean_box(base);
  size_t used = 0, room = 16;
  uint64_t *part = malloc(room * sizeof *part);
  while (part && !lean_is_scalar(n)) {
    if (used == room) part = realloc(part, (room *= 2) * sizeof *part);
    if (!part) break;
    part[used++] = lean_unbox(lean_nat_mod(n, b));
    n = lean_nat_div(n, b);
  }
  if (!part) { fprintf(stderr, "hydropus: no memory to print the result\n"); exit(4); }
  uint64_t top = lean_unbox(n);
  int started = 0;
  if (top >= base) { printf("%" PRIu64 "%018" PRIu64, top / base, top % base); started = 1; }
  else if (top) { printf("%" PRIu64, top); started = 1; }
  while (used) {
    uint64_t p = part[--used];
    if (started) printf("%018" PRIu64, p); else { printf("%" PRIu64, p); started = 1; }
  }
  printf("\n");
  free(part);
}

/* What the result is. The compiler knows it (proof/Hydropus/Result.lean) and defines HYDROPUS_RESULT: 0, a number of Lean, which is
 * a word or a large number; 1, a number in unary from a λ□ file, where zero is the word 1 and a successor an object of tag 1 with one
 * field; 2, no number, with a description in HYDROPUS_WHAT. A result that does not have the shape is not printed. */
#ifndef HYDROPUS_RESULT
#define HYDROPUS_RESULT 0
#endif
#ifndef HYDROPUS_WHAT
#define HYDROPUS_WHAT "an object"
#endif

static int no_number(const char *what) {
  fflush(stdout);
  fprintf(stderr, "hydropus: the result is not a number: %s\n", what);
  return 6;
}

static int print_result(void *r) {
  uintptr_t w = (uintptr_t)r;
#if HYDROPUS_RESULT == 0
  if (w & 1) { printf("%" PRIu64 "\n", (uint64_t)(w >> 1)); return 0; }
  if (((uint8_t *)r)[7] == LeanMPZ) { print_big((lean_object *)r); return 0; }
  return no_number("an object");
#elif HYDROPUS_RESULT == 1
  uint64_t successors = 0;
  while (!(w & 1)) {
    if (((uint8_t *)w)[7] != 1 || ((uint8_t *)w)[6] != 1) return no_number("an object");
    successors++;
    w = ((uintptr_t *)w)[1];
  }
  if (w != 1) return no_number("an object");
  printf("%" PRIu64 "\n", successors);
  return 0;
#else
  (void)w;
  return no_number(HYDROPUS_WHAT);
#endif
}

/* ---- The start ------------------------------------------------------------------------------------------------------- */

static void *result;
static void *run(void *unused) { (void)unused; result = program_main(); return NULL; }

static size_t megabytes(const char *name, size_t otherwise) {
  const char *s = getenv(name);
  long long n = s ? atoll(s) : 0;
  return (n > 0 ? (size_t)n : otherwise) << 20;
}

int main(void) {
  lean_initialize_runtime_module();
  size_t heap = megabytes("HYDROPUS_HEAP_MB", 12288);
  heap_start = mmap(NULL, heap, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0);
  if (heap_start == MAP_FAILED) { perror("hydropus: heap"); return 5; }
  heap_next = heap_start;
  heap_end = heap_start + heap;
  /* The compiled code recurses as deeply as the program: it runs in a thread with a large stack. */
  pthread_attr_t attr;
  pthread_t thread;
  if (pthread_attr_init(&attr) || pthread_attr_setstacksize(&attr, megabytes("HYDROPUS_STACK_MB", 8192)) ||
      pthread_create(&thread, &attr, run, NULL)) {
    fprintf(stderr, "hydropus: cannot start a thread with this stack (HYDROPUS_STACK_MB sets its size)\n");
    return 5;
  }
  pthread_join(thread, NULL);
  int code = print_result(result);
  if (getenv("HYDROPUS_STATS"))
    fprintf(stderr, "hydropus: %" PRIu64 " objects allocated, %" PRIu64 " freed, %" PRIu64 " large numbers freed, heap %" PRIu64
            " bytes\n", allocated, freed, freed_big, (uint64_t)(heap_next - heap_start));
  return code;
}
