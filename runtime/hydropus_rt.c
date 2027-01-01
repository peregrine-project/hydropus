/* The run-time system of Hydropus, for one compiled program (Linux, x86-64 and AArch64).
 *
 * A program is a module with the entry point `passB.main`, a function without arguments that returns a Lean object. The
 * module calls the functions below. For numbers of 2^63 or more there are two kinds of modules:
 *
 *   HYDROPUS_OWN_NUMBERS=1  the module has its own functions for large numbers. They call `pg_num_alloc`, `pg_num_free` and
 *                   seven kernels on arrays of words. Nothing of Lean's run-time system is linked, and no GMP.
 *   HYDROPUS_OWN_NUMBERS=0  the module calls the arithmetic of Lean's own run-time system (libleanrt, with GMP).
 *
 * Functions that the correctness theorems specify:
 *
 *   pg_alloc        returns fresh memory. Model: `pgAlloc` (`RcRt.alloc`, proof/Middle/RouteRR/Rc0/Emit.lean). The
 *                   compiled `pg_inc` asks for 2^64 - 1 bytes when an object gets its 2^32-th reference; such a request
 *                   never succeeds.
 *   pg_free         takes back an object. Model: `pgFreeModel` (`RcRt.free`, same file).
 *   pg_unsupported  is a failure of the run-time system: the theorems say "or the run-time system fails".
 * With HYDROPUS_OWN_NUMBERS=1 (`NumLink`, proof/Middle/Inline/Big):
 *   pg_num_alloc, pg_num_free  the allocator of the numbers. Models: `pgAlloc` and `pgFreeModel`.
 *   mpn_*           the seven kernels. Their contract is `KernelRuns` (PureVeir/Proof/Mpn). With HYDROPUS_KERNELS=0 they are not in
 *                   this file, and an object file with them is linked (option `kernels`).
 *   catcrypt_sha256_absorb_block  the kernel on arrays, for programs with `Prim.sha256Absorb`.
 * With HYDROPUS_OWN_NUMBERS=0:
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
 * Exit codes: 0; 3 for `pg_unsupported`; 4 when the heap is full or an object gets its 2^32-th reference;
 * 5 when the program cannot start; 6 when the result is not a number; 9 when the SHA-256 kernel is called outside its domain. When the
 * stack is full the program is stopped by a segmentation fault. */
#ifndef HYDROPUS_OWN_NUMBERS
#define HYDROPUS_OWN_NUMBERS 0
#endif
#ifndef HYDROPUS_KERNELS
#define HYDROPUS_KERNELS 1
#endif
#ifndef HYDROPUS_IO /* 1 to 4: a driver for input and output, `hydropus_io.c`; with 4 there is no `main` */
#define HYDROPUS_IO 0
#endif

#include <inttypes.h>
#if !HYDROPUS_OWN_NUMBERS
#include <lean/lean.h>
#endif
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/mman.h>

#if !HYDROPUS_OWN_NUMBERS
extern void lean_initialize_runtime_module(void);
#endif
extern void *program_main(void) __asm__("passB.main");

/* ---- Memory ---------------------------------------------------------------------------------------------------------- */

/* Objects of at most 1024 words are in pages of 64 KB, each page for one size. New objects of a size come from its current page: first the freed
 * ones, then the unused rest. When it is full, the next page is one with freed objects, or a new one. So new objects are near each other.
 * Larger objects come from the list of the freed ones of their size in words, or from the unused rest of one large region. */
#define CLASSES 8192
static void *free_list[CLASSES];
static uint8_t *heap_start, *heap_next, *heap_end;
static uint64_t allocated, freed, freed_big;


#define PG_SHIFT 16
#define PG_BYTES ((uint64_t)1 << PG_SHIFT)
#define SMALL 1025
typedef struct page { void *free; uint8_t *bump; struct page *next; uint32_t listed, words; } page; /* 32 bytes */
static page *pages;
static uint8_t *pages_base; /* the entry of address 0 */
static page *cur[SMALL], *avail_head[SMALL], *avail_tail[SMALL];
static __attribute__((noinline)) void heap_full(uint64_t bytes) {
  if (bytes == UINT64_MAX) fprintf(stderr, "hydropus: an object got its 2^32-th reference\n");
  else fprintf(stderr, "hydropus: the heap is full after %" PRIu64 " objects (HYDROPUS_HEAP_MB sets its size)\n", allocated);
  exit(4);
}
static inline page *page_of(void *o) { return (page *)((uint8_t *)pages_base + (((uint64_t)o >> PG_SHIFT) << 5)); }
static uint64_t cur_id[SMALL]; /* the number of the current page of a size: its address without the last 16 bits */
/* The free objects of the current page are in `free_list`, those of another page in the entry of the page. */
static __attribute__((noinline)) void *take_slow(uint64_t words) {
  page *p = cur[words];
  if (p) {
    uint64_t used = (uint64_t)p->bump & (PG_BYTES - 1);
    if (used != 0 && PG_BYTES - used >= words << 3) { void *o = p->bump; p->bump += words << 3; return o; }
    p->listed = 0;
  }
  p = avail_head[words];
  if (p) {
    avail_head[words] = p->next;
    if (!p->next) avail_tail[words] = NULL;
    void *o = p->free;
    cur[words] = p; cur_id[words] = (uint64_t)o >> PG_SHIFT;
    free_list[words] = *(void **)o; p->free = NULL;
    return o;
  }
  if ((uint64_t)(heap_end - heap_next) < PG_BYTES + ((0 - (uint64_t)heap_next) & (PG_BYTES - 1))) heap_full(words << 3);
  uint8_t *q = heap_next + ((0 - (uint64_t)heap_next) & (PG_BYTES - 1));
  heap_next = q + PG_BYTES;
  p = page_of(q);
  p->free = NULL; p->bump = q + (words << 3); p->words = (uint32_t)words; p->listed = 1;
  cur[words] = p; cur_id[words] = (uint64_t)q >> PG_SHIFT;
  return q;
}
static inline void *take(uint64_t bytes) {
  uint64_t words = (bytes >> 3) + ((bytes & 7) != 0); /* does not overflow */
  if (words < CLASSES && free_list[words]) { void *o = free_list[words]; free_list[words] = *(void **)o; return o; }
  if (words < SMALL) return take_slow(words);
  if ((uint64_t)(heap_end - heap_next) >> 3 < words) heap_full(bytes);
  void *o = heap_next; heap_next += words << 3; return o;
}
static __attribute__((noinline)) void give_page(void *o) {
  page *p = page_of(o);
  *(void **)o = p->free; p->free = o;
  if (!p->listed) {
    uint32_t w = p->words;
    p->listed = 1; p->next = NULL;
    if (avail_tail[w]) avail_tail[w]->next = p; else avail_head[w] = p;
    avail_tail[w] = p;
  }
}
static inline void give(void *o, uint64_t words) {
  if (words >= SMALL || cur_id[words] == (uint64_t)o >> PG_SHIFT) { *(void **)o = free_list[words]; free_list[words] = o; }
  else give_page(o);
}

void *pg_alloc(uint64_t bytes) {
  allocated++;
  return take(bytes);
}

/* The size is in the header. An object of size 0 has no known size and is kept. */
void *pg_free(void *o) {
  uint64_t words = ((uint64_t)((uint16_t *)o)[2] + 7) >> 3;
  if (words == 0) return o;
  if (words < CLASSES) give(o, words);
  freed++;
  return o;
}

#if HYDROPUS_OWN_NUMBERS
/* The memory of the numbers. The module frees arrays of digits, which have no header, so the size of a block (in words) is kept in the
 * word before it. Blocks of CLASSES words or more are rounded up to a power of two and have one list for each power. */
static void *large_list[64];
static uint64_t num_allocated, num_freed;

static int power_of(uint64_t words) { /* the least p with words <= 2^p; words is at most 2^61 + 1 */
  int p = 0;
  while (((uint64_t)1 << p) < words) p++;
  return p;
}

void *pg_num_alloc(uint64_t bytes) {
  if (bytes == UINT64_MAX) { /* the number functions ask for this where a result is too large, or for the 2^32-th reference */
    fprintf(stderr, "hydropus: a number is too large for the memory, or an object got its 2^32-th reference\n");
    exit(4);
  }
  uint64_t words = (bytes >> 3) + ((bytes & 7) != 0) + 1;
  uint64_t *b;
  if (words < CLASSES) b = take(words << 3);
  else {
    int p = power_of(words);
    words = (uint64_t)1 << p;
    if (large_list[p]) {
      b = large_list[p];
      large_list[p] = *(void **)b;
    } else {
      /* words << 3 can overflow for a request that no heap can meet */
      b = take(words >> 60 ? UINT64_MAX - 7 : words << 3);
    }
  }
  num_allocated++;
  b[0] = words;
  return b + 1;
}

void *pg_num_free(void *o) {
  uint64_t *b = (uint64_t *)o - 1;
  uint64_t words = b[0];
  if (words < CLASSES) give(b, words);
  else { void **list = &large_list[power_of(words)]; *(void **)b = *list; *list = b; }
  num_freed++;
  return o;
}

#if HYDROPUS_KERNELS
/* The kernels: arrays of words of 64 bits, the lowest first. That they meet `KernelRuns` is an assumption. An argument may be the array of
 * the result (`r == a`), so every word is read before the one in its place is written. */
typedef unsigned __int128 wide;

uint64_t mpn_add_n_loop_owned(uint64_t *r, const uint64_t *a, const uint64_t *b, uint64_t n) { /* returns the carry */
  uint64_t c = 0;
  for (uint64_t i = 0; i < n; i++) {
    wide s = (wide)a[i] + b[i] + c;
    r[i] = (uint64_t)s;
    c = (uint64_t)(s >> 64);
  }
  return c;
}

uint64_t mpn_sub_n_loop_owned(uint64_t *r, const uint64_t *a, const uint64_t *b, uint64_t n) { /* returns the borrow */
  uint64_t c = 0;
  for (uint64_t i = 0; i < n; i++) {
    wide s = (wide)a[i] - b[i] - c;
    r[i] = (uint64_t)s;
    c = (uint64_t)(s >> 64) & 1;
  }
  return c;
}

uint64_t mpn_and_n_loop_owned(uint64_t *r, const uint64_t *a, const uint64_t *b, uint64_t n) {
  for (uint64_t i = 0; i < n; i++) r[i] = a[i] & b[i];
  return 0;
}

uint64_t mpn_ior_n_loop_owned(uint64_t *r, const uint64_t *a, const uint64_t *b, uint64_t n) {
  for (uint64_t i = 0; i < n; i++) r[i] = a[i] | b[i];
  return 0;
}

uint64_t mpn_xor_n_loop_owned(uint64_t *r, const uint64_t *a, const uint64_t *b, uint64_t n) {
  for (uint64_t i = 0; i < n; i++) r[i] = a[i] ^ b[i];
  return 0;
}

/* The product of u (un words) and v (vn words) into the un + vn words of r, which are zero before. */
uint64_t mpn_mul_basecase_rt(uint64_t *r, const uint64_t *u, const uint64_t *v, uint64_t un, uint64_t vn) {
  for (uint64_t j = 0; j < vn; j++) {
    uint64_t c = 0, y = v[j];
    for (uint64_t i = 0; i < un; i++) {
      wide t = (wide)u[i] * y + r[i + j] + c; /* at most 2^128 - 1 */
      r[i + j] = (uint64_t)t;
      c = (uint64_t)(t >> 64);
    }
    r[un + j] = c;
  }
  return 0;
}

/* u (n words) times 2^s into the n + 1 words of r, for 0 < s < 64. The caller has written 0 to r[0]. u may be r + 1. */
uint64_t mpn_shift_rt(uint64_t *r, const uint64_t *u, uint64_t n, uint64_t s) {
  uint64_t low = r[0];
  for (uint64_t i = 0; i < n; i++) {
    uint64_t x = u[i];
    r[i] = low | x << s;
    low = x >> (64 - s);
  }
  r[n] = low;
  return 0;
}
#endif

/* The kernel on arrays: one block of SHA-256. The whole module of a program with input and output names it whether the program uses it or not;
 * another module names it only if a run can reach it. The symbol is weak, so an object file of the option `kernels` may define it. Each element is
 * a word of 32 bits in 64; the state h (8 elements) is updated in place, the block m (16) is only read. That it meets `KernelSpec` is an
 * assumption: the premise `ArrExt` of `sha256_command_digest` (proof/Hydropus/Entry/ShaCommand.lean). `validate` says that without it the model fails. */
static const uint32_t sha_k[64] = {
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2 };

static uint32_t rotr32(uint32_t x, int n) { return (x >> n) | (x << (32 - n)); }

__attribute__((weak)) uint64_t catcrypt_sha256_absorb_block(uint64_t *h, const uint64_t *m) {
  uint32_t w[64], s[8];
  uint64_t high = 0;
  for (int i = 0; i < 8; i++) { high |= h[i] >> 32; s[i] = (uint32_t)h[i]; }
  for (int i = 0; i < 16; i++) { high |= m[i] >> 32; w[i] = (uint32_t)m[i]; }
  if (high != 0) {
    fprintf(stderr, "hydropus: the SHA-256 kernel got an element of more than 32 bits\n");
    exit(9);
  }
  for (int i = 16; i < 64; i++) {
    uint32_t a = w[i - 15], b = w[i - 2];
    w[i] = w[i - 16] + (rotr32(a, 7) ^ rotr32(a, 18) ^ (a >> 3)) + w[i - 7] + (rotr32(b, 17) ^ rotr32(b, 19) ^ (b >> 10));
  }
  for (int i = 0; i < 64; i++) {
    uint32_t e = s[4], a = s[0];
    uint32_t t1 = s[7] + (rotr32(e, 6) ^ rotr32(e, 11) ^ rotr32(e, 25)) + ((e & s[5]) ^ (~e & s[6])) + sha_k[i] + w[i];
    uint32_t t2 = (rotr32(a, 2) ^ rotr32(a, 13) ^ rotr32(a, 22)) + ((a & s[1]) ^ (a & s[2]) ^ (s[1] & s[2]));
    for (int j = 7; j > 0; j--) s[j] = s[j - 1];
    s[4] += t1;
    s[0] = t1 + t2;
  }
  for (int i = 0; i < 8; i++) h[i] = (uint32_t)(h[i] + s[i]);
  return 0;
}

#else
/* A large number is an object of Lean's run-time system, with the count 1 when it comes here. */
void *pg_free_big(void *o) {
  freed_big++;
  lean_dec_ref((lean_object *)o);
  return o;
}
#endif

void *pg_unsupported(void) {
  fprintf(stderr, "hydropus: the program reached an operation that the run-time system does not support\n");
  exit(3);
}

#if !HYDROPUS_OWN_NUMBERS
/* Compiled programs call `lean_nat_shiftl`, which is an inline function in Lean's header and no symbol of its library. The
 * symbol is defined here, as a * 2^b; it cannot call the inline function, which would have the same symbol. */
lean_obj_res shiftl_symbol(b_lean_obj_arg a, b_lean_obj_arg b) __asm__("lean_nat_shiftl");
lean_obj_res shiftl_symbol(b_lean_obj_arg a, b_lean_obj_arg b) {
  lean_object *power = lean_nat_pow(lean_box(2), b);
  lean_object *product = lean_nat_mul(a, power);
  lean_dec(power);
  return product;
}

/* The builtins `Prim.subShift` and `Prim.subMulAddShift`, for a program that is compiled without the pass `kernels`. No model of a
 * correctness theorem has these two functions, and `validate` refuses a program that calls them. All arguments are borrowed. */
lean_obj_res prim_sub_shift(b_lean_obj_arg a, b_lean_obj_arg b, b_lean_obj_arg s) { /* (a - b) >> s */
  lean_object *difference = lean_nat_sub(a, b);
  lean_object *result = lean_nat_shiftr(difference, s);
  lean_dec(difference);
  return result;
}

lean_obj_res prim_sub_mul_add_shift(b_lean_obj_arg a, b_lean_obj_arg b, b_lean_obj_arg c, b_lean_obj_arg d,
                                    b_lean_obj_arg s) { /* ((a - b) * c + d) >> s */
  lean_object *difference = lean_nat_sub(a, b);
  lean_object *product = lean_nat_mul(difference, c);
  lean_object *sum = lean_nat_add(product, d);
  lean_object *result = lean_nat_shiftr(sum, s);
  lean_dec(difference);
  lean_dec(product);
  lean_dec(sum);
  return result;
}
#endif

/* ---- The result ------------------------------------------------------------------------------------------------------ */

#if HYDROPUS_OWN_NUMBERS
/* A number of 2^63 or more is an object of 32 bytes: the header, the sign, at 16 the number of digits and at 24 their address. A digit
 * is a word of 64 bits, and the lowest comes first. It is divided by 10^9 on halves of words, so that no function for a division of 128
 * bits is linked. The time is quadratic in the length. */
static void print_big(const void *n) {
  uint64_t len = ((const uint64_t *)n)[2];
  const uint64_t *digit = ((uint64_t *const *)n)[3];
  uint64_t *w = malloc((len + 1) * sizeof *w);
  /* 2^64 < 10^27, so 3 parts of 9 decimal digits are enough for each word */
  uint32_t *part = malloc((3 * len + 1) * sizeof *part);
  if (!w || !part) { fprintf(stderr, "hydropus: no memory to print the result\n"); exit(4); }
  for (uint64_t i = 0; i < len; i++) w[i] = digit[i];
  uint64_t used = 0;
  while (len && w[len - 1] == 0) len--;
  while (len) {
    uint64_t rest = 0;
    for (uint64_t i = len; i-- > 0;) {
      uint64_t high = rest << 32 | w[i] >> 32;
      uint64_t low = (high % 1000000000) << 32 | (w[i] & UINT32_MAX);
      w[i] = (high / 1000000000) << 32 | low / 1000000000;
      rest = low % 1000000000;
    }
    part[used++] = (uint32_t)rest;
    while (len && w[len - 1] == 0) len--;
  }
  if (!used) printf("0");
  else printf("%" PRIu32, part[--used]);
  while (used) printf("%09" PRIu32, part[--used]);
  printf("\n");
  free(part);
  free(w);
}
#else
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
#endif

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
  if (((uint8_t *)r)[7] == 250) { print_big(r); return 0; } /* the tag of a large number, `LeanMPZ` */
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

#if HYDROPUS_IO
#include "hydropus_io.c"
static void *run(void *unused) { (void)unused; io_run(); return NULL; }
#else
static void *run(void *unused) { (void)unused; result = program_main(); return NULL; }
#endif

static size_t megabytes(const char *name, size_t otherwise) {
  const char *s = getenv(name);
  long long n = s ? atoll(s) : 0;
  return (n > 0 ? (size_t)n : otherwise) << 20;
}

/* Makes the heap at the first call, and runs the program. 0, or the exit code 5. */
static int start(void) {
  if (!heap_start) {
    size_t heap = megabytes("HYDROPUS_HEAP_MB", 12288);
    void *region = mmap(NULL, heap, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0);
    if (region == MAP_FAILED) { perror("hydropus: heap"); return 5; }
    heap_start = heap_next = region;
    heap_end = heap_start + heap;
    pages = mmap(NULL, ((heap >> PG_SHIFT) + 1) * sizeof(page), PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0);
    if (pages == MAP_FAILED) { perror("hydropus: heap"); return 5; }
    heap_start = heap_next = (uint8_t *)(((uint64_t)region + PG_BYTES - 1) & ~(PG_BYTES - 1));
    pages_base = (uint8_t *)pages - (((uint64_t)heap_start >> PG_SHIFT) << 5);
  }
  /* The compiled code recurses as deeply as the program: it runs in a thread with a large stack. */
  pthread_attr_t attr;
  pthread_t thread;
  if (pthread_attr_init(&attr) || pthread_attr_setstacksize(&attr, megabytes("HYDROPUS_STACK_MB", 8192)) ||
      pthread_create(&thread, &attr, run, NULL)) {
    fprintf(stderr, "hydropus: cannot start a thread with this stack (HYDROPUS_STACK_MB sets its size)\n");
    return 5;
  }
  pthread_join(thread, NULL);
  pthread_attr_destroy(&attr);
  return 0;
}

static void statistics(void) {
  if (!getenv("HYDROPUS_STATS")) return;
  fprintf(stderr, "hydropus: %" PRIu64 " objects allocated, %" PRIu64 " freed, %" PRIu64 " large numbers freed, heap %" PRIu64
          " bytes\n", allocated, freed, freed_big, (uint64_t)(heap_next - heap_start));
#if HYDROPUS_OWN_NUMBERS
  fprintf(stderr, "hydropus: for large numbers %" PRIu64 " blocks allocated, %" PRIu64 " freed\n", num_allocated, num_freed);
#endif
}

#if HYDROPUS_IO == 4
#include "hydropus_lib.c"
#else
int main(int argc, char **argv) {
#if HYDROPUS_IO
  int refused = io_arguments(argc, argv);
  if (refused) return refused;
#else
  (void)argc;
  (void)argv;
#endif
#if !HYDROPUS_OWN_NUMBERS
  lean_initialize_runtime_module();
#endif
  int failed = start();
  if (failed) return failed;
#if HYDROPUS_IO
  int code = io_end();
#else
  int code = print_result(result);
#endif
  statistics();
  return code;
}
#endif
