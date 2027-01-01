/* The seven kernels for numbers of 2^63 or more, one more time, for the test of the option `kernels` (`Big.lean`). They work on halves of words, and share
 * no code with those of `runtime/hydropus_rt.c`. The option takes an object file; the command gives the file to clang, which compiles a C file too. */
#include <stdint.h>

typedef uint64_t u64;
typedef const uint64_t *src;

/* a + b + c for c <= 1, by halves; the carry goes to *c */
static u64 add3(u64 a, u64 b, u64 *c) {
  u64 l = (a & 0xffffffff) + (b & 0xffffffff) + *c;
  u64 h = (a >> 32) + (b >> 32) + (l >> 32);
  *c = h >> 32;
  return h << 32 | (l & 0xffffffff);
}

u64 mpn_add_n_loop_owned(u64 *r, src a, src b, u64 n) {
  u64 c = 0;
  for (u64 i = 0; i < n; i++) r[i] = add3(a[i], b[i], &c);
  return c;
}

/* a - b is a + (not b) + 1 */
u64 mpn_sub_n_loop_owned(u64 *r, src a, src b, u64 n) {
  u64 c = 1;
  for (u64 i = 0; i < n; i++) r[i] = add3(a[i], ~b[i], &c);
  return 1 - c;
}

u64 mpn_and_n_loop_owned(u64 *r, src a, src b, u64 n) {
  for (u64 i = 0; i < n; i++) r[i] = ~(~a[i] | ~b[i]);
  return 7; /* the contract does not say what the logical kernels return */
}

u64 mpn_ior_n_loop_owned(u64 *r, src a, src b, u64 n) {
  for (u64 i = 0; i < n; i++) r[i] = ~(~a[i] & ~b[i]);
  return 7;
}

u64 mpn_xor_n_loop_owned(u64 *r, src a, src b, u64 n) {
  for (u64 i = 0; i < n; i++) r[i] = (a[i] | b[i]) - (a[i] & b[i]);
  return 7;
}

/* r[i], r[i + 1], ... gets x more */
static void bump(u64 *r, u64 i, u64 x) {
  while (x) {
    u64 s = r[i] + x;
    x = s < x;
    r[i++] = s;
  }
}

u64 mpn_mul_basecase_rt(u64 *r, src u, src v, u64 un, u64 vn) {
  for (u64 i = 0; i < un; i++)
    for (u64 j = 0; j < vn; j++) {
      u64 a = u[i] & 0xffffffff, b = u[i] >> 32, c = v[j] & 0xffffffff, d = v[j] >> 32;
      bump(r, i + j, a * c);
      bump(r, i + j + 1, b * d);
      bump(r, i + j, (a * d) << 32);
      bump(r, i + j + 1, (a * d) >> 32);
      bump(r, i + j, (b * c) << 32);
      bump(r, i + j + 1, (b * c) >> 32);
    }
  return 7;
}

u64 mpn_shift_rt(u64 *r, src u, u64 n, u64 s) {
  u64 low = 0;
  for (u64 i = 0; i < n; i++) {
    u64 x = u[i];
    r[i] = (x << s) + low;
    low = x >> (64 - s);
  }
  r[n] = low;
  return 7;
}
