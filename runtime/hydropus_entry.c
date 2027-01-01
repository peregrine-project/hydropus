/* The driver for programs with arguments and results of first-order types. `hydropus_io.c` includes this file.
 *
 *   HYDROPUS_IO=3  an executable. Its arguments are values on the command line, and it prints the result.
 *   HYDROPUS_IO=4  an object file with functions (`hydropus lib`). A caller in C gives and gets words.
 *
 * The program is `kit t` for the tree `t = entry g` or `value v` (proof/Hydropus/Entry/Val.lean). Its operations are
 *   3  opWrite: the argument is the next word of the result; the response is 0.
 *   4  opCount: the response is the number of words of the arguments.
 *   5  opRead: the response is the word of the arguments after which as many words come as the argument says. The program asks for the
 *      words in order, so the arguments go down to 0 (`reads`).
 * The result of the tree is 0, or 1 if the words are no arguments of the program; then there is no opWrite.
 *
 * A word is a number below 2^62. The words of a value build it on a stack:
 *   4d      push the number d, for d < 2^60                         (HYDROPUS_NUMBER)
 *   4d + 1  the number n on the top becomes n * 2^60 + d            (HYDROPUS_DIGIT)
 *   4c + 2  the list of fields on the top becomes the constructor number c with these fields
 *   3       push the empty list of fields
 *   7       a value on the top, and a list below it, become the list with the value before the others
 * The driver reads no object of the program. For HYDROPUS_IO=3 the file `hydropus_types.h`, which the compiler writes, has the constructors of
 * the types. It is used for the text of a value only.
 *
 * The text of a value: a number is in decimal digits; a constructor is its name and its fields in order, `_` for a proof or a type, and a
 * field with fields of its own is in parentheses: `List.cons 1 (List.cons 2 List.nil)`. In an argument the last part of the name, or more parts, is
 * enough: `cons 1 nil`. */
#include <string.h>

typedef struct { uint64_t *at; uint64_t n, room; } io_words;

static io_words io_in, io_out; /* the words of the arguments and of the result */

static void *io_memory(void *p, uint64_t bytes) {
  void *q = realloc(p, bytes);
  if (!q) { fprintf(stderr, "hydropus: no memory for the arguments or the result\n"); exit(4); }
  return q;
}

static void io_push(io_words *l, uint64_t w) {
  if (l->n == l->room) l->at = io_memory(l->at, (l->room = l->room ? 2 * l->room : 64) * sizeof *l->at);
  l->at[l->n++] = w;
}

static int io_operation(uint64_t code, uint64_t arg, uint64_t *r) {
  switch (code) {
  case 3:
    io_push(&io_out, arg);
    *r = 0;
    return 1;
  case 4:
    *r = io_in.n;
    return 1;
  case 5:
    if (arg < io_in.n) { *r = io_in.at[io_in.n - 1 - arg]; return 1; }
    io_stop(9, "the program reads a word that does not exist");
    return 0;
  default:
    io_stop(9, "the program asks for an operation that is not supported");
    return 0;
  }
}

static void io_result(uint64_t a) {
  if (a) io_stop(7, "the program refuses its arguments: they are no values of the types, or a proof in a constructor does not hold");
}

#if HYDROPUS_IO == 3

/* ---- The types ------------------------------------------------------------------------------------------------------- */

typedef struct { const char *name; int fields; const int *field; } io_ctor; /* a field is the number of a row, or -1 for a proof or a type */
typedef struct { const char *name; int ctors; const io_ctor *ctor; } io_row; /* without a name: the natural numbers */
typedef struct { const char *name; const io_row *types; } io_type;           /* the type is the first row */
#include "hydropus_types.h" /* io_arg[IO_ARGS + 1]; the last one is the result */

/* ---- Values ---------------------------------------------------------------------------------------------------------- */

typedef struct io_value io_value;
struct io_value {
  int kind;       /* 0 a number, 1 a constructor, 2 no fields, 3 a field and those after it */
  uint64_t c;     /* the number of the constructor, or the number of digits */
  uint64_t *digit; /* to the base 2^60, the highest first */
  uint64_t room;
  io_value *a, *b; /* the list of fields; the field and the rest */
};

static io_value *io_new(int kind, uint64_t c, io_value *a, io_value *b) {
  io_value *v = io_memory(NULL, sizeof *v);
  *v = (io_value){kind, c, NULL, 0, a, b};
  return v;
}

static void io_digit60(io_value *v, uint64_t d) {
  if (v->c == v->room) v->digit = io_memory(v->digit, (v->room = v->room ? 2 * v->room : 1) * sizeof *v->digit);
  v->digit[v->c++] = d;
}

/* The words of a value, as `Val.onto`. */
static void io_write(const io_value *v) {
  switch (v->kind) {
  case 0:
    for (uint64_t i = 0; i < v->c; i++) io_push(&io_in, 4 * v->digit[i] + (i ? 1 : 0));
    break;
  case 1: /* the word of a constructor comes after its fields */
    io_write(v->a);
    io_push(&io_in, 4 * v->c + 2);
    break;
  case 2:
    io_push(&io_in, 3);
    break;
  default:
    io_write(v->b);
    io_write(v->a);
    io_push(&io_in, 7);
  }
}

/* The value that the words of the result build, as `run` and `step`. NULL if they build none. */
static io_value *io_build(void) {
  io_value **stack = io_memory(NULL, (io_out.n + 1) * sizeof *stack), *v = NULL;
  uint64_t n = 0;
  for (uint64_t i = 0; i < io_out.n; i++) {
    uint64_t w = io_out.at[i], d = w / 4;
    switch (w % 4) {
    case 0:
      stack[n] = io_new(0, 0, NULL, NULL);
      io_digit60(stack[n++], d);
      break;
    case 1:
      if (!n || stack[n - 1]->kind) goto end;
      io_digit60(stack[n - 1], d);
      break;
    case 2:
      if (!n) goto end;
      stack[n - 1] = io_new(1, d, stack[n - 1], NULL);
      break;
    default:
      if (d == 0) stack[n++] = io_new(2, 0, NULL, NULL);
      else {
        if (n < 2) goto end;
        stack[n - 2] = io_new(3, 0, stack[n - 1], stack[n - 2]);
        n--;
      }
    }
  }
  if (n == 1) v = stack[0];
end:
  free(stack);
  return v;
}

/* ---- From a value to its text ---------------------------------------------------------------------------------------- */

/* A number is divided by 10^9 in digits to the base 2^30, so that each step fits in a word. The time is quadratic in the length. */
static void io_print_number(const io_value *v) {
  uint64_t len = 2 * v->c, used = 0;
  uint32_t *h = io_memory(NULL, len * sizeof *h), *part = io_memory(NULL, 2 * len * sizeof *part); /* 2^30 < 10^18: 2 parts for each digit are enough */
  for (uint64_t i = 0; i < v->c; i++) {
    h[2 * i] = (uint32_t)(v->digit[i] >> 30);
    h[2 * i + 1] = (uint32_t)(v->digit[i] & 0x3fffffff);
  }
  uint64_t from = 0;
  while (from < len && !h[from]) from++;
  while (from < len) {
    uint64_t rest = 0;
    for (uint64_t i = from; i < len; i++) {
      uint64_t x = rest << 30 | h[i];
      h[i] = (uint32_t)(x / 1000000000);
      rest = x % 1000000000;
    }
    part[used++] = (uint32_t)rest;
    while (from < len && !h[from]) from++;
  }
  if (!used) printf("0");
  else printf("%" PRIu32, part[--used]);
  while (used) printf("%09" PRIu32, part[--used]);
  free(part);
  free(h);
}

/* Prints `v` as a value of the row `row`. `inner`: with parentheses, if it has fields. 0 if it is none. */
static int io_print(const io_row *types, int row, const io_value *v, int inner) {
  const io_row *t = &types[row];
  if (!t->name) {
    if (v->kind) return 0;
    io_print_number(v);
    return 1;
  }
  if (v->kind != 1 || v->c >= (uint64_t)t->ctors) return 0;
  const io_ctor *c = &t->ctor[v->c];
  int paren = inner && c->fields;
  printf(paren ? "(%s" : "%s", c->name);
  const io_value *l = v->a;
  for (int i = 0; i < c->fields; i++) {
    putchar(' ');
    if (c->field[i] < 0) { putchar('_'); continue; }
    if (l->kind != 3 || !io_print(types, c->field[i], l->a, 1)) return 0;
    l = l->b;
  }
  if (paren) putchar(')');
  return l->kind == 2;
}

/* ---- From a text to a value ------------------------------------------------------------------------------------------ */

static char **io_texts;
static const char *io_text, *io_at; /* the argument that is read, and the place in it */
static const char *io_name;

static io_value *io_wrong(const char *what, const io_row *t) {
  if (!io_code) { /* only the first message */
    fprintf(stderr, "hydropus: argument %s, at character %td: %s", io_name, io_at - io_text + 1, what);
    if (t && t->name) {
      fprintf(stderr, " of the type %s:", t->name);
      if (!t->ctors) fprintf(stderr, " it has none");
      for (int i = 0; i < t->ctors; i++) fprintf(stderr, "%s %s", i ? "," : "", t->ctor[i].name);
    }
    fprintf(stderr, "\n");
    io_code = 7;
  }
  return NULL;
}

static void io_space(void) { while (isspace((unsigned char)*io_at)) io_at++; }

static io_value *io_parse_number(void) {
  if (!isdigit((unsigned char)*io_at)) return io_wrong("a number is expected", NULL);
  uint64_t len = 0, room = 4;
  uint32_t *h = io_memory(NULL, room * sizeof *h); /* to the base 2^30, the lowest first */
  while (isdigit((unsigned char)*io_at)) {
    uint64_t times = 1, add = 0;
    for (int i = 0; i < 9 && isdigit((unsigned char)*io_at); i++) {
      times *= 10;
      add = 10 * add + (uint64_t)(*io_at++ - '0');
    }
    for (uint64_t i = 0; i < len; i++) {
      uint64_t x = h[i] * times + add;
      h[i] = (uint32_t)(x & 0x3fffffff);
      add = x >> 30;
    }
    if (add) {
      if (len == room) h = io_memory(h, (room *= 2) * sizeof *h);
      h[len++] = (uint32_t)add; /* below 2^30, since times <= 10^9 */
    }
  }
  io_value *v = io_new(0, 0, NULL, NULL);
  if (!len) io_digit60(v, 0);
  for (uint64_t i = (len + 1) / 2; i-- > 0;) io_digit60(v, (2 * i + 1 < len ? (uint64_t)h[2 * i + 1] << 30 : 0) | h[2 * i]);
  free(h);
  return v;
}

/* The constructor with the name of length `n` at `s`: the full name, or its last parts. */
static int io_ctor_of(const io_row *t, const char *s, size_t n) {
  for (int whole = 1; whole >= 0; whole--)
    for (int i = 0; i < t->ctors; i++) {
      const char *name = t->ctor[i].name;
      size_t len = strlen(name);
      if (whole ? len == n && !memcmp(name, s, n) : len > n && name[len - n - 1] == '.' && !memcmp(name + len - n, s, n)) return i;
    }
  return -1;
}

/* A value of the row `row`. `inner`: it is a field, so one with fields needs parentheses. NULL after an error. */
static io_value *io_parse(const io_row *types, int row, int inner) {
  const io_row *t = &types[row];
  io_space();
  if (*io_at == '(') {
    io_at++;
    io_value *v = io_parse(types, row, 0);
    if (!v) return NULL;
    io_space();
    if (*io_at != ')') return io_wrong("`)` is expected", NULL);
    io_at++;
    return v;
  }
  if (!t->name) return io_parse_number();
  const char *s = io_at;
  for (int quoted = 0; *s && (quoted || (!isspace((unsigned char)*s) && *s != '(' && *s != ')')); s++) {
    if (!strncmp(s, "\xc2\xab", 2)) quoted = 1; /* the quotation marks of a name in Lean */
    if (!strncmp(s, "\xc2\xbb", 2)) quoted = 0;
  }
  size_t n = (size_t)(s - io_at);
  int k = n ? io_ctor_of(t, io_at, n) : -1;
  if (k < 0) return io_wrong("expected is a constructor", t);
  const io_ctor *c = &t->ctor[k];
  if (inner && c->fields) return io_wrong("a constructor with fields needs parentheses here", NULL);
  io_at = s;
  io_value *fields = io_new(2, 0, NULL, NULL), **end = &fields;
  for (int i = 0; i < c->fields; i++) {
    if (c->field[i] < 0) {
      io_space();
      if (*io_at != '_') return io_wrong("`_` is expected for a proof", NULL);
      io_at++;
      continue;
    }
    io_value *v = io_parse(types, c->field[i], 1);
    if (!v) return NULL;
    *end = io_new(3, 0, v, *end);
    end = &(*end)->b;
  }
  return io_new(1, (uint64_t)k, fields, NULL);
}

static int io_arguments(int argc, char **argv) {
  io_texts = argv + 1;
  if (argc == IO_ARGS + 1) return 0;
  fprintf(stderr, "hydropus: this program takes %d argument%s", IO_ARGS, IO_ARGS == 1 ? "" : "s");
  for (int i = 0; i < IO_ARGS; i++) {
    const io_row *t = &io_arg[i].types[0];
    fprintf(stderr, "%s %s : %s", i ? "," : ":", io_arg[i].name, t->name ? t->name : "Nat");
  }
  fprintf(stderr, "\n");
  return 7;
}

/* The words of the arguments. It runs on the large stack, since a value may be deep. */
static int io_begin(void) {
  for (int i = 0; i < IO_ARGS; i++) {
    io_name = io_arg[i].name;
    io_text = io_at = io_texts[i];
    io_value *v = io_parse(io_arg[i].types, 0, 0);
    if (!v) return 0;
    io_space();
    if (*io_at) { io_wrong("the value ends before this", NULL); return 0; }
    io_write(v);
  }
  return 1;
}

static void io_finish(void) {
  if (io_code) return;
  io_value *v = io_build();
  if (!v || !io_print(io_arg[IO_ARGS].types, 0, v, 0)) io_stop(6, "the words of the result are no value of its type");
  else putchar('\n');
}

#else

static int io_begin(void) { return 1; }
static void io_finish(void) {}

#endif
