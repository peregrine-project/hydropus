/* The functions of `hydropus lib`. `hydropus_rt.c` includes this file with HYDROPUS_IO=4, in place of `main`.
 *
 * `library_call` runs the program at the words of the arguments of the function number `k`. The program of a library gets the number of
 * the function as its last argument (`libraryOf`, proof/Hydropus/Entry/Codec.lean). The file `hydropus_types.h`, which the compiler
 * writes, has one function in C for each function of the library; the header for the caller says how to call it.
 *
 * There is one heap, so the calls run one after the other. */
static pthread_mutex_t library_lock = PTHREAD_MUTEX_INITIALIZER;

static int library_call(uint64_t k, const uint64_t *args, size_t nargs, uint64_t **res, size_t *nres) {
  *res = NULL;
  *nres = 0;
  for (size_t i = 0; i < nargs; i++)
    if (args[i] >> 62) return 7;
  pthread_mutex_lock(&library_lock);
  io_code = 0;
  io_in.n = io_out.n = 0;
  for (size_t i = 0; i < nargs; i++) io_push(&io_in, args[i]);
  io_push(&io_in, 4 * k);
  int code = start();
  if (!code) code = io_code;
  if (!code) {
    *res = io_out.at; /* the caller frees it */
    *nres = io_out.n;
    io_out = (io_words){NULL, 0, 0};
  }
  statistics();
  pthread_mutex_unlock(&library_lock);
  return code;
}

#include "hydropus_types.h"
