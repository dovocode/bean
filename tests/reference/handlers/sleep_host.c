// Minimal host for the unmodified sleep.c. Its constructor must register
// a single handler. The host owns the clock and the pending continuation.
#include <assert.h>
#include <stdint.h>
typedef uint32_t Term, u32;
typedef uint64_t u64;
typedef void *Env;
typedef struct { u64 due; } IoWork;
typedef Term (*Resume)(Env, IoWork *);
static Term (*handler)(Env, Term *, IoWork *);
static Resume pending;
#define CID(name) 1
#define term_pak(tag, value) tag
#define io_tick() 43000000ull
#define io_eff(tag, fn) do { assert(!handler); handler = fn; } while (0)
static Term io_wait_on(IoWork *w, int fd, int mask, u64 time, Resume next) {
  assert(!fd && !mask && !pending);
  pending = next;
  w->due = time;
  return 0;
}
#include "sleep.c"

int main(void) {
  assert(handler);
  IoWork job = {0};
  Term delay = 7;
  assert(handler(0, &delay, &job) == 0);
  assert(job.due == 50000000 && pending);
  Resume wake = pending;
  pending = 0;
  assert(wake(0, &job) == 1 && !pending);
}
