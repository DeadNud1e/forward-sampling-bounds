#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef int64_t i64;
static void fail(const char *m, i64 a, i64 b) {
  fprintf(stderr, "REJECT: %s (%lld, %lld)\n", m, (long long)a, (long long)b);
  exit(1);
}
static char *slurp(const char *path, size_t *len) {
  FILE *f = fopen(path, "rb");
  if (!f)
    fail("cannot open", 0, 0);
  fseek(f, 0, SEEK_END);
  long n = ftell(f);
  fseek(f, 0, SEEK_SET);
  char *b = malloc(n + 2);
  if (!b)
    fail("memory", n, 0);
  if (fread(b, 1, n, f) != (size_t)n)
    fail("read", 0, 0);
  fclose(f);
  b[n] = '\n';
  b[n + 1] = 0;
  *len = n;
  return b;
}

static const char *cur, *end;
static i64 lineno = 1;
static void skip_sp(void) {
  while (cur < end && (*cur == ' ' || *cur == '\t' || *cur == '\r'))
    cur++;
}
static int at_eol(void) {
  skip_sp();
  return cur >= end || *cur == '\n';
}
static void next_line(void) {
  if (!at_eol())
    fail("trailing garbage on line", lineno, *cur);
  if (cur < end)
    cur++;
  lineno++;
}
static i64 num(void) {
  skip_sp();
  int neg = 0;
  if (cur < end && *cur == '-') {
    neg = 1;
    cur++;
  }
  if (cur >= end || *cur < '0' || *cur > '9')
    fail("number expected on line", lineno, cur < end ? *cur : -1);
  i64 v = 0;
  int digits = 0;
  while (cur < end && *cur >= '0' && *cur <= '9') {
    if (++digits > 17)
      fail("number too long on line", lineno, 0);
    v = v * 10 + (*cur - '0');
    cur++;
  }
  if (cur < end && *cur != ' ' && *cur != '\n' && *cur != '\t' && *cur != '\r')
    fail("bad char after number on line", lineno, *cur);
  return neg ? -v : v;
}
static int *arena;
static size_t asz, acap;
static i64 *off;
static i64 offcap; /* Offset plus one, zero if absent. */
static void store(i64 id, const int *lits, int n) {
  if (id <= 0)
    fail("bad clause id", id, lineno);
  if (id >= offcap) {
    i64 nc = offcap ? offcap : 1 << 20;
    while (nc <= id)
      nc *= 2;
    if (nc > ((i64)1 << 33))
      fail("clause id too large", id, lineno);
    off = realloc(off, nc * sizeof(i64));
    if (!off)
      fail("memory", 0, 0);
    memset(off + offcap, 0, (nc - offcap) * sizeof(i64));
    offcap = nc;
  }
  if (off[id])
    fail("clause id reused", id, lineno);
  if (asz + n + 1 > acap) {
    acap = acap ? acap * 2 : 1 << 24;
    while (asz + n + 1 > acap)
      acap *= 2;
    arena = realloc(arena, acap * sizeof(int));
    if (!arena)
      fail("memory", 0, 0);
  }
  arena[asz] = n;
  memcpy(arena + asz + 1, lits, n * sizeof(int));
  off[id] = (i64)asz + 1;
  asz += n + 1;
}
int main(int argc, char **argv) {
  if (argc != 3) {
    fprintf(stderr, "check f.cnf f.lrat\n");
    return 2;
  }
  size_t len;
  char *b = slurp(argv[1], &len);
  cur = b;
  end = b + len;
  while (cur < end && *cur == 'c') {
    while (cur < end && *cur != '\n')
      cur++;
    cur++;
    lineno++;
  }
  if (strncmp(cur, "p cnf ", 6))
    fail("header", lineno, 0);
  cur += 6;
  i64 nvars = num(), m = num();
  next_line();
  if (nvars <= 0 || nvars > 1000000000 || m < 0)
    fail("header values", nvars, m);
  int cap = 1 << 16, *buf = malloc(cap * sizeof(int)), n = 0;
  i64 id = 0;
  while (1) {
    while (at_eol() && cur < end)
      next_line();
    if (cur >= end)
      break;
    i64 x = num();
    if (x == 0) {
      store(++id, buf, n);
      n = 0;
    } else {
      if (x > nvars || x < -nvars)
        fail("cnf literal out of range", x, lineno);
      if (n == cap) {
        cap *= 2;
        buf = realloc(buf, cap * sizeof(int));
      }
      buf[n++] = (int)x;
    }
  }
  if (n)
    fail("unterminated cnf clause", lineno, 0);
  if (id != m)
    fail("clause count mismatch", id, m);
  free(b);
  /* stamp[CODE(l)] == now means literal l is false for this step. */
  unsigned *stamp = calloc(2 * (size_t)nvars + 2, sizeof(unsigned));
  unsigned now = 0;
#define CODE(l) ((l) > 0 ? 2 * (size_t)(l) : 2 * (size_t)(-(l)) + 1)
  b = slurp(argv[2], &len);
  cur = b;
  end = b + len;
  lineno = 1;
  i64 last = m, steps = 0, dels = 0, maxh = 0;
  int hcap = 1 << 16;
  i64 *h = malloc(hcap * sizeof(i64));
  int done = 0;
  while (1) {
    while (at_eol() && cur < end)
      next_line();
    if (cur >= end)
      break;
    if (done)
      fail("content after empty clause", lineno, 0);
    id = num();
    skip_sp();
    if (cur < end && *cur == 'd') {
      cur++;
      if (cur < end && *cur != ' ')
        fail("bad deletion line", lineno, 0);
      while (1) {
        i64 d = num();
        if (d == 0)
          break;
        if (d < 0 || d >= offcap || !off[d])
          fail("deleting absent clause", d, lineno);
        off[d] = 0;
        dels++;
      }
      next_line();
      continue;
    }
    if (id <= last)
      fail("ids not increasing", id, lineno);
    last = id;
    n = 0;
    while (1) {
      i64 x = num();
      if (x == 0)
        break;
      if (x > nvars || x < -nvars)
        fail("proof literal out of range", x, lineno);
      if (n == cap) {
        cap *= 2;
        buf = realloc(buf, cap * sizeof(int));
      }
      buf[n++] = (int)x;
    }
    int nh = 0;
    while (1) {
      i64 x = num();
      if (x == 0)
        break;
      if (x < 0)
        fail("negative (RAT) hint", id, lineno);
      if (nh == hcap) {
        hcap *= 2;
        h = realloc(h, hcap * sizeof(i64));
      }
      h[nh++] = x;
    }
    next_line();
    if (nh > maxh)
      maxh = nh;
    if (++now == 0)
      fail("stamp overflow", 0, 0);
    int taut = 0;
    for (int i = 0; i < n; i++) {
      int l = buf[i];
      if (stamp[CODE(-l)] == now)
        taut = 1;
      stamp[CODE(l)] = now;
    }
    int conflict = taut; /* A tautology needs no hints. */
    for (int j = 0; j < nh && !conflict; j++) {
      i64 hid = h[j];
      if (hid >= offcap || !off[hid])
        fail("hint refers to absent clause", hid, lineno - 1);
      const int *c = arena + off[hid] - 1;
      int k = c[0], unit = 0;
      for (int i = 1; i <= k; i++) {
        int l = c[i];
        if (stamp[CODE(l)] == now)
          continue;
        if (stamp[CODE(-l)] == now)
          fail("hint clause has a true literal", hid, lineno - 1);
        if (unit && unit != l)
          fail("hint clause not unit", hid, lineno - 1);
        unit = l;
      }
      if (!unit)
        conflict = 1;
      else
        stamp[CODE(-unit)] = now; /* The negated unit is false. */
    }
    if (!conflict)
      fail("no conflict for clause", id, lineno - 1);
    store(id, buf, n);
    steps++;
    if (n == 0)
      done = 1;
  }
  if (!done)
    fail("empty clause not derived", steps, 0);
  printf("VERIFIED UNSAT: formula clauses %lld, vars %lld, proof steps %lld, "
         "deletions %lld, max hints %lld\n",
         (long long)m, (long long)nvars, (long long)steps, (long long)dels,
         (long long)maxh);
  return 0;
}
