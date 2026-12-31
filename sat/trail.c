/* Second checker for the supplied deletion-free text LRAT certificates.
 * Read one clause at a time and undo assignments explicitly after each RUP.
 * The DIMACS input has a header followed by clauses without comments. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int **clauses;
static size_t capacity;
static signed char *value;
static int *trail, used, variables;
static long long id;

static void reject(const char *reason) {
  fprintf(stderr, "REJECT: %s (clause %lld)\n", reason, id);
  exit(1);
}

static void *resize(void *ptr, size_t bytes) {
  void *p = realloc(ptr, bytes);
  if (!p)
    reject("out of memory");
  return p;
}

static long long read_number(FILE *input) {
  long long x;
  if (fscanf(input, "%lld", &x) != 1)
    reject("missing integer");
  return x;
}

static int *read_clause(FILE *input) {
  size_t n = 0, cap = 4;
  int *row = resize(NULL, cap * sizeof(int));
  for (;;) {
    long long x = read_number(input);
    if (x < -variables || x > variables)
      reject("literal out of range");
    if (n == cap) {
      cap *= 2;
      row = resize(row, cap * sizeof(int));
    }
    row[n++] = (int)x;
    if (!x)
      return row;
  }
}

static void store(int *row) {
  if (id > 100000000)
    reject("clause index exceeds instance limit");
  if ((size_t)id >= capacity) {
    size_t old = capacity;
    capacity = (size_t)id * 2 + 1;
    clauses = resize(clauses, capacity * sizeof(int *));
    memset(clauses + old, 0, (capacity - old) * sizeof(int *));
  }
  clauses[id] = row;
}

static int truth(int lit) { return lit > 0 ? value[lit] : -value[-lit]; }

/* Call only on an unassigned variable, so the trail has at most n entries. */
static void assign(int lit) {
  trail[used++] = abs(lit);
  value[abs(lit)] = lit > 0 ? 1 : -1;
}

static void verify(int *row, FILE *proof) {
  int conflict = 0;
  for (int *p = row; *p; ++p) {
    if (truth(*p) > 0)
      conflict = 1;
    if (!truth(*p))
      assign(-*p);
  }
  for (;;) {
    long long h = read_number(proof);
    if (!h)
      break;
    if (h < 0 || h >= id || (size_t)h >= capacity || !clauses[h])
      reject("invalid RUP hint");
    if (conflict)
      continue;
    int unit = 0;
    for (int *p = clauses[h]; *p; ++p) {
      int v = truth(*p);
      if (v > 0)
        reject("satisfied hint");
      if (!v) {
        if (unit && unit != *p)
          reject("non-unit hint");
        unit = *p;
      }
    }
    if (!unit)
      conflict = 1;
    else
      assign(unit);
  }
  if (!conflict)
    reject("no contradiction");
  while (used)
    value[trail[--used]] = 0;
}

static void finish(FILE *input) {
  char extra;
  if (fscanf(input, " %c", &extra) != EOF || ferror(input))
    reject("trailing data or read failure");
  fclose(input);
}

int main(int argc, char **argv) {
  if (argc != 3)
    return 2;
  FILE *formula = fopen(argv[1], "r"), *proof = fopen(argv[2], "r");
  if (!formula || !proof)
    reject("cannot open input");
  long long m;
  if (fscanf(formula, " p cnf %d %lld", &variables, &m) != 2 || variables < 1 ||
      variables > 10000000 || m < 1 || m > 100000000)
    reject("bad header or instance too large");
  value = calloc((size_t)variables + 1, sizeof(*value));
  if (!value)
    reject("out of memory");
  trail = resize(NULL, (size_t)variables * sizeof(int));
  while (id < m) {
    ++id;
    store(read_clause(formula));
  }
  finish(formula);
  long long steps = 0;
  for (;;) {
    long long next = read_number(proof);
    if (next <= id)
      reject("non-increasing ID");
    id = next;
    int *row = read_clause(proof);
    verify(row, proof);
    store(row);
    ++steps;
    if (!row[0])
      break;
  }
  finish(proof);
  printf("Trail checker confirmed UNSAT in %lld steps\n", steps);
  return 0;
}
