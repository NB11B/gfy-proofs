#ifndef CGMP_STEPS_H
#define CGMP_STEPS_H

#include "ore.h"
#include <stddef.h>

#define MAX_WORD_OPS  64
#define MAX_SUBSTEPS  128

typedef struct {
    char label[128];
    DilOp B;
    DilOp A;
} DilStepSpec;

typedef struct {
    char label[128];
    MahOp B;
    MahOp A;
} MahStepSpec;

/* Parse a nested fractal word string in C (e.g. "Fix(Fix(cantor_egf; J2); Jq_1/3)")
 * into seed_name and inner-to-outer high-level operator list.
 * Returns 1 on success, 0 on syntax error (fail closed). */
int steps_parse_fractal_word(const char *raw_word,
                             char *seed_out, size_t seed_sz,
                             char ops_out[][128], size_t max_ops,
                             size_t *n_ops_out);

/* Derive exact expected (label, B, A) substeps in DILATION mode from (is_ogf, ops).
 * Caller must free each out[i].B and out[i].A via dil_clear.
 * Returns 1 on success, 0 on unknown operator or invalid state (fail closed). */
int steps_expand_dil(int is_ogf, const char ops[][128], size_t n_ops, int oneshot_j2,
                     DilStepSpec *out, size_t max_steps, size_t *n_steps_out);

/* Derive exact expected (label, B, A) substeps in MAHLER(k) mode from ops.
 * Caller must free each out[i].B and out[i].A via mah_clear.
 * Returns 1 on success, 0 on unknown operator (fail closed). */
int steps_expand_mah(unsigned long k, const char ops[][128], size_t n_ops,
                     MahStepSpec *out, size_t max_steps, size_t *n_steps_out);

#endif /* CGMP_STEPS_H */
