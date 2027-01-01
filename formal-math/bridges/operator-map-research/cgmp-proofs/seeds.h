#ifndef CGMP_SEEDS_H
#define CGMP_SEEDS_H

#include "ore.h"

/* Look up trusted seed (L, R) in DILATION mode.
 * Sets *is_ogf_out = 1 for OGF seeds (cantor_ogf, takagi_ogf), 0 otherwise.
 * Returns 1 if found, 0 if unknown seed_name (fail closed). */
int seeds_lookup_dil(const char *seed_name, DilOp *L_out, ExpRat *R_out, int *is_ogf_out);

/* Look up trusted seed (L, R) in MAHLER(k) mode.
 * Returns 1 if found, 0 if unknown seed_name or wrong k (fail closed). */
int seeds_lookup_mah(const char *seed_name, unsigned long k, MahOp *L_out, Rat *R_out);

#endif /* CGMP_SEEDS_H */
