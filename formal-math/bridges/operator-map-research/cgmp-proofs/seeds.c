#include "seeds.h"
#include <stdlib.h>
#include <string.h>

static void parse_q_or_die(mpq_t out, const char *s) {
    if (!mpq_parse_exact(out, s)) {
        fprintf(stderr, "FATAL: bad hardcoded rational '%s'\n", s);
        exit(2);
    }
}

static void poly_from_strs(Poly *p, size_t n, const char *const *cs) {
    poly_zero(p);
    mpq_t q;
    mpq_init(q);
    for (size_t i = 0; i < n; i++) {
        parse_q_or_die(q, cs[i]);
        poly_set_coeff_q(p, i, q);
    }
    mpq_clear(q);
    poly_trim(p);
}

static void add_dil_poly(DilOp *op, unsigned int d_ord, const char *scale_s,
                         const char *rate_s, size_t n, const char *const *cs) {
    mpq_t sc, rt;
    mpq_init(sc); mpq_init(rt);
    parse_q_or_die(sc, scale_s);
    parse_q_or_die(rt, rate_s);
    Poly p; poly_init(&p);
    poly_from_strs(&p, n, cs);
    Rat r; rat_init(&r);
    rat_set_poly(&r, &p);
    ExpRat er; er_init(&er);
    er_add_term(&er, rt, &r);
    dil_add_term(op, d_ord, sc, &er);
    er_clear(&er); rat_clear(&r); poly_clear(&p);
    mpq_clear(sc); mpq_clear(rt);
}

static void add_dil_const(DilOp *op, unsigned int d_ord, const char *scale_s,
                          const char *rate_s, const char *val_s) {
    const char *arr[1] = { val_s };
    add_dil_poly(op, d_ord, scale_s, rate_s, 1, arr);
}

static void add_er_rat(ExpRat *er, const char *rate_s,
                       size_t nn, const char *const *num_s,
                       size_t nd, const char *const *den_s) {
    mpq_t rt; mpq_init(rt);
    parse_q_or_die(rt, rate_s);
    Poly pn, pd; poly_init(&pn); poly_init(&pd);
    poly_from_strs(&pn, nn, num_s);
    poly_from_strs(&pd, nd, den_s);
    Rat r; rat_init(&r);
    rat_set_frac(&r, &pn, &pd);
    er_add_term(er, rt, &r);
    rat_clear(&r); poly_clear(&pn); poly_clear(&pd); mpq_clear(rt);
}

static void add_mah_poly(MahOp *op, unsigned int d_ord, unsigned int s_pow,
                         size_t n, const char *const *cs) {
    Poly p; poly_init(&p);
    poly_from_strs(&p, n, cs);
    Rat r; rat_init(&r);
    rat_set_poly(&r, &p);
    mah_add_term(op, d_ord, s_pow, &r);
    rat_clear(&r); poly_clear(&p);
}

static void build_euler_smooth(DilOp *L_out, const int *primes, size_t np) {
    dil_zero(L_out);
    add_dil_const(L_out, 0, "1", "0", "1");
    for (size_t i = 0; i < np; i++) {
        int p = primes[i];
        char sc[32], cf[32];
        snprintf(sc, sizeof(sc), "1/%d", p);
        snprintf(cf, sizeof(cf), "-1/%d", p * p);
        DilOp fac; dil_init(&fac);
        add_dil_const(&fac, 0, "1", "0", "1");
        add_dil_const(&fac, 0, sc, "0", cf);
        dil_compose(L_out, L_out, &fac);
        dil_clear(&fac);
    }
    DilOp dm1; dil_init(&dm1);
    add_dil_const(&dm1, 1, "1", "0", "1");
    add_dil_const(&dm1, 0, "1", "0", "-1");
    dil_compose(L_out, &dm1, L_out);
    dil_clear(&dm1);
}

int seeds_lookup_dil(const char *name, DilOp *L, ExpRat *R, int *is_ogf_out) {
    dil_zero(L);
    er_zero(R);
    if (is_ogf_out) *is_ogf_out = 0;

    /* ---- 1. Fractal seeds (OreSeedsAndCommutation.lean) ---- */
    if (strcmp(name, "cantor_egf") == 0 || strcmp(name, "cantor_ogf") == 0) {
        if (is_ogf_out) *is_ogf_out = (strcmp(name, "cantor_ogf") == 0);
        add_dil_const(L, 0, "1", "0", "1");
        add_dil_const(L, 0, "1/3", "0", "-1/2");
        add_dil_const(L, 0, "1/3", "2/3", "-1/2");
        return 1;
    }
    if (strcmp(name, "takagi_egf") == 0 || strcmp(name, "takagi_ogf") == 0) {
        if (is_ogf_out) *is_ogf_out = (strcmp(name, "takagi_ogf") == 0);
        add_dil_const(L, 0, "1", "0", "1");
        add_dil_const(L, 0, "1/2", "0", "-1/4");
        add_dil_const(L, 0, "1/2", "1/2", "-1/4");
        const char *x2[3] = {"0", "0", "1"};
        const char *n1[1] = {"1"};
        const char *nm2[1] = {"-2"};
        add_er_rat(R, "0", 1, n1, 3, x2);
        add_er_rat(R, "1/2", 1, nm2, 3, x2);
        add_er_rat(R, "1", 1, n1, 3, x2);
        return 1;
    }

    /* ---- 2. Universality Family A (self-similar) ---- */
    if (strcmp(name, "A1_unequal_cantor_p1_3") == 0) {
        add_dil_const(L, 0, "1", "0", "1");
        add_dil_const(L, 0, "1/3", "0", "-1/3");
        add_dil_const(L, 0, "1/3", "2/3", "-2/3");
        return 1;
    }
    if (strcmp(name, "A2_incommensurate_IFS_1_2_and_1_3") == 0) {
        add_dil_const(L, 0, "1", "0", "1");
        add_dil_const(L, 0, "1/2", "0", "-1/2");
        add_dil_const(L, 0, "1/3", "2/3", "-1/2");
        return 1;
    }
    if (strcmp(name, "A3_weierstrass_ps_analog") == 0) {
        add_dil_const(L, 2, "1", "0", "1");
        add_dil_const(L, 0, "1", "0", "1");
        add_dil_const(L, 2, "1/2", "0", "-1/8");
        add_dil_const(L, 0, "1/2", "0", "-1/2");
        return 1;
    }
    if (strcmp(name, "A4_derham_lebesgue_p1_3") == 0) {
        add_dil_const(L, 0, "1", "0", "1");
        add_dil_const(L, 0, "1/2", "0", "-1/3");
        add_dil_const(L, 0, "1/2", "1/2", "-2/3");
        return 1;
    }

    /* ---- 3. Universality Family B (bivariate q-series, q = 1/2) ---- */
    if (strcmp(name, "B1_bivariate_partition_P_x_q") == 0) {
        const char *p[2] = {"1", "-1/2"};
        add_dil_poly(L, 0, "1", "0", 2, p);
        add_dil_const(L, 0, "1/2", "0", "-1");
        return 1;
    }
    if (strcmp(name, "B2_partial_jacobi_theta") == 0) {
        const char *mx[2] = {"0", "-1"};
        const char *one[1] = {"1"};
        add_dil_const(L, 0, "1", "0", "1");
        add_dil_poly(L, 0, "1/2", "0", 2, mx);
        add_er_rat(R, "0", 1, one, 1, one);
        return 1;
    }
    if (strcmp(name, "B3a_rogers_ramanujan_G") == 0) {
        const char *p[2] = {"0", "-1/2"};
        add_dil_const(L, 0, "1", "0", "1");
        add_dil_const(L, 0, "1/2", "0", "-1");
        add_dil_poly(L, 0, "1/4", "0", 2, p);
        return 1;
    }
    if (strcmp(name, "B3b_rogers_ramanujan_H") == 0) {
        const char *p[2] = {"0", "-1/4"};
        add_dil_const(L, 0, "1", "0", "1");
        add_dil_const(L, 0, "1/2", "0", "-1");
        add_dil_poly(L, 0, "1/4", "0", 2, p);
        return 1;
    }
    if (strcmp(name, "B4a_q_exp_little_eq") == 0) {
        const char *p[2] = {"1", "-1"};
        add_dil_poly(L, 0, "1", "0", 2, p);
        add_dil_const(L, 0, "1/2", "0", "-1");
        return 1;
    }
    if (strcmp(name, "B4b_q_exp_big_Eq") == 0) {
        const char *p[2] = {"-1", "-1"};
        add_dil_const(L, 0, "1", "0", "1");
        add_dil_poly(L, 0, "1/2", "0", 2, p);
        return 1;
    }

    /* ---- 4. Universality Family D (classical D-finite) ---- */
    if (strcmp(name, "D1_exp") == 0) {
        add_dil_const(L, 1, "1", "0", "1");
        add_dil_const(L, 0, "1", "0", "-1");
        return 1;
    }
    if (strcmp(name, "D2_bessel_J0") == 0) {
        const char *px[2] = {"0", "1"};
        add_dil_poly(L, 2, "1", "0", 2, px);
        add_dil_const(L, 1, "1", "0", "1");
        add_dil_poly(L, 0, "1", "0", 2, px);
        return 1;
    }
    if (strcmp(name, "D3_airy_Ai1") == 0) {
        const char *mx[2] = {"0", "-1"};
        add_dil_const(L, 2, "1", "0", "1");
        add_dil_poly(L, 0, "1", "0", 2, mx);
        return 1;
    }
    if (strcmp(name, "D4_hypergeom_2F1_half") == 0) {
        const char *p2[3] = {"0", "1", "-1"};
        const char *p1[2] = {"1", "-2"};
        add_dil_poly(L, 2, "1", "0", 3, p2);
        add_dil_poly(L, 1, "1", "0", 2, p1);
        add_dil_const(L, 0, "1", "0", "-1/4");
        return 1;
    }
    if (strcmp(name, "D5_legendre_nu_1_2") == 0) {
        const char *p2[3] = {"1", "0", "-1"};
        const char *p1[2] = {"0", "-2"};
        add_dil_poly(L, 2, "1", "0", 3, p2);
        add_dil_poly(L, 1, "1", "0", 2, p1);
        add_dil_const(L, 0, "1", "0", "3/4");
        return 1;
    }
    if (strcmp(name, "D6a_central_binomial") == 0) {
        const char *p1[2] = {"1", "-4"};
        add_dil_poly(L, 1, "1", "0", 2, p1);
        add_dil_const(L, 0, "1", "0", "-2");
        return 1;
    }
    if (strcmp(name, "D6b_catalan") == 0) {
        const char *p1[3] = {"0", "1", "-4"};
        const char *p0[2] = {"1", "-2"};
        const char *one[1] = {"1"};
        add_dil_poly(L, 1, "1", "0", 3, p1);
        add_dil_poly(L, 0, "1", "0", 2, p0);
        add_er_rat(R, "0", 1, one, 1, one);
        return 1;
    }

    /* ---- 5. Universality Family E (finite B-smooth Euler products) ---- */
    if (strcmp(name, "E1a_smooth_2_3") == 0) {
        const int ps[2] = {2, 3};
        build_euler_smooth(L, ps, 2);
        return 1;
    }
    if (strcmp(name, "E1b_smooth_2_3_5") == 0) {
        const int ps[3] = {2, 3, 5};
        build_euler_smooth(L, ps, 3);
        return 1;
    }

    /* ---- 6. Modular bridge seeds (proved for all n in Part 1 check_modular) ---- */
    if (strcmp(name, "M1_y_E4_quarter") == 0) {
        const char *c0[1] = {"5"};
        const char *c1[2] = {"-144", "216"};
        const char *c2[3] = {"0", "-144", "144"};
        add_dil_poly(L, 0, "1", "0", 1, c0);
        add_dil_poly(L, 1, "1", "0", 2, c1);
        add_dil_poly(L, 2, "1", "0", 3, c2);
        return 1;
    }
    if (strcmp(name, "M2_E4") == 0) {
        const char *c0[2] = {"-90", "320"};
        const char *c1[3] = {"648", "-11250", "17600"};
        const char *c2[4] = {"0", "9720", "-55485", "56160"};
        const char *c3[5] = {"0", "0", "16200", "-55530", "41760"};
        const char *c4[6] = {"0", "0", "0", "6480", "-16200", "9720"};
        const char *c5[7] = {"0", "0", "0", "0", "648", "-1296", "648"};
        add_dil_poly(L, 0, "1", "0", 2, c0);
        add_dil_poly(L, 1, "1", "0", 3, c1);
        add_dil_poly(L, 2, "1", "0", 4, c2);
        add_dil_poly(L, 3, "1", "0", 5, c3);
        add_dil_poly(L, 4, "1", "0", 6, c4);
        add_dil_poly(L, 5, "1", "0", 7, c5);
        return 1;
    }
    if (strcmp(name, "M3_E6") == 0) {
        const char *c0[4]  = {"-1512","-54327","-121170","-27111"};
        const char *c1[8]  = {"-5184","113616","-1246887","3653445","-5610093","4936383","-2271360","430080"};
        const char *c2[9]  = {"0","-326592","4248720","-20910120","51664620","-71524320","56712012","-24165120","4300800"};
        const char *c3[10] = {"0","0","-1560384","15492960","-62400100","134141420","-167844460","123059524","-49185920","8296960"};
        const char *c4[11] = {"0","0","0","-1814400","15548400","-55848240","109519200","-127058400","87418800","-33087600","5322240"};
        const char *c5[12] = {"0","0","0","0","-725760","5671008","-18839520","34534080","-37759680","24645600","-8896608","1370880"};
        const char *c6[13] = {"0","0","0","0","0","-108864","798336","-2503872","4354560","-4536000","2830464","-979776","145152"};
        const char *c7[14] = {"0","0","0","0","0","0","-5184","36288","-108864","181440","-181440","108864","-36288","5184"};
        add_dil_poly(L, 0, "1", "0", 4, c0);
        add_dil_poly(L, 1, "1", "0", 8, c1);
        add_dil_poly(L, 2, "1", "0", 9, c2);
        add_dil_poly(L, 3, "1", "0", 10, c3);
        add_dil_poly(L, 4, "1", "0", 11, c4);
        add_dil_poly(L, 5, "1", "0", 12, c5);
        add_dil_poly(L, 6, "1", "0", 13, c6);
        add_dil_poly(L, 7, "1", "0", 14, c7);
        return 1;
    }
    if (strcmp(name, "M4_E2") == 0 || strcmp(name, "M5_Sigma1_inhom") == 0) {
        const char *c0[1] = {"1"};
        const char *c1[3] = {"72", "-250", "160"};
        const char *c2[4] = {"0", "216", "-504", "288"};
        const char *c3[5] = {"0", "0", "72", "-144", "72"};
        add_dil_poly(L, 0, "1", "0", 1, c0);
        add_dil_poly(L, 1, "1", "0", 3, c1);
        add_dil_poly(L, 2, "1", "0", 4, c2);
        add_dil_poly(L, 3, "1", "0", 5, c3);
        if (strcmp(name, "M5_Sigma1_inhom") == 0) {
            const char *rn[1] = {"1/24"};
            const char *rd[1] = {"1"};
            add_er_rat(R, "0", 1, rn, 1, rd);
        }
        return 1;
    }
    if (strcmp(name, "M6_theta3_sq") == 0) {
        const char *c0[1] = {"1"};
        const char *c1[2] = {"-4", "8"};
        const char *c2[3] = {"0", "-4", "4"};
        add_dil_poly(L, 0, "1", "0", 1, c0);
        add_dil_poly(L, 1, "1", "0", 2, c1);
        add_dil_poly(L, 2, "1", "0", 3, c2);
        return 1;
    }
    if (strcmp(name, "M7_eta_sq_ps") == 0) {
        const char *c0[2] = {"-3", "4"};
        const char *c1[3] = {"36", "-96", "60"};
        const char *c2[4] = {"0", "36", "-72", "36"};
        add_dil_poly(L, 0, "1", "0", 2, c0);
        add_dil_poly(L, 1, "1", "0", 3, c1);
        add_dil_poly(L, 2, "1", "0", 4, c2);
        return 1;
    }
    if (strcmp(name, "M8_Delta") == 0) {
        const char *c0[2]  = {"-3359232","1399680"};
        const char *c1[8]  = {"0","3359232","-2799360","3124707840","-134318784600","988597209600","-2152550400000","1377632256000"};
        const char *c2[9]  = {"0","0","0","-11654435520","1091050112880","-15504881792400","66494818790400","-105462054297600","54829763788800"};
        const char *c3[10] = {"0","0","0","4585351680","-1124897155200","31110338029680","-240153761647800","715554662222400","-890703830016000","389456638771200"};
        const char *c4[11] = {"0","0","0","0","218568430080","-14624469699840","208401767814240","-1078126045881885","2453864167634880","-2513571130470400","947489544601600"};
        const char *c5[12] = {"0","0","0","0","0","1657757477376","-54639492171264","506887053112440","-1961802071511282","3613845039764960","-3146401698119680","1041678589952000"};
        const char *c6[13] = {"0","0","0","0","0","0","3927506558976","-82092060610560","560103908436072","-1732195296379548","2683506821355360","-2032800976926720","599712841728000"};
        const char *c7[14] = {"0","0","0","0","0","0","0","3912134713344","-59228361713664","319617413725896","-824660270638776","1103898145058280","-740465975208960","196934007029760"};
        const char *c8[15] = {"0","0","0","0","0","0","0","0","1910912560128","-22687403042304","101527958024064","-225228552408288","265776959242080","-160036925368320","38737050992640"};
        const char *c9[16] = {"0","0","0","0","0","0","0","0","0","496702761984","-4869832720896","18676439949024","-36416754069696","38467780157664","-21022110869760","4667774791680"};
        const char *c10[17]= {"0","0","0","0","0","0","0","0","0","0","71094786048","-596559712320","2008214208000","-3499963758720","3349781360640","-1676298431808","343731548160"};
        const char *c11[18]= {"0","0","0","0","0","0","0","0","0","0","0","5546092032","-40873921920","122979617280","-194101090560","169973406720","-78468953472","14944849920"};
        const char *c12[19]= {"0","0","0","0","0","0","0","0","0","0","0","0","218350080","-1441110528","3930301440","-5677102080","4585351680","-1965150720","349360128"};
        const char *c13[20]= {"0","0","0","0","0","0","0","0","0","0","0","0","0","3359232","-20155392","50388480","-67184640","50388480","-20155392","3359232"};
        add_dil_poly(L, 0, "1", "0", 2, c0);
        add_dil_poly(L, 1, "1", "0", 8, c1);
        add_dil_poly(L, 2, "1", "0", 9, c2);
        add_dil_poly(L, 3, "1", "0", 10, c3);
        add_dil_poly(L, 4, "1", "0", 11, c4);
        add_dil_poly(L, 5, "1", "0", 12, c5);
        add_dil_poly(L, 6, "1", "0", 13, c6);
        add_dil_poly(L, 7, "1", "0", 14, c7);
        add_dil_poly(L, 8, "1", "0", 15, c8);
        add_dil_poly(L, 9, "1", "0", 16, c9);
        add_dil_poly(L, 10, "1", "0", 17, c10);
        add_dil_poly(L, 11, "1", "0", 18, c11);
        add_dil_poly(L, 12, "1", "0", 19, c12);
        add_dil_poly(L, 13, "1", "0", 20, c13);
        return 1;
    }

    return 0;
}

int seeds_lookup_mah(const char *name, unsigned long k, MahOp *L, Rat *R) {
    mah_zero(L);
    L->k = k;
    rat_zero(R);
    if (k != 2) return 0;

    if (strcmp(name, "C1_thue_morse") == 0) {
        const char *one[1] = {"1"};
        const char *c1[2] = {"-1", "1"};
        add_mah_poly(L, 0, 0, 1, one);
        add_mah_poly(L, 0, 1, 2, c1);
        return 1;
    }
    if (strcmp(name, "C2_lacunary_sum_x_2n") == 0) {
        const char *one[1] = {"1"};
        const char *m1[1] = {"-1"};
        const char *px[2] = {"0", "1"};
        add_mah_poly(L, 0, 0, 1, one);
        add_mah_poly(L, 0, 1, 1, m1);
        Poly p; poly_init(&p);
        poly_from_strs(&p, 2, px);
        rat_set_poly(R, &p);
        poly_clear(&p);
        return 1;
    }
    if (strcmp(name, "C3_stern_diatomic") == 0) {
        const char *one[1] = {"1"};
        const char *c1[3] = {"-1", "-1", "-1"};
        add_mah_poly(L, 0, 0, 1, one);
        add_mah_poly(L, 0, 1, 3, c1);
        return 1;
    }
    if (strcmp(name, "C4_baum_sweet") == 0) {
        const char *one[1] = {"1"};
        const char *mx[2] = {"0", "-1"};
        const char *m1[1] = {"-1"};
        add_mah_poly(L, 0, 0, 1, one);
        add_mah_poly(L, 0, 1, 2, mx);
        add_mah_poly(L, 0, 2, 1, m1);
        return 1;
    }
    if (strcmp(name, "C5_rudin_shapiro") == 0) {
        const char *one[1] = {"1"};
        const char *c1[2] = {"-1", "1"};
        const char *c2[2] = {"0", "-2"};
        add_mah_poly(L, 0, 0, 1, one);
        add_mah_poly(L, 0, 1, 2, c1);
        add_mah_poly(L, 0, 2, 2, c2);
        return 1;
    }

    return 0;
}
