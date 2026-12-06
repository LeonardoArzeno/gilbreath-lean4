// bloco3_caixa_roda.cpp — Validacao exata da Secao 4 (Caixa Completa B_N = (N, N^2] e 1a volta da roda P(z)):
//   (1) Deplecao de Buchstab + ultima faixa p > N^{2/3} para N = 1e3, 3e3, 1e4, 3e4, 1e5 (N^2 ate 1e10);
//   (2) Forma bilinear de Chowla no canal (P, P) em B_N para N = 1e3, 3e3, 1e4, 3e4 (N^2 ate 9e8);
//   (3) Palindromo par e 1a volta da roda P(z) para z = 7, 11, 13, 17, 19, 23, 29 (P(29) = 6.47e9).
// Uso: bloco3_caixa_roda.exe <portao|run> <fios> <pasta_saida>
// Compilar (VS 2022, Win7 / Xeon sem AVX2): cl /nologo /O2 /openmp /EHsc /MT bloco3_caixa_roda.cpp /Fe:bloco3_caixa_roda.exe
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <cstdint>
#include <cstring>
#include <vector>
#include <string>
#include <algorithm>
#include <omp.h>

typedef long long i64;
typedef unsigned long long u64;

struct I128 {
    i64 hi; u64 lo;
    I128(i64 v = 0) : hi(v < 0 ? -1LL : 0LL), lo((u64)v) {}
    void add_i64(i64 v) {
        u64 vlo = (u64)v; i64 vhi = (v < 0) ? -1LL : 0LL;
        u64 nlo = lo + vlo; i64 carry = (nlo < lo) ? 1LL : 0LL;
        lo = nlo; hi += vhi + carry;
    }
    void add(const I128& o) {
        u64 nlo = lo + o.lo; i64 carry = (nlo < lo) ? 1LL : 0LL;
        lo = nlo; hi += o.hi + carry;
    }
    I128 neg() const { I128 r; r.lo = ~lo + 1ULL; r.hi = ~hi + (r.lo == 0ULL ? 1LL : 0LL); return r; }
    double to_double() const {
        if (hi < 0) { I128 p = neg(); return -((double)p.hi * 18446744073709551616.0 + (double)p.lo); }
        return (double)hi * 18446744073709551616.0 + (double)lo;
    }
    bool operator==(const I128& o) const { return hi == o.hi && lo == o.lo; }
};

static std::vector<u64> gera_primos(u64 limit) {
    std::vector<unsigned char> c((size_t)limit + 1, 1);
    std::vector<u64> ps;
    for (u64 i = 2; i * i <= limit; i++)
        if (c[(size_t)i])
            for (u64 j = i * i; j <= limit; j += i) c[(size_t)j] = 0;
    for (u64 i = 2; i <= limit; i++) if (c[(size_t)i]) ps.push_back(i);
    return ps;
}

// ---------- Parte 1: Deplecao de Buchstab e ultima faixa p > N^{2/3} em B_N = (N, N^2] ----------
static void roda_buchstab(const std::vector<u64>& Ns, int fios, FILE* fout) {
    fprintf(fout, "N,N2,d_phi,d_t,surv_N23,surv2_N23,pi_BN,pi2_BN,rho1,rho2,rho2_over_rho1sq,frac_depl1_lastband,frac_depl2_lastband,seg\n");
    for (u64 N : Ns) {
        double ts = omp_get_wtime();
        u64 N2 = N * N;
        u64 N23 = (u64)floor(pow((double)N, 2.0 / 3.0) + 1e-9);
        std::vector<u64> ps = gera_primos(N);
        double d_phi = 1.0, d_t = 0.5; // p=2: 1/2 para phi, 1/2 para t(P)/P (fator 2 de pares impares -> 1/2 * prod_{p>=3} (p-2)/p)
        // Na convencao exata: d_phi = phi(P(N))/P(N) = prod_{p<=N} (p-1)/p ; d_t = t(P(N))/P(N) = (1/2) * prod_{3<=p<=N} (p-2)/p
        for (u64 p : ps) {
            d_phi *= (double)(p - 1) / (double)p;
            if (p >= 3) d_t *= (double)(p - 2) / (double)p;
        }
        u64 L0 = (N + 1) | 1ULL;
        u64 R0 = (N2 & 1ULL) ? N2 : (N2 - 1);
        u64 total_odds = (R0 - L0) / 2 + 1;
        const u64 CHUNK = 1ULL << 20; // 1M impares por bloco
        u64 nchunks = (total_odds + CHUNK - 1) / CHUNK;

        u64 surv_N23 = 0, surv2_N23 = 0, pi_BN = 0, pi2_BN = 0;
        // Guardar tambem o estado de fronteira (ultimo impar de cada bloco) para contar pares (x, x+2) cruzando blocos!
        std::vector<unsigned char> first_a((size_t)nchunks, 0), last_a((size_t)nchunks, 0);
        std::vector<unsigned char> first_b((size_t)nchunks, 0), last_b((size_t)nchunks, 0);

        omp_set_num_threads(fios);
#pragma omp parallel for schedule(dynamic, 1) reduction(+:surv_N23,surv2_N23,pi_BN,pi2_BN)
        for (i64 ci = 0; ci < (i64)nchunks; ci++) {
            u64 i0 = (u64)ci * CHUNK;
            u64 n = std::min<u64>(CHUNK, total_odds - i0);
            u64 cur = L0 + 2 * i0;
            u64 H = cur + 2 * n;
            std::vector<unsigned char> bits((size_t)n, 1);
            // Passo A: crivar primos 3 <= p <= N^{2/3}
            size_t t = 0;
            for (; t < ps.size(); t++) {
                u64 p = ps[t];
                if (p == 2) continue;
                if (p > N23) break;
                u64 ini = p * p;
                if (ini < cur) { ini = ((cur + p - 1) / p) * p; if ((ini & 1ULL) == 0) ini += p; }
                for (u64 j = (ini - cur) >> 1; j < n; j += p) bits[(size_t)j] = 0;
            }
            u64 la = 0, la2 = 0;
            first_a[(size_t)ci] = bits[0]; last_a[(size_t)ci] = bits[(size_t)(n - 1)];
            for (u64 j = 0; j < n; j++) {
                if (bits[(size_t)j]) { la++; if (j + 1 < n && bits[(size_t)(j + 1)]) la2++; }
            }
            surv_N23 += la; surv2_N23 += la2;

            // Passo B: crivar ultima faixa N^{2/3} < p <= N
            for (; t < ps.size(); t++) {
                u64 p = ps[t];
                if (p * p >= H) break;
                u64 ini = p * p;
                if (ini < cur) { ini = ((cur + p - 1) / p) * p; if ((ini & 1ULL) == 0) ini += p; }
                for (u64 j = (ini - cur) >> 1; j < n; j += p) bits[(size_t)j] = 0;
            }
            u64 lb = 0, lb2 = 0;
            first_b[(size_t)ci] = bits[0]; last_b[(size_t)ci] = bits[(size_t)(n - 1)];
            for (u64 j = 0; j < n; j++) {
                if (bits[(size_t)j]) { lb++; if (j + 1 < n && bits[(size_t)(j + 1)]) lb2++; }
            }
            pi_BN += lb; pi2_BN += lb2;
        }
        for (u64 ci = 0; ci + 1 < nchunks; ci++) {
            if (last_a[(size_t)ci] && first_a[(size_t)(ci + 1)]) surv2_N23++;
            if (last_b[(size_t)ci] && first_b[(size_t)(ci + 1)]) pi2_BN++;
        }
        double len = (double)(N2 - N);
        double exp1 = len * d_phi;
        double exp2 = len * d_t;
        double rho1 = (double)pi_BN / exp1;
        double rho2 = (double)pi2_BN / exp2;
        double d_phi23 = 1.0, d_t23 = 0.5;
        for (u64 p : ps) {
            if (p > N23) break;
            d_phi23 *= (double)(p - 1) / (double)p;
            if (p >= 3) d_t23 *= (double)(p - 2) / (double)p;
        }
        double rho1_23 = (double)surv_N23 / (len * d_phi23);
        double rho2_23 = (double)surv2_N23 / (len * d_t23);
        double f1 = (fabs(1.0 - rho1) > 1e-12) ? ((rho1_23 - rho1) / (1.0 - rho1)) : 0.0;
        double f2 = (fabs(1.0 - rho2) > 1e-12) ? ((rho2_23 - rho2) / (1.0 - rho2)) : 0.0;
        double seg = omp_get_wtime() - ts;
        fprintf(fout, "%llu,%llu,%.8f,%.8f,%llu,%llu,%llu,%llu,%.6f,%.6f,%.6f,%.5f,%.5f,%.2f\n",
                N, N2, d_phi, d_t, surv_N23, surv2_N23, pi_BN, pi2_BN, rho1, rho2, rho2 / (rho1 * rho1), f1, f2, seg);
        printf("[Buchstab N=%6llu] rho1=%.5f rho2=%.5f rho2/rho1^2=%.5f | last_band(1)=%.1f%% last_band(2)=%.1f%% | %.1fs\n",
               N, rho1, rho2, rho2 / (rho1 * rho1), 100.0 * f1, 100.0 * f2, seg);
        fflush(stdout);
    }
}

// ---------- Parte 2: Chowla bilinear no canal (P, P) em B_N = (N, N^2] ----------
static void roda_chowla(const std::vector<u64>& Ns, int fios, FILE* fout) {
    fprintf(fout, "N,N2,LL,LP,PL,PP,total,band0,band1,band2,band3,seg\n");
    for (u64 N : Ns) {
        double ts = omp_get_wtime();
        u64 N2 = N * N;
        std::vector<u64> ps = gera_primos(N);
        // Faixas logaritmicas de max(a, b) em [1, N): 4 quartis logaritmicos
        double logN = log((double)N);
        u64 cuts[3];
        for (int b = 0; b < 3; b++) cuts[b] = (u64)floor(exp(logN * (double)(b + 1) / 4.0));

        // Segmentos de [N+1, N^2] com sobreposicao de 2 elementos para (n, n+2)
        const u64 SEGL = 1ULL << 19; // 512K inteiros
        u64 Lstart = N + 1;
        u64 total_len = N2 - Lstart + 1; // queremos n em [N+1, N^2 - 2]
        u64 nchunks = (total_len + SEGL - 1) / SEGL;

        i64 sLL = 0, sLP = 0, sPL = 0, sPP = 0;
        i64 band0 = 0, band1 = 0, band2 = 0, band3 = 0;
        omp_set_num_threads(fios);
#pragma omp parallel for schedule(dynamic, 1) reduction(+:sLL,sLP,sPL,sPP,band0,band1,band2,band3)
        for (i64 ci = 0; ci < (i64)nchunks; ci++) {
            u64 L = Lstart + (u64)ci * SEGL;
            u64 R_eval = std::min<u64>(N2 - 2, L + SEGL - 1);
            if (L > R_eval) continue;
            u64 R = R_eval + 2;
            size_t len = (size_t)(R - L + 1);
            std::vector<u64> rem(len);
            std::vector<uint8_t> par(len, 0);
            for (size_t i = 0; i < len; i++) rem[i] = L + (u64)i;

            for (u64 p : ps) {
                u64 ini = ((L + p - 1) / p) * p;
                for (u64 x = ini; x <= R; x += p) {
                    size_t idx = (size_t)(x - L);
                    while (rem[idx] % p == 0) { rem[idx] /= p; par[idx] ^= 1; }
                }
            }
            // Apos dividir por todos p <= N: rem[i] == 1 => N-liso (canal L); rem[i] > 1 => primo > N (canal P), parte lisa a = x / rem[i] < N!
            for (u64 x = L; x <= R_eval; x++) {
                size_t i1 = (size_t)(x - L), i2 = i1 + 2;
                bool p1 = (rem[i1] > 1), p2 = (rem[i2] > 1);
                int lam1 = ((par[i1] ^ (p1 ? 1 : 0)) == 0) ? 1 : -1;
                int lam2 = ((par[i2] ^ (p2 ? 1 : 0)) == 0) ? 1 : -1;
                int prod = lam1 * lam2;
                if (!p1 && !p2) sLL += prod;
                else if (!p1 && p2) sLP += prod;
                else if (p1 && !p2) sPL += prod;
                else {
                    sPP += prod;
                    u64 a = x / rem[i1];
                    u64 b = (x + 2) / rem[i2];
                    u64 mx = std::max(a, b);
                    if (mx < cuts[0]) band0 += prod;
                    else if (mx < cuts[1]) band1 += prod;
                    else if (mx < cuts[2]) band2 += prod;
                    else band3 += prod;
                }
            }
        }
        double denom = (double)(N2 - 2 - N);
        double seg = omp_get_wtime() - ts;
        fprintf(fout, "%llu,%llu,%.7f,%.7f,%.7f,%.7f,%.7f,%.7f,%.7f,%.7f,%.7f,%.2f\n",
                N, N2, sLL / denom, sLP / denom, sPL / denom, sPP / denom, (sLL + sLP + sPL + sPP) / denom,
                band0 / denom, band1 / denom, band2 / denom, band3 / denom, seg);
        printf("[Chowla B_%llu] LL=%+.5f LP=%+.5f PL=%+.5f PP=%+.5f tot=%+.5f | PP bands=(%+.5f,%+.5f,%+.5f,%+.5f) | %.1fs\n",
               N, sLL / denom, sLP / denom, sPL / denom, sPP / denom, (sLL + sLP + sPL + sPP) / denom,
               band0 / denom, band1 / denom, band2 / denom, band3 / denom, seg);
        fflush(stdout);
    }
}

// ---------- Parte 3: Palindromo e 1a volta da roda P(z) ate z = 29 ----------
struct BlocoRoda {
    u64 first_u, last_u, count_u, min_in;
    I128 sum_abs, sum_dc; // sinal local iniciando em +1
};

static void roda_palindromo_volta(const std::vector<u64>& zs, int fios, FILE* fout) {
    fprintf(fout, "z,M,phi,tM,S_left,S_mid,S_right,pal_ok,S_1volta,S_abs,ratio_abs,scaled_sqrt_tM,seg\n");
    for (u64 z : zs) {
        double ts = omp_get_wtime();
        std::vector<u64> ps = gera_primos(z);
        u64 M = 1, phi = 1, tM = 1;
        for (u64 p : ps) {
            M *= p;
            phi *= (p - 1);
            if (p >= 3) tM *= (p - 2);
        }
        // Particiona [1, M/2] e (M/2, M-1] separadamente para medir S_left, S_mid, S_right exatos!
        u64 half = M / 2; // impar!
        auto roda_intervalo = [&](u64 L_in, u64 R_in, u64& out_first, u64& out_last, u64& out_min, I128& out_abs, I128& out_dc) {
            u64 L = L_in | 1ULL;
            u64 R = (R_in & 1ULL) ? R_in : (R_in - 1);
            u64 total_odds = (R - L) / 2 + 1;
            const u64 CHUNK = 1ULL << 19;
            u64 nchunks = (total_odds + CHUNK - 1) / CHUNK;
            std::vector<BlocoRoda> bl((size_t)nchunks);
            omp_set_num_threads(fios);
#pragma omp parallel for schedule(dynamic, 1)
            for (i64 ci = 0; ci < (i64)nchunks; ci++) {
                u64 i0 = (u64)ci * CHUNK;
                u64 n = std::min<u64>(CHUNK, total_odds - i0);
                u64 cur = L + 2 * i0;
                std::vector<unsigned char> bits((size_t)n, 1);
                for (u64 p : ps) {
                    if (p == 2) continue;
                    u64 ini = ((cur + p - 1) / p) * p;
                    if ((ini & 1ULL) == 0) ini += p;
                    for (u64 j = (ini - cur) >> 1; j < n; j += p) bits[(size_t)j] = 0;
                }
                BlocoRoda& B = bl[(size_t)ci];
                B.first_u = 0; B.last_u = 0; B.count_u = 0; B.min_in = 0;
                B.sum_abs = I128(0); B.sum_dc = I128(0);
                u64 prev = 0; int sgn = 1;
                for (u64 j = 0; j < n; j++) {
                    if (!bits[(size_t)j]) continue;
                    u64 u = cur + 2 * j;
                    if (B.count_u == 0) B.first_u = u;
                    else {
                        u64 g = u - prev; u64 k = g >> 1;
                        i64 c = (i64)(g * (k * k - 1));
                        B.sum_abs.add_i64(c);
                        B.sum_dc.add_i64(sgn > 0 ? c : -c);
                        if (k == 1) { B.min_in++; sgn = -sgn; }
                    }
                    prev = u; B.count_u++;
                }
                B.last_u = prev;
            }
            out_first = 0; out_last = 0; out_min = 0; out_abs = I128(0); out_dc = I128(0);
            u64 prev = 0; int sgn = 1;
            for (u64 ci = 0; ci < nchunks; ci++) {
                const BlocoRoda& B = bl[(size_t)ci];
                if (B.count_u == 0) continue;
                if (out_first == 0) out_first = B.first_u;
                if (prev > 0) {
                    u64 g = B.first_u - prev; u64 k = g >> 1;
                    i64 c = (i64)(g * (k * k - 1));
                    out_abs.add_i64(c);
                    out_dc.add_i64(sgn > 0 ? c : -c);
                    if (k == 1) { out_min++; sgn = -sgn; }
                }
                out_min += B.min_in;
                out_abs.add(B.sum_abs);
                out_dc.add(sgn > 0 ? B.sum_dc : B.sum_dc.neg());
                if (B.min_in & 1ULL) sgn = -sgn;
                prev = B.last_u;
            }
            out_last = prev;
        };

        u64 fL, lL, mL, fR, lR, mR;
        I128 absL, dcL, absR, dcR;
        roda_intervalo(1, half - 2, fL, lL, mL, absL, dcL);
        roda_intervalo(half + 2, M - 1, fR, lR, mR, absR, dcR);

        int sgn_mid = (mL & 1ULL) ? -1 : 1;
        u64 g_mid = fR - lL; u64 k_mid = g_mid >> 1;
        i64 c_mid = (i64)(g_mid * (k_mid * k_mid - 1));
        i64 S_mid = sgn_mid * c_mid;
        // Na segunda metade, sinal inicial eh sgn_mid (pois gap central tem k_mid >= 2, nunca minimo!)
        I128 S_right = (sgn_mid > 0) ? dcR : dcR.neg();
        I128 S_1v = dcL;
        S_1v.add_i64(S_mid);
        S_1v.add(S_right);
        I128 S_abs = absL;
        S_abs.add_i64(c_mid);
        S_abs.add(absR);

        bool pal_ok = (dcL == S_right);
        double ratio = fabs(S_1v.to_double()) / S_abs.to_double();
        double scaled = ratio * sqrt((double)tM);
        double seg = omp_get_wtime() - ts;
        fprintf(fout, "%llu,%llu,%llu,%llu,%.0f,%lld,%.0f,%d,%.0f,%.0f,%.8f,%.4f,%.2f\n",
                z, M, phi, tM, dcL.to_double(), S_mid, S_right.to_double(), pal_ok ? 1 : 0,
                S_1v.to_double(), S_abs.to_double(), ratio, scaled, seg);
        printf("[Roda P(%2llu)=%10llu] S_left=%+.0f S_mid=%+lld S_right=%+.0f (pal=%d) | |S1|/Sabs=%.6f (*sqrt(tM)=%.3f) | %.1fs\n",
               z, M, dcL.to_double(), S_mid, S_right.to_double(), pal_ok ? 1 : 0, ratio, scaled, seg);
        fflush(stdout);
    }
}

int main(int argc, char** argv) {
    if (argc < 4) {
        printf("uso: bloco3_caixa_roda.exe <portao|run> <fios> <pasta_saida>\n");
        return 2;
    }
    std::string modo = argv[1];
    int FIOS = atoi(argv[2]);
    std::string pasta = argv[3];
    double t0 = omp_get_wtime();

    std::string cmd = "if not exist \"" + pasta + "\" mkdir \"" + pasta + "\"";
    system(cmd.c_str());

    FILE* fb = fopen((pasta + "\\buchstab.csv").c_str(), "w");
    FILE* fc = fopen((pasta + "\\chowla.csv").c_str(), "w");
    FILE* fr = fopen((pasta + "\\roda_volta.csv").c_str(), "w");

    if (modo == "portao") {
        roda_buchstab({1000}, FIOS, fb);
        roda_chowla({1000}, FIOS, fc);
        roda_palindromo_volta({7, 11, 13, 17, 19}, FIOS, fr);
    } else if (modo == "run") {
        roda_buchstab({1000, 3000, 10000, 30000, 100000}, FIOS, fb);
        roda_chowla({1000, 3000, 10000, 30000}, FIOS, fc);
        roda_palindromo_volta({7, 11, 13, 17, 19, 23, 29}, FIOS, fr);
    } else {
        printf("modo invalido: %s\n", modo.c_str());
        return 2;
    }

    fclose(fb); fclose(fc); fclose(fr);
    printf("BLOCO3_OK | tempo total %.1f s\n", omp_get_wtime() - t0);
    return 0;
}
