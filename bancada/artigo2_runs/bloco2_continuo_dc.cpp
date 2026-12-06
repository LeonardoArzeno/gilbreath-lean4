// bloco2_continuo_dc.cpp — Varredura continua [3, X] sem FFT com acumulacao exata 128-bit de D_real(X) vs barreira de Holder H(X).
// Paralelizado em blocos disjuntos de 1e8 (costura exata pela paridade do numero de gemeos).
// Uso: bloco2_continuo_dc.exe <X_max> <fios> <pasta_saida>
// Compilar (VS 2022, Win7 / Xeon sem AVX2): cl /nologo /O2 /openmp /EHsc /MT bloco2_continuo_dc.cpp /Fe:bloco2_continuo_dc.exe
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

// Inteiro exato com sinal de 128 bits (sem depender de __int128 do GCC)
struct I128 {
    i64 hi;
    u64 lo;
    I128(i64 v = 0) : hi(v < 0 ? -1LL : 0LL), lo((u64)v) {}
    void add_i64(i64 v) {
        u64 vlo = (u64)v;
        i64 vhi = (v < 0) ? -1LL : 0LL;
        u64 nlo = lo + vlo;
        i64 carry = (nlo < lo) ? 1LL : 0LL;
        lo = nlo;
        hi += vhi + carry;
    }
    void add(const I128& o) {
        u64 nlo = lo + o.lo;
        i64 carry = (nlo < lo) ? 1LL : 0LL;
        lo = nlo;
        hi += o.hi + carry;
    }
    I128 neg() const {
        I128 r;
        r.lo = ~lo + 1ULL;
        r.hi = ~hi + (r.lo == 0ULL ? 1LL : 0LL);
        return r;
    }
    double to_double() const {
        if (hi < 0) {
            I128 p = neg();
            return -((double)p.hi * 18446744073709551616.0 + (double)p.lo);
        }
        return (double)hi * 18446744073709551616.0 + (double)lo;
    }
    bool operator==(const I128& o) const { return hi == o.hi && lo == o.lo; }
};

static std::vector<u64> base_primes;

static void gera_base(u64 limit) {
    base_primes.clear();
    std::vector<unsigned char> c((size_t)limit + 1, 1);
    for (u64 i = 2; i * i <= limit; i++)
        if (c[(size_t)i])
            for (u64 j = i * i; j <= limit; j += i) c[(size_t)j] = 0;
    for (u64 i = 3; i <= limit; i += 2)
        if (c[(size_t)i]) base_primes.push_back(i);
}

struct BlocoResumo {
    u64 L, R;
    u64 first_p, last_p;
    u64 count_p;
    u64 count_twins_in;
    I128 sum_abs_in;
    I128 sum_dc_in; // com sinal local iniciando em +1
    u64 ident_fail;
};

static void processa_bloco(u64 L_in, u64 R_in, BlocoResumo& B) {
    B.L = L_in; B.R = R_in;
    B.first_p = 0; B.last_p = 0; B.count_p = 0; B.count_twins_in = 0;
    B.sum_abs_in = I128(0); B.sum_dc_in = I128(0); B.ident_fail = 0;

    u64 L = (L_in <= 3) ? 3 : (L_in | 1ULL);
    u64 R = (R_in & 1ULL) ? R_in : (R_in - 1);
    if (L > R) return;

    const u64 SEGB = 1ULL << 19; // 512K impares = 1M inteiros (cabe no L2)
    std::vector<unsigned char> bits;
    u64 prev = 0;
    int sinal = 1;

    for (u64 cur = L; cur <= R; cur += 2 * SEGB) {
        u64 n = std::min<u64>(SEGB, (R - cur) / 2 + 1);
        bits.assign((size_t)n, 1);
        u64 H = cur + 2 * n;
        for (size_t t = 0; t < base_primes.size(); t++) {
            u64 p = base_primes[t];
            if (p * p >= H) break;
            u64 ini = p * p;
            if (ini < cur) {
                ini = ((cur + p - 1) / p) * p;
                if ((ini & 1ULL) == 0) ini += p;
            }
            for (u64 j = (ini - cur) >> 1; j < n; j += p) bits[(size_t)j] = 0;
        }
        for (u64 j = 0; j < n; j++) {
            if (!bits[(size_t)j]) continue;
            u64 b = cur + 2 * j;
            if (B.count_p == 0) {
                B.first_p = b;
            } else {
                u64 g = b - prev;
                u64 k = g >> 1;
                if (k * k >= prev + b - 1) B.ident_fail++;
                i64 contrib = (i64)(g * (k * k - 1));
                B.sum_abs_in.add_i64(contrib);
                B.sum_dc_in.add_i64(sinal > 0 ? contrib : -contrib);
                if (k == 1) { B.count_twins_in++; sinal = -sinal; }
            }
            prev = b;
            B.count_p++;
        }
    }
    B.last_p = prev;
}

struct ResultadoContinuo {
    u64 pi_total; // incluindo o primo 2
    u64 pi2_total;
    I128 sum_abs;
    I128 sum_dc;
    u64 ident_fail;
};

static ResultadoContinuo executa_continuo(u64 Xmax, u64 chunk_sz, int fios, FILE* fcsv) {
    u64 nblocks = (Xmax + chunk_sz - 1) / chunk_sz;
    std::vector<BlocoResumo> blocos((size_t)nblocks);
    omp_set_num_threads(fios);
#pragma omp parallel for schedule(dynamic, 1)
    for (i64 bi = 0; bi < (i64)nblocks; bi++) {
        u64 L = (bi == 0) ? 3ULL : ((u64)bi * chunk_sz + 1ULL);
        u64 R = std::min<u64>(Xmax, (u64)(bi + 1) * chunk_sz);
        processa_bloco(L, R, blocos[(size_t)bi]);
    }

    ResultadoContinuo res;
    res.pi_total = 1; // primo 2
    res.pi2_total = 0;
    res.sum_abs = I128(0);
    res.sum_dc = I128(0);
    res.ident_fail = 0;

    u64 prev_last = 0;
    int sinal = 1;
    u64 next_pow = 1000000ULL;

    for (u64 bi = 0; bi < nblocks; bi++) {
        const BlocoResumo& B = blocos[(size_t)bi];
        if (B.count_p == 0) continue;
        if (prev_last > 0) {
            u64 g = B.first_p - prev_last;
            u64 k = g >> 1;
            if (k * k >= prev_last + B.first_p - 1) res.ident_fail++;
            i64 contrib = (i64)(g * (k * k - 1));
            res.sum_abs.add_i64(contrib);
            res.sum_dc.add_i64(sinal > 0 ? contrib : -contrib);
            if (k == 1) { res.pi2_total++; sinal = -sinal; }
        }
        res.pi_total += B.count_p;
        res.pi2_total += B.count_twins_in;
        res.sum_abs.add(B.sum_abs_in);
        res.sum_dc.add(sinal > 0 ? B.sum_dc_in : B.sum_dc_in.neg());
        res.ident_fail += B.ident_fail;
        if (B.count_twins_in & 1ULL) sinal = -sinal;
        prev_last = B.last_p;

        bool grava = (bi + 1 == nblocks) || (B.R >= next_pow) || ((bi + 1) % std::max<u64>(1, nblocks / 200) == 0);
        if (fcsv && grava) {
            double Xd = (double)B.last_p;
            double m = (double)(res.pi_total - 2); // numero de lacunas a partir de 3
            double H = (Xd - 3.0) * (Xd - 3.0) * (Xd - 3.0) / (4.0 * m * m) - (Xd - 3.0);
            double sabs = res.sum_abs.to_double();
            double sdc = res.sum_dc.to_double();
            fprintf(fcsv, "%llu,%llu,%llu,%.6e,%.6e,%.6e,%.6f,%.6e\n",
                    B.R, res.pi_total, res.pi2_total, sabs, sdc, H, sabs / H, fabs(sdc) / H);
            if (B.R >= next_pow) {
                printf("  [X=%13llu] pi=%12llu pi2=%10llu | A/H=%.4f | |D|/H=%.3e | D=%.3e\n",
                       B.R, res.pi_total, res.pi2_total, sabs / H, fabs(sdc) / H, sdc);
                fflush(stdout);
                while (B.R >= next_pow) next_pow *= 10ULL;
            }
        }
    }
    return res;
}

int main(int argc, char** argv) {
    if (argc < 4) {
        printf("uso: bloco2_continuo_dc.exe <X_max> <fios> <pasta_saida>\n");
        return 2;
    }
    u64 Xmax = (u64)(atof(argv[1]) + 0.5);
    int FIOS = atoi(argv[2]);
    std::string pasta = argv[3];
    double t0 = omp_get_wtime();

    u64 rbase = (u64)sqrt((double)std::max<u64>(Xmax, 100000000ULL)) + 100;
    gera_base(rbase);
    printf("bloco2_continuo_dc: Xmax=%llu, fios=%d, base=%zu primos\n", Xmax, FIOS, base_primes.size());
    fflush(stdout);

    // Portao B embutido: 1e8 com 1 fio vs FIOS fios
    ResultadoContinuo r1 = executa_continuo(100000000ULL, 100000000ULL, 1, nullptr);
    ResultadoContinuo rN = executa_continuo(100000000ULL, 2500000ULL, FIOS, nullptr);
    bool ok_gate = (r1.pi_total == 5761455ULL && r1.pi2_total == 440312ULL &&
                    r1.pi_total == rN.pi_total && r1.pi2_total == rN.pi2_total &&
                    r1.sum_abs == rN.sum_abs && r1.sum_dc == rN.sum_dc && rN.ident_fail == 0);
    printf("PORTAO 1e8 (1 fio vs %d fios): pi=%llu pi2=%llu sum_abs=%.0f sum_dc=%.0f -> %s\n",
           FIOS, rN.pi_total, rN.pi2_total, rN.sum_abs.to_double(), rN.sum_dc.to_double(),
           ok_gate ? "PASSA" : "FALHA");
    fflush(stdout);
    if (!ok_gate) return 21;

    std::string cmd = "if not exist \"" + pasta + "\" mkdir \"" + pasta + "\"";
    system(cmd.c_str());

    FILE* fcsv = fopen((pasta + "\\continuo_dc.csv").c_str(), "w");
    fprintf(fcsv, "X,pi,pi2,sum_abs,sum_dc,holder_H,ratio_abs_H,ratio_dc_H\n");
    u64 chunk = (Xmax >= 10000000000ULL) ? 100000000ULL : 10000000ULL;
    ResultadoContinuo fin = executa_continuo(Xmax, chunk, FIOS, fcsv);
    fclose(fcsv);

    printf("FINAL X=%llu: pi=%llu pi2=%llu ident_fail=%llu | tempo %.1f s | BLOCO2_OK\n",
           Xmax, fin.pi_total, fin.pi2_total, fin.ident_fail, omp_get_wtime() - t0);
    return 0;
}
