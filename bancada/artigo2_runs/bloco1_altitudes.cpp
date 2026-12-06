// bloco1_altitudes.cpp — Escada de altitudes 10^10 .. 10^15 (sinal oscilante, Welch 2^20, deslocamento sistematico e lei de Holder).
// Uso:
//   bloco1_altitudes.exe portao <fios> <pasta_saida>   -> reproduz 2a metade de 10^8 (s=0,1,8) para validar contra job 019
//   bloco1_altitudes.exe run    <fios> <pasta_saida>   -> 6 altitudes (10^10..10^15), W=2e9 (1e9 + 1e9), 8 fluxos cada (48 tarefas em paralelo)
// Compilar (VS 2022, Win7 / Xeon sem AVX2): cl /nologo /O2 /openmp /EHsc /MT bloco1_altitudes.cpp /Fe:bloco1_altitudes.exe
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <cstdint>
#include <cstring>
#include <vector>
#include <deque>
#include <string>
#include <algorithm>
#include <omp.h>

typedef long long i64;
typedef unsigned long long u64;

static const int LOGN = 20, NSEG = 1 << LOGN;
static const double FS = 40000.0;
static std::vector<u64> base_primes;
static std::vector<double> tw_re, tw_im, janela;
static std::vector<int> rev;

static void prepara_fft() {
    tw_re.resize(NSEG / 2); tw_im.resize(NSEG / 2);
    janela.resize(NSEG); rev.resize(NSEG);
    const double PI = 3.14159265358979323846;
    for (int k = 0; k < NSEG / 2; k++) {
        tw_re[k] = cos(2.0 * PI * k / NSEG);
        tw_im[k] = -sin(2.0 * PI * k / NSEG);
    }
    for (int n = 0; n < NSEG; n++) janela[n] = 0.5 - 0.5 * cos(2.0 * PI * n / (NSEG - 1));
    for (int i = 0; i < NSEG; i++) {
        int r = 0;
        for (int b = 0; b < LOGN; b++) if ((i >> b) & 1) r |= 1 << (LOGN - 1 - b);
        rev[i] = r;
    }
}

static void fft(double* re, double* im) {
    for (int i = 0; i < NSEG; i++) {
        int r = rev[i];
        if (r > i) { std::swap(re[i], re[r]); std::swap(im[i], im[r]); }
    }
    const int BLOCO = 1 << 13;
    for (int ini = 0; ini < NSEG; ini += BLOCO)
        for (int len = 2; len <= BLOCO; len <<= 1) {
            int half = len >> 1, passo = NSEG / len;
            for (int i = ini; i < ini + BLOCO; i += len)
                for (int j = 0; j < half; j++) {
                    double wr = tw_re[j * passo], wi = tw_im[j * passo];
                    double xr = re[i + j + half] * wr - im[i + j + half] * wi;
                    double xi = re[i + j + half] * wi + im[i + j + half] * wr;
                    re[i + j + half] = re[i + j] - xr; im[i + j + half] = im[i + j] - xi;
                    re[i + j] += xr; im[i + j] += xi;
                }
        }
    for (int len = 2 * BLOCO; len <= NSEG; len <<= 1) {
        int half = len >> 1, passo = NSEG / len;
        for (int i = 0; i < NSEG; i += len)
            for (int j = 0; j < half; j++) {
                double wr = tw_re[j * passo], wi = tw_im[j * passo];
                double xr = re[i + j + half] * wr - im[i + j + half] * wi;
                double xi = re[i + j + half] * wi + im[i + j + half] * wr;
                re[i + j + half] = re[i + j] - xr; im[i + j + half] = im[i + j] - xi;
                re[i + j] += xr; im[i + j] += xi;
            }
    }
}

struct Welch {
    std::vector<double> buf, re, im, acc;
    int cheio;
    i64 nblocos;
    Welch() : buf(NSEG), re(NSEG), im(NSEG), acc(NSEG / 2 + 1, 0.0), cheio(0), nblocos(0) {}
    void processa() {
        for (int n = 0; n < NSEG; n++) { re[n] = buf[n] * janela[n]; im[n] = 0.0; }
        fft(re.data(), im.data());
        for (int k = 0; k <= NSEG / 2; k++) acc[k] += re[k] * re[k] + im[k] * im[k];
        nblocos++;
    }
    void empurra(double v, i64 n) {
        while (n > 0) {
            i64 m = std::min<i64>(n, (i64)(NSEG - cheio));
            std::fill(buf.begin() + cheio, buf.begin() + cheio + m, v);
            cheio += (int)m; n -= m;
            if (cheio == NSEG) {
                processa();
                memmove(buf.data(), buf.data() + NSEG / 2, sizeof(double) * (NSEG / 2));
                cheio = NSEG / 2;
            }
        }
    }
};

static void gera_base(u64 limit) {
    base_primes.clear();
    std::vector<unsigned char> c((size_t)limit + 1, 1);
    for (u64 i = 2; i * i <= limit; i++)
        if (c[(size_t)i])
            for (u64 j = i * i; j <= limit; j += i) c[(size_t)j] = 0;
    for (u64 i = 3; i <= limit; i += 2)
        if (c[(size_t)i]) base_primes.push_back(i);
}

// Criva impares em [L, R] (ambos impares, L >= 3) em subsegmentos de tamanho SEGB.
static void crivo_intervalo(u64 L, u64 R, std::vector<u64>& out) {
    out.clear();
    if (L > R) return;
    const u64 SEGB = 1ULL << 20; // 1M impares = 2M inteiros por segmento
    std::vector<unsigned char> bits;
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
        for (u64 j = 0; j < n; j++) if (bits[(size_t)j]) out.push_back(cur + 2 * j);
    }
}

struct JanelaPrimos {
    std::string label;
    u64 X0, CORTE, X1;
    u64 a_ult;          // ultimo primo <= CORTE
    int sinal_corte;    // sinal no corte (+1 ou -1)
    double max1;
    i64 n1, zeros1, ident1;
    std::vector<uint16_t> gaps2; // gaps entre primos consecutivos a partir de a_ult ate X1 (inclui 1o gap a_ult -> p_first2)
    i64 n_orig2;
};

static void prepara_janela(JanelaPrimos& J, int fios) {
    double t0 = omp_get_wtime();
    u64 L0 = (J.X0 <= 3) ? 3 : (J.X0 | 1ULL);
    u64 R1 = (J.X1 & 1ULL) ? J.X1 : (J.X1 - 1);
    int nchunks = std::max(1, fios * 4);
    u64 total_odds = (R1 - L0) / 2 + 1;
    std::vector<std::vector<u64>> chunks((size_t)nchunks);
    omp_set_num_threads(fios);
#pragma omp parallel for schedule(dynamic, 1)
    for (int c = 0; c < nchunks; c++) {
        u64 i0 = (total_odds * (u64)c) / (u64)nchunks;
        u64 i1 = (total_odds * (u64)(c + 1)) / (u64)nchunks;
        if (i0 < i1) crivo_intervalo(L0 + 2 * i0, L0 + 2 * (i1 - 1), chunks[(size_t)c]);
    }
    // Primeira metade <= CORTE e construcao de gaps2 para > CORTE
    J.max1 = 0.0; J.n1 = 0; J.zeros1 = 0; J.ident1 = 0; J.n_orig2 = 0;
    J.gaps2.clear();
    u64 prev = 0; int sinal = 1; bool tem_prev = false;
    bool achou_corte = false;
    for (int c = 0; c < nchunks; c++) {
        for (u64 b : chunks[(size_t)c]) {
            if (b <= J.CORTE) {
                if (tem_prev) {
                    u64 hh = (b - prev) >> 1;
                    double z = (double)(hh * hh - 1);
                    if (hh * hh >= prev + b - 1) J.ident1++;
                    if (z > J.max1) J.max1 = z;
                    if (hh == 1) { J.zeros1++; sinal = -sinal; }
                }
                prev = b; tem_prev = true; J.n1++;
            } else {
                if (!achou_corte) {
                    J.a_ult = prev;
                    J.sinal_corte = sinal;
                    achou_corte = true;
                }
                u64 diff = b - prev;
                if (diff > 65535ULL) {
                    printf("ERRO: gap %llu > 65535 em %s\n", diff, J.label.c_str());
                    exit(99);
                }
                J.gaps2.push_back((uint16_t)diff);
                prev = b;
                J.n_orig2++;
            }
        }
        std::vector<u64>().swap(chunks[(size_t)c]);
    }
    printf("[crivo %s] [%.3g, %.3g] 1a_met=%lld primos (%lld gemeos), 2a_met=%lld primos, a_ult=%llu, sinal=%+d | %.1f s\n",
           J.label.c_str(), (double)J.X0, (double)J.X1, J.n1, J.zeros1, J.n_orig2, J.a_ult, J.sinal_corte, omp_get_wtime() - t0);
    fflush(stdout);
}

struct Resultado {
    int alt_idx;
    int s;
    i64 dmin;
    i64 movidos, desl_max, cont_max, fora, zeros2, ident_falha, blocos;
    double maxv, soma_dc, soma_abs, degrau_norm, holder_piso, Q_holder;
    double f_half_cyc, ratio_1_6_dB, ratio_1_3_dB;
    int n_linhas_12dB;
    double maior_linha_hz, maior_linha_dB;
    double segundos;
    std::vector<double> psd;
};

static double calc_ratio_bin_dB(const std::vector<double>& psd, int b, bool take_min) {
    std::vector<double> viz;
    viz.reserve(96);
    for (int k = b - 50; k <= b - 4; k++) if (k >= 1 && k < (int)psd.size()) viz.push_back(psd[(size_t)k]);
    for (int k = b + 4; k <= b + 50; k++) if (k >= 1 && k < (int)psd.size()) viz.push_back(psd[(size_t)k]);
    std::sort(viz.begin(), viz.end());
    double med = viz[viz.size() / 2];
    double val = psd[(size_t)b];
    for (int k = b - 2; k <= b + 2; k++) {
        if (k >= 1 && k < (int)psd.size()) {
            val = take_min ? std::min(val, psd[(size_t)k]) : std::max(val, psd[(size_t)k]);
        }
    }
    return 10.0 * log10((val + 1e-300) / (med + 1e-300));
}

static void analisa_psd(Resultado& R) {
    const int M = (int)R.psd.size(); // NSEG/2 + 1
    // Frequencia de meia potencia (excluindo bin DC k=0)
    double tot = 0.0;
    for (int k = 1; k < M; k++) tot += R.psd[(size_t)k];
    double acc = 0.0; int khalf = 1;
    for (int k = 1; k < M; k++) {
        acc += R.psd[(size_t)k];
        if (acc >= 0.5 * tot) { khalf = k; break; }
    }
    R.f_half_cyc = (double)khalf / (double)NSEG;

    int b16 = (int)llround((double)NSEG / 6.0);
    int b13 = (int)llround((double)NSEG / 3.0);
    R.ratio_1_6_dB = calc_ratio_bin_dB(R.psd, b16, R.s == 0);
    R.ratio_1_3_dB = calc_ratio_bin_dB(R.psd, b13, R.s == 0);

    // Linhas > 12 dB: media movel centrada de log(psd) com normalizacao exata (hi - lo + 1), 40 < f_hz < 19900
    std::vector<double> lp((size_t)M);
    for (int k = 0; k < M; k++) lp[(size_t)k] = log(R.psd[(size_t)k] + 1e-300);
    std::vector<double> pref((size_t)M + 1, 0.0);
    for (int k = 0; k < M; k++) pref[(size_t)k + 1] = pref[(size_t)k] + lp[(size_t)k];
    const int HW = 1000;
    int nlin = 0, prev_k = -10;
    double max_exc = 0.0; int max_k = 0;
    const double c10 = 10.0 / log(10.0);
    for (int k = 1; k < M; k++) {
        double fhz = (double)k / (double)NSEG * FS;
        if (fhz <= 40.0 || fhz >= 19900.0) continue;
        int lo = std::max(1, k - HW);
        int hi = std::min(M - 1, k + HW);
        double lm = (pref[(size_t)hi + 1] - pref[(size_t)lo]) / (double)(hi - lo + 1);
        double exc = (lp[(size_t)k] - lm) * c10;
        if (exc > 12.0) {
            if (prev_k < 0 || k - prev_k > 3) nlin++;
            prev_k = k;
            if (exc > max_exc) { max_exc = exc; max_k = k; }
        }
    }
    R.n_linhas_12dB = nlin;
    R.maior_linha_hz = (max_k > 0) ? ((double)max_k / (double)NSEG * FS) : 0.0;
    R.maior_linha_dB = max_exc;
}

static void roda_fluxo(const JanelaPrimos& J, int alt_idx, int s, double norma, Resultado& R) {
    double ts = omp_get_wtime();
    R.alt_idx = alt_idx; R.s = s; R.dmin = 2 * ((i64)s + 1);
    R.movidos = R.desl_max = R.cont_max = R.fora = R.zeros2 = R.ident_falha = 0;
    R.maxv = J.max1;
    R.soma_dc = 0.0; R.soma_abs = 0.0;

    Welch w;
    std::deque<u64> pend;
    u64 orig = J.a_ult;
    u64 prev = J.a_ult;
    int sinal = J.sinal_corte;
    bool sinal_aberto = true;
    const u64 H0 = J.CORTE;
    const u64 X1 = J.X1;
    const u64 D0 = H0 + 1000;
    u64 prox_pos = J.a_ult;

    for (size_t idx = 0; idx < J.gaps2.size(); idx++) {
        u64 b = orig + (u64)J.gaps2[idx];
        orig = b;
        u64 nb = (b >= prev + (u64)R.dmin) ? b : (prev + (u64)R.dmin);
        if (nb > b) {
            R.movidos++;
            i64 dl = (i64)(nb - b);
            if (dl > R.desl_max) R.desl_max = dl;
        }
        if (nb > X1) R.fora++;
        pend.push_back(nb);
        while (!pend.empty() && pend.front() <= b) pend.pop_front();
        if ((i64)pend.size() > R.cont_max) R.cont_max = (i64)pend.size();

        if (sinal_aberto) {
            if (nb > X1 + 3) sinal_aberto = false;
            else {
                u64 hh = (nb - prev) >> 1;
                double z = (double)(hh * hh - 1);
                if (hh * hh >= prev + nb - 1) R.ident_falha++;
                double g = sinal * z;
                if (prev <= X1 && z > R.maxv) R.maxv = z;

                // posicoes [prev, min(nb, X1 + 3)) -> no degraus_filtro original: indice = pos - 3 em [0, X)
                // logo pos em [H0 + 3, X1 + 3) tem comprimento H = X1 - H0!
                u64 p_ini = prev;
                u64 p_fim = std::min<u64>(nb, X1 + 3);
                if (p_fim > p_ini) {
                    u64 d_ini = std::max<u64>(p_ini, D0 + 3);
                    if (p_fim > d_ini) {
                        double len = (double)(p_fim - d_ini);
                        R.soma_dc += g * len;
                        R.soma_abs += z * len;
                    }
                    u64 w_ini = std::max<u64>(p_ini, H0 + 3);
                    if (p_fim > w_ini) w.empurra(g, (i64)(p_fim - w_ini));
                    prox_pos = p_fim;
                }
                if (hh == 1) { R.zeros2++; sinal = -sinal; }
            }
        }
        prev = nb;
    }
    if (prox_pos < X1 + 3) {
        u64 w_ini = std::max<u64>(prox_pos, H0 + 3);
        if (X1 + 3 > w_ini) w.empurra(0.0, (i64)(X1 + 3 - w_ini));
    }

    R.blocos = w.nblocos;
    double len_dc = (double)(X1 - H0 - 1000);
    R.degrau_norm = (R.soma_dc / len_dc) / R.maxv;
    double gbar = (double)(X1 - H0) / (double)J.n_orig2;
    R.holder_piso = len_dc * ((gbar * gbar) / 4.0 - 1.0);
    R.Q_holder = fabs(R.soma_dc) / R.holder_piso;

    R.psd.resize(NSEG / 2 + 1);
    for (int k = 0; k <= NSEG / 2; k++)
        R.psd[(size_t)k] = w.acc[(size_t)k] / ((double)w.nblocos * norma) * ((k == 0 || k == NSEG / 2) ? 1.0 : 2.0);
    analisa_psd(R);
    R.segundos = omp_get_wtime() - ts;
}

int main(int argc, char** argv) {
    if (argc < 4) {
        printf("uso: bloco1_altitudes.exe <portao|run> <fios> <pasta_saida>\n");
        return 2;
    }
    std::string modo = argv[1];
    int FIOS = atoi(argv[2]);
    std::string pasta = argv[3];
    double t0 = omp_get_wtime();

    prepara_fft();
    double norma = 0.0;
    for (int n = 0; n < NSEG; n++) norma += janela[n] * janela[n];

    std::string cmd = "if not exist \"" + pasta + "\" mkdir \"" + pasta + "\"";
    system(cmd.c_str());

    std::vector<JanelaPrimos> janelas;
    std::vector<std::pair<int, int>> tarefas; // (alt_idx, s)

    if (modo == "portao") {
        gera_base(12000);
        JanelaPrimos J;
        J.label = "1e8"; J.X0 = 3; J.CORTE = 50000000ULL; J.X1 = 100000000ULL;
        prepara_janela(J, FIOS);
        janelas.push_back(std::move(J));
        int ss[] = {0, 1, 8};
        for (int s : ss) tarefas.push_back({0, s});
    } else if (modo == "run") {
        u64 max_end = 1000000000000000ULL + 2000000000ULL;
        u64 rbase = (u64)sqrt((double)max_end) + 100;
        printf("Gerando base de primos ate %llu...\n", rbase); fflush(stdout);
        gera_base(rbase);
        printf("Base pronta: %zu primos | %.2f s\n", base_primes.size(), omp_get_wtime() - t0); fflush(stdout);

        const u64 W = 2000000000ULL;
        const u64 alts[6] = {
            10000000000ULL,
            100000000000ULL,
            1000000000000ULL,
            10000000000000ULL,
            100000000000000ULL,
            1000000000000000ULL
        };
        const char* labels[6] = {"1e10", "1e11", "1e12", "1e13", "1e14", "1e15"};
        const int sc_list[6] = {10, 12, 13, 14, 15, 16};

        janelas.resize(6);
        for (int i = 0; i < 6; i++) {
            janelas[i].label = labels[i];
            janelas[i].X0 = alts[i];
            janelas[i].CORTE = alts[i] + W / 2;
            janelas[i].X1 = alts[i] + W;
            prepara_janela(janelas[i], FIOS);
            int sc = sc_list[i];
            int ss[8] = {0, 1, 2, 3, sc - 2, sc - 1, sc, sc + 1};
            for (int k = 0; k < 8; k++) tarefas.push_back({i, ss[k]});
        }
    } else {
        printf("modo invalido: %s\n", modo.c_str());
        return 2;
    }

    std::vector<Resultado> res(tarefas.size());
    omp_set_num_threads(FIOS);
#pragma omp parallel for schedule(dynamic, 1)
    for (int tid = 0; tid < (int)tarefas.size(); tid++) {
        int ai = tarefas[(size_t)tid].first;
        int s = tarefas[(size_t)tid].second;
        roda_fluxo(janelas[(size_t)ai], ai, s, norma, res[(size_t)tid]);
#pragma omp critical
        {
            const Resultado& R = res[(size_t)tid];
            printf("[%s s=%2d dmin=%2lld] mov=%lld desl=%lld cont=%lld zeros=%lld Q=%.3f f1/2=%.5f (%.1fHz) v1/6=%+.2fdB v1/3=%+.2fdB lin=%d (%.0fHz %+.1fdB) | %.0fs\n",
                   janelas[(size_t)ai].label.c_str(), R.s, R.dmin, R.movidos, R.desl_max, R.cont_max, R.zeros2,
                   R.Q_holder, R.f_half_cyc, R.f_half_cyc * FS, R.ratio_1_6_dB, R.ratio_1_3_dB,
                   R.n_linhas_12dB, R.maior_linha_hz, R.maior_linha_dB, R.segundos);
            fflush(stdout);
        }
    }

    FILE* fr = fopen((pasta + "\\resumo_altitudes.csv").c_str(), "w");
    fprintf(fr, "altitude,X0,W_half,n_primos_2a,s,dmin,movidos,desl_max,cont_max,fora,zeros2,maxv,degrau_norm,soma_dc,holder_piso,Q_holder,soma_abs,f_half_cyc,ratio_1_6_dB,ratio_1_3_dB,n_linhas_12dB,maior_linha_hz,maior_linha_dB,blocos,ident_falha,segundos\n");
    for (size_t i = 0; i < res.size(); i++) {
        const Resultado& R = res[i];
        const JanelaPrimos& J = janelas[(size_t)R.alt_idx];
        fprintf(fr, "%s,%llu,%llu,%lld,%d,%lld,%lld,%lld,%lld,%lld,%lld,%.0f,%.6f,%.6e,%.6e,%.6f,%.6e,%.8f,%.3f,%.3f,%d,%.1f,%.2f,%lld,%lld,%.1f\n",
                J.label.c_str(), J.X0, J.X1 - J.CORTE, J.n_orig2, R.s, R.dmin, R.movidos, R.desl_max, R.cont_max, R.fora, R.zeros2,
                R.maxv, R.degrau_norm, R.soma_dc, R.holder_piso, R.Q_holder, R.soma_abs, R.f_half_cyc,
                R.ratio_1_6_dB, R.ratio_1_3_dB, R.n_linhas_12dB, R.maior_linha_hz, R.maior_linha_dB,
                R.blocos, R.ident_falha + J.ident1, R.segundos);
        char fn[128];
        sprintf(fn, "\\psd_%s_s%d.bin", J.label.c_str(), R.s);
        FILE* fp = fopen((pasta + fn).c_str(), "wb");
        if (fp) { fwrite(R.psd.data(), sizeof(double), R.psd.size(), fp); fclose(fp); }
    }
    fclose(fr);
    printf("BLOCO1_OK | tempo total %.1f s\n", omp_get_wtime() - t0);
    return 0;
}
