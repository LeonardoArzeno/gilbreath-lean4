# -*- coding: utf-8 -*-
"""Gera as 3 figuras vetoriais (PDF) para o Paper 2 diretamente dos CSVs da bancada."""
import csv
import math
import os
import sys
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
DEFAULT_CSV_DIR = os.path.normpath(os.path.join(
    SCRIPT_DIR, "..", "bancada", "retorno", "artigo2_runs"
))
CSV_DIR = sys.argv[1] if len(sys.argv) > 1 else DEFAULT_CSV_DIR
OUT_DIR = sys.argv[2] if len(sys.argv) > 2 else os.path.join(SCRIPT_DIR, "figuras")
os.makedirs(OUT_DIR, exist_ok=True)

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 9.5,
    "axes.titlesize": 10,
    "axes.labelsize": 9.5,
    "legend.fontsize": 8,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
    "axes.grid": True,
    "grid.alpha": 0.3,
    "grid.linestyle": "--",
})

def load_csv(name):
    with open(os.path.join(CSV_DIR, name), "r", encoding="utf-8") as f:
        return list(csv.DictReader(f))

# ------------------------------------------------------------------
# Figura 1: Continuo [3, 10^12] — |D_real(X)|/H(X) e A(X)/H(X)
# ------------------------------------------------------------------
rows2 = load_csv("continuo_dc.csv")
X2 = np.array([float(r["X"]) for r in rows2])
r_abs = np.array([float(r["ratio_abs_H"]) for r in rows2])
r_dc = np.array([float(r["ratio_dc_H"]) for r in rows2])

fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(9.6, 3.6), constrained_layout=True)

ax1.loglog(X2, r_dc, lw=1.4, color="#1f4e79", label=r"$|D_{\mathrm{real}}(X)| / H(X)$")
# Curva guia ~ c * X^{-1/2} * ln X ancorada em 1e10
c_guide = 4.427e-4 / (1e10**(-0.5) * math.log(1e10))
ax1.loglog(X2, c_guide * X2**(-0.5) * np.log(X2), "--", lw=1.1, color="#c0392b",
           label=r"$\propto X^{-1/2}\log X$ guide")
ax1.axhline(1.0, color="#222222", ls=":", lw=1.1, label="Hölder barrier ($=1$)")
ax1.set_xlabel(r"$X$")
ax1.set_ylabel(r"$|D_{\mathrm{real}}(X)| / H(X)$")
ax1.set_title(r"(a) Exact cumulative DC cancellation ($3 \leq p_n < 10^{12}$)")
ax1.set_ylim(2e-5, 2.5)
ax1.legend(loc="lower left", frameon=True)

ax2.semilogx(X2, r_abs, lw=1.6, color="#2c7a4b", label=r"$A(X) / H(X)$ (unsigned)")
ax2.axhline(6.0, color="#7f8c8d", ls="--", lw=1.1, label="Exponential-gap limit ($6$)")
ax2.axhline(1.0, color="#222222", ls=":", lw=1.1, label="Hölder floor ($1$)")
ax2.set_xlabel(r"$X$")
ax2.set_ylabel(r"$A(X) / H(X)$")
ax2.set_title("(b) Unsigned cubic moment vs. Hölder floor")
ax2.set_ylim(0.5, 6.5)
ax2.legend(loc="center right", frameon=True)

fig.savefig(os.path.join(OUT_DIR, "fig1_continuo_dc_1e12.pdf"))
plt.close(fig)

# ------------------------------------------------------------------
# Figura 2: Escada de altitudes 10^10 .. 10^15
# ------------------------------------------------------------------
rows1 = load_csv("resumo_altitudes.csv")
alts = ["1e10", "1e11", "1e12", "1e13", "1e14", "1e15"]
alt_vals = [1e10, 1e11, 1e12, 1e13, 1e14, 1e15]
alt_lbls = [r"$10^{10}$", r"$10^{11}$", r"$10^{12}$", r"$10^{13}$", r"$10^{14}$", r"$10^{15}$"]
colors = ["#1b4f72", "#2874a6", "#1e8449", "#b7950b", "#ca6f1e", "#922b21"]

fig, axes = plt.subplots(1, 3, figsize=(11.4, 3.5), constrained_layout=True)

# (a) Lei universal Q(X_0, s) vs d_min / ln(X_0)
ax = axes[0]
for a, av, lbl, col in zip(alts, alt_vals, alt_lbls, colors):
    sub = [r for r in rows1 if r["altitude"] == a and int(r["s"]) > 0]
    sub.sort(key=lambda r: int(r["s"]))
    xs = [float(r["dmin"]) / math.log(av) for r in sub]
    ys = [float(r["Q_holder"]) for r in sub]
    ax.plot(xs, ys, "-o", ms=4, lw=1.3, color=col, label=lbl)
ax.axhline(1.0, color="#222222", ls=":", lw=1.1, label="Hölder floor ($Q=1$)")
ax.axvline(1.0, color="#555555", ls="--", lw=0.9)
ax.set_xlabel(r"$d_{\min} / \log X_0$")
ax.set_ylabel(r"$Q(X_0, s)$")
ax.set_title("(a) Universal Hölder collapse ($10^{10}$–$10^{15}$)")
ax.set_ylim(0.5, 5.4)
ax.legend(ncol=2, loc="upper right", frameon=True, fontsize=7.2)

# (b) Escala de f_{1/2} no real s=0
ax = axes[1]
lnX = np.array([math.log(v) for v in alt_vals])
fhalf_hz = []
for a in alts:
    r0 = [r for r in rows1 if r["altitude"] == a and int(r["s"]) == 0][0]
    fhalf_hz.append(float(r0["f_half_cyc"]) * 40000.0)
fhalf_hz = np.array(fhalf_hz)
ax.plot(lnX, fhalf_hz, "o-", lw=1.6, color="#1f4e79", label=r"Measured $f_{1/2}$ (Hz)")
c1 = fhalf_hz[0] * lnX[0]
c2 = fhalf_hz[0] * (lnX[0]**2)
ax.plot(lnX, c1 / lnX, "--", lw=1.2, color="#1e8449", label=r"$\propto (\log X_0)^{-1}$")
ax.plot(lnX, c2 / (lnX**2), ":", lw=1.2, color="#c0392b", label=r"$\propto (\log X_0)^{-2}$")
ax.set_xlabel(r"$\log X_0$")
ax.set_ylabel(r"Half-power frequency $f_{1/2}$ (Hz)")
ax.set_title(r"(b) Real-signal knee scaling ($s=0$)")
ax.legend(loc="upper right", frameon=True)

# (c) Linha 1/3 vs log10(X0) para s=0, 1, 2, 3
ax = axes[2]
log10X = np.array([10, 11, 12, 13, 14, 15])
for s_val, style, col, lbl in [
    (3, "s-", "#922b21", r"$s=3$ ($d_{\min}=8 \equiv 2\;\mathrm{mod}\;6$)"),
    (1, "o-", "#ca6f1e", r"$s=1$ ($d_{\min}=4 \equiv 4\;\mathrm{mod}\;6$)"),
    (2, "^--", "#2874a6", r"$s=2$ ($d_{\min}=6 \equiv 0\;\mathrm{mod}\;6$)"),
    (0, "d:", "#222222", r"$s=0$ (real primes)"),
]:
    ys = [float([r for r in rows1 if r["altitude"] == a and int(r["s"]) == s_val][0]["ratio_1_3_dB"]) for a in alts]
    ax.plot(log10X, ys, style, ms=4.5, lw=1.4, color=col, label=lbl)
ax.set_xlabel(r"$\log_{10} X_0$")
ax.set_ylabel(r"$1/3$ line contrast (dB)")
ax.set_title(r"(c) Mod-$6$ modulation at $f=1/3$ ($10^{10}$--$10^{15}$)")
ax.set_xticks(log10X)
ax.legend(loc="best", frameon=True, fontsize=7.3)

fig.savefig(os.path.join(OUT_DIR, "fig2_altitudes_1e15.pdf"))
plt.close(fig)

# ------------------------------------------------------------------
# Figura 3: Caixa completa B_N (Buchstab, Chowla) e 1a volta da roda P(z)
# ------------------------------------------------------------------
rb = load_csv("buchstab.csv")
rc = load_csv("chowla.csv")
rr = load_csv("roda_volta.csv")

fig, axes = plt.subplots(1, 3, figsize=(11.4, 3.5), constrained_layout=True)

# (a) Buchstab
ax = axes[0]
Nb = np.array([float(r["N"]) for r in rb])
rho1 = np.array([float(r["rho1"]) for r in rb])
rho2 = np.array([float(r["rho2"]) for r in rb])
rat = np.array([float(r["rho2_over_rho1sq"]) for r in rb])
eg2 = math.exp(0.5772156649) / 2.0
ax.semilogx(Nb, rat, "s-", lw=1.5, color="#1f4e79", label=r"$\rho_2(N)/\rho_1(N)^2$")
ax.semilogx(Nb, rho1, "o-", lw=1.4, color="#1e8449", label=r"$\rho_1(N)$")
ax.semilogx(Nb, rho2, "^-", lw=1.4, color="#c0392b", label=r"$\rho_2(N)$")
ax.axhline(1.0, color="#1f4e79", ls=":", lw=0.9)
ax.axhline(eg2, color="#1e8449", ls="--", lw=0.9, label=r"$e^\gamma/2 \approx 0.8905$")
ax.axhline(eg2**2, color="#c0392b", ls="--", lw=0.9, label=r"$(e^\gamma/2)^2 \approx 0.7931$")
ax.set_xlabel(r"$N$ (box $B_N = (N, N^2]$)")
ax.set_ylabel("Density ratio")
ax.set_title(r"(a) Buchstab depletion in $B_N$ ($N \leq 10^5$)")
ax.set_ylim(0.76, 1.03)
ax.legend(loc="lower left", frameon=True, fontsize=7.2)

# (b) Chowla (P, P) quartis
ax = axes[1]
Nc = [int(r["N"]) for r in rc]
x = np.arange(len(Nc))
w = 0.2
b0 = [1e3 * float(r["band0"]) for r in rc]
b1 = [1e3 * float(r["band1"]) for r in rc]
b2 = [1e3 * float(r["band2"]) for r in rc]
b3 = [1e3 * float(r["band3"]) for r in rc]
ax.bar(x - 1.5*w, b0, width=w, color="#1f4e79", label="Q1 (small)")
ax.bar(x - 0.5*w, b1, width=w, color="#c0392b", label="Q2")
ax.bar(x + 0.5*w, b2, width=w, color="#1e8449", label="Q3")
ax.bar(x + 1.5*w, b3, width=w, color="#7f8c8d", label="Q4 (large)")
ax.axhline(0, color="#000000", lw=0.8)
ax.set_xticks(x)
ax.set_xticklabels([r"$10^3$", r"$3\!\cdot\!10^3$", r"$10^4$", r"$3\!\cdot\!10^4$"])
ax.set_xlabel(r"$N$ (channel $(P,P)$ by $\max(a,b)$ quartile)")
ax.set_ylabel(r"Normalized sum ($\times 10^{-3}$)")
ax.set_title(r"(b) Bilinear Chowla cancellation in $B_N$")
ax.legend(loc="upper right", frameon=True, fontsize=7.2)

# (c) 1a volta da roda P(z) ate P(29)
ax = axes[2]
tM = np.array([float(r["tM"]) for r in rr])
zs = [int(r["z"]) for r in rr]
rat_w = np.array([float(r["ratio_abs"]) for r in rr])
ax.loglog(tM, rat_w, "o-", lw=1.5, color="#1f4e79", label=r"$|S_1(P(z))|/S_{\mathrm{abs}}(P(z))$")
ax.loglog(tM, 1.5 * tM**(-0.5), "--", lw=1.1, color="#c0392b", label=r"$1.5\,t(P(z))^{-1/2}$")
for xi, yi, zi in zip(tM, rat_w, zs):
    ax.annotate(f"z={zi}", (xi, yi), textcoords="offset points", xytext=(4, 4), fontsize=7.2)
ax.set_xlabel(r"$t(P(z)) = \prod_{3\leq p\leq z}(p-2)$")
ax.set_ylabel(r"$|S_1| / S_{\mathrm{abs}}$")
ax.set_title(r"(c) First-turn wheel sum ($z = 7 \dots 29$)")
ax.legend(loc="lower left", frameon=True, fontsize=7.4)

fig.savefig(os.path.join(OUT_DIR, "fig3_caixa_roda.pdf"))
plt.close(fig)

print("FIGURAS GERADAS COM SUCESSO:", os.listdir(OUT_DIR))
