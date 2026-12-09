# Prime Representations $N = p + m$ with Fixed Odd $\Omega(N - p) = 27$ in Lean 4

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24985231.svg)](https://doi.org/10.5281/zenodo.24985231)

This archive contains:

1. **Lean 4 formalization (`lean/`, 36 modules, 92,731 lines):** a zero-`sorry`,
   zero-custom-axiom machine-checked proof of the conditional implication:
   assuming a zero-free half-plane $\mathrm{QRH}(\theta)$ ($1/2 \le \theta < 1$)
   for primitive Dirichlet $L$-functions together with two classical theorems
   (the de la Vallée Poussin Möbius bound and Bombieri–Vinogradov in Chebyshev
   $\psi$-form, or alternatively Dirichlet GRH together with the
   Ernvall-Hytönen–Palojärvi and RH $\psi$-bounds in arithmetic progressions),
   every sufficiently large even integer $N$ admits a prime $p \in (N/4, N/2]$
   such that $\Omega(N - p) = 27$.
2. **Formalization companion paper (`papers/lean_formalization/`):**
   *A Formalized Proof of Prime Representations $N = p + m$ with Fixed Odd
   $\Omega(N - p) = 27$ in Lean 4* (13 pages, PDF + LaTeX source).
3. **Analytic companion manuscript (`papers/analytic_manuscript/`):**
   *Prime representations $N = p + ah$ with fixed odd $\Omega(N - p) = 9$*
   (PDF + LaTeX source), containing the prose analytic proof for both
   $\Omega(N - p) = 27$ and the sharpened $\Omega(N - p) = 9$ (the sharpened
   $\Omega = 9$ argument in §5 is not part of the Lean formalization).

---

## Verified Main Theorems (`lean/ConcreteOmega27Perron.lean`)

- `ConcreteOmega27Perron.exists_prime_omega27_of_qrh_dlvp_bv` —
  from `QRHPrimitive θ` ($1/2 \le \theta < 1$), `DeLaValleePoussinMobius`,
  and `BombieriVinogradovPsi` to
  `∃ N₀, ∀ N ≥ N₀, Even N → ∃ p, Nat.Prime p ∧ N / 4 < p ∧ p ≤ N / 2 ∧ ArithmeticFunction.cardFactors (N - p) = 27 ∧ (N - p).primeFactorsList.length = 27`.
- `ConcreteOmega27Perron.exists_prime_omega27_of_dirichlet_grh_dlvp_ehp` —
  from `QRHStrong (1 / 2)` (matching Alpöge's Dirichlet GRH declaration verbatim),
  `DeLaValleePoussinMobius`, `EHP2022Theorem1Psi` (Theorem 3 of
  Ernvall-Hytönen–Palojärvi), and `RHPsiBound`.
- `ConcreteOmega27MinorArc.concreteOmega27_RE1_minor_arc_scaled` —
  the **100% unconditional** reflected minor-arc bilinear estimate (RE1) across
  23 modules (57,841 lines), built on an elementary $3/4$-exponent Kloosterman
  bound for all moduli (`KloostermanFourthMoment.lean`), bypassing Weil–Estermann.
- `ConcreteOmega27Perron.qrh_implies_primeSum_bridge` —
  self-contained uniform smoothed-Perron bridge from `QRH θ` ($1/2 \le \theta < 1$)
  to twisted prime sums inside Lean 4.

All audited top-level declarations report strictly Lean's three standard axioms
`[propext, Classical.choice, Quot.sound]`, with no `sorry`, `admit`, custom
`axiom`, `native_decide`, `unsafe`, or kernel-skipping options anywhere in the
36 source files.

> **Status of external hypotheses:** No zero-free half-plane $\Re s > \theta$
> with $\theta < 1$ was known prior to autumn 2026; today it rests on two
> external, unrefereed Lean developments on newer toolchains (`4.33.1` and
> `4.34.1`) not yet joined into a shared build with this `4.30.0-rc2` project.
> The Möbius and Bombieri–Vinogradov inputs are classical theorems not yet
> formalized inside this repository.

---

## Reproducing the Lean 4 Verification

- **Toolchain:** `leanprover/lean4:v4.30.0-rc2` (see `lean-toolchain`)
- **Mathlib:** `mathlib4` commit `5450b53e5ddc75d46418fabb605edbf36bd0beb6` (see `lakefile.toml`)
- **Source manifest:** `lean/SHA256SUMS.omega27` (manifest SHA-256: `d6bf5cde09819fa30917b4ea8d32acbc9d6e1e40ff05b5494fbe9f2f190048ea`)

### 1. Standard Lake build (fresh checkout)

```bash
# Verify the 36 source files against the manifest
(cd lean && sha256sum -c SHA256SUMS.omega27)

# Fetch prebuilt Mathlib .oleans for the pinned commit
lake exe cache get

# Build all 36 modules through ConcreteOmega27Perron.lean
lake build ConcreteOmega27Perron
```

### 2. Offline verification with an existing Mathlib `.lake/packages` cache

```bash
CLEAN=1 LEAN_PACKAGES_ROOT=/path/to/.lake/packages bash scripts/verify_lean.sh
```

A cold single-threaded (`-j1`) rebuild of all 36 modules from frozen sources
completes in roughly 23 minutes with ~2.4 GiB peak RAM (with zero warnings and
zero errors). Two declarations raise `maxHeartbeats` locally above the global
200,000 limit (`Proposition45OneEdge.lean:752` to `400000` and
`Lemma31AndCor32Concrete.lean:2238` to `2400000`).

---

## Repository Layout

```text
.
├── CITATION.cff                     # Citation metadata
├── LICENSE                          # Apache-2.0 (Lean code & scripts)
├── LICENSE-PAPERS.md                # CC-BY-4.0 notice (manuscripts)
├── README.md
├── .zenodo.json                     # Zenodo archive metadata
├── lean-toolchain                   # leanprover/lean4:v4.30.0-rc2
├── lakefile.toml                    # Pinned Mathlib 5450b53e... & Omega27 library
├── lean/
│   ├── SHA256SUMS.omega27           # SHA-256 manifest for the 36 active modules
│   └── *.lean                       # 36 active Lean 4 modules (92,731 lines)
├── papers/
│   ├── lean_formalization/          # Lean Omega(N - p) = 27 paper (TeX + PDF)
│   └── analytic_manuscript/         # Companion analytic manuscript (TeX + PDF)
└── scripts/
    └── verify_lean.sh               # Portable manifest + build verifier
```

---

## Related Contemporaneous Preprints

Contemporaneously with our early-December 2026 companion manuscript, unrefereed
Zenodo preprints by K. Lin (29 November 2026,
[DOI 10.5281/zenodo.24635814](https://doi.org/10.5281/zenodo.24635814)) and
C. Karalis & R. Cleveland (4–7 December 2026,
[DOI 10.5281/zenodo.24915629](https://doi.org/10.5281/zenodo.24915629) and
[DOI 10.5281/zenodo.24867496](https://doi.org/10.5281/zenodo.24867496))
independently pursued reflected bilinear estimates at $N - p$ in prose, with
Karalis–Cleveland claiming representations down to $\Omega(N - p) = 8$ under a
zero-free half-plane. Those preprints are prose-only; the distinctive
contribution of this repository is the complete, machine-checked Lean 4
formalization of the $\Omega(N - p) = 27$ theorem and its intermediate
analytic/combinatorial machinery.

---

## Provenance and AI Disclosure

The Lean 4 formalization, accompanying manuscripts, diagnostic scripts, and
independent multi-model referee audits in this repository were produced with
substantial assistance from large language models (Google Gemini, Anthropic
Claude, and OpenAI Codex) under the author's direction. All 36 active Lean 4
modules (92,731 lines) are type-checked by the Lean 4 kernel (`v4.30.0-rc2`)
with zero `sorry`, zero custom axioms, and only Lean's three standard axioms
`[propext, Classical.choice, Quot.sound]`.

---

## Licenses

- **Lean 4 code, Lake configuration, and scripts (`lean/`, `scripts/`, `lakefile.toml`, `lean-toolchain`):**
  Apache License, Version 2.0 ([`LICENSE`](LICENSE)).
- **Manuscripts and PDFs (`papers/`):**
  Creative Commons Attribution 4.0 International ([`LICENSE-PAPERS.md`](LICENSE-PAPERS.md)).
