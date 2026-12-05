# Star and Triangle Pairing Readouts for a Four-Spin Decoherence-Free Memory Benchmark

<!-- manuscript-edition:start -->
**Edition v1.2.1.** The first-page AI disclosure notice now aligns with the abstract. The scientific content is unchanged.

[Current PDF](four-spin-memory-benchmark.pdf) · [Editable source](editions/v1.2.1/main.tex) · [Reproduction guide](editions/v1.2.1/README.md)

[GitHub release](https://github.com/eprnn/four-spin-memory-benchmark/releases/tag/v1.2.1) · [alphaXiv](https://www.alphaxiv.org/abs/2611.four-spin-memory-benchmarkv2) · [Earlier edition](https://github.com/eprnn/four-spin-memory-benchmark/releases/tag/v1.2.0) · [Zenodo](https://doi.org/10.5281/zenodo.24696005)
<!-- manuscript-edition:end -->

Verification code for *Star and Triangle Pairing Readouts for a Four-Spin Decoherence-Free Memory Benchmark*, a research manuscript by Erno Pirinen.

Two ways of measuring pairs of spins agree on every valid encoded input. They give different upper bounds on the score of a classical device that measures its input and prepares a replacement state. When the measured pairs form a triangle, the optimal score is 75%. When all three pairs share a spin (a star), it is approximately 78.10%. These are theoretical bounds. The example trial counts are synthetic.

![Two-panel comic strip titled "Alice, Bob & Friends: Four-Spin Memory Benchmark": Panel 1 (TRIANGLE READOUT) shows Alice beside a four-spin diagram with three measured pairs in a triangle and spectator spin 4 while Mallory pushes a classical measure-and-prepare box into a red MAX SCORE = 75% barrier; Panel 2 (STAR READOUT) shows the four spins measured in a star sharing spin 1 as Mallory smirks at a gauge reaching approx 78.10% while Victor holds a certified checkmark clipboard noting the theoretical bounds.](comic/four-spin-memory-benchmark.png)

*AI-generated illustration of the result (not part of the paper) — see [Edition v1.2.1](https://github.com/eprnn/four-spin-memory-benchmark/releases/tag/v1.2.1) and [Zenodo](https://doi.org/10.5281/zenodo.24696005).*

## Manuscript and release files

- [Preprint PDF](four-spin-memory-benchmark.pdf)
- [Editable LaTeX source and figure archive](four-spin-memory-source.zip)
- [Reproduction package with an offline verification entry point](four-spin-memory-reproduction.zip)
- [SHA-256 manifest](SHA256SUMS)

The November 2026 paper release includes the same v1.1.0 numerical and Lean implementations referenced by the manuscript.

## Reproduce the main result

Use Python 3 with NumPy. From the repository root:

```sh
python3 -m venv .venv
. .venv/bin/activate
python -m pip install numpy
python anc/verify_pairing.py
```

Section B of the output evaluates all eight fixed wirings from the four-spin operators. The expected star and triangle values are approximately **0.78102344** and **0.75000000**, respectively. Keep Python assertions enabled when running the checks.

## Check the formal proof of Theorem 1

The [Lean companion](lean/README.md) proves the exact maximum classical score for all eight ideal fixed wirings and constructs strategies that attain it. It covers every finite-outcome measure-and-prepare strategy with a single input copy and permits arbitrary four-spin output states. The [main theorem](lean/FourSpin/Dichotomy.lean) states both attainability and the upper bound. Experimental calibration and the other results in the manuscript have separate checks.

With the Lean toolchain manager installed, run the following from the repository root.

```sh
cd lean
lake exe cache get
lake --wfail build
lake env lean FourSpin.lean
```

The project pins Lean 4.24.0 and the Mathlib revision used for verification.

## Reproduce the remaining calculations

```sh
python anc/pairing_readout.py
python anc/paired_score_decoder.py
python anc/verify_decoder.py
python anc/check_readout.py
```

- `pairing_readout.py` constructs a replacement strategy that attains the star bound and tests the spin-sector calibration.
- `paired_score_decoder.py` checks all eight fixed wirings, the score-preserving decoder, and the split preparation record.
- `verify_decoder.py` independently checks the decoder and writes `anc/decoder-results.json`.
- `check_readout.py` checks the routed pair measurement, the star witness and exact binomial tails. For the illustrative 1,540 matches in 2,000 triangle trials, it brackets the largest mean detector-error allowance compatible with the one-sided 5% test between 0.00398332760 and 0.00398332761. It also reconstructs the star bound from the published swap matrices in [Ćwikliński et al., Eq. (43)](https://arxiv.org/abs/1201.6077).

To regenerate the two manuscript figures, install Matplotlib and run the following commands. The resulting PDFs are written in `anc/`.

```sh
python -m pip install matplotlib
python anc/draw_wiring.py
python anc/draw_star_score.py
```

The checks and figures have been run with Python 3.14.10, NumPy 2.5.5 and Matplotlib 3.11.2.

## Contributions and reuse

Erno Pirinen initiated and directed the research. Gemini 4 Neon drafted the manuscript and independently checked the detector and decoder calculations. GPT-6.2 Astra derived the wiring bounds and decoder and integrated the calculations. Claude Fable developed the same-trial star witness and independently checked the derivations. Corrections, references to earlier work and independent replications are welcome.

The code is available under the [MIT License](LICENSE).
