# Building and checking the pairing-detector manuscript

The source archive contains `main.tex`, its included section `star-check.tex`, the two vector figures `wiring.pdf` and `star-data.pdf`, the verification programs in `anc/`, and the formal proof in `lean/`. From the extracted directory, use `latexmk -pdf main.tex` or `tectonic main.tex` with a standard LaTeX installation. The references are included in the source. The PDF can be built without running the numerical checks.

The same Python scripts and figure generators are available in the code companion [eprnn/four-spin-memory-benchmark v1.1.0](https://github.com/eprnn/four-spin-memory-benchmark/tree/v1.1.0). Use the source archive for the manuscript and its included figures.

For the checks, use Python 3 with NumPy (verified on Python 3.14.10 with NumPy 2.5.5), leave Python assertions enabled, and run the following commands from the extracted directory.

```sh
python3 anc/pairing_readout.py
python3 anc/paired_score_decoder.py
python3 anc/verify_decoder.py
python3 anc/verify_pairing.py
python3 anc/check_readout.py
```

The first program verifies the physical four-spin bound, a strategy that attains it and the spin-sector calibration. The second tests all eight fixed wirings, the decoder identities and the writable-record example. The third independently checks the balanced decoder and its limits, then writes its numerical results to `anc/decoder-results.json`. The fourth independently reconstructs the pairing geometries, star calibration and four-site square calculations. The last program recovers the star score from the swap matrices in Eq. (43) of the 2012 cloning preprint arXiv:1201.6077, checks a proposed routed measurement on a square, verifies the same-record star inequality on rational inputs, tests the late-acceptance and recorded-rotation counterexamples, and computes exact binomial tails for the illustrative triangle trial counts. The same-data star statistic uses the bounded-score test in the manuscript. These checks use generated quantum states or arithmetic. No experimental observations enter the analysis.

Gemini 4 Neon (Google) and Claude Fable 5.2 (Anthropic) contributed the independent decoder audit and pairing checks, respectively. See the manuscript's AI Use Disclosure section for their roles and the contributions of GPT-6.2 Astra (OpenAI Codex).

The two figure generators use Matplotlib and NumPy (verified with Matplotlib 3.11.2 and NumPy 2.5.5). In an extracted archive, run `python3 anc/draw_wiring.py` and `python3 anc/draw_star_score.py`. They write `wiring.pdf` and `star-data.pdf` beside the scripts. Copy those figures to the top-level directory before rebuilding to use the regenerated versions.


## Check the formal result

The `lean/` directory comes from companion tag `v1.1.0` (commit `5b6ca5dc0b015f361b35c73c08e572c219b82abb`). It proves the exact upper bounds and attainment in Theorem 1 for the eight fixed ideal wirings, one input copy, and all finite-outcome measure-and-prepare strategies with arbitrary four-spin output states. The remaining manuscript results use their own proofs and numerical checks.

Install the Lean toolchain manager, then run:

```sh
cd lean
lake exe cache get
lake --wfail build
lake env lean FourSpin.lean
```

See `lean/README.md` for versions, the formal theorem statement, source map and scope. The MIT files apply to companion code. The manuscript and its figures are included as article sources.
