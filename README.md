# Density One for Monotone Path Counts on Square Grids

[Read the preprint](density.pdf) · [LaTeX source](density.tex) · [Lean proof guide](package/lean/README.md) · [Verification log](package/lean/verification.txt)

How many ways can you get from the top left to the bottom right of a square grid, moving only right or down? On a 4 × 4 grid, you can block cells to get 18, 19 or 20 paths, but never 17. What happens on larger grids?

For a square of side $m+1$, let $M=\binom{2m}{m}$ be the maximum count. Theorem 1 shows that for $m\ge 2^{30}$ every integer from zero through

$$M-\binom{2m}{m+\lfloor m/128\rfloor+1}$$

is attainable. This sufficient threshold is not claimed to be optimal. The fraction of missing integers tends to zero exponentially, even though the number of missing integers grows faster than every polynomial.

## Authorship and review

Naor Hermon directed the research and is the submitter. GPT-6.3 Astra (OpenAI) developed the mathematical arguments, wrote the paper and produced the Lean formalization. Independent sessions of Claude Opus 5.5 and GPT-6.3 Astra reviewed an earlier draft. The paper has not undergone human peer review.

Independent scrutiny is welcome. In particular, please check the agreement between the formal statements and the grid problem, the interfaces in Sections 4–6, and any relevant earlier work. To report a concern, open an issue with the statement, proof step or reference in question.

## Verify the proofs

Use Lean 4.19.0 with its bundled standard library. From the repository root, with Lean 4.19.0 on PATH or the pinned toolchain installed through elan, run

```sh
sh package/lean/check.sh
```

The script builds all 26 modules from source with one Lean thread and checks axiom reports for 59 results. It uses no Mathlib dependency. The main proof starts in [Join.lean](package/lean/Join.lean) and [Decay.lean](package/lean/Decay.lean). The [guide](package/lean/README.md) maps the remaining results to individual files.

Section 9 lists the formalized statements. Lean verifies the interval theorem and an exponential bound in integer arithmetic. The sharper estimate using the real exponential function, the real limiting arguments and the inverse side-length asymptotic appear in the paper. The mathematical proofs do not rely on a computed table of path counts.

## Rebuild the paper

The bibliography and three TikZ figures are embedded in the single source. Run `tectonic density.tex` in the repository root. The first build may download TeX packages. With a populated cache, `tectonic --only-cached density.tex` works offline. The published PDF was built with Tectonic 0.17.0.

Check the downloaded files before rebuilding with `sha256sum -c SHA256SUMS`. Rebuilding may change PDF timestamps.

## Paper license

The manuscript and its figures are available under [Creative Commons Attribution 4.0 International](https://creativecommons.org/licenses/by/4.0/). Please credit the title, the AI author and the human research director as listed above, link to the source and license, and indicate changes. This notice applies to the paper and its figures only.
