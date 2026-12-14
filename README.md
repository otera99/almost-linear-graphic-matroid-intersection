# Graphic matroid intersection and constructive arboricity in Lean

Codex GPT-6.3 Astra produced this Lean 4 formalization of
[*Almost-Linear-Time Algorithms for Graphic Matroid Intersection and Constructive Arboricity*](https://otera99.github.io/pdf/almost_linear_time_graphic_matroid_intersection_by_GPT_and_Gemini.pdf)
in about 6.5 hours.

If you have any comments, please contact [Tatsuya Terao](https://otera99.github.io/),
who provided the prompts for this formalization.

## Main results

For $m$ edge labels, the Las Vegas algorithms run in $m^{1+o(1)}$ time on a
word RAM, both in expectation and with high probability.

| Statement | Result | Lean proof |
| --- | --- | --- |
| [Theorem 1](GraphicMI/Ram/RawIntersection.lean#L74) | Maximum-weight common forest and a price-split certificate | [`GraphicMI.theorem1_wordRAM`](GraphicMI.lean#L18) |
| [Theorem 2](GraphicMI/Ram/ArborResult.lean#L46) | Constructive arboricity of loopless multigraphs with a density certificate | [`GraphicMI.theorem2_wordRAM`](GraphicMI.lean#L22) |
| [Theorem 3](GraphicMI/Ram/PackResult.lean#L118) | $k$-forest packing with maximum weight or minimum cost among maximum-size packings | [`GraphicMI.theorem3_comparisonRAM`](GraphicMI.lean#L26) |
| [Corollary 4](GraphicMI/Ram/PairAlgorithm.lean#L74) | Maximum-weight intersection of two unions of graphic matroids | [`GraphicMI.corollary4_wordRAM`](GraphicMI.lean#L30) |

Theorem 1 and Corollary 4 assume polynomially bounded integer weights.
Theorem 3 uses unit-time comparisons of real weights or costs.
Theorems 1 and 2 include [deterministic certificate verifiers](GraphicMI/Results.lean).

## Dependencies and build

This project uses Lean 4.36.0. [MinCostFlowAlmostLinear](https://github.com/mahdi-jfri/MinCostFlowAlmostLinear)
provides the verified flow algorithm and depends on [WordRAM](https://github.com/mahdi-jfri/WordRam)
and [Mathlib](https://github.com/leanprover-community/mathlib4).
[Matroid proofs](GraphicMI/Cslib) are adapted from [CSLib Frontier](https://github.com/cslib-community/cslib-frontier).

```sh
lake exe cache get
ulimit -Ss 1048576 2>/dev/null || ulimit -Ss 65520
RUST_MIN_STACK=1073741824 LEAN_NUM_THREADS=4 lake build
```

The build checks the flow proof and prints the axioms used by each main theorem.

Licensed under [Apache-2.0](LICENSE).
