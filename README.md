# A diagonal Ramsey lower bound with a larger constant term, checked in Lean

Cheng Xin · December 2026 · [Paper (PDF)](paper/main.pdf), which also proves the [upper bound](https://github.com/jackal092927/diagonal-ramsey-upper-bound)

Let $R(k,k)$ be the least $n$ such that every simple graph on $n$ vertices has a clique or an independent set of size $k$. All logarithms are natural. The Lean declaration `Round2.diagonal_ramsey_fixed` proves that for all sufficiently large $k$

$$
R(k,k)>\frac{\sqrt2}{e}\,2^{k/2}\Bigl(k+\tfrac12\log k+\tfrac12\log(2\pi)-2+\log\tfrac{17}{40}\Bigr).
$$

`Round2.diagonal_ramsey_liminf` proves

$$
\liminf_{k\to\infty}\Bigl(\frac{eR(k,k)}{\sqrt2\,2^{k/2}}-k-\tfrac12\log k\Bigr)\ge\tfrac12\log(2\pi)-2+\log\xi=-1.93292972\ldots,
$$

where $\xi\in(0.42661715923688,\,0.42661715923689)$ is the unique zero in $(0,1)$ of $\log x+xB(x)+(1-x)C(x)$, with $C(x)=\int_0^1e^{-xt}\,dt$ and $B(x)=\int_0^1C(xt)\,dt$.

## How it compares

Result | Bound on the liminf above | Evidence
--- | --- | ---
[Spencer, 1975](https://doi.org/10.1016/0097-3165(75)90071-0) | $R(k,k)\ge(\sqrt2/e+o(1))k2^{k/2}$, no second-order terms | Journal
[Gu, December 2026](https://doi.org/10.5281/zenodo.25225278) | $\tfrac12\log(2\pi)-3=-2.0810614668\ldots$ | Preprint
This repository | $\tfrac12\log(2\pi)-2+\log\xi=-1.93292972\ldots$ | Lean

The gain over Gu's constant is $1+\log\xi=0.14813\ldots$. The exponential base $\sqrt2$ and the coefficient of $\log k$ are unchanged. The proof adapts Gu's use of the Kozik–Shabanov recolouring method. The new parts are a stopping rule that counts repeated random labels on tree links, the replacement of whole branches by single cliques, and a joint estimate for the absence of all such replacements.

## Lean

The library `Round2` has 126 modules, about 12,600 lines, for Lean 4.35.0 and Mathlib `v4.35.0` (commit `56a00585`). The first release, commit [`91eeeb1`](https://github.com/jackal092927/diagonal-ramsey-lower-bound/tree/91eeeb101b6b82967157bcff8e87a8c022c212d3), used Lean 4.29.1. The port to Lean 4.35.0 and its module system changes no statement. `Round2.R k` is the least $n$ such that every `SimpleGraph (Fin n)` has a $k$-clique or an independent $k$-set, and `Round2.R_least` proves that it is the least.

Declaration | Statement
--- | ---
`Round2.diagonal_ramsey_fixed` | The bound above for all large $k$.
`Round2.diagonal_ramsey_family` | The same with $\log x$ in place of $\log(17/40)$, for every fixed $0<x<\xi$.
`Round2.diagonal_ramsey_liminf`, `Round2.equation_14` | The liminf bound.
`Round2.diagonal_ramsey_graphs`, `Round2.diagonal_ramsey_graphs_family` | Graphs on $\lfloor N\rfloor$ vertices with no clique or independent set of size $k$.
`Round2.Enclosure.xi_interval`, `Round2.Enclosure.gain_interval` | The decimal enclosures of $\xi$ and $1+\log\xi$.

Every declaration depends only on `propext`, `Classical.choice` and `Quot.sound`. There is no `sorry`, no added axiom and no `native_decide`. [PROOF_MAP.md](PROOF_MAP.md) maps the steps of the paper to the Lean files.

[Challenge.lean](Challenge.lean) states nine conclusions using Mathlib definitions only, and [Solution.lean](Solution.lean) proves them from `Round2`. [comparator.json](comparator.json) names them for [Comparator](https://github.com/leanprover/comparator), and [formalization.yaml](formalization.yaml) describes the project for the [Palomar Registry](https://palomar-registry.org).

## Check it yourself

With [elan](https://github.com/leanprover/elan) installed, run from the repository root:

```sh
lake exe cache get
lake build
lake env lean CheckTargets.lean
lake env lean Audit.lean
```

`CheckTargets.lean` restates the final conclusions in expanded form and checks each against the library. `Audit.lean` lists every axiom reachable from the project's declarations. The workflow [palomar-preflight.yml](.github/workflows/palomar-preflight.yml) runs the Palomar Registry's mechanical checks: Comparator, and kernel replays by two independent checkers, nanoda and con-ron. The logs in [audit](audit) are from the first release, built and replayed twice with `leanchecker` on macOS arm64 on 22 December 2026.

## License

The Lean code is under the [MIT License](LICENSE). The documentation and logs are under [CC BY 4.0](LICENSE-CC-BY-4.0). The paper in [paper/](paper) is © 2026 Cheng Xin, all rights reserved.

## Citation

See [CITATION.cff](CITATION.cff).
