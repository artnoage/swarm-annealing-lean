# Polynomial cooling for swarm gradient dynamics on compact manifolds

Lean 4 proofs accompanying [Vaios Laschos, *Polynomial cooling for swarm gradient dynamics on compact manifolds*, version 1.0](https://doi.org/10.5281/zenodo.25872015).

For the power penalty with exponent `0 < m < 1` joined to a quadratic above density one, the Wasserstein dissipation controls the excess penalized cost. For a Poincaré constant `λ > 0` and an upper bound `B` on the oscillation of the scaled cost `βU`, the coefficient is

```
2λ (m / (2 (1+B)))^(1/(1-m)).
```

A smooth landscape with two wells shows that the power is sharp in general. For a regular continuum flow at inverse temperature `k (1+t)^α`, the mean cost tends to its global minimum for every `k > 0` and `0 < α ≤ 1-m`. This includes the endpoint.

## What is formalized

The definitions and four target statements are in [Challenge.lean](Challenge.lean). [Solution.lean](Solution.lean) supplies the proofs from the [library](SwarmAnnealing). The table gives the names in the `SwarmCooling` namespace. The library uses the same names under `SwarmAnnealing`.

| Paper | Target | Precise scope |
| --- | --- | --- |
| Theorem 1 | [power_inequality](SwarmAnnealing/Power.lean) | Existence of an equilibrium, minimality and the lower bound for strictly positive continuously differentiable probability densities. |
| Theorem 1 | [power_optimal](SwarmAnnealing/Optimal.lean) | A fixed smooth cost on a nontrivial space with full support and regular trial densities for each inverse temperature at least one. |
| Theorem 2 | [general_inequality](SwarmAnnealing/Inequality.lean) | Uniformly convex penalties with finite value and slope tending to minus infinity at zero. The two scalar thresholds are explicit inputs. |
| Proposition 3 | [polynomial_cooling](SwarmAnnealing/Cooling.lean) | Convergence of the mean cost for a regular solution satisfying the weak equation in `IsSwarmFlow`. The library derives the energy identity. |

The paper uses normalized volume on a compact connected Riemannian manifold without boundary. The formal inequalities take a probability measure and a Poincaré inequality as data. They require a continuously differentiable cost and positive continuously differentiable densities. In the paper one can take `B = β osc U` for `β ≥ 0`. The weak pressure gradient formulation, the quantitative rate, Remark 4 and Proposition 5 are proved in the paper only. Existence for the time-dependent equation, an optimal cooling schedule and a finite particle algorithm are outside these claims.

## Relation to the original question

[Bolte, Miclo and Villeneuve](https://arxiv.org/pdf/2204.01306v1#page=12) prove a functional inequality on the circle and conjecture a wider setting. [Le and Miclo](https://arxiv.org/pdf/2404.09572v1#page=3) describe the higher-dimensional question. The paper proves the compact connected manifold extension for the joined penalty. The regular version is the subject of these Lean files.

The [Left to Solve listing](https://lefttosolve.com/p/arxiv-2204.01306) flags a mismatch. The scalar statement about convexity and the entropy limit of the power generator in its original Lean file is a different result. This repository has its own challenge.

## Reproduce

Install Lean via elan. The toolchain and Mathlib revision are pinned in this repository.

```sh
lake exe cache get
lake build SwarmAnnealing Solution Challenge
```

The four proof holes in the challenge are intentional. The solution and library contain no proof holes. The four results depend only on `propext`, `Classical.choice` and `Quot.sound`. The comparison uses [comparator.json](comparator.json).

## Credits and license

Vaios Laschos is the author of the paper. Claude developed the Lean formalization under the author's direction. Codex checked the statements and build. The code is available under the [Apache License 2.0](LICENSE).
