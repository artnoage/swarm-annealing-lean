module

public import SwarmAnnealing

/-! # Proofs of the statements in `Challenge.lean` -/

@[expose] public section

open Set Filter Topology MeasureTheory Bundle Manifold
open scoped ENNReal ContDiff

namespace SwarmCooling

open SwarmAnnealing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  {ℓ : Measure M} [IsProbabilityMeasure ℓ]

/-- **Theorem 2 for regular densities.** Let `M` be a compact smooth manifold with a continuous
Riemannian metric and `ℓ` a Borel probability measure on `M` that satisfies the Poincaré inequality with
a constant `lam ≥ 0`. Let `φ` be a penalty with `φ'' ≥ κ`, let `U` be continuously differentiable, and let
`β U(x) - β U(y) ≤ B` for all `x`, `y`. Let `a, δ > 0` satisfy `φ'(a) = -B` and `φ'(δ) = -B - A`, where
`A = (φ(0) - φ(a)) / a + κ a / 2`. Then there is a positive continuously differentiable density `μ` whose
chemical potential is constant. Among these densities `μ` minimizes the penalized cost, and the
dissipation of every such density `ρ` is at least `2 κ lam δ (cost ρ - cost μ)`. -/
theorem general_inequality {φ : ℝ → ℝ} {κ : ℝ} (h : IsPenalty φ κ) {U : M → ℝ}
    (hU : ContMDiff I 𝓘(ℝ, ℝ) 1 U) {β B lam a δ : ℝ} (hB : ∀ x y, β * U x - β * U y ≤ B)
    (hlam : 0 ≤ lam) (hP : Poincare I ℓ lam) (ha : 0 < a) (haB : deriv φ a = -B) (hδ : 0 < δ)
    (hδB : deriv φ δ = -B - IsPenalty.cut φ κ a) :
    ∃ μ : M → ℝ, IsDensity I ℓ μ ∧ (∃ c, ∀ x, potential φ β U μ x = c) ∧
      ∀ ρ : M → ℝ, IsDensity I ℓ ρ → cost ℓ φ β U μ ≤ cost ℓ φ β U ρ ∧
        ENNReal.ofReal (2 * κ * lam * δ * (cost ℓ φ β U ρ - cost ℓ φ β U μ)) ≤
          dissipation I ℓ φ β U ρ :=
  SwarmAnnealing.general_inequality h hU hB hlam hP ha haB hδ hδB

/-- **Theorem 1, the inequality, for regular densities.** Let `M`, `ℓ` and `lam` be as in
`general_inequality`, let `0 < m < 1`, let `U` be continuously differentiable, and let
`β U(x) - β U(y) ≤ B` for all `x`, `y`. For the penalty `powerPenalty m` there is a positive continuously
differentiable density `μ` with constant chemical potential. Among these densities it minimizes the
penalized cost, and the dissipation of every such density `ρ` is at least
`2 lam (m / (2 (1 + B))) ^ (1 / (1 - m)) (cost ρ - cost μ)`. -/
theorem power_inequality {m : ℝ} (hm : 0 < m) (hm1 : m < 1) {U : M → ℝ}
    (hU : ContMDiff I 𝓘(ℝ, ℝ) 1 U) {β B lam : ℝ} (hB : ∀ x y, β * U x - β * U y ≤ B)
    (hlam : 0 ≤ lam) (hP : Poincare I ℓ lam) :
    ∃ μ : M → ℝ, IsDensity I ℓ μ ∧ (∃ c, ∀ x, potential (powerPenalty m) β U μ x = c) ∧
      ∀ ρ : M → ℝ, IsDensity I ℓ ρ →
        cost ℓ (powerPenalty m) β U μ ≤ cost ℓ (powerPenalty m) β U ρ ∧
        ENNReal.ofReal (2 * lam * (m / (2 * (1 + B))) ^ (1 / (1 - m)) *
            (cost ℓ (powerPenalty m) β U ρ - cost ℓ (powerPenalty m) β U μ)) ≤
          dissipation I ℓ (powerPenalty m) β U ρ :=
  SwarmAnnealing.power_inequality hm hm1 hU hB hlam hP

/-- **Theorem 1, the exponent cannot be improved.** Let `M` be a compact smooth manifold with at least
two points and a continuous Riemannian metric, and let `ℓ` be a Borel probability measure that is positive
on nonempty open sets. Let `0 < m < 1`. Then there are a smooth function `U` with values in `[0, 1]` and a
constant `C > 0` such that for every `β ≥ 1` there are positive continuously differentiable densities `ρ` and
`μ` with the following properties. The chemical potential of `μ` is constant, the penalized cost of `ρ` is
larger than that of `μ`, and the dissipation of `ρ` is at most
`C β ^ (-1 / (1 - m)) (cost ρ - cost μ)`. -/
theorem power_optimal [Nontrivial M] [ℓ.IsOpenPosMeasure] {m : ℝ} (hm : 0 < m) (hm1 : m < 1) :
    ∃ U : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ U ∧ (∀ x, U x ∈ Icc (0 : ℝ) 1) ∧ ∃ C : ℝ, 0 < C ∧
      ∀ β : ℝ, 1 ≤ β → ∃ ρ μ : M → ℝ, IsDensity I ℓ ρ ∧ IsDensity I ℓ μ ∧
        (∃ c, ∀ x, potential (powerPenalty m) β U μ x = c) ∧
        0 < cost ℓ (powerPenalty m) β U ρ - cost ℓ (powerPenalty m) β U μ ∧
        dissipation I ℓ (powerPenalty m) β U ρ ≤ ENNReal.ofReal (C * β ^ (-(1 / (1 - m))) *
          (cost ℓ (powerPenalty m) β U ρ - cost ℓ (powerPenalty m) β U μ)) :=
  SwarmAnnealing.power_optimal hm hm1

/-- **Proposition on cooling, for regular solutions.** Let `M` be a compact smooth manifold with a
continuous Riemannian metric, and let `ℓ` be a Borel probability measure that is positive on nonempty open
sets and satisfies the Poincaré inequality with a constant `lam > 0`. Let `0 < m < 1`, `k > 0` and
`0 < α ≤ 1 - m`, and let `U` be continuously differentiable with a minimum at `x₀`. If `ρ` is a regular
solution, in the sense of `IsSwarmFlow`, of the swarm gradient flow for the penalty `powerPenalty m` and the
inverse temperature `β(t) = k (1 + t) ^ α`, then the mean cost `∫ U ρ(t) dℓ` converges to `U(x₀)` as
`t → ∞`. The existence of such a solution is not asserted. -/
theorem polynomial_cooling [ℓ.IsOpenPosMeasure] {m : ℝ} (hm : 0 < m) (hm1 : m < 1) {U : M → ℝ}
    (hU : ContMDiff I 𝓘(ℝ, ℝ) 1 U) {lam : ℝ} (hlam : 0 < lam) (hP : Poincare I ℓ lam) {k α : ℝ}
    (hk : 0 < k) (hα : 0 < α) (hαm : α ≤ 1 - m) {ρ : ℝ → M → ℝ}
    (flow : IsSwarmFlow I ℓ (powerPenalty m) (fun t ↦ k * (1 + t) ^ α) U ρ) {x₀ : M}
    (hx₀ : ∀ x, U x₀ ≤ U x) :
    Tendsto (fun t ↦ ∫ x, U x * ρ t x ∂ℓ) atTop (𝓝 (U x₀)) :=
  SwarmAnnealing.polynomial_cooling hm hm1 hU hlam hP hk hα hαm flow hx₀

end SwarmCooling
