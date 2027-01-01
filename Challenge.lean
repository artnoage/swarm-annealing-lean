module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Polynomial cooling for swarm gradient dynamics

A swarm with the density `ρ` looks for the minimum of a cost `U` on a compact manifold. It follows the
Wasserstein gradient flow of the penalized cost `∫ (β U ρ + φ(ρ)) dℓ`, where the inverse temperature `β`
grows in time. The statements say how fast this cost is dissipated and how fast `β` may grow.

This file states results of the paper Vaios Laschos, *Polynomial cooling for swarm gradient dynamics on
compact manifolds*. The definitions come first. The proofs are in `Solution.lean` and the library
`SwarmAnnealing`.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Bundle Manifold
open scoped ENNReal ContDiff

namespace SwarmAnnealing

noncomputable section

/-- A penalty: `φ` is continuous on `[0, ∞)`, twice continuously differentiable on `(0, ∞)`,
`φ(1) = φ'(1) = 0`, `φ'' ≥ κ > 0` on `(0, ∞)`, and `φ'(r) → -∞` as `r → 0` from the right. -/
structure IsPenalty (φ : ℝ → ℝ) (κ : ℝ) : Prop where
  continuousOn : ContinuousOn φ (Ici 0)
  contDiffOn : ContDiffOn ℝ 2 φ (Ioi 0)
  value_one : φ 1 = 0
  deriv_one : deriv φ 1 = 0
  pos : 0 < κ
  convex : ∀ r, 0 < r → κ ≤ deriv (deriv φ) r
  steep : Tendsto (deriv φ) (𝓝[>] 0) atBot

/-- The number `(φ(0) - φ(a)) / a + κ a / 2`. The chemical potential is cut off at minus this level. -/
def IsPenalty.cut (φ : ℝ → ℝ) (κ a : ℝ) : ℝ := (φ 0 - φ a) / a + κ * a / 2

/-- The penalty of Bolte, Miclo and Villeneuve with the exponent `m`, used for `0 < m < 1`:
`(r^m - 1 - m(r - 1)) / (m(m - 1))` for `r ≤ 1` and `(r - 1)² / 2` for `r > 1`. -/
def powerPenalty (m r : ℝ) : ℝ :=
  if r ≤ 1 then (r ^ m - 1 - m * (r - 1)) / (m * (m - 1)) else (r - 1) ^ 2 / 2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [MeasurableSpace M]

/-- A probability density with respect to `ℓ` that is positive and continuously differentiable. -/
structure IsDensity (ℓ : Measure M) (ρ : M → ℝ) : Prop where
  contMDiff : ContMDiff I 𝓘(ℝ, ℝ) 1 ρ
  pos : ∀ x, 0 < ρ x
  mass : ∫ x, ρ x ∂ℓ = 1

/-- The chemical potential `φ'(ρ) + β U`. -/
def potential (φ : ℝ → ℝ) (β : ℝ) (U ρ : M → ℝ) (x : M) : ℝ := deriv φ (ρ x) + β * U x

/-- The penalized cost `∫ (β U ρ + φ(ρ)) dℓ`. -/
def cost (ℓ : Measure M) (φ : ℝ → ℝ) (β : ℝ) (U ρ : M → ℝ) : ℝ :=
  ∫ x, (β * U x * ρ x + φ (ρ x)) ∂ℓ

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- The dissipation `∫ ρ |∇(φ'(ρ) + β U)|² dℓ` as a number in `[0, ∞]`. The length of the gradient is
written as the norm of the differential `mvfderiv` with respect to the Riemannian metric. -/
def dissipation (ℓ : Measure M) (φ : ℝ → ℝ) (β : ℝ) (U ρ : M → ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (ρ x) * ‖mvfderiv I (potential φ β U ρ) x‖ₑ ^ 2 ∂ℓ

/-- The Poincaré inequality `lam ∫ (f - ∫ f dℓ)² dℓ ≤ ∫ |∇f|² dℓ` for all continuously differentiable
functions `f`. -/
def Poincare (ℓ : Measure M) (lam : ℝ) : Prop :=
  ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) 1 f →
    ENNReal.ofReal (lam * ∫ x, (f x - ∫ y, f y ∂ℓ) ^ 2 ∂ℓ) ≤ ∫⁻ x, ‖mvfderiv I f x‖ₑ ^ 2 ∂ℓ

/-- The vector field `v` is the Riemannian gradient of the function `f`. -/
def IsGradient (f : M → ℝ) (v : ∀ x : M, TangentSpace I x) : Prop :=
  ∀ (x : M) (w : TangentSpace I x), inner ℝ (v x) w = mvfderiv I f x w

/-- A regular solution `ρ` for all times `t > 0` of `∂ₜρ = div(ρ ∇(φ'(ρ) + β(t) U))`. Each `ρ(t)` is a
positive continuously differentiable probability density, `ρ` is differentiable in time, `ρ` and `∂ₜρ` are
continuous in `(t, x)`, and the equation holds in the weak form
`∫ f ∂ₜρ dℓ = - ∫ ρ ⟨∇f, ∇(φ'(ρ) + β(t) U)⟩ dℓ` for all continuously differentiable functions `f`.
The values of `ρ` for `t ≤ 0` play no role. -/
structure IsSwarmFlow (ℓ : Measure M) (φ β : ℝ → ℝ) (U : M → ℝ) (ρ : ℝ → M → ℝ) : Prop where
  density : ∀ t, 0 < t → IsDensity I ℓ (ρ t)
  differentiable : ∀ t, 0 < t → ∀ x, DifferentiableAt ℝ (fun s ↦ ρ s x) t
  continuousOn : ContinuousOn (fun z : ℝ × M ↦ ρ z.1 z.2) (Ioi 0 ×ˢ univ)
  continuousOn_deriv :
    ContinuousOn (fun z : ℝ × M ↦ deriv (fun s ↦ ρ s z.2) z.1) (Ioi 0 ×ˢ univ)
  equation : ∀ t, 0 < t → ∃ v : ∀ x : M, TangentSpace I x,
    IsGradient I (potential φ (β t) U (ρ t)) v ∧
      ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) 1 f →
        ∫ x, f x * deriv (fun s ↦ ρ s x) t ∂ℓ = -∫ x, ρ t x * mvfderiv I f x (v x) ∂ℓ

end

end SwarmAnnealing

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
          dissipation I ℓ φ β U ρ := by
  sorry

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
          dissipation I ℓ (powerPenalty m) β U ρ := by
  sorry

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
          (cost ℓ (powerPenalty m) β U ρ - cost ℓ (powerPenalty m) β U μ)) := by
  sorry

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
    Tendsto (fun t ↦ ∫ x, U x * ρ t x ∂ℓ) atTop (𝓝 (U x₀)) := by
  sorry

end SwarmCooling
