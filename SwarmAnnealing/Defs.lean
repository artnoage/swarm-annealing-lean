module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Definitions

The penalty, the densities, the penalized cost, its dissipation, the Poincaré inequality and the swarm
gradient flow on a compact manifold. `Challenge.lean` repeats these definitions word by word.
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
