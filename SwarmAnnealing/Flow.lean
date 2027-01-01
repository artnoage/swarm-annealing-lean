module

public import SwarmAnnealing.Power
public import SwarmAnnealing.Gradient
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# The swarm gradient flow and the cooling schedule

The flow `∂ₜρ = div(ρ ∇(φ'(ρ) + β(t) U))` in weak form, its energy identity, and the convergence of the
mean cost to the minimum for `β(t) = k (1 + t) ^ α` with `0 < α ≤ 1 - m`.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Bundle Manifold
open scoped ENNReal ContDiff

namespace SwarmAnnealing

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [MeasurableSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

variable {I}

omit [MeasurableSpace M] in
/-- The differential of `f` applied to the gradient of `f` is the squared length of the differential. -/
theorem IsGradient.apply_self {f : M → ℝ} {v : ∀ x : M, TangentSpace I x} (h : IsGradient I f v)
    (x : M) : mvfderiv I f x (v x) = ‖mvfderiv I f x‖ ^ 2 := by
  have e1 : mvfderiv I f x (v x) = ‖v x‖ ^ 2 := by rw [← h x (v x), real_inner_self_eq_norm_sq]
  have e2 : ‖mvfderiv I f x‖ = ‖v x‖ := by
    refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w ↦ ?_) ?_
    · rw [← h x w]
      exact norm_inner_le_norm _ _
    · rcases (norm_nonneg (v x)).eq_or_lt with h0 | h0
      · rw [← h0]
        exact norm_nonneg (mvfderiv I f x)
      · have := (le_abs_self _).trans ((mvfderiv I f x).le_opNorm (v x))
        rw [e1] at this
        nlinarith
  rw [e1, e2]

variable [CompactSpace M] [BorelSpace M] {ℓ : Measure M} [IsProbabilityMeasure ℓ]
  [IsManifold I 1 M] [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- The dissipation as a real integral. -/
theorem dissipation_eq {φ : ℝ → ℝ} {κ β : ℝ} (h : IsPenalty φ κ) {U ρ : M → ℝ}
    (hU : ContMDiff I 𝓘(ℝ, ℝ) 1 U) (dρ : IsDensity I ℓ ρ) :
    dissipation I ℓ φ β U ρ =
      ENNReal.ofReal (∫ x, ρ x * ‖mvfderiv I (potential φ β U ρ) x‖ ^ 2 ∂ℓ) := by
  have c1 := continuous_norm_mvfderiv (potential_contMDiff (β := β) h hU dρ.contMDiff dρ.pos)
  have c2 := dρ.contMDiff.continuous
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_of_continuous (by fun_prop))
    (Eventually.of_forall fun x ↦ mul_nonneg (dρ.pos x).le (sq_nonneg _))]
  refine lintegral_congr fun x ↦ ?_
  rw [ENNReal.ofReal_mul (dρ.pos x).le, ← ofReal_norm]
  congr 1
  exact (ENNReal.ofReal_pow (norm_nonneg (mvfderiv I (potential φ β U ρ) x)) 2).symm

omit [IsManifold I 1 M] [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
/-- **The energy identity.** -/
theorem IsSwarmFlow.hasDerivAt_cost {φ β β' : ℝ → ℝ} {κ : ℝ} (h : IsPenalty φ κ) {U : M → ℝ}
    (hU : ContMDiff I 𝓘(ℝ, ℝ) 1 U) {ρ : ℝ → M → ℝ} (flow : IsSwarmFlow I ℓ φ β U ρ)
    (hβ : ∀ t, 0 < t → HasDerivAt β (β' t) t) (cβ' : ContinuousOn β' (Ioi 0)) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ cost ℓ φ (β s) U (ρ s)) (β' t * (∫ x, U x * ρ t x ∂ℓ) -
      ∫ x, ρ t x * ‖mvfderiv I (potential φ (β t) U (ρ t)) x‖ ^ 2 ∂ℓ) t := by
  have cU := hU.continuous
  have cβ : ContinuousOn β (Ioi 0) := fun s hs ↦ (hβ s hs).continuousAt.continuousWithinAt
  have fstm : MapsTo (Prod.fst : ℝ × M → ℝ) (Ioi 0 ×ˢ univ) (Ioi 0) := fun z hz ↦ hz.1
  -- the derivative of the integrand
  set F' : ℝ → M → ℝ := fun s x ↦ β' s * (U x * ρ s x) +
    potential φ (β s) U (ρ s) x * deriv (fun r ↦ ρ r x) s with hF'
  have cF' : ContinuousOn (fun z : ℝ × M ↦ F' z.1 z.2) (Ioi 0 ×ˢ univ) := by
    have a1 : ContinuousOn (fun z : ℝ × M ↦ β' z.1) (Ioi 0 ×ˢ univ) :=
      cβ'.comp continuousOn_fst fstm
    have a2 : ContinuousOn (fun z : ℝ × M ↦ β z.1) (Ioi 0 ×ˢ univ) :=
      cβ.comp continuousOn_fst fstm
    have a3 : ContinuousOn (fun z : ℝ × M ↦ U z.2) (Ioi 0 ×ˢ univ) :=
      (cU.comp continuous_snd).continuousOn
    have a4 : ContinuousOn (fun z : ℝ × M ↦ deriv φ (ρ z.1 z.2)) (Ioi 0 ×ˢ univ) :=
      h.continuousOn_deriv.comp flow.continuousOn fun z hz ↦ (flow.density z.1 hz.1).pos z.2
    exact (a1.mul (a3.mul flow.continuousOn)).add ((a4.add (a2.mul a3)).mul flow.continuousOn_deriv)
  have sub : Icc (t / 2) (2 * t) ×ˢ (univ : Set M) ⊆ Ioi 0 ×ˢ univ := fun z hz ↦
    ⟨lt_of_lt_of_le (by linarith) hz.1.1, mem_univ _⟩
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn (cF'.mono sub)
  have slice : ∀ s, 0 < s → Continuous (F' s) := fun s hs ↦
    cF'.comp_continuous (continuous_const.prodMk continuous_id) fun x ↦ ⟨hs, mem_univ _⟩
  have cint : ∀ s, 0 < s → Continuous fun x ↦ β s * U x * ρ s x + φ (ρ s x) := fun s hs ↦ by
    have c1 := (flow.density s hs).contMDiff.continuous
    have c2 : Continuous fun x ↦ φ (ρ s x) :=
      h.continuousOn.comp_continuous c1 fun x ↦ ((flow.density s hs).pos x).le
    exact ((continuous_const.mul cU).mul c1).add c2
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := ℓ) (x₀ := t)
    (s := Ioo (t / 2) (2 * t)) (F := fun s x ↦ β s * U x * ρ s x + φ (ρ s x)) (F' := F')
    (bound := fun _ ↦ C) (Ioo_mem_nhds (by linarith) (by linarith))
    (by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      exact (integrable_of_continuous (cint s hs)).aestronglyMeasurable)
    (integrable_of_continuous (cint t ht))
    (integrable_of_continuous (slice t ht)).aestronglyMeasurable
    (Eventually.of_forall fun x s hs ↦ hC (s, x) ⟨⟨hs.1.le, hs.2.le⟩, mem_univ _⟩)
    (integrable_const _)
    (Eventually.of_forall fun x s hs ↦ by
      have hs0 : 0 < s := lt_trans (by linarith) hs.1
      have d1 := (flow.differentiable s hs0 x).hasDerivAt
      have d2 := (((hβ s hs0).mul_const (U x)).mul d1).add
        ((h.hasDerivAt ((flow.density s hs0).pos x)).comp s d1)
      refine d2.congr_deriv ?_
      simp only [hF', potential]
      ring)
  have val : ∫ x, F' t x ∂ℓ = β' t * (∫ x, U x * ρ t x ∂ℓ) -
      ∫ x, ρ t x * ‖mvfderiv I (potential φ (β t) U (ρ t)) x‖ ^ 2 ∂ℓ := by
    have dt := flow.density t ht
    have spot := potential_contMDiff (β := β t) h hU dt.contMDiff dt.pos
    have c1 := dt.contMDiff.continuous
    have c3 : Continuous fun x ↦ deriv (fun r ↦ ρ r x) t :=
      flow.continuousOn_deriv.comp_continuous (continuous_const.prodMk continuous_id)
        fun x ↦ ⟨ht, mem_univ _⟩
    have i1 : Integrable (fun x ↦ β' t * (U x * ρ t x)) ℓ := integrable_of_continuous (by fun_prop)
    have i2 : Integrable (fun x ↦ potential φ (β t) U (ρ t) x * deriv (fun r ↦ ρ r x) t) ℓ :=
      integrable_of_continuous (spot.continuous.mul c3)
    obtain ⟨v, hv, eq⟩ := flow.equation t ht
    simp only [hF']
    rw [integral_add i1 i2, integral_const_mul, eq _ spot]
    simp_rw [hv.apply_self]
    ring
  rw [← val]
  exact key.2

end

end SwarmAnnealing
