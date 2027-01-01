module

public import SwarmAnnealing.Setting

/-!
# The length of the differential is continuous

On a manifold with a continuous Riemannian metric the length of the differential of a continuously
differentiable function is continuous.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Bundle Manifold
open scoped ENNReal ContDiff

namespace SwarmAnnealing

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

omit [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
/-- The differential read in a trivialization of the tangent bundle is continuous. -/
theorem continuousAt_form {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) 1 f) (x₀ : M) :
    ContinuousAt (fun y ↦ (mvfderiv I f y) ∘L
      (trivializationAt E (TangentSpace I : M → Type _) x₀).symmL ℝ y) x₀ := by
  have h1 := ((hf x₀).mfderiv_const (m := 0) (by norm_num)).continuousAt
  refine h1.congr ?_
  filter_upwards with y
  ext v
  simp [inTangentCoordinates, ContinuousLinearMap.inCoordinates, mvfderiv]
  rfl

theorem continuous_norm_mvfderiv {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) 1 f) :
    Continuous fun x ↦ ‖mvfderiv I f x‖ := by
  rw [continuous_iff_continuousAt]
  intro x₀
  set e := trivializationAt E (TangentSpace I : M → Type _) x₀ with he
  have hx₀ : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  set F : M → E →L[ℝ] ℝ := fun y ↦ (mvfderiv I f y) ∘L e.symmL ℝ y with hF
  have cF : ContinuousAt F x₀ := continuousAt_form hf x₀
  have read : ∀ y ∈ e.baseSet, ∀ v : TangentSpace I y,
      F y (e.continuousLinearMapAt ℝ y v) = mvfderiv I f y v := by
    intro y hy v
    simp only [hF, ContinuousLinearMap.comp_apply]
    rw [e.symmL_continuousLinearMapAt hy]
  obtain ⟨C, hC, bC⟩ := eventually_norm_trivializationAt_lt E (fun x : M ↦ TangentSpace I x) x₀
  set C' := ‖e.continuousLinearMapAt ℝ x₀‖ with hC'
  have hC'0 : 0 ≤ C' := by rw [hC']; exact norm_nonneg (e.continuousLinearMapAt ℝ x₀)
  have small : ∀ η : ℝ, 0 < η → ∀ᶠ y in 𝓝 x₀, ‖F y - F x₀‖ < η := by
    intro η hη
    have := Metric.continuousAt_iff'.1 cF η hη
    simpa [dist_eq_norm] using this
  have base : ∀ᶠ y in 𝓝 x₀, y ∈ e.baseSet := e.open_baseSet.mem_nhds hx₀
  -- comparison of the two lengths near `x₀`
  have up : ∀ r : ℝ, 1 < r → ∀ η : ℝ, 0 < η → ∀ᶠ y in 𝓝 x₀,
      ‖mvfderiv I f y‖ ≤ ‖mvfderiv I f x₀‖ * r + η * C := by
    intro r hr η hη
    filter_upwards [small η hη, bC, base,
      eventually_norm_symmL_trivializationAt_self_comp_lt E (fun x : M ↦ TangentSpace I x) x₀ hr]
      with y h1 h2 hy h3
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    have split : mvfderiv I f y v =
        mvfderiv I f x₀ ((e.symmL ℝ x₀ ∘L e.continuousLinearMapAt ℝ y) v) +
          (F y - F x₀) (e.continuousLinearMapAt ℝ y v) := by
      rw [← read y hy v]
      simp only [hF, ContinuousLinearMap.comp_apply, sub_apply]
      ring
    rw [split, add_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · calc _ ≤ ‖mvfderiv I f x₀‖ * ‖(e.symmL ℝ x₀ ∘L e.continuousLinearMapAt ℝ y) v‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖mvfderiv I f x₀‖ * (r * ‖v‖) := by
            gcongr
            exact (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr)
        _ = _ := by ring
    · calc _ ≤ ‖F y - F x₀‖ * ‖e.continuousLinearMapAt ℝ y v‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ η * (C * ‖v‖) := by
            gcongr
            exact (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr)
        _ = _ := by ring
  have down : ∀ r : ℝ, 1 < r → ∀ η : ℝ, 0 < η → ∀ᶠ y in 𝓝 x₀,
      ‖mvfderiv I f x₀‖ ≤ ‖mvfderiv I f y‖ * r + η * C' := by
    intro r hr η hη
    filter_upwards [small η hη, base,
      eventually_norm_symmL_trivializationAt_comp_self_lt E (fun x : M ↦ TangentSpace I x) x₀ hr]
      with y h1 hy h3
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    have split : mvfderiv I f x₀ v =
        mvfderiv I f y ((e.symmL ℝ y ∘L e.continuousLinearMapAt ℝ x₀) v) -
          (F y - F x₀) (e.continuousLinearMapAt ℝ x₀ v) := by
      rw [← read x₀ hx₀ v]
      simp only [hF, ContinuousLinearMap.comp_apply, sub_apply]
      ring
    rw [split, add_mul]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · calc _ ≤ ‖mvfderiv I f y‖ * ‖(e.symmL ℝ y ∘L e.continuousLinearMapAt ℝ x₀) v‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖mvfderiv I f y‖ * (r * ‖v‖) := by
            gcongr
            exact (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr)
        _ = _ := by ring
    · calc _ ≤ ‖F y - F x₀‖ * ‖e.continuousLinearMapAt ℝ x₀ v‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ η * (C' * ‖v‖) := by
            gcongr
            exact ContinuousLinearMap.le_opNorm _ _
        _ = _ := by ring
  set N := ‖mvfderiv I f x₀‖ with hN
  have hN0 : 0 ≤ N := by rw [hN]; exact norm_nonneg (mvfderiv I f x₀)
  refine tendsto_order.2 ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · -- lower bound
    have hb' : max b 0 < N ∨ N = 0 := by
      rcases hN0.eq_or_lt with h | h
      · exact Or.inr h.symm
      · exact Or.inl (max_lt hb h)
    rcases hb' with hb' | h0
    · set b' := max b 0 with hb'def
      have hb0 : 0 ≤ b' := le_max_right _ _
      set t := N - b' with ht
      have htpos : 0 < t := sub_pos.2 hb'
      have hr : 1 < 1 + t / (2 * (b' + 1)) := by
        have : 0 < t / (2 * (b' + 1)) := by positivity
        linarith
      have hη : 0 < t / (4 * (C' + 1)) := by positivity
      filter_upwards [down _ hr _ hη] with y hy
      refine lt_of_le_of_lt (le_max_left b 0) ?_
      by_contra hcon
      have hcon' : ‖mvfderiv I f y‖ ≤ b' := not_lt.1 hcon
      have h1 : ‖mvfderiv I f y‖ * (1 + t / (2 * (b' + 1))) ≤ b' * (1 + t / (2 * (b' + 1))) := by
        gcongr
      have h2 : b' * (t / (2 * (b' + 1))) ≤ t / 2 := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
        nlinarith
      have h3 : t / (4 * (C' + 1)) * C' ≤ t / 4 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      nlinarith
    · filter_upwards with y
      have hb0 : b < N := hb
      rw [h0] at hb0
      exact lt_of_lt_of_le hb0 (norm_nonneg (mvfderiv I f y))
  · -- upper bound
    set t := b - N with ht
    have htpos : 0 < t := sub_pos.2 hb
    have hr : 1 < 1 + t / (2 * (N + 1)) := by
      have : 0 < t / (2 * (N + 1)) := by positivity
      linarith
    have hη : 0 < t / (4 * C) := by positivity
    filter_upwards [up _ hr _ hη] with y hy
    have h2 : N * (t / (2 * (N + 1))) ≤ t / 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
      nlinarith
    have h3 : t / (4 * C) * C = t / 4 := by field_simp
    nlinarith

end

end SwarmAnnealing
