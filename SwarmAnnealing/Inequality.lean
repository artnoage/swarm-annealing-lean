module

public import SwarmAnnealing.Setting

/-!
# The inequality between cost and dissipation

The excess of the penalized cost over its minimum is bounded by the dissipation.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Bundle Manifold
open scoped ENNReal ContDiff

namespace SwarmAnnealing

noncomputable section

section Measure

variable {M : Type*} [TopologicalSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {ℓ : Measure M} [IsProbabilityMeasure ℓ]

theorem integrable_of_continuous {f : M → ℝ} (hf : Continuous f) : Integrable f ℓ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

/-- For a continuous `V` with values in `[b, B]` there is a constant `c ∈ [b, B]` such that
`ψ(c - V)` has mass one. Here `ψ` is an inverse of `φ'`. -/
theorem exists_level {φ ψ : ℝ → ℝ} {κ b B : ℝ} (h : IsPenalty φ κ) (mono : Monotone ψ)
    (hLip : LipschitzWith (Real.toNNReal κ⁻¹) ψ) (linv : ∀ r, 0 < r → ψ (deriv φ r) = r)
    {V : M → ℝ} (hV : Continuous V) (hVb : ∀ x, b ≤ V x) (hVB : ∀ x, V x ≤ B) :
    ∃ c, b ≤ c ∧ c ≤ B ∧ ∫ x, ψ (c - V x) ∂ℓ = 1 := by
  have ψ0 : ψ 0 = 1 := by rw [← linv 1 one_pos, h.deriv_one]
  have cψ := hLip.continuous
  have int : ∀ c, Integrable (fun x ↦ ψ (c - V x)) ℓ := fun c ↦
    integrable_of_continuous (by fun_prop)
  have mass_lip : LipschitzWith (Real.toNNReal κ⁻¹) fun c ↦ ∫ x, ψ (c - V x) ∂ℓ := by
    refine LipschitzWith.of_dist_le_mul fun s t ↦ ?_
    rw [Real.dist_eq, ← integral_sub (int s) (int t), ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := Real.toNNReal κ⁻¹ * dist s t)
      (Eventually.of_forall fun x ↦ ?_)).trans (by simp)
    have := hLip.dist_le_mul (s - V x) (t - V x)
    simpa [Real.dist_eq] using this
  have hB : b ≤ B := by
    obtain ⟨x⟩ : Nonempty M := nonempty_of_isProbabilityMeasure ℓ
    exact (hVb x).trans (hVB x)
  have low : ∫ x, ψ (b - V x) ∂ℓ ≤ 1 := by
    calc ∫ x, ψ (b - V x) ∂ℓ ≤ ∫ _, (1 : ℝ) ∂ℓ :=
          integral_mono (int b) (integrable_const _) fun x ↦ by
            rw [← ψ0]; exact mono (by linarith [hVb x])
      _ = 1 := by simp
  have up : 1 ≤ ∫ x, ψ (B - V x) ∂ℓ := by
    calc (1 : ℝ) = ∫ _, (1 : ℝ) ∂ℓ := by simp
      _ ≤ ∫ x, ψ (B - V x) ∂ℓ := integral_mono (integrable_const _) (int B) fun x ↦ by
            rw [← ψ0]; exact mono (by linarith [hVB x])
  obtain ⟨c, hc, e⟩ := intermediate_value_Icc hB mass_lip.continuous.continuousOn ⟨low, up⟩
  exact ⟨c, hc.1, hc.2, e⟩

/-- The excess of the cost over the equilibrium controls the squared distance to it. -/
theorem sq_le_excess {φ : ℝ → ℝ} {κ : ℝ} (h : IsPenalty φ κ) {ρ μ V : M → ℝ}
    (cρ : Continuous ρ) (cμ : Continuous μ) (cV : Continuous V)
    (pρ : ∀ x, 0 < ρ x) (pμ : ∀ x, 0 < μ x) (mρ : ∫ x, ρ x ∂ℓ = 1) (mμ : ∫ x, μ x ∂ℓ = 1)
    {c : ℝ} (hc : ∀ x, deriv φ (μ x) + V x = c) :
    κ / 2 * ∫ x, (ρ x - μ x) ^ 2 ∂ℓ ≤
      (∫ x, (V x * ρ x + φ (ρ x)) ∂ℓ) - ∫ x, (V x * μ x + φ (μ x)) ∂ℓ := by
  have i : ∀ {f : M → ℝ}, Continuous f → Integrable f ℓ := integrable_of_continuous
  have cφρ : Continuous fun x ↦ φ (ρ x) := h.continuousOn.comp_continuous cρ fun x ↦ (pρ x).le
  have cφμ : Continuous fun x ↦ φ (μ x) := h.continuousOn.comp_continuous cμ fun x ↦ (pμ x).le
  have i3 : Integrable (fun x ↦ V x * ρ x + φ (ρ x)) ℓ := i ((cV.mul cρ).add cφρ)
  have i4 : Integrable (fun x ↦ V x * μ x + φ (μ x)) ℓ := i ((cV.mul cμ).add cφμ)
  have i5 : Integrable (fun x ↦ κ / 2 * (ρ x - μ x) ^ 2) ℓ := i (by fun_prop)
  have i6 : Integrable (fun x ↦ c * (ρ x - μ x)) ℓ := i (by fun_prop)
  have e : ∫ x, (κ / 2 * (ρ x - μ x) ^ 2 + c * (ρ x - μ x)) ∂ℓ =
      κ / 2 * ∫ x, (ρ x - μ x) ^ 2 ∂ℓ := by
    rw [integral_add i5 i6, integral_const_mul, integral_const_mul, integral_sub (i cρ) (i cμ),
      mρ, mμ]
    ring
  rw [← integral_sub i3 i4, ← e]
  refine integral_mono (i5.add i6) (i3.sub i4) fun x ↦ ?_
  have h1 := h.tangent_le (pμ x) (pρ x)
  have h2 : deriv φ (μ x) = c - V x := by linarith [hc x]
  rw [h2] at h1
  nlinarith

/-- The analytic core. `T` is a cut-off potential with variance at most `D / lam`. -/
theorem excess_le_variance {φ : ℝ → ℝ} {κ ε A : ℝ} (h : IsPenalty φ κ) {ρ μ V T : M → ℝ}
    (cρ : Continuous ρ) (cμ : Continuous μ) (cV : Continuous V) (cT : Continuous T)
    (pρ : ∀ x, 0 < ρ x) (pμ : ∀ x, 0 < μ x) (mρ : ∫ x, ρ x ∂ℓ = 1) (mμ : ∫ x, μ x ∂ℓ = 1)
    {c : ℝ} (hc : ∀ x, deriv φ (μ x) + V x = c) (hε : 0 ≤ ε)
    (close : ∀ x, |T x - max (deriv φ (ρ x) + V x) (-A)| ≤ ε)
    (pt : ∀ x, φ (ρ x) - φ (μ x) - deriv φ (μ x) * (ρ x - μ x) + κ / 2 * (ρ x - μ x) ^ 2 ≤
      (max (deriv φ (ρ x) + V x) (-A) - c) * (ρ x - μ x)) :
    (∫ x, (V x * ρ x + φ (ρ x)) ∂ℓ) - ∫ x, (V x * μ x + φ (μ x)) ∂ℓ ≤
      (∫ x, (T x - ∫ y, T y ∂ℓ) ^ 2 ∂ℓ) / (2 * κ) + 2 * ε := by
  have cφ : ∀ {f : M → ℝ}, Continuous f → (∀ x, 0 < f x) → Continuous fun x ↦ φ (f x) :=
    fun cf pf ↦ h.continuousOn.comp_continuous cf fun x ↦ (pf x).le
  have cφρ := cφ cρ pρ
  have cφμ := cφ cμ pμ
  set m := ∫ y, T y ∂ℓ
  have i : ∀ {f : M → ℝ}, Continuous f → Integrable f ℓ := integrable_of_continuous
  have hκ := h.pos
  -- pointwise bound
  have key : ∀ x, V x * ρ x + φ (ρ x) - (V x * μ x + φ (μ x)) ≤
      (T x - m) ^ 2 / (2 * κ) + (m * (ρ x - μ x) + ε * (ρ x + μ x)) := by
    intro x
    have h1 := pt x
    have h2 : (max (deriv φ (ρ x) + V x) (-A) - T x) * (ρ x - μ x) ≤ ε * (ρ x + μ x) := by
      calc _ ≤ |(max (deriv φ (ρ x) + V x) (-A) - T x) * (ρ x - μ x)| := le_abs_self _
        _ = |T x - max (deriv φ (ρ x) + V x) (-A)| * |ρ x - μ x| := by
            rw [abs_mul, abs_sub_comm]
        _ ≤ ε * (ρ x + μ x) := by
            refine mul_le_mul (close x) ?_ (abs_nonneg _) hε
            rw [abs_le]
            constructor <;> linarith [pρ x, pμ x]
    have h3 : (T x - m) * (ρ x - μ x) - κ / 2 * (ρ x - μ x) ^ 2 ≤ (T x - m) ^ 2 / (2 * κ) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (T x - m - κ * (ρ x - μ x))]
    have h4 : deriv φ (μ x) = c - V x := by linarith [hc x]
    rw [h4] at h1
    nlinarith
  have i1 : Integrable (fun x ↦ (T x - m) ^ 2 / (2 * κ)) ℓ := i (by fun_prop)
  have i2 : Integrable (fun x ↦ m * (ρ x - μ x) + ε * (ρ x + μ x)) ℓ := i (by fun_prop)
  have i3 : Integrable (fun x ↦ V x * ρ x + φ (ρ x)) ℓ := i ((cV.mul cρ).add cφρ)
  have i4 : Integrable (fun x ↦ V x * μ x + φ (μ x)) ℓ := i ((cV.mul cμ).add cφμ)
  rw [← integral_sub i3 i4]
  refine (integral_mono (i3.sub i4) (i1.add i2) key).trans ?_
  have e : ∫ x, ((T x - m) ^ 2 / (2 * κ) + (m * (ρ x - μ x) + ε * (ρ x + μ x))) ∂ℓ
      = (∫ x, (T x - m) ^ 2 ∂ℓ) / (2 * κ) + (m * (1 - 1) + ε * (1 + 1)) := by
    rw [integral_add i1 i2, integral_div, integral_add (i (by fun_prop)) (i (by fun_prop)),
      integral_const_mul, integral_const_mul, integral_sub (i cρ) (i cμ),
      integral_add (i cρ) (i cμ), mρ, mμ]
  simp only [Pi.add_apply]
  rw [e]
  linarith

end Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [MeasurableSpace M]
  [BorelSpace M] {ℓ : Measure M} [IsProbabilityMeasure ℓ]

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
theorem potential_contMDiff {φ : ℝ → ℝ} {κ β : ℝ} (h : IsPenalty φ κ) {U ρ : M → ℝ}
    (hU : ContMDiff I 𝓘(ℝ, ℝ) 1 U) (hρ : ContMDiff I 𝓘(ℝ, ℝ) 1 ρ) (pρ : ∀ x, 0 < ρ x) :
    ContMDiff I 𝓘(ℝ, ℝ) 1 (potential φ β U ρ) := by
  have h1 : ContMDiff I 𝓘(ℝ, ℝ) 1 fun x ↦ deriv φ (ρ x) :=
    h.contDiffOn_deriv.contMDiffOn.comp_contMDiff hρ pρ
  exact h1.add ((contDiff_const.mul contDiff_id).contMDiff.comp hU)

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- The chain rule for a function of a real-valued function. -/
theorem mvfderiv_real_comp {g : ℝ → ℝ} {g' : ℝ} {f : M → ℝ} {x : M}
    (hg : HasDerivAt g g' (f x)) (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x) :
    mvfderiv I (fun y ↦ g (f y)) x = g' • mvfderiv I f x := by
  have h1 := (hg.hasFDerivAt.hasMFDerivAt.comp x hf.hasMFDerivAt).mfderiv
  ext v
  have h2 : (mfderiv I 𝓘(ℝ, ℝ) (g ∘ f) x v : ℝ) =
      (ContinuousLinearMap.toSpanSingleton ℝ g') (mfderiv I 𝓘(ℝ, ℝ) f x v : ℝ) :=
    congrArg (fun L ↦ L v) h1
  have h3 : mvfderiv I (fun y ↦ g (f y)) x v = (mfderiv I 𝓘(ℝ, ℝ) (g ∘ f) x v : ℝ) := rfl
  have h4 : mvfderiv I f x v = (mfderiv I 𝓘(ℝ, ℝ) f x v : ℝ) := rfl
  have h5 : ∀ t : ℝ, (ContinuousLinearMap.toSpanSingleton ℝ g') t = g' • t := fun t ↦ by
    simp [mul_comm]
  rw [h3, h2, smul_apply, h4]
  exact h5 _

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
theorem enorm_zero_form {x : M} : ‖(0 : TangentSpace I x →L[ℝ] ℝ)‖ₑ = 0 := by
  have h : ‖(0 : TangentSpace I x →L[ℝ] ℝ)‖ₑ ≤ ‖(0 : ℝ)‖ₑ := by
    rw [enorm_le_iff_norm_le, ContinuousLinearMap.opNorm_zero]
    exact norm_nonneg _
  simpa using h

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
theorem enorm_smul_le_self {x : M} {t : ℝ} (ht : |t| ≤ 1) (L : TangentSpace I x →L[ℝ] ℝ) :
    ‖t • L‖ₑ ≤ ‖L‖ₑ := by
  rw [enorm_le_iff_norm_le]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
  calc ‖(t • L) v‖ = |t| * ‖L v‖ := by
        rw [smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    _ ≤ 1 * ‖L v‖ := by gcongr
    _ ≤ ‖L‖ * ‖v‖ := by rw [one_mul]; exact L.le_opNorm v

/-- **The inequality for a general penalty.** Let `V = β U` have oscillation at most `B`, let
`φ'(a) = -B` and `φ'(δ) = -B - cut φ κ a`. Then there is an equilibrium `μ`, it minimizes the cost, and
`2 κ lam δ (cost ρ - cost μ)` is at most the dissipation of `ρ`. -/
theorem general_inequality {φ : ℝ → ℝ} {κ : ℝ} (h : IsPenalty φ κ) {U : M → ℝ}
    (hU : ContMDiff I 𝓘(ℝ, ℝ) 1 U) {β B lam a δ : ℝ} (hB : ∀ x y, β * U x - β * U y ≤ B)
    (hlam : 0 ≤ lam) (hP : Poincare I ℓ lam) (ha : 0 < a) (haB : deriv φ a = -B) (hδ : 0 < δ)
    (hδB : deriv φ δ = -B - IsPenalty.cut φ κ a) :
    ∃ μ : M → ℝ, IsDensity I ℓ μ ∧ (∃ c, ∀ x, potential φ β U μ x = c) ∧
      ∀ ρ : M → ℝ, IsDensity I ℓ ρ → cost ℓ φ β U μ ≤ cost ℓ φ β U ρ ∧
        ENNReal.ofReal (2 * κ * lam * δ * (cost ℓ φ β U ρ - cost ℓ φ β U μ)) ≤
          dissipation I ℓ φ β U ρ := by
  have hκ := h.pos
  have : Nonempty M := nonempty_of_isProbabilityMeasure ℓ
  have cU : Continuous fun x ↦ β * U x := continuous_const.mul hU.continuous
  obtain ⟨x₀, hx₀⟩ := cU.exists_forall_le_of_hasCompactSupport (.of_compactSpace _)
  set b := β * U x₀ with hb
  have hVB : ∀ x, β * U x ≤ b + B := fun x ↦ by linarith [hB x x₀]
  have hB0 : 0 ≤ B := by simpa using hB x₀ x₀
  obtain ⟨ψ, dψ, pψ, rinv, smono, hLip, linv⟩ := h.exists_inverse
  obtain ⟨c, hbc, hcB, mμ⟩ := exists_level (ℓ := ℓ) h smono.monotone hLip linv cU hx₀ hVB
  have sU : ContMDiff I 𝓘(ℝ, ℝ) 1 fun x ↦ c - β * U x :=
    (contDiff_const.sub (contDiff_const.mul contDiff_id)).contMDiff.comp hU
  have dμ : IsDensity I ℓ fun x ↦ ψ (c - β * U x) := ⟨dψ.contMDiff.comp sU, fun x ↦ pψ _, mμ⟩
  have hc : ∀ x, deriv φ (ψ (c - β * U x)) + β * U x = c := fun x ↦ by rw [rinv]; ring
  refine ⟨_, dμ, ⟨c, hc⟩, fun ρ dρ ↦ ⟨?_, ?_⟩⟩
  · have := sq_le_excess h dρ.contMDiff.continuous dμ.contMDiff.continuous cU dρ.pos dμ.pos dρ.mass
      dμ.mass hc
    have h0 : 0 ≤ κ / 2 * ∫ x, (ρ x - ψ (c - β * U x)) ^ 2 ∂ℓ :=
      mul_nonneg (by positivity) (integral_nonneg fun x ↦ sq_nonneg _)
    unfold cost
    linarith
  set μ : M → ℝ := fun x ↦ ψ (c - β * U x)
  set A := IsPenalty.cut φ κ a
  have hA : 0 ≤ A := h.cut_nonneg ha (by linarith)
  have spot := potential_contMDiff (β := β) h hU dρ.contMDiff dρ.pos
  -- the cut-off potential for every `ε > 0`
  have main : ∀ ε : ℝ, 0 < ε →
      ENNReal.ofReal (2 * κ * lam * δ * (cost ℓ φ β U ρ - cost ℓ φ β U μ)) ≤
        dissipation I ℓ φ β U ρ + ENNReal.ofReal (4 * κ * lam * δ * ε) := by
    intro ε hε
    set T : M → ℝ := fun x ↦ soft A ε (potential φ β U ρ x - b) with hT
    have sT : ContMDiff I 𝓘(ℝ, ℝ) 1 T :=
      ((soft_contDiff A hε).comp (contDiff_id.sub contDiff_const)).contMDiff.comp spot
    have var := excess_le_variance (ℓ := ℓ) (A := A) (T := T) (V := fun x ↦ β * U x - b)
      (c := c - b) h dρ.contMDiff.continuous dμ.contMDiff.continuous (cU.sub continuous_const)
      sT.continuous dρ.pos dμ.pos dρ.mass dμ.mass (fun x ↦ by linarith [hc x]) hε.le
      (fun x ↦ by
        have := soft_close A hε (potential φ β U ρ x - b)
        simpa [hT, potential, add_sub_assoc] using this)
      (fun x ↦ h.pointwise (by linarith [hx₀ x]) (by linarith [hVB x]) ha haB (by linarith)
        (dμ.pos x) (by linarith [hc x]) (dρ.pos x) hA)
    have shift : ∀ f : M → ℝ, IsDensity I ℓ f →
        ∫ x, ((β * U x - b) * f x + φ (f x)) ∂ℓ = cost ℓ φ β U f - b := by
      intro f df
      have cf := df.contMDiff.continuous
      have cφ : Continuous fun x ↦ φ (f x) :=
        h.continuousOn.comp_continuous cf fun x ↦ (df.pos x).le
      have e : ∀ x, (β * U x - b) * f x + φ (f x) = β * U x * f x + φ (f x) - b * f x :=
        fun x ↦ by ring
      simp_rw [e]
      have i1 : Integrable (fun x ↦ β * U x * f x + φ (f x)) ℓ :=
        integrable_of_continuous ((cU.mul cf).add cφ)
      have i2 : Integrable (fun x ↦ b * f x) ℓ := integrable_of_continuous (by fun_prop)
      rw [integral_sub i1 i2, integral_const_mul, df.mass, mul_one]
      rfl
    rw [shift ρ dρ, shift μ dμ] at var
    -- the gradient of the cut-off potential
    have grad : ∀ x, ENNReal.ofReal δ * ‖mvfderiv I T x‖ₑ ^ 2 ≤
        ENNReal.ofReal (ρ x) * ‖mvfderiv I (potential φ β U ρ) x‖ₑ ^ 2 := by
      intro x
      have hd : HasDerivAt (fun s ↦ soft A ε (s - b))
          (deriv (soft A ε) (potential φ β U ρ x - b)) (potential φ β U ρ x) := by
        have h1 := (soft_hasDerivAt A hε (potential φ β U ρ x - b)).differentiableAt.hasDerivAt
        have h2 := h1.comp (potential φ β U ρ x) ((hasDerivAt_id (potential φ β U ρ x)).sub_const b)
        rw [mul_one] at h2
        exact h2
      rw [hT, mvfderiv_real_comp hd (spot.mdifferentiableAt one_ne_zero)]
      obtain ⟨t0, t1⟩ := soft_deriv_mem A hε (potential φ β U ρ x - b)
      rcases le_or_gt (potential φ β U ρ x - b) (-A) with hlow | hhigh
      · rw [soft_deriv_eq_zero hε hlow, zero_smul, enorm_zero_form]
        simp
      · have hδρ : δ ≤ ρ x := by
          refine h.le_of_deriv_le hδ (dρ.pos x) ?_
          have : potential φ β U ρ x = deriv φ (ρ x) + β * U x := rfl
          linarith [hVB x]
        refine mul_le_mul' (ENNReal.ofReal_le_ofReal hδρ) ?_
        gcongr
        exact enorm_smul_le_self (by rw [abs_of_nonneg t0]; exact t1) _
    have poin := hP T sT
    have step : ENNReal.ofReal (δ * (lam * ∫ x, (T x - ∫ y, T y ∂ℓ) ^ 2 ∂ℓ)) ≤
        dissipation I ℓ φ β U ρ := by
      rw [ENNReal.ofReal_mul hδ.le]
      calc _ ≤ ENNReal.ofReal δ * ∫⁻ x, ‖mvfderiv I T x‖ₑ ^ 2 ∂ℓ := by gcongr
        _ ≤ ∫⁻ x, ENNReal.ofReal δ * ‖mvfderiv I T x‖ₑ ^ 2 ∂ℓ :=
            lintegral_const_mul_le _ _
        _ ≤ _ := lintegral_mono grad
    have real : 2 * κ * lam * δ * (cost ℓ φ β U ρ - cost ℓ φ β U μ) ≤
        δ * (lam * ∫ x, (T x - ∫ y, T y ∂ℓ) ^ 2 ∂ℓ) + 4 * κ * lam * δ * ε := by
      set S := ∫ x, (T x - ∫ y, T y ∂ℓ) ^ 2 ∂ℓ
      calc _ = 2 * κ * lam * δ * (cost ℓ φ β U ρ - b - (cost ℓ φ β U μ - b)) := by ring
        _ ≤ 2 * κ * lam * δ * (S / (2 * κ) + 2 * ε) :=
            mul_le_mul_of_nonneg_left var (by positivity)
        _ = _ := by field_simp; ring
    calc _ ≤ ENNReal.ofReal (δ * (lam * ∫ x, (T x - ∫ y, T y ∂ℓ) ^ 2 ∂ℓ) + 4 * κ * lam * δ * ε) :=
          ENNReal.ofReal_le_ofReal real
      _ ≤ _ := ENNReal.ofReal_add_le.trans (by gcongr)
  have lim : Tendsto (fun ε : ℝ ↦ dissipation I ℓ φ β U ρ + ENNReal.ofReal (4 * κ * lam * δ * ε))
      (𝓝[>] 0) (𝓝 (dissipation I ℓ φ β U ρ + ENNReal.ofReal (4 * κ * lam * δ * 0))) := by
    refine tendsto_const_nhds.add (ENNReal.tendsto_ofReal ?_)
    exact (tendsto_id.mono_left nhdsWithin_le_nhds).const_mul _
  rw [mul_zero, ENNReal.ofReal_zero, add_zero] at lim
  exact ge_of_tendsto lim (by filter_upwards [self_mem_nhdsWithin] with ε hε using main ε hε)

end

end SwarmAnnealing
