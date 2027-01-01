module

public import SwarmAnnealing.Flow

/-!
# Polynomial cooling

For `β(t) = k (1 + t) ^ α` with `k > 0` and `0 < α ≤ 1 - m` the mean cost of every regular solution
converges to the minimum of the landscape.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Bundle Manifold
open scoped ENNReal ContDiff

namespace SwarmAnnealing

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] {ℓ : Measure M} [IsProbabilityMeasure ℓ]
  [ℓ.IsOpenPosMeasure]

/-- There are densities whose mean cost is at most a little larger than the value at `x₀`. -/
theorem exists_concentrated {U : M → ℝ} (cU : Continuous U) (x₀ : M)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ : M → ℝ, IsDensity I ℓ ρ ∧ ∫ x, U x * ρ x ∂ℓ ≤ U x₀ + ε := by
  have i : ∀ {g : M → ℝ}, Continuous g → Integrable g ℓ := integrable_of_continuous
  have hopen : IsOpen {x | U x < U x₀ + ε / 2} := isOpen_lt cU continuous_const
  obtain ⟨f, f0, f1, fI⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := (⊤ : ℕ∞)) I
    hopen.isClosed_compl (isClosed_singleton (x := x₀)) (by
      rw [Set.disjoint_singleton_right]
      simpa using by linarith)
  rw [nhdsSet_singleton] at f1
  have sf : ContMDiff I 𝓘(ℝ, ℝ) 1 f := f.contMDiff.of_le (by exact_mod_cast le_top)
  have cf := sf.continuous
  have Z : 0 < ∫ x, f x ∂ℓ := by
    refine (integral_pos_iff_support_of_nonneg (fun x ↦ (fI x).1) (i cf)).2 ?_
    have : x₀ ∈ Function.support f := by
      rw [Function.mem_support, f1.self_of_nhds]
      exact one_ne_zero
    exact cf.isOpen_support.measure_pos ℓ ⟨x₀, this⟩
  set z := ∫ x, f x ∂ℓ with hz
  obtain ⟨K, hK⟩ := isCompact_univ.exists_bound_of_continuousOn
    (cU.sub continuous_const : Continuous fun x ↦ U x - U x₀).continuousOn
  have hK' : ∀ x, U x - U x₀ ≤ K := fun x ↦ (le_abs_self _).trans (hK x (mem_univ x))
  have hK0 : 0 ≤ K := by simpa using hK' x₀
  set σ := ε / 2 * z / (K + 1) with hσ
  have σpos : 0 < σ := by positivity
  have mass : ∫ x, (f x + σ) ∂ℓ = z + σ := by
    rw [integral_add (i cf) (integrable_const _)]
    simp [hz]
  have total : 0 < z + σ := by positivity
  refine ⟨fun x ↦ (f x + σ) / (z + σ), ⟨?_, fun x ↦ ?_, ?_⟩, ?_⟩
  · exact ((contDiff_id.add contDiff_const).div_const (z + σ)).contMDiff.comp sf
  · have := (fI x).1
    positivity
  · rw [integral_div, mass, div_self total.ne']
  · have e : ∀ x, U x * ((f x + σ) / (z + σ)) =
        ((U x - U x₀) * (f x + σ) + U x₀ * (f x + σ)) / (z + σ) := fun x ↦ by ring
    have i1 : Integrable (fun x ↦ (U x - U x₀) * (f x + σ)) ℓ := i (by fun_prop)
    have i2 : Integrable (fun x ↦ U x₀ * (f x + σ)) ℓ := i (by fun_prop)
    simp_rw [e]
    rw [integral_div, integral_add i1 i2, integral_const_mul, mass, div_le_iff₀ total]
    have bound : ∫ x, (U x - U x₀) * (f x + σ) ∂ℓ ≤ ε / 2 * z + K * σ := by
      have pt : ∀ x, (U x - U x₀) * (f x + σ) ≤ ε / 2 * f x + K * σ := by
        intro x
        have h1 : (U x - U x₀) * f x ≤ ε / 2 * f x := by
          by_cases hx : U x < U x₀ + ε / 2
          · exact mul_le_mul_of_nonneg_right (by linarith) (fI x).1
          · rw [f0.self_of_nhdsSet x hx]
            simp
        have h2 := mul_le_mul_of_nonneg_right (hK' x) σpos.le
        linarith
      calc _ ≤ ∫ x, (ε / 2 * f x + K * σ) ∂ℓ := integral_mono i1 (i (by fun_prop)) pt
        _ = _ := by
          rw [integral_add (i (by fun_prop)) (integrable_const _), integral_const_mul]
          simp [hz]
    have hKσ : K * σ ≤ ε / 2 * z := by
      have : σ * (K + 1) = ε / 2 * z := div_mul_cancel₀ _ (by positivity)
      nlinarith
    nlinarith [mul_pos hε σpos]

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- **Polynomial cooling.** Let `lam > 0` satisfy the Poincaré inequality, and let `ρ` be a regular
solution of the swarm gradient flow for the power penalty and `β(t) = k (1 + t) ^ α` with `k > 0` and
`0 < α ≤ 1 - m`. Then the mean cost `∫ U ρ(t) dℓ` converges to the minimum of `U`. -/
theorem polynomial_cooling {m : ℝ} (hm : 0 < m) (hm1 : m < 1) {U : M → ℝ}
    (hU : ContMDiff I 𝓘(ℝ, ℝ) 1 U) {lam : ℝ} (hlam : 0 < lam) (hP : Poincare I ℓ lam) {k α : ℝ}
    (hk : 0 < k) (hα : 0 < α) (hαm : α ≤ 1 - m) {ρ : ℝ → M → ℝ}
    (flow : IsSwarmFlow I ℓ (powerPenalty m) (fun t ↦ k * (1 + t) ^ α) U ρ) {x₀ : M}
    (hx₀ : ∀ x, U x₀ ≤ U x) :
    Tendsto (fun t ↦ ∫ x, U x * ρ t x ∂ℓ) atTop (𝓝 (U x₀)) := by
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by norm_num)
  have h := isPenalty_power hm hm1
  have h1m : 0 < 1 - m := by linarith
  have cU := hU.continuous
  have i : ∀ {g : M → ℝ}, Continuous g → Integrable g ℓ := integrable_of_continuous
  set φ := powerPenalty m with hφ
  set β : ℝ → ℝ := fun t ↦ k * (1 + t) ^ α with hβdef
  have βpos : ∀ t, 0 < t → 0 < β t := fun t ht ↦ by
    have : 0 < 1 + t := by linarith
    positivity
  -- the derivative of the schedule
  set β' : ℝ → ℝ := fun t ↦ k * (α * (1 + t) ^ (α - 1)) with hβ'def
  have dβ : ∀ t, 0 < t → HasDerivAt β (β' t) t := fun t ht ↦ by
    have h1 := ((hasDerivAt_id t).const_add 1).rpow_const (p := α) (Or.inl (by simp; linarith))
    have h2 := h1.const_mul k
    refine h2.congr_deriv ?_
    simp [hβ'def]
  have β'nonneg : ∀ t, 0 < t → 0 ≤ β' t := fun t ht ↦ by
    have : 0 < 1 + t := by linarith
    positivity
  have cβ' : ContinuousOn β' (Ioi 0) := by
    refine continuousOn_const.mul (continuousOn_const.mul ?_)
    exact ContinuousOn.rpow_const (by fun_prop) fun t ht ↦ Or.inl (by
      have := mem_Ioi.1 ht
      linarith)
  -- the oscillation of the landscape
  obtain ⟨K, hK⟩ := isCompact_univ.exists_bound_of_continuousOn
    (cU.sub continuous_const : Continuous fun x ↦ U x - U x₀).continuousOn
  have hK' : ∀ x, U x - U x₀ ≤ K := fun x ↦ (le_abs_self _).trans (hK x (mem_univ x))
  have hK0 : 0 ≤ K := by simpa using hK' x₀
  -- the lower bound `c₀ / (1 + t)` for the constant in the inequality
  set p := 1 / (1 - m) with hp
  have hp0 : 0 < p := by positivity
  set c₀ := 2 * lam * (m / (2 * (1 + k * K))) ^ p with hc₀
  have c₀pos : 0 < c₀ := by positivity
  have rate : ∀ t, 0 < t → c₀ / (1 + t) ≤ 2 * lam * (m / (2 * (1 + β t * K))) ^ p := by
    intro t ht
    have h1 : (1 : ℝ) ≤ 1 + t := by linarith
    have hq : 1 ≤ (1 + t) ^ α := Real.one_le_rpow h1 hα.le
    have h2 : m / (2 * (1 + k * K)) * ((1 + t) ^ α)⁻¹ ≤ m / (2 * (1 + β t * K)) := by
      rw [← div_eq_mul_inv, div_div]
      have : 0 ≤ β t * K := mul_nonneg (βpos t ht).le hK0
      refine div_le_div_of_nonneg_left hm.le (by positivity) ?_
      have e : β t * K = k * K * (1 + t) ^ α := by simp only [hβdef]; ring
      rw [e]
      nlinarith
    have h3 : (1 + t)⁻¹ ≤ (((1 + t) ^ α)⁻¹) ^ p := by
      rw [Real.inv_rpow (by positivity), ← Real.rpow_mul (by linarith)]
      refine inv_anti₀ (by positivity) ?_
      calc (1 + t) ^ (α * p) ≤ (1 + t) ^ (1 : ℝ) := by
            refine Real.rpow_le_rpow_of_exponent_le h1 ?_
            rw [hp, mul_one_div, div_le_one h1m]
            exact hαm
        _ = 1 + t := Real.rpow_one _
    calc c₀ / (1 + t) = 2 * lam * ((m / (2 * (1 + k * K))) ^ p * (1 + t)⁻¹) := by
          rw [hc₀, div_eq_mul_inv]; ring
      _ ≤ 2 * lam * ((m / (2 * (1 + k * K))) ^ p * (((1 + t) ^ α)⁻¹) ^ p) := by gcongr
      _ = 2 * lam * (m / (2 * (1 + k * K)) * ((1 + t) ^ α)⁻¹) ^ p := by
          rw [Real.mul_rpow (by positivity) (by positivity)]
      _ ≤ _ := by gcongr
  -- the normalized cost
  set F : ℝ → ℝ := fun t ↦ cost ℓ φ (β t) U (ρ t) / β t with hF
  have split : ∀ {b : ℝ} {g : M → ℝ}, IsDensity I ℓ g →
      cost ℓ φ b U g = b * (∫ x, U x * g x ∂ℓ) + ∫ x, φ (g x) ∂ℓ := by
    intro b g dg
    have c1 := dg.contMDiff.continuous
    have c2 : Continuous fun x ↦ φ (g x) :=
      h.continuousOn.comp_continuous c1 fun x ↦ (dg.pos x).le
    have e : ∀ x, b * U x * g x = b * (U x * g x) := fun x ↦ by ring
    unfold cost
    simp_rw [e]
    rw [integral_add (i (by fun_prop)) (i c2), integral_const_mul]
  have pen : ∀ {g : M → ℝ}, IsDensity I ℓ g → 0 ≤ ∫ x, φ (g x) ∂ℓ := fun dg ↦
    integral_nonneg fun x ↦ h.nonneg (dg.pos x)
  have mean_le : ∀ t, 0 < t → ∫ x, U x * ρ t x ∂ℓ ≤ F t := by
    intro t ht
    simp only [hF]
    rw [le_div_iff₀ (βpos t ht), split (flow.density t ht)]
    linarith [pen (flow.density t ht)]
  have mean_ge : ∀ t, 0 < t → U x₀ ≤ ∫ x, U x * ρ t x ∂ℓ := by
    intro t ht
    have d := flow.density t ht
    have c1 := d.contMDiff.continuous
    calc U x₀ = ∫ x, U x₀ * ρ t x ∂ℓ := by rw [integral_const_mul, d.mass, mul_one]
      _ ≤ _ := integral_mono (i (continuous_const.mul c1)) (i (cU.mul c1)) fun x ↦
          mul_le_mul_of_nonneg_right (hx₀ x) (d.pos x).le
  -- the differential inequality, compared with an arbitrary density `g`
  have diff : ∀ t, 0 < t → ∃ F' : ℝ, HasDerivAt F F' t ∧ ∀ g : M → ℝ, IsDensity I ℓ g →
      F' ≤ -(c₀ / (1 + t)) * (F t - (∫ x, U x * g x ∂ℓ) - (∫ x, φ (g x) ∂ℓ) / β t) := by
    intro t ht
    have d := flow.density t ht
    have b0 := βpos t ht
    have hd := (flow.hasDerivAt_cost h hU dβ cβ' ht).div (dβ t ht) b0.ne'
    refine ⟨_, hd, fun g dg ↦ ?_⟩
    set J := ∫ x, ρ t x * ‖mvfderiv I (potential φ (β t) U (ρ t)) x‖ ^ 2 ∂ℓ with hJ
    have J0 : 0 ≤ J := integral_nonneg fun x ↦ mul_nonneg (d.pos x).le (sq_nonneg _)
    obtain ⟨μ, dμ, -, hμ⟩ := power_inequality (I := I) (ℓ := ℓ) (β := β t) (B := β t * K) hm hm1 hU
      (fun x y ↦ by
        have : U x - U y ≤ K := by linarith [hK' x, hx₀ y]
        calc β t * U x - β t * U y = β t * (U x - U y) := by ring
          _ ≤ _ := by gcongr) hlam.le hP
    have h1 := (hμ _ d).2
    have h2 := (hμ _ d).1
    have h3 := (hμ _ dg).1
    rw [dissipation_eq h hU d, ENNReal.ofReal_le_ofReal_iff J0] at h1
    have h4 : c₀ / (1 + t) * (cost ℓ φ (β t) U (ρ t) - cost ℓ φ (β t) U μ) ≤ J :=
      (mul_le_mul_of_nonneg_right (rate t ht) (sub_nonneg.2 h2)).trans h1
    have h5 : c₀ / (1 + t) * (cost ℓ φ (β t) U (ρ t) - cost ℓ φ (β t) U g) ≤ J := by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ ?_) h4
      · linarith
      · have : 0 < 1 + t := by linarith
        positivity
    have e1 : (β' t * (∫ x, U x * ρ t x ∂ℓ) - J) * β t - cost ℓ φ (β t) U (ρ t) * β' t =
        -(J * β t) - β' t * ∫ x, φ (ρ t x) ∂ℓ := by
      rw [split d]
      ring
    have e2 : F t - (∫ x, U x * g x ∂ℓ) - (∫ x, φ (g x) ∂ℓ) / β t =
        (cost ℓ φ (β t) U (ρ t) - cost ℓ φ (β t) U g) / β t := by
      simp only [hF]
      rw [split dg]
      field_simp
      ring
    rw [e1, e2, div_le_iff₀ (by positivity)]
    have h6 := mul_nonneg (β'nonneg t ht) (pen d)
    have e3 : -(c₀ / (1 + t)) * ((cost ℓ φ (β t) U (ρ t) - cost ℓ φ (β t) U g) / β t) * β t ^ 2 =
        -(c₀ / (1 + t) * (cost ℓ φ (β t) U (ρ t) - cost ℓ φ (β t) U g)) * β t := by
      field_simp
    rw [e3]
    nlinarith
  -- the conclusion
  have βtop : Tendsto β atTop atTop :=
    ((tendsto_rpow_atTop hα).comp (tendsto_atTop_add_const_left _ 1 tendsto_id)).const_mul_atTop hk
  have upper : ∀ ε, 0 < ε → ∀ᶠ t in atTop, ∫ x, U x * ρ t x ∂ℓ < U x₀ + ε := by
    intro ε hε
    obtain ⟨g, dg, hg⟩ := exists_concentrated (I := I) (ℓ := ℓ) cU x₀ (show 0 < ε / 4 by linarith)
    have small : ∀ᶠ t in atTop, (∫ x, φ (g x) ∂ℓ) / β t < ε / 4 :=
      (tendsto_const_nhds.div_atTop βtop).eventually_lt_const (by linarith)
    obtain ⟨T, hT⟩ := eventually_atTop.1 (small.and (eventually_gt_atTop 0))
    have hT0 : 0 < T := (hT T le_rfl).2
    set L := U x₀ + ε / 2 with hL
    -- `(1 + t) ^ c₀ (F t - L)` does not increase
    set G : ℝ → ℝ := fun t ↦ (1 + t) ^ c₀ * (F t - L) with hG
    have mono : AntitoneOn G (Ici T) := by
      have pos : ∀ t ∈ Ici T, 0 < t := fun t ht ↦ hT0.trans_le ht
      have dG : ∀ t ∈ Ici T, ∃ G', HasDerivAt G G' t ∧ G' ≤ 0 := by
        intro t ht
        have t0 := pos t ht
        have t1 : 0 < 1 + t := by linarith
        obtain ⟨F', hF', hle⟩ := diff t t0
        have q1 : HasDerivAt (fun s : ℝ ↦ (1 + s) ^ c₀) (c₀ * (1 + t) ^ (c₀ - 1)) t := by
          have h1 := ((hasDerivAt_id t).const_add 1).rpow_const (p := c₀) (Or.inl (by
            simp; linarith))
          refine h1.congr_deriv ?_
          simp
        refine ⟨_, q1.mul (hF'.sub_const L), ?_⟩
        have q2 := hle g dg
        have q3 : F t - L ≤ F t - (∫ x, U x * g x ∂ℓ) - (∫ x, φ (g x) ∂ℓ) / β t := by
          have := (hT t ht).1
          linarith
        have q4 : F' ≤ -(c₀ / (1 + t)) * (F t - L) := by
          refine q2.trans ?_
          have := mul_le_mul_of_nonneg_left q3 (show 0 ≤ c₀ / (1 + t) by positivity)
          linarith
        have q5 : (1 + t) ^ (c₀ - 1) = (1 + t) ^ c₀ / (1 + t) := by
          rw [Real.rpow_sub_one t1.ne']
        have q6 : 0 < (1 + t) ^ c₀ := by positivity
        rw [q5]
        calc _ ≤ c₀ * ((1 + t) ^ c₀ / (1 + t)) * (F t - L) +
              (1 + t) ^ c₀ * (-(c₀ / (1 + t)) * (F t - L)) := by gcongr
          _ = 0 := by ring
      refine antitoneOn_of_deriv_nonpos (convex_Ici T) (fun t ht ↦ ?_) (fun t ht ↦ ?_) fun t ht ↦ ?_
      · obtain ⟨_, h1, -⟩ := dG t ht
        exact h1.continuousAt.continuousWithinAt
      · obtain ⟨_, h1, -⟩ := dG t (interior_subset ht)
        exact h1.differentiableAt.differentiableWithinAt
      · obtain ⟨_, h1, h2⟩ := dG t (interior_subset ht)
        rw [h1.deriv]
        exact h2
    have top : Tendsto (fun t : ℝ ↦ (1 + t) ^ c₀) atTop atTop :=
      (tendsto_rpow_atTop c₀pos).comp (tendsto_atTop_add_const_left _ 1 tendsto_id)
    have fin : ∀ᶠ t in atTop, |G T| / (1 + t) ^ c₀ < ε / 2 :=
      (tendsto_const_nhds.div_atTop top).eventually_lt_const (by linarith)
    filter_upwards [fin, eventually_ge_atTop T] with t h1 h2
    have t0 : 0 < t := hT0.trans_le h2
    have q6 : 0 < (1 + t) ^ c₀ := by
      have : 0 < 1 + t := by linarith
      positivity
    have h3 : (1 + t) ^ c₀ * (F t - L) ≤ |G T| :=
      (mono self_mem_Ici h2 h2).trans (le_abs_self _)
    have h4 : F t - L ≤ |G T| / (1 + t) ^ c₀ := by
      rw [le_div_iff₀ q6]
      linarith
    have := mean_le t t0
    linarith
  refine tendsto_order.2 ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [eventually_gt_atTop 0] with t ht using hb.trans_le (mean_ge t ht)
  · have := upper (b - U x₀) (by linarith)
    filter_upwards [this] with t ht
    linarith

end

end SwarmAnnealing
