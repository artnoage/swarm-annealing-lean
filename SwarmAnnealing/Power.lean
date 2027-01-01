module

public import SwarmAnnealing.Inequality
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# The power penalty

The penalty of Bolte, Miclo and Villeneuve: a power `m ∈ (0, 1)` below density one and a quadratic
above it. The constant in the inequality is a power of the oscillation of the landscape.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Bundle Manifold
open scoped ENNReal ContDiff

namespace SwarmAnnealing

noncomputable section

/-- Joining two functions at the point one. -/
theorem hasDerivAt_piecewise {f g f' g' : ℝ → ℝ} (hf : ∀ r, 0 < r → HasDerivAt f (f' r) r)
    (hg : ∀ r, HasDerivAt g (g' r) r) (h : f 1 = g 1) (h' : f' 1 = g' 1) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun s ↦ if s ≤ 1 then f s else g s) (if r ≤ 1 then f' r else g' r) r := by
  rcases lt_trichotomy r 1 with h1 | rfl | h1
  · rw [ite_eq_left h1.le]
    refine (hf r hr).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h1] with s hs using ite_eq_left (mem_Iio.1 hs).le
  · rw [ite_eq_left le_rfl]
    exact hasDerivAt_join (hf 1 hr) (h' ▸ hg 1) h
  · rw [ite_eq_right (not_le.2 h1)]
    refine (hg r).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h1] with s hs using ite_eq_right (not_le.2 (mem_Ioi.1 hs))

variable {m : ℝ}

theorem powerPenalty_hasDerivAt (hm : 0 < m) (hm1 : m < 1) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (powerPenalty m) (if r ≤ 1 then (r ^ (m - 1) - 1) / (m - 1) else r - 1) r := by
  have hne : m - 1 ≠ 0 := by linarith
  refine hasDerivAt_piecewise (f := fun r ↦ (r ^ m - 1 - m * (r - 1)) / (m * (m - 1)))
    (g := fun r ↦ (r - 1) ^ 2 / 2) (f' := fun r ↦ (r ^ (m - 1) - 1) / (m - 1))
    (g' := fun r ↦ r - 1) (fun s hs ↦ ?_) (fun s ↦ ?_) (by simp) (by simp) hr
  · have h1 := (((Real.hasDerivAt_rpow_const (p := m) (Or.inl hs.ne')).sub_const 1).sub
      (((hasDerivAt_id s).sub_const 1).const_mul m)).div_const (m * (m - 1))
    convert! h1 using 1
    field_simp
  · have h1 := (((hasDerivAt_id s).sub_const 1).pow 2).div_const 2
    convert! h1 using 1
    simp

theorem deriv_powerPenalty (hm : 0 < m) (hm1 : m < 1) {r : ℝ} (hr : 0 < r) :
    deriv (powerPenalty m) r = if r ≤ 1 then (r ^ (m - 1) - 1) / (m - 1) else r - 1 :=
  (powerPenalty_hasDerivAt hm hm1 hr).deriv

theorem deriv_powerPenalty_hasDerivAt (hm : 0 < m) (hm1 : m < 1) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (deriv (powerPenalty m)) ((min r 1) ^ (m - 2)) r := by
  have hne : m - 1 ≠ 0 := by linarith
  have h1 : HasDerivAt (fun s ↦ if s ≤ 1 then (s ^ (m - 1) - 1) / (m - 1) else s - 1)
      (if r ≤ 1 then r ^ (m - 2) else 1) r := by
    refine hasDerivAt_piecewise (f := fun r ↦ (r ^ (m - 1) - 1) / (m - 1)) (g := fun r ↦ r - 1)
      (f' := fun r ↦ r ^ (m - 2)) (g' := fun _ ↦ 1) (fun s hs ↦ ?_)
      (fun s ↦ (hasDerivAt_id s).sub_const 1) (by simp) (by simp) hr
    have h2 := ((Real.hasDerivAt_rpow_const (p := m - 1) (Or.inl hs.ne')).sub_const 1).div_const
      (m - 1)
    convert! h2 using 1
    rw [show m - 1 - 1 = m - 2 by ring]
    field_simp
  have e : (if r ≤ 1 then r ^ (m - 2) else 1) = (min r 1) ^ (m - 2) := by
    split_ifs with h
    · rw [min_eq_left h]
    · rw [min_eq_right (not_le.1 h).le, Real.one_rpow]
  rw [← e]
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hr] with s hs using deriv_powerPenalty hm hm1 hs

/-- The power penalty belongs to the class of penalties, with `κ = 1`. -/
theorem isPenalty_power (hm : 0 < m) (hm1 : m < 1) : IsPenalty (powerPenalty m) 1 where
  continuousOn := by
    intro x hx
    rcases (mem_Ici.1 hx).eq_or_lt with rfl | hx
    · refine ContinuousAt.continuousWithinAt ?_
      have h1 : ContinuousAt (fun r : ℝ ↦ (r ^ m - 1 - m * (r - 1)) / (m * (m - 1))) 0 := by
        have := Real.continuousAt_rpow_const 0 m (Or.inr hm.le)
        fun_prop
      refine h1.congr ?_
      filter_upwards [Iio_mem_nhds one_pos] with s hs using (ite_eq_left (mem_Iio.1 hs).le).symm
    · exact (powerPenalty_hasDerivAt hm hm1 hx).continuousAt.continuousWithinAt
  contDiffOn := by
    rw [show (2 : ℕ∞ω) = 1 + 1 by norm_num, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨fun x hx ↦ (powerPenalty_hasDerivAt hm hm1 hx).differentiableAt.differentiableWithinAt,
      by simp, ?_⟩
    rw [show (1 : ℕ∞ω) = 0 + 1 by norm_num, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨fun x hx ↦
      (deriv_powerPenalty_hasDerivAt hm hm1 hx).differentiableAt.differentiableWithinAt,
      by simp, ?_⟩
    rw [contDiffOn_zero]
    have h1 : ContinuousOn (fun r : ℝ ↦ (min r 1) ^ (m - 2)) (Ioi 0) :=
      ContinuousOn.rpow_const (by fun_prop) fun x hx ↦ Or.inl (lt_min hx one_pos).ne'
    exact h1.congr fun x hx ↦ (deriv_powerPenalty_hasDerivAt hm hm1 hx).deriv
  value_one := by simp [powerPenalty]
  deriv_one := by rw [deriv_powerPenalty hm hm1 one_pos]; simp
  pos := one_pos
  convex r hr := by
    rw [(deriv_powerPenalty_hasDerivAt hm hm1 hr).deriv]
    exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos (lt_min hr one_pos) (min_le_right _ _)
      (by linarith)
  steep := by
    have h1 : Tendsto (fun r : ℝ ↦ r ^ (m - 1)) (𝓝[>] 0) atTop := by
      have h2 := (tendsto_rpow_atTop (show 0 < 1 - m by linarith)).comp tendsto_inv_nhdsGT_zero
      refine h2.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with r hr
      simp only [Function.comp]
      rw [Real.inv_rpow (mem_Ioi.1 hr).le, ← Real.rpow_neg (mem_Ioi.1 hr).le]
      congr 1
      ring
    have h3 : Tendsto (fun r : ℝ ↦ (r ^ (m - 1) - 1) / (m - 1)) (𝓝[>] 0) atBot :=
      (tendsto_atTop_add_const_right _ (-1) h1).atTop_div_const_of_neg (by linarith)
    refine h3.congr' ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds one_pos)] with r hr h1
    rw [deriv_powerPenalty hm hm1 hr, ite_eq_left (mem_Iio.1 h1).le]

/-- The point at which the derivative of the power penalty is `-s`, for `s ≥ 0`. -/
theorem deriv_powerPenalty_inverse (hm : 0 < m) (hm1 : m < 1) {s : ℝ} (hs : 0 ≤ s) :
    0 < (1 + (1 - m) * s) ^ (-(1 / (1 - m))) ∧ (1 + (1 - m) * s) ^ (-(1 / (1 - m))) ≤ 1 ∧
      deriv (powerPenalty m) ((1 + (1 - m) * s) ^ (-(1 / (1 - m)))) = -s := by
  have h1m : 0 < 1 - m := by linarith
  have hb : 1 ≤ 1 + (1 - m) * s := by linarith [mul_nonneg h1m.le hs]
  have hpos : 0 < (1 + (1 - m) * s) ^ (-(1 / (1 - m))) := Real.rpow_pos_of_pos (by linarith) _
  have hle : (1 + (1 - m) * s) ^ (-(1 / (1 - m))) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hb (by simpa using h1m.le)
  refine ⟨hpos, hle, ?_⟩
  rw [deriv_powerPenalty hm hm1 hpos, ite_eq_left hle, ← Real.rpow_mul (by linarith)]
  have : -(1 / (1 - m)) * (m - 1) = 1 := by
    field_simp
    ring
  rw [this, Real.rpow_one]
  have : m - 1 ≠ 0 := by linarith
  field_simp
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [MeasurableSpace M]
  [BorelSpace M] {ℓ : Measure M} [IsProbabilityMeasure ℓ]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- **The inequality for the power penalty.** The constant is a power of the oscillation `B` of
`β U`, with the exponent `1 / (1 - m)`. -/
theorem power_inequality (hm : 0 < m) (hm1 : m < 1) {U : M → ℝ} (hU : ContMDiff I 𝓘(ℝ, ℝ) 1 U)
    {β B lam : ℝ} (hB : ∀ x y, β * U x - β * U y ≤ B) (hlam : 0 ≤ lam) (hP : Poincare I ℓ lam) :
    ∃ μ : M → ℝ, IsDensity I ℓ μ ∧ (∃ c, ∀ x, potential (powerPenalty m) β U μ x = c) ∧
      ∀ ρ : M → ℝ, IsDensity I ℓ ρ →
        cost ℓ (powerPenalty m) β U μ ≤ cost ℓ (powerPenalty m) β U ρ ∧
        ENNReal.ofReal (2 * lam * (m / (2 * (1 + B))) ^ (1 / (1 - m)) *
            (cost ℓ (powerPenalty m) β U ρ - cost ℓ (powerPenalty m) β U μ)) ≤
          dissipation I ℓ (powerPenalty m) β U ρ := by
  have h1m : 0 < 1 - m := by linarith
  have hB0 : 0 ≤ B := by
    obtain ⟨x⟩ : Nonempty M := nonempty_of_isProbabilityMeasure ℓ
    simpa using hB x x
  have h := isPenalty_power hm hm1
  obtain ⟨ha, ha1, haB⟩ := deriv_powerPenalty_inverse hm hm1 hB0
  set a := (1 + (1 - m) * B) ^ (-(1 / (1 - m))) with hadef
  -- the cut-off level
  have hcut : IsPenalty.cut (powerPenalty m) 1 a = (1 + B) / m + a / 2 := by
    have e1 : a ^ (m - 1) = 1 + (1 - m) * B := by
      rw [hadef, ← Real.rpow_mul (by nlinarith [mul_nonneg h1m.le hB0])]
      have : -(1 / (1 - m)) * (m - 1) = 1 := by field_simp; ring
      rw [this, Real.rpow_one]
    have e2 : a ^ m = a * (1 + (1 - m) * B) := by
      rw [← e1, mul_comm, ← Real.rpow_add_one ha.ne']
      congr 1
      ring
    have e3 : m - 1 ≠ 0 := by linarith
    unfold IsPenalty.cut powerPenalty
    rw [ite_eq_left ha1, ite_eq_left zero_le_one, Real.zero_rpow hm.ne', e2]
    field_simp
    ring
  have hA0 : 0 ≤ (1 + B) / m + a / 2 := by positivity
  obtain ⟨hδ, -, hδB⟩ := deriv_powerPenalty_inverse hm hm1 (add_nonneg hB0 hA0)
  set δ := (1 + (1 - m) * (B + ((1 + B) / m + a / 2))) ^ (-(1 / (1 - m))) with hδdef
  have low : (m / (2 * (1 + B))) ^ (1 / (1 - m)) ≤ δ := by
    have e : (m / (2 * (1 + B))) ^ (1 / (1 - m)) = (2 * (1 + B) / m) ^ (-(1 / (1 - m))) := by
      rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
    rw [e, hδdef]
    refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by simpa using h1m.le)
    rw [le_div_iff₀ hm]
    have e4 : (1 + (1 - m) * (B + ((1 + B) / m + a / 2))) * m =
        m + (1 - m) * (B * m + (1 + B) + a * m / 2) := by
      have : (1 + B) / m * m = 1 + B := div_mul_cancel₀ _ hm.ne'
      linear_combination (1 - m) * this
    rw [e4]
    nlinarith [mul_nonneg hm.le h1m.le, mul_nonneg (mul_nonneg hm.le h1m.le) (sub_nonneg.2 ha1),
      mul_nonneg hB0 (mul_self_nonneg m), mul_nonneg hB0 hm.le]
  obtain ⟨μ, dμ, hc, hμ⟩ := general_inequality h hU hB hlam hP ha haB hδ (by
    rw [hδB, hcut]; ring)
  refine ⟨μ, dμ, hc, fun ρ dρ ↦ ⟨(hμ ρ dρ).1, le_trans (ENNReal.ofReal_le_ofReal ?_) (hμ ρ dρ).2⟩⟩
  refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.2 (hμ ρ dρ).1)
  calc _ ≤ 2 * lam * δ := by gcongr
    _ = _ := by ring

end

end SwarmAnnealing
