module

public import SwarmAnnealing.Defs
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.Slope
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Penalties and the pointwise inequality

The convex penalty `φ`, the cut-off of the chemical potential, and the inequality between the
excess of the cost and the cut-off potential at one point.
-/

@[expose] public section

open Set Filter Topology

namespace SwarmAnnealing

/-- Two functions with the same value and the same derivative at `x` can be joined at `x`. -/
theorem hasDerivAt_join {f g : ℝ → ℝ} {x d : ℝ} (hf : HasDerivAt f d x) (hg : HasDerivAt g d x)
    (h : f x = g x) : HasDerivAt (fun y ↦ if y ≤ x then f y else g y) d x := by
  rw [← hasDerivWithinAt_univ, ← Iic_union_Ici (a := x)]
  refine HasDerivWithinAt.union ?_ ?_
  · refine hf.hasDerivWithinAt.congr (fun y hy ↦ ?_) ?_
    · simp [mem_Iic.1 hy]
    · simp
  · refine hg.hasDerivWithinAt.congr (fun y hy ↦ ?_) ?_
    · rcases (mem_Ici.1 hy).eq_or_lt with rfl | h'
      · simp [h]
      · simp [not_le.2 h']
    · simp [h]

namespace IsPenalty

variable {φ : ℝ → ℝ} {κ : ℝ}

theorem contDiffOn_deriv (h : IsPenalty φ κ) : ContDiffOn ℝ 1 (deriv φ) (Ioi 0) :=
  ((contDiffOn_succ_iff_deriv_of_isOpen (n := 1) isOpen_Ioi).1 (by
    simpa [one_add_one_eq_two] using h.contDiffOn)).2.2

theorem hasDerivAt (h : IsPenalty φ κ) {r : ℝ} (hr : 0 < r) : HasDerivAt φ (deriv φ r) r :=
  ((h.contDiffOn.differentiableOn (by norm_num)).differentiableAt (Ioi_mem_nhds hr)).hasDerivAt

theorem hasDerivAt_deriv (h : IsPenalty φ κ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (deriv φ) (deriv (deriv φ) r) r :=
  ((h.contDiffOn_deriv.differentiableOn (by norm_num)).differentiableAt
    (Ioi_mem_nhds hr)).hasDerivAt

theorem continuousOn_deriv (h : IsPenalty φ κ) : ContinuousOn (deriv φ) (Ioi 0) :=
  h.contDiffOn_deriv.continuousOn

/-- The derivative grows at least linearly. -/
theorem deriv_sub (h : IsPenalty φ κ) {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s) :
    κ * (s - r) ≤ deriv φ s - deriv φ r := by
  have key : MonotoneOn (fun x ↦ deriv φ x - κ * x) (Ioi 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioi 0) ?_ ?_ ?_
    · exact h.continuousOn_deriv.sub (by fun_prop)
    · intro x hx
      rw [interior_Ioi] at hx
      exact ((h.hasDerivAt_deriv hx).sub ((hasDerivAt_id x).const_mul κ)).differentiableAt
        |>.differentiableWithinAt
    · intro x hx
      rw [interior_Ioi] at hx
      have := ((h.hasDerivAt_deriv hx).sub ((hasDerivAt_id x).const_mul κ)).deriv
      have e : deriv (fun x ↦ deriv φ x - κ * x) x = deriv (deriv φ) x - κ * 1 := this
      rw [e]
      linarith [h.convex x hx]
  have := key hr (mem_Ioi.2 (lt_of_lt_of_le hr hrs)) hrs
  simp only at this
  linarith

theorem strictMonoOn (h : IsPenalty φ κ) : StrictMonoOn (deriv φ) (Ioi 0) := by
  intro r hr s _ hrs
  have := h.deriv_sub hr hrs.le
  have := mul_pos h.pos (sub_pos.2 hrs)
  linarith

theorem le_of_deriv_le (h : IsPenalty φ κ) {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hrs : deriv φ r ≤ deriv φ s) : r ≤ s :=
  (h.strictMonoOn.le_iff_le hr hs).1 hrs

/-- The derivative takes every real value on `(0, ∞)`. -/
theorem exists_deriv_eq (h : IsPenalty φ κ) (s : ℝ) : ∃ r, 0 < r ∧ deriv φ r = s := by
  obtain ⟨r₀, hr₀, hr₀s⟩ : ∃ r, 0 < r ∧ deriv φ r < s :=
    ((eventually_mem_nhdsWithin : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioi 0).and
      (h.steep.eventually_lt_atBot s)).exists
  have up : s ≤ deriv φ (r₀ + (s - deriv φ r₀) / κ) := by
    have hd : 0 ≤ (s - deriv φ r₀) / κ := div_nonneg (by linarith) h.pos.le
    have := h.deriv_sub hr₀ (le_add_of_nonneg_right hd)
    have e : κ * (r₀ + (s - deriv φ r₀) / κ - r₀) = s - deriv φ r₀ := by
      field_simp [h.pos.ne']
      ring
    linarith
  have hle : r₀ ≤ r₀ + (s - deriv φ r₀) / κ :=
    le_add_of_nonneg_right (div_nonneg (by linarith) h.pos.le)
  obtain ⟨r, hr, e⟩ := intermediate_value_Icc hle
    (h.continuousOn_deriv.mono fun x hx ↦ lt_of_lt_of_le hr₀ hx.1) ⟨hr₀s.le, up⟩
  exact ⟨r, lt_of_lt_of_le hr₀ hr.1, e⟩

/-- The inverse of `φ'`. It is positive, increasing, Lipschitz and continuously differentiable. -/
theorem exists_inverse (h : IsPenalty φ κ) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ 1 ψ ∧ (∀ s, 0 < ψ s) ∧ (∀ s, deriv φ (ψ s) = s) ∧ StrictMono ψ ∧
      LipschitzWith (Real.toNNReal κ⁻¹) ψ ∧ ∀ r, 0 < r → ψ (deriv φ r) = r := by
  choose ψ hψ hψ' using h.exists_deriv_eq
  have mono : ∀ s t, s ≤ t → ψ s ≤ ψ t := fun s t hst ↦
    h.le_of_deriv_le (hψ s) (hψ t) (by rw [hψ', hψ']; exact hst)
  have lip : ∀ s t, s ≤ t → ψ t - ψ s ≤ (t - s) / κ := by
    intro s t hst
    have := h.deriv_sub (hψ s) (mono s t hst)
    rw [hψ', hψ'] at this
    rw [le_div_iff₀ h.pos]
    linarith
  have hLip : LipschitzWith (Real.toNNReal κ⁻¹) ψ := by
    refine LipschitzWith.of_dist_le_mul fun s t ↦ ?_
    rw [Real.coe_toNNReal _ (inv_nonneg.2 h.pos.le), Real.dist_eq, Real.dist_eq]
    rcases le_total s t with hst | hst
    · have h1 := mono s t hst
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      calc -(ψ s - ψ t) ≤ (t - s) / κ := by linarith [lip s t hst]
        _ = κ⁻¹ * -(s - t) := by ring
    · have h1 := mono t s hst
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      calc ψ s - ψ t ≤ (s - t) / κ := lip t s hst
        _ = κ⁻¹ * (s - t) := by ring
  have hd : ∀ s, HasDerivAt ψ (deriv (deriv φ) (ψ s))⁻¹ s := fun s ↦
    HasDerivAt.of_local_left_inverse hLip.continuous.continuousAt (h.hasDerivAt_deriv (hψ s))
      (lt_of_lt_of_le h.pos (h.convex _ (hψ s))).ne' (Eventually.of_forall hψ')
  refine ⟨ψ, ?_, hψ, hψ', ?_, hLip, fun r hr ↦ ?_⟩
  · rw [contDiff_one_iff_deriv]
    refine ⟨fun s ↦ (hd s).differentiableAt, ?_⟩
    have e : deriv ψ = fun s ↦ (deriv (deriv φ) (ψ s))⁻¹ := funext fun s ↦ (hd s).deriv
    rw [e]
    have c2 : ContinuousOn (deriv (deriv φ)) (Ioi 0) :=
      ((contDiffOn_succ_iff_deriv_of_isOpen (n := 0) isOpen_Ioi).1 (by
        simpa using h.contDiffOn_deriv)).2.2.continuousOn
    exact (c2.comp_continuous hLip.continuous hψ).inv₀ fun s ↦
      (lt_of_lt_of_le h.pos (h.convex _ (hψ s))).ne'
  · refine (show Monotone ψ from fun s t ↦ mono s t).strictMono_of_injective fun s t hst ↦ ?_
    rw [← hψ' s, hst, hψ']
  · exact h.strictMonoOn.injOn (hψ _) hr (hψ' _)

/-- `φ(r) - κ r² / 2` is convex on `[0, ∞)`. -/
theorem convexOn (h : IsPenalty φ κ) : ConvexOn ℝ (Ici 0) fun r ↦ φ r - κ / 2 * r ^ 2 := by
  have d1 : ∀ x, 0 < x → HasDerivAt (fun r ↦ φ r - κ / 2 * r ^ 2) (deriv φ x - κ * x) x := by
    intro x hx
    convert (h.hasDerivAt hx).sub ((hasDerivAt_pow 2 x).const_mul (κ / 2)) using 1
    norm_num
    ring
  refine MonotoneOn.convexOn_of_deriv (convex_Ici 0) ?_ ?_ ?_
  · exact h.continuousOn.sub (by fun_prop)
  · intro x hx
    rw [interior_Ici] at hx
    exact (d1 x hx).differentiableAt.differentiableWithinAt
  · rw [interior_Ici]
    intro x hx y hy hxy
    rw [(d1 x hx).deriv, (d1 y hy).deriv]
    linarith [h.deriv_sub hx hxy]

/-- Strong convexity with the tangent at a positive point. -/
theorem tangent_le (h : IsPenalty φ κ) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    φ r + deriv φ r * (s - r) + κ / 2 * (s - r) ^ 2 ≤ φ s := by
  have d1 : HasDerivAt (fun r ↦ φ r - κ / 2 * r ^ 2) (deriv φ r - κ * r) r := by
    convert (h.hasDerivAt hr).sub ((hasDerivAt_pow 2 r).const_mul (κ / 2)) using 1
    norm_num
    ring
  have hr' : r ∈ Ici (0 : ℝ) := hr.le
  have hs' : s ∈ Ici (0 : ℝ) := hs.le
  rcases lt_trichotomy r s with hlt | rfl | hlt
  · have := h.convexOn.le_slope_of_hasDerivAt hr' hs' hlt d1
    rw [slope_def_field, le_div_iff₀ (sub_pos.2 hlt)] at this
    nlinarith
  · simp
  · have := h.convexOn.slope_le_of_hasDerivAt hs' hr' hlt d1
    rw [slope_def_field, div_le_iff₀ (sub_pos.2 hlt)] at this
    nlinarith

theorem nonneg (h : IsPenalty φ κ) {r : ℝ} (hr : 0 < r) : 0 ≤ φ r := by
  have := h.tangent_le one_pos hr
  rw [h.value_one, h.deriv_one] at this
  nlinarith [h.pos, sq_nonneg (r - 1)]

/-- **The pointwise inequality.** The values `V ∈ [0, B]` of the landscape, `c ≥ 0` and the
equilibrium `μ` with `φ'(μ) + V = c` are given, and `φ'(a) = -B`. Cutting `φ'(ρ) + V` off at
`-cut φ κ a` does not destroy the convexity inequality. -/
theorem pointwise (h : IsPenalty φ κ) {B a V c μ ρ : ℝ} (hV : 0 ≤ V) (hVB : V ≤ B) (ha : 0 < a)
    (haB : deriv φ a = -B) (hc : 0 ≤ c) (hμ : 0 < μ) (hμc : deriv φ μ + V = c) (hρ : 0 < ρ)
    (hcut : 0 ≤ cut φ κ a) :
    φ ρ - φ μ - deriv φ μ * (ρ - μ) + κ / 2 * (ρ - μ) ^ 2 ≤
      (max (deriv φ ρ + V) (-cut φ κ a) - c) * (ρ - μ) := by
  rcases le_total (-cut φ κ a) (deriv φ ρ + V) with hcase | hcase
  · rw [max_eq_left hcase]
    have := h.tangent_le hρ hμ
    nlinarith
  · rw [max_eq_right hcase]
    have haμ : a ≤ μ := h.le_of_deriv_le ha hμ (by linarith)
    have hρμ : ρ ≤ μ := h.le_of_deriv_le hρ hμ (by linarith)
    rcases hρμ.eq_or_lt with rfl | hlt
    · simp
    -- secants of the convex function `φ - κ r² / 2`
    have hk := h.convexOn
    have m0 : (0 : ℝ) ∈ Ici (0 : ℝ) := le_rfl
    have ma : a ∈ Ici (0 : ℝ) := ha.le
    have mμ : μ ∈ Ici (0 : ℝ) := hμ.le
    have mρ : ρ ∈ Ici (0 : ℝ) := hρ.le
    have s1 := ConvexOn.secant_mono hk m0 ma mμ ha.ne' hμ.ne' haμ
    have s2 := ConvexOn.secant_mono hk mμ m0 mρ hμ.ne hlt.ne hρ.le
    have e1 : (φ a - κ / 2 * a ^ 2 - (φ 0 - κ / 2 * 0 ^ 2)) / (a - 0) = -cut φ κ a := by
      unfold cut
      field_simp
      ring
    have e2 : (φ 0 - κ / 2 * 0 ^ 2 - (φ μ - κ / 2 * μ ^ 2)) / (0 - μ) =
        (φ μ - κ / 2 * μ ^ 2 - (φ 0 - κ / 2 * 0 ^ 2)) / (μ - 0) := by
      rw [← neg_div_neg_eq]
      congr 1 <;> ring
    have s3 : -cut φ κ a ≤ (φ ρ - κ / 2 * ρ ^ 2 - (φ μ - κ / 2 * μ ^ 2)) / (ρ - μ) := by
      rw [← e1]
      exact s1.trans (e2 ▸ s2)
    rw [le_div_iff_of_neg (sub_neg.2 hlt)] at s3
    have hd : deriv φ μ = c - V := by linarith
    rw [hd]
    nlinarith [mul_nonneg h.pos.le (mul_nonneg hρ.le (sub_pos.2 hlt).le),
      mul_nonneg hV (sub_pos.2 hlt).le]

/-- The cut-off level is nonnegative if `φ'(a) ≤ 0`. -/
theorem cut_nonneg (h : IsPenalty φ κ) {a : ℝ} (ha : 0 < a) (haB : deriv φ a ≤ 0) :
    0 ≤ cut φ κ a := by
  have anti : φ a ≤ φ 0 := by
    have hk : AntitoneOn φ (Icc 0 a) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 a)
        (h.continuousOn.mono Icc_subset_Ici_self) ?_ ?_
      · intro x hx
        rw [interior_Icc] at hx
        exact (h.hasDerivAt hx.1).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        have := h.strictMonoOn hx.1 ha hx.2
        linarith
    exact hk ⟨le_rfl, ha.le⟩ ⟨ha.le, le_rfl⟩ ha.le
  have := h.pos
  unfold cut
  have : 0 ≤ (φ 0 - φ a) / a := div_nonneg (by linarith) ha.le
  positivity

end IsPenalty

/-- The square of the positive part has the derivative `2 max x 0`. -/
theorem hasDerivAt_posPart_sq (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (max y 0) ^ 2) (2 * max x 0) x := by
  have e : (fun y : ℝ ↦ (max y 0) ^ 2) = fun y ↦ if y ≤ 0 then (fun _ ↦ (0 : ℝ)) y else y ^ 2 := by
    ext y
    split_ifs with hy
    · simp [max_eq_right hy]
    · simp [max_eq_left (not_le.1 hy).le]
  have sq : ∀ z : ℝ, HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * z) z := fun z ↦ by
    simpa using hasDerivAt_pow 2 z
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [max_eq_right hx.le, mul_zero]
    refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hx] with y hy
    simp [max_eq_right (mem_Iio.1 hy).le]
  · rw [e]
    have := hasDerivAt_join (x := 0) (hasDerivAt_const 0 (0 : ℝ))
      (by simpa using sq 0 : HasDerivAt (fun y : ℝ ↦ y ^ 2) 0 0) (by simp)
    simpa using this
  · rw [max_eq_left hx.le]
    refine (sq x).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hx] with y hy
    simp [max_eq_left (mem_Ioi.1 hy).le]

/-- A continuously differentiable approximation of `s ↦ max s (-A)`. -/
noncomputable def soft (A ε s : ℝ) : ℝ := Real.sqrt ((max (s + A) 0) ^ 2 + ε ^ 2) - ε - A

theorem soft_hasDerivAt (A : ℝ) {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    HasDerivAt (soft A ε) (max (s + A) 0 / Real.sqrt ((max (s + A) 0) ^ 2 + ε ^ 2)) s := by
  have h1 : HasDerivAt (fun s ↦ (max (s + A) 0) ^ 2 + ε ^ 2) (2 * max (s + A) 0) s := by
    have := (hasDerivAt_posPart_sq (s + A)).comp s ((hasDerivAt_id s).add_const A)
    simpa using this.add_const (ε ^ 2)
  have hne : (max (s + A) 0) ^ 2 + ε ^ 2 ≠ 0 := by positivity
  have h2 := ((h1.sqrt hne).sub_const ε).sub_const A
  rw [mul_div_mul_left _ _ (two_ne_zero)] at h2
  exact h2

theorem soft_contDiff (A : ℝ) {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ 1 (soft A ε) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun s ↦ (soft_hasDerivAt A hε s).differentiableAt, ?_⟩
  have : deriv (soft A ε) = fun s ↦ max (s + A) 0 / Real.sqrt ((max (s + A) 0) ^ 2 + ε ^ 2) :=
    funext fun s ↦ (soft_hasDerivAt A hε s).deriv
  rw [this]
  refine Continuous.div (by fun_prop) (by fun_prop) fun s ↦ (Real.sqrt_pos.2 (by positivity)).ne'

theorem soft_deriv_mem (A : ℝ) {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    deriv (soft A ε) s ∈ Icc (0 : ℝ) 1 := by
  rw [(soft_hasDerivAt A hε s).deriv]
  have hp : 0 < Real.sqrt ((max (s + A) 0) ^ 2 + ε ^ 2) := Real.sqrt_pos.2 (by positivity)
  refine ⟨by positivity, (div_le_one hp).2 (Real.le_sqrt_of_sq_le ?_)⟩
  nlinarith [sq_nonneg ε]

theorem soft_deriv_eq_zero {A ε s : ℝ} (hε : 0 < ε) (hs : s ≤ -A) : deriv (soft A ε) s = 0 := by
  rw [(soft_hasDerivAt A hε s).deriv, max_eq_right (by linarith), zero_div]

theorem soft_close (A : ℝ) {ε : ℝ} (hε : 0 < ε) (s : ℝ) : |soft A ε s - max s (-A)| ≤ ε := by
  have e : max s (-A) = max (s + A) 0 - A := by
    rcases le_total s (-A) with h | h
    · rw [max_eq_right h, max_eq_right (by linarith)]; ring
    · rw [max_eq_left h, max_eq_left (by linarith)]; ring
  have hx : 0 ≤ max (s + A) 0 := le_max_right _ _
  set x := max (s + A) 0
  have h1 : x ≤ Real.sqrt (x ^ 2 + ε ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ε])
  have h2 : Real.sqrt (x ^ 2 + ε ^ 2) ≤ x + ε := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  rw [e, abs_le]
  unfold soft
  constructor <;> linarith

end SwarmAnnealing
