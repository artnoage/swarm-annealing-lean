module

public import SwarmAnnealing.Power
public import SwarmAnnealing.Gradient
public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# The power of `β` is optimal

Two flat wells separated by a plateau. A density that carries different chemical potentials in the two
wells dissipates only on the plateau, where its values are of order `β ^ (-1 / (1 - m))`.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Bundle Manifold
open scoped ENNReal ContDiff

namespace SwarmAnnealing

noncomputable section

/-- The inverse of the derivative of the power penalty decays like a power. -/
theorem inverse_decay {m : ℝ} (hm : 0 < m) (hm1 : m < 1) {ψ : ℝ → ℝ} (mono : Monotone ψ)
    (pψ : ∀ s, 0 < ψ s) (linv : ∀ r, 0 < r → ψ (deriv (powerPenalty m) r) = r) {C : ℝ}
    (hC : 0 ≤ C) :
    ∃ K : ℝ, 0 < K ∧ ∀ β : ℝ, 1 ≤ β → ψ (C - β) ≤ K * β ^ (-(1 / (1 - m))) := by
  have h1m : 0 < 1 - m := by linarith
  set p := 1 / (1 - m) with hp
  have hp0 : 0 < p := by positivity
  refine ⟨ψ C * (2 * C + 1) ^ p + ((1 - m) / 2) ^ (-p), ?_, fun β hβ ↦ ?_⟩
  · have := pψ C
    positivity
  have hβ0 : 0 < β := by linarith
  have hβp : 0 < β ^ (-p) := Real.rpow_pos_of_pos hβ0 _
  have t1 : 0 ≤ ψ C * (2 * C + 1) ^ p := by have := pψ C; positivity
  have t2 : 0 ≤ ((1 - m) / 2) ^ (-p) := by positivity
  rw [add_mul]
  rcases le_or_gt β (2 * C + 1) with h | h
  · have h1 : ψ (C - β) ≤ ψ C := mono (by linarith)
    have h2 : 1 ≤ (2 * C + 1) ^ p * β ^ (-p) := by
      rw [Real.rpow_neg hβ0.le, ← div_eq_mul_inv, one_le_div (by positivity)]
      exact Real.rpow_le_rpow hβ0.le h hp0.le
    calc ψ (C - β) ≤ ψ C * 1 := by linarith
      _ ≤ ψ C * ((2 * C + 1) ^ p * β ^ (-p)) := by have := (pψ C).le; gcongr
      _ = ψ C * (2 * C + 1) ^ p * β ^ (-p) := by ring
      _ ≤ _ := le_add_of_nonneg_right (mul_nonneg t2 hβp.le)
  · have hs : 0 ≤ β - C := by linarith
    obtain ⟨hpos, -, hd⟩ := deriv_powerPenalty_inverse hm hm1 hs
    have e : ψ (C - β) = (1 + (1 - m) * (β - C)) ^ (-p) := by
      rw [← linv _ hpos, hd, neg_sub]
    have h3 : (1 - m) / 2 * β ≤ 1 + (1 - m) * (β - C) := by nlinarith
    rw [e]
    calc _ ≤ ((1 - m) / 2 * β) ^ (-p) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) h3 (by linarith)
      _ = ((1 - m) / 2) ^ (-p) * β ^ (-p) := Real.mul_rpow (by positivity) hβ0.le
      _ ≤ _ := le_add_of_nonneg_left (mul_nonneg t1 hβp.le)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] {ℓ : Measure M} [IsProbabilityMeasure ℓ]
  [ℓ.IsOpenPosMeasure]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

omit [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
theorem mvfderiv_eq_zero_of_eventually_const {f : M → ℝ} {x : M} {c : ℝ}
    (h : ∀ᶠ y in 𝓝 x, f y = c) : mvfderiv I f x = 0 := by
  have h1 : mfderiv I 𝓘(ℝ, ℝ) f x = 0 :=
    ((hasMFDerivAt_const c x).congr_of_eventuallyEq h).mfderiv
  ext v
  exact congrArg (fun L ↦ L v) h1

/-- **The exponent `1 / (1 - m)` is optimal.** On every compact Riemannian manifold with at least two
points there are a smooth landscape `U` with values in `[0, 1]` and a constant `C` such that for every
`β ≥ 1` some density `ρ` different from the equilibrium `μ` has a dissipation of at most
`C β ^ (-1 / (1 - m))` times its excess cost. -/
theorem power_optimal [Nontrivial M] {m : ℝ} (hm : 0 < m) (hm1 : m < 1) :
    ∃ U : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ U ∧ (∀ x, U x ∈ Icc (0 : ℝ) 1) ∧ ∃ C : ℝ, 0 < C ∧
      ∀ β : ℝ, 1 ≤ β → ∃ ρ μ : M → ℝ, IsDensity I ℓ ρ ∧ IsDensity I ℓ μ ∧
        (∃ c, ∀ x, potential (powerPenalty m) β U μ x = c) ∧
        0 < cost ℓ (powerPenalty m) β U ρ - cost ℓ (powerPenalty m) β U μ ∧
        dissipation I ℓ (powerPenalty m) β U ρ ≤ ENNReal.ofReal (C * β ^ (-(1 / (1 - m))) *
          (cost ℓ (powerPenalty m) β U ρ - cost ℓ (powerPenalty m) β U μ)) := by
  have h := isPenalty_power hm hm1
  obtain ⟨ψ, dψ, pψ, rinv, smono, hLip, linv⟩ := h.exists_inverse
  have cψ := dψ.continuous
  obtain ⟨x₀, x₁, hne⟩ := exists_pair_ne M
  -- the function `f` that distinguishes the wells, and the landscape `U`
  obtain ⟨f, f0, f1, fI⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := (⊤ : ℕ∞)) I
    (isClosed_singleton (x := x₀)) (isClosed_singleton (x := x₁)) (by simpa using hne)
  rw [nhdsSet_singleton] at f0 f1
  set O : Set M := interior {x | f x = 0} ∪ interior {x | f x = 1} with hO
  have oO : IsOpen O := isOpen_interior.union isOpen_interior
  have m0 : x₀ ∈ interior {x | f x = 0} := mem_interior_iff_mem_nhds.2 f0
  have m1 : x₁ ∈ interior {x | f x = 1} := mem_interior_iff_mem_nhds.2 f1
  obtain ⟨U, U0, U1, UI⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := (⊤ : ℕ∞)) I
    (s := {x₀, x₁}) (t := Oᶜ) ((Set.finite_singleton x₁).insert x₀).isClosed oO.isClosed_compl (by
      rw [Set.disjoint_compl_right_iff_subset]
      rintro z (rfl | rfl)
      · exact Or.inl m0
      · exact Or.inr m1)
  have U0₀ : ∀ᶠ x in 𝓝 x₀, U x = 0 := U0.filter_mono (nhds_le_nhdsSet (by simp))
  have U0₁ : ∀ᶠ x in 𝓝 x₁, U x = 0 := U0.filter_mono (nhds_le_nhdsSet (by simp))
  have plateau : ∀ x, x ∉ O → U x = 1 := fun x hx ↦ U1.self_of_nhdsSet x hx
  set W₀ : Set M := interior {x | U x = 0 ∧ f x = 0} with hW₀
  set W₁ : Set M := interior {x | U x = 0 ∧ f x = 1} with hW₁
  have w0 : ∀ x ∈ W₀, U x = 0 ∧ f x = 0 := fun x hx ↦
    (interior_subset hx : x ∈ {x | U x = 0 ∧ f x = 0})
  have w1 : ∀ x ∈ W₁, U x = 0 ∧ f x = 1 := fun x hx ↦
    (interior_subset hx : x ∈ {x | U x = 0 ∧ f x = 1})
  have pos0 : 0 < ℓ.real W₀ := by
    refine ENNReal.toReal_pos (isOpen_interior.measure_pos ℓ ⟨x₀, ?_⟩).ne' (measure_ne_top _ _)
    exact mem_interior_iff_mem_nhds.2 (U0₀.and f0)
  have pos1 : 0 < ℓ.real W₁ := by
    refine ENNReal.toReal_pos (isOpen_interior.measure_pos ℓ ⟨x₁, ?_⟩).ne' (measure_ne_top _ _)
    exact mem_interior_iff_mem_nhds.2 (U0₁.and f1)
  set θ := min (ℓ.real W₀) (ℓ.real W₁) with hθ
  have θpos : 0 < θ := lt_min pos0 pos1
  have sf : ContMDiff I 𝓘(ℝ, ℝ) 1 f := f.contMDiff.of_le (by exact_mod_cast le_top)
  have sU : ContMDiff I 𝓘(ℝ, ℝ) 1 U := U.contMDiff.of_le (by exact_mod_cast le_top)
  have cf := sf.continuous
  have cU := sU.continuous
  -- the constants
  set C₁ := max (deriv (powerPenalty m) (1 / ℓ.real W₁)) 0 with hC₁
  have hC₁0 : 0 ≤ C₁ := le_max_right _ _
  obtain ⟨K, hK, decay⟩ := inverse_decay hm hm1 smono.monotone pψ linv hC₁0
  obtain ⟨L, hL⟩ : ∃ L : ℝ, ∀ x, ‖mvfderiv I f x‖ ≤ L := by
    have c1 : Continuous fun x ↦ ‖mvfderiv I f x‖ := by
      have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by norm_num)
      exact continuous_norm_mvfderiv sf
    obtain ⟨L, hL⟩ := isCompact_univ.exists_bound_of_continuousOn c1.continuousOn
    exact ⟨L, fun x ↦ (le_abs_self _).trans (hL x (mem_univ x))⟩
  obtain ⟨g, hg, contrast⟩ : ∃ g : ℝ, 0 < g ∧ ∀ c ∈ Icc (-1) C₁, g ≤ ψ (c + 1) - ψ c := by
    obtain ⟨c₀, -, hc₀⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := C₁)).exists_isMinOn
      ⟨-1, le_rfl, by linarith⟩ (f := fun c ↦ ψ (c + 1) - ψ c) (by fun_prop)
    exact ⟨ψ (c₀ + 1) - ψ c₀, sub_pos.2 (smono (by linarith)), fun c hc ↦ hc₀ hc⟩
  set e₀ := 1 / 2 * (θ * (g ^ 2 / 2)) with he₀
  have e₀pos : 0 < e₀ := by positivity
  refine ⟨U, U.contMDiff, UI, K * (L ^ 2 + 1) / e₀, by positivity, fun β hβ ↦ ?_⟩
  have hβ0 : 0 ≤ β := by linarith
  have cV : Continuous fun x ↦ β * U x := by fun_prop
  -- the test density
  obtain ⟨c, hc1, -, mρ⟩ := exists_level (ℓ := ℓ) (V := fun x ↦ β * U x - f x) (b := -1) (B := β) h
    smono.monotone hLip linv (by fun_prop) (fun x ↦ by
      have := mul_nonneg hβ0 (UI x).1
      linarith [(fI x).2]) (fun x ↦ by
      have := mul_le_mul_of_nonneg_left (UI x).2 hβ0
      linarith [(fI x).1])
  obtain ⟨c', -, -, mμ⟩ := exists_level (ℓ := ℓ) (V := fun x ↦ β * U x) (b := 0) (B := β) h
    smono.monotone hLip linv (by fun_prop) (fun x ↦ mul_nonneg hβ0 (UI x).1) (fun x ↦ by
      have := mul_le_mul_of_nonneg_left (UI x).2 hβ0
      linarith)
  set ρ : M → ℝ := fun x ↦ ψ (c - (β * U x - f x)) with hρ
  set μ : M → ℝ := fun x ↦ ψ (c' - β * U x) with hμ
  have dρ : IsDensity I ℓ ρ := by
    refine ⟨dψ.contMDiff.comp ?_, fun x ↦ pψ _, mρ⟩
    exact contMDiff_const.sub (((contDiff_const.mul contDiff_id).contMDiff.comp sU).sub sf)
  have dμ : IsDensity I ℓ μ := by
    refine ⟨dψ.contMDiff.comp ?_, fun x ↦ pψ _, mμ⟩
    exact contMDiff_const.sub ((contDiff_const.mul contDiff_id).contMDiff.comp sU)
  have hpot : ∀ x, potential (powerPenalty m) β U μ x = c' := fun x ↦ by
    simp only [potential, hμ, rinv]; ring
  have cρ := dρ.contMDiff.continuous
  have cμ := dμ.contMDiff.continuous
  have mea₀ : MeasurableSet W₀ := isOpen_interior.measurableSet
  have mea₁ : MeasurableSet W₁ := isOpen_interior.measurableSet
  -- the level `c` is bounded
  have hcC : c + 1 ≤ C₁ := by
    have h1 : ℓ.real W₁ * ψ (c + 1) ≤ 1 := by
      calc ℓ.real W₁ * ψ (c + 1) = ∫ _ in W₁, ψ (c + 1) ∂ℓ := by simp
        _ = ∫ x in W₁, ρ x ∂ℓ := setIntegral_congr_fun mea₁ fun x hx ↦ by
            simp only [hρ]
            rw [(w1 x hx).1, (w1 x hx).2]
            congr 1
            ring
        _ ≤ ∫ x, ρ x ∂ℓ := setIntegral_le_integral (integrable_of_continuous cρ)
            (Eventually.of_forall fun x ↦ (dρ.pos x).le)
        _ = 1 := dρ.mass
    have h2 : ψ (c + 1) ≤ 1 / ℓ.real W₁ := by
      rw [le_div_iff₀ pos1]
      linarith
    have h3 := h.strictMonoOn.monotoneOn (mem_Ioi.2 (pψ (c + 1)))
      (mem_Ioi.2 (one_div_pos.2 pos1)) h2
    rw [rinv] at h3
    exact h3.trans (le_max_left _ _)
  -- the excess is bounded from below
  have excess : e₀ ≤ cost ℓ (powerPenalty m) β U ρ - cost ℓ (powerPenalty m) β U μ := by
    have h1 := sq_le_excess (V := fun x ↦ β * U x) h cρ cμ cV dρ.pos dμ.pos dρ.mass dμ.mass hpot
    have h2 : θ * (g ^ 2 / 2) ≤ ∫ x, (ρ x - μ x) ^ 2 ∂ℓ := by
      have i0 : Integrable (fun x ↦ (ρ x - μ x) ^ 2) ℓ := integrable_of_continuous (by fun_prop)
      have v0 : ∫ x in W₀, (ρ x - μ x) ^ 2 ∂ℓ = ℓ.real W₀ * (ψ c - ψ c') ^ 2 := by
        rw [setIntegral_congr_fun (g := fun _ ↦ (ψ c - ψ c') ^ 2) mea₀ fun x hx ↦ by
          simp only [hρ, hμ]
          rw [(w0 x hx).1, (w0 x hx).2]
          simp]
        simp
      have v1 : ∫ x in W₁, (ρ x - μ x) ^ 2 ∂ℓ = ℓ.real W₁ * (ψ (c + 1) - ψ c') ^ 2 := by
        rw [setIntegral_congr_fun (g := fun _ ↦ (ψ (c + 1) - ψ c') ^ 2) mea₁ fun x hx ↦ by
          simp only [hρ, hμ]
          rw [(w1 x hx).1, (w1 x hx).2]
          simp]
        simp
      have disj : Disjoint W₀ W₁ := Set.disjoint_left.2 fun x h0 h1 ↦ by
        have := (w0 x h0).2.symm.trans (w1 x h1).2
        norm_num at this
      have h3 : ℓ.real W₀ * (ψ c - ψ c') ^ 2 + ℓ.real W₁ * (ψ (c + 1) - ψ c') ^ 2 ≤
          ∫ x, (ρ x - μ x) ^ 2 ∂ℓ := by
        rw [← v0, ← v1, ← setIntegral_union disj mea₁ i0.integrableOn i0.integrableOn]
        exact setIntegral_le_integral i0 (Eventually.of_forall fun x ↦ sq_nonneg _)
      have h4 := contrast c ⟨hc1, by linarith⟩
      refine le_trans ?_ h3
      calc θ * (g ^ 2 / 2) ≤ θ * ((ψ c - ψ c') ^ 2 + (ψ (c + 1) - ψ c') ^ 2) := by
            gcongr
            nlinarith [sq_nonneg (ψ c - ψ c' + (ψ (c + 1) - ψ c'))]
        _ = θ * (ψ c - ψ c') ^ 2 + θ * (ψ (c + 1) - ψ c') ^ 2 := by ring
        _ ≤ _ := by
            gcongr
            · exact min_le_left _ _
            · exact min_le_right _ _
    have h5 : cost ℓ (powerPenalty m) β U ρ - cost ℓ (powerPenalty m) β U μ =
        (∫ x, (β * U x * ρ x + powerPenalty m (ρ x)) ∂ℓ) -
          ∫ x, (β * U x * μ x + powerPenalty m (μ x)) ∂ℓ := rfl
    rw [h5]
    linarith
  refine ⟨ρ, μ, dρ, dμ, ⟨c', hpot⟩, e₀pos.trans_le excess, ?_⟩
  -- the dissipation is small
  have pot : potential (powerPenalty m) β U ρ = fun x ↦ c + f x := by
    funext x
    simp only [potential, hρ, rinv]
    ring
  have grad : ∀ x, mvfderiv I (potential (powerPenalty m) β U ρ) x = mvfderiv I f x := by
    intro x
    rw [pot]
    have := mvfderiv_real_comp (I := I) (f := f) (x := x) ((hasDerivAt_id (f x)).const_add c)
      (sf.mdifferentiableAt one_ne_zero)
    rw [one_smul] at this
    exact this
  have point : ∀ x, ENNReal.ofReal (ρ x) * ‖mvfderiv I (potential (powerPenalty m) β U ρ) x‖ₑ ^ 2 ≤
      ENNReal.ofReal (K * β ^ (-(1 / (1 - m))) * L ^ 2) := by
    intro x
    rw [grad]
    by_cases hx : x ∈ O
    · have z : mvfderiv I f x = 0 := by
        rcases hx with hx | hx
        · exact mvfderiv_eq_zero_of_eventually_const (mem_interior_iff_mem_nhds.1 hx)
        · exact mvfderiv_eq_zero_of_eventually_const (mem_interior_iff_mem_nhds.1 hx)
      rw [z, enorm_zero_form]
      simp
    · have b1 : ρ x ≤ K * β ^ (-(1 / (1 - m))) := by
        refine le_trans (smono.monotone ?_) (decay β hβ)
        rw [plateau x hx]
        linarith [(fI x).2]
      have b2 : ‖mvfderiv I f x‖ₑ ≤ ENNReal.ofReal L := by
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hL x)
      have hL0 : 0 ≤ L := (norm_nonneg (mvfderiv I f x)).trans (hL x)
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hL0]
      gcongr
  calc dissipation I ℓ (powerPenalty m) β U ρ
      ≤ ∫⁻ _, ENNReal.ofReal (K * β ^ (-(1 / (1 - m))) * L ^ 2) ∂ℓ := lintegral_mono point
    _ = ENNReal.ofReal (K * β ^ (-(1 / (1 - m))) * L ^ 2) := by simp
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hq : 0 ≤ K * β ^ (-(1 / (1 - m))) := by positivity
        calc K * β ^ (-(1 / (1 - m))) * L ^ 2 ≤ K * β ^ (-(1 / (1 - m))) * (L ^ 2 + 1) := by
              gcongr
              linarith
          _ = K * (L ^ 2 + 1) / e₀ * β ^ (-(1 / (1 - m))) * e₀ := by field_simp
          _ ≤ _ := by gcongr

end

end SwarmAnnealing
