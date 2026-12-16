module

public import UniqueCFT.Observation.CellRadius
public import UniqueCFT.Observation.GaussianBessel

/-! Linear observations in a truncated ball. The noise contribution has
size N^(Δ−3/2) times the square root of the volume. On the radii actually
used by the telescoping argument this costs at most u^(3−Δ). -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation

open MeasureTheory ProbabilityTheory Filter
open scoped RealInnerProductSpace

variable {s : Scale} {u Δ A : ℝ}

/-- The variance estimate for a projected white noise uses the mesh
lower bound. It need not hold for arbitrarily small positive radii. -/
theorem Scale.TestRadius.noise_le (hu : s.TestRadius u)
    (hβ : s.β = 3 - Δ) (hΔ : Δ ≤ 3 / 2) (A : ℝ) :
    s.N ^ (2 * Δ - 3) * (A ^ 2 * u ^ 3) ≤ (A * u ^ s.β) ^ 2 := by
  have hp : 0 < u := hu.pos
  have hn : 0 < s.N := s.N_pos
  have h : s.N ^ (2 * Δ - 3) ≤ u ^ (3 - 2 * Δ) := by
    rw [show 2 * Δ - 3 = -(3 - 2 * Δ) by ring, Real.rpow_neg hn.le,
      ← Real.inv_rpow hn.le, ← one_div]
    exact Real.rpow_le_rpow (by positivity) hu.mesh_le (by linarith)
  apply (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ A ^ 2 * u ^ 3)).trans_eq
  have he : u ^ (3 - 2 * Δ) * u ^ 3 = (u ^ s.β) ^ 2 := by
    rw [← Real.rpow_natCast u 3, ← Real.rpow_add hp, ← Real.rpow_mul_natCast hp.le, hβ]
    push_cast
    congr 1
    ring
  rw [mul_left_comm, he, mul_pow]

/-- The projection direction can already include the attenuation and the
piecewise constant or averaged test. -/
theorem L2Bound.of_gaussian_projection {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {W : Ω → E} (hW : MeasurePreserving W μ (stdGaussian E))
    (v : E) : L2Bound μ (fun x => ⟪v, W x⟫) ‖v‖ := by
  have hv : MemLp (fun y => ⟪v, y⟫) 2 (stdGaussian E) :=
    (memLp_two_iff_integrable_sq (by fun_prop)).mpr (Gaussian.integrable_inner_sq v)
  exact (L2Bound.of_integral_le hv (norm_nonneg _) (Gaussian.integral_inner_sq v).le).comp hW

variable {ι : Type*} {l : Filter ι} {Ω E : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)] [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)]
    {μ : ∀ i, Measure (Ω i)} {W : ∀ i, Ω i → E i} {v : ∀ i, E i} {S F G : ∀ i, Ω i → ℝ}
    {P : ℝ}

/-- At a fixed dyadic ball, the limiting signal estimate and the noise
projection estimate suffice. The test and its truncation may be coupled
on any space. Their difference uses just one Gaussian projection. -/
theorem LimL2Bound.of_signal_and_noise (hu : s.TestRadius u)
    (hβ : s.β = 3 - Δ) (hΔ : Δ ≤ 3 / 2) (hA : 0 ≤ A)
    (hs : LimL2Bound l μ S (P * u ^ s.β))
    (hw : ∀ᶠ i in l, MeasurePreserving (W i) (μ i) (stdGaussian (E i)))
    (hv : ∀ᶠ i in l, ‖v i‖ ^ 2 ≤ s.N ^ (2 * Δ - 3) * (A ^ 2 * u ^ 3))
    (he : ∀ᶠ i in l, ∀ᵐ x ∂μ i, F i x - G i x = S i x + ⟪v i, W i x⟫) :
    LimL2Bound l μ (fun i x => F i x - G i x) ((P + A) * u ^ s.β) := by
  have hnoise : LimL2Bound l μ (fun i x => ⟪v i, W i x⟫) (A * u ^ s.β) := by
    apply LimL2Bound.of_eventually
    filter_upwards [hw, hv] with i hwi hvi
    exact (L2Bound.of_gaussian_projection hwi (v i)).mono
      (le_of_sq_le_sq (hvi.trans (hu.noise_le hβ hΔ A))
        (mul_nonneg hA (Real.rpow_nonneg hu.pos.le _)))
  rw [add_mul]
  exact (hs.add hnoise).congr (he.mono fun _ hi => Filter.EventuallyEq.symm hi)

end UniqueCFT.Observation
end
