module

public import UniqueCFT.Observation.MixtureSymmetry
public import UniqueCFT.Observation.PriorityGrid

/-! Symmetries of the finite-dimensional Gaussian likelihood evaluated
on coupled masks. A permutation of the underlying spin labels and an
isometry of the observation space can be used simultaneously. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation

open MeasureTheory

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem Gaussian.kernel_isometry (U : E →ₗᵢ[ℝ] F) (v y : E) :
    Gaussian.kernel (U v) (U y) = Gaussian.kernel v y := by
  rw [Gaussian.kernel, Gaussian.kernel, U.inner_map_map, U.norm_map]

namespace Mixture

variable {I J : Type*} [Fintype I] [Fintype J] {p : I → ℝ} {q : J → ℝ} {S : I → E} {T : J → F}

/-- The reference Gaussian kernel is unchanged by a common isometric
embedding, even if one observation uses more coordinates. -/
theorem density_isometry (U : E →ₗᵢ[ℝ] F) (e : I ≃ J)
    (hp : ∀ i, q (e i) = p i) (hS : ∀ i, T (e i) = U (S i)) (y : E) :
    density q T (U y) = density p S y := by
  unfold density
  rw [← e.sum_comp (fun j => q j * Gaussian.kernel (T j) (U y))]
  simp only [hp, hS, Gaussian.kernel_isometry]

/-- Log likelihood for the first sign minus that for the second sign. -/
def logContrast (p : I → ℝ) (P Q : I → E) (y : E) : ℝ :=
  Real.log (density p P y) - Real.log (density p Q y)

variable {P Q : I → E}

/-- A simultaneous spin and noise reversal preserves the log contrast. -/
theorem logContrast_even (e : Equiv.Perm I) (hp : ∀ i, p (e i) = p i)
    (hP : ∀ i, P (e i) = -P i) (hQ : ∀ i, Q (e i) = -Q i) (y : E) :
    logContrast p P Q (-y) = logContrast p P Q y := by
  rw [logContrast, density_neg p P e hp hP, density_neg p Q e hp hQ, logContrast]

/-- An isometry exchanging the two signals negates the log contrast. -/
theorem logContrast_exchange (U : E →ₗᵢ[ℝ] E) (e : Equiv.Perm I) (hp : ∀ i, p (e i) = p i)
    (hP : ∀ i, P (e i) = U (Q i)) (hQ : ∀ i, Q (e i) = U (P i)) (y : E) :
    logContrast p P Q (U y) = -logContrast p P Q y := by
  rw [logContrast, density_isometry U e hp hP, density_isometry U e hp hQ, logContrast, neg_sub]

end Mixture

namespace Tiling.MaskedContrast

variable {N M K : ℕ} {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    {μ : Measure Ω} (D : MaskedContrast N M K Ω) {p : I → ℝ} {P Q : I → E}
    {Y : Set Space → Ω → E}

/-- Spin parity of the corrected increment, directly for Gaussian
mixtures and an input built from the field and two noises. -/
theorem correctedIncrement_mixture_even (z : ↥(grid N K))
    (hD : ∀ S x, D.corrected z S x = Mixture.logContrast p P Q (Y S x))
    (e : Equiv.Perm I) (hp : ∀ i, p (e i) = p i)
    (hP : ∀ i, P (e i) = -P i) (hQ : ∀ i, Q (e i) = -Q i)
    (flip : Ω → Ω) (hY : ∀ S, MeasurableSet S → ∀ᵐ x ∂μ, Y S (flip x) = -Y S x) :
    ∀ᵐ x ∂μ, D.correctedIncrement z (flip x) = D.correctedIncrement z x := by
  apply D.correctedIncrement_even_ae
  intro S hS
  filter_upwards [hY S hS] with x hx
  rw [hD, hD, hx, Mixture.logContrast_even e hp hP hQ]

/-- On an ordinary cell only two geometric inputs remain. The signed
signals exchange under a local isometry, and the masked observation
transforms by the same isometry on reflected regions. -/
theorem correctedIncrement_mixture_odd (hN : 0 < N) (a : Fin 3) (z : ↥(grid N K))
    (ho : z.val.2 ∈ ordinary N M z.val.1)
    (hD : ∀ S x, D.corrected z S x = Mixture.logContrast p P Q (Y S x))
    (U : E →ₗᵢ[ℝ] E) (e : Equiv.Perm I) (hp : ∀ i, p (e i) = p i)
    (hP : ∀ i, P (e i) = U (Q i)) (hQ : ∀ i, Q (e i) = U (P i)) (R : Ω → Ω)
    (hY : ∀ S T : Set Space, MeasurableSet S → MeasurableSet T →
      (∀ᵐ u ∂volume.restrict (Window (width N z.val.1) M z.val.2),
        reflect a (width N z.val.1) z.val.2 u ∈ T ↔ u ∈ S) →
      ∀ᵐ x ∂μ, Y T (R x) = U (Y S x)) :
    ∀ᵐ x ∂μ, D.correctedIncrement z (R x) = -D.correctedIncrement z x := by
  apply D.correctedIncrement_reflect_ae hN a z ho
  intro S T hS hT hst
  filter_upwards [hY S T hS hT hst] with x hx
  rw [hD, hD, hx, Mixture.logContrast_exchange U e hp hP hQ]

end Tiling.MaskedContrast

end UniqueCFT.Observation
end
