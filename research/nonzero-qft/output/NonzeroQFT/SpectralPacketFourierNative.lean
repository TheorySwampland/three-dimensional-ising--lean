module

public import NonzeroQFT.SpectralPacketFourier
public import NonzeroQFT.SpectralPacketNative

/-! # Fixed-momentum localization of a reflected space-time Gram form -/

@[expose] public section
noncomputable section

open MeasureTheory
open scoped ComplexOrder

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

/-- The physical transverse Fourier transform of one reflected matrix entry. -/
def spatialPacketFourier {G : Type*} (K : ℝ → EuclideanSpace ℝ (Fin 2) → G → G → ℂ)
    (p : EuclideanSpace ℝ (Fin 2)) (t : ℝ) (g h : G) : ℂ :=
  ∫ y, Complex.exp ((-inner ℝ p y : ℝ) * Complex.I) * K t y g h

/-- The reflected Hankel matrix remains positive at each individual transverse
momentum for every finite choice of nonnegative times and orbit labels. -/
theorem HasSpatialPacketPositivity.fourier_positive {G : Type*}
    {K : ℝ → EuclideanSpace ℝ (Fin 2) → G → G → ℂ} (h : HasSpatialPacketPositivity K)
    (hc : ∀ t, 0 ≤ t → ∀ g h, Continuous (fun y => K t y g h))
    (hi : ∀ t, 0 ≤ t → ∀ g h, Integrable (fun y => K t y g h))
    (p : EuclideanSpace ℝ (Fin 2)) (ι : Type) [Fintype ι]
    (d : ι → ℂ) (s : ι → ℝ) (hs : ∀ i, 0 ≤ s i) (g : ι → G) :
    0 ≤ ∑ i, ∑ j, star (d i) * d j * spatialPacketFourier K p (s i + s j) (g i) (g j) := by
  apply NonzeroQFT.spectralPacket_fourier_positive_euclidean
    (K := fun i j y => K (s i + s j) y (g i) (g j))
    (fun i j => hc _ (add_nonneg (hs i) (hs j)) _ _)
    (fun i j => hi _ (add_nonneg (hs i) (hs j)) _ _)
  intro κ _ a x u
  have hh := h κ u (fun k => s (a k)) (fun k => hs (a k)) x (fun k => g (a k))
  exact ⟨hh.2, hh.1.symm⟩

end ConstructiveQFT.Model.Ising3D.ScalingLimit
