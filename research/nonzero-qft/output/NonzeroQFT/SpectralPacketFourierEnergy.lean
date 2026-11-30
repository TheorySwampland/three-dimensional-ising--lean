module

public import NonzeroQFT.SpectralPacketFourierYukawa
public import NonzeroQFT.SpectralPacketFourierLaplace
public import NonzeroQFT.SpectralBranchLaplace

/-! # Fixed-momentum energy representation of the regularized Ising packet

For each complex polarization the regularized, reflected Fourier matrix has a
positive energy measure supported at energies at least the regularizing mass.
Every sufficiently large support delay works for all masses, momenta and polarizations.
-/

@[expose] public section
noncomputable section

open MeasureTheory NonzeroQFT
open scoped ComplexOrder

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open OsterwalderSchraderAxiom

/-- Scalar polarizations of the positive matrix-valued Laplace transform in
(A7), in the real-energy convention of the two Cauchy branches. -/
theorem exists_delayedYukawaFourier_energy {G : Type*}
    {C : ℝ → EuclideanSpace ℝ (Fin 2) → G → G → ℂ} {A B : ℝ}
    (hA : 0 < A) (hB : ∀ t y g h, ‖C t y g h‖ ≤ B)
    (hc : ∀ g h, Continuous (fun z : ℝ × EuclideanSpace ℝ (Fin 2) => C z.1 z.2 g h))
    (hGram : HasSpatialPacketPositivity (fun t y g h => C (A + t) y g h))
    {m : ℝ} (hm : 0 < m) (p : EuclideanSpace ℝ (Fin 2))
    {ι : Type} [Fintype ι] (c : ι → ℂ) (g : ι → G) :
    ∃ ρ : FiniteMeasure ℝ, (∀ᵐ E ∂ρ.toMeasure, m ≤ E) ∧ ∀ t : ℝ, 0 ≤ t →
      (∑ i, ∑ j, star (c i) * c j * delayedYukawaFourier C m A p t (g i) (g j)) =
        spectralBranchLaplace ρ t := by
  obtain ⟨ρ, hρ, h⟩ := exists_spectralPacket_fourier_laplace_gap
    (delayedYukawaFourier_positive hm hA hB hc hGram p)
    (fun g h => (continuous_delayedYukawaFourier hm hB hc p g h).continuousOn)
    ⟨B / (2 * m), fun t ht => norm_delayedYukawaFourier_le hm hA.le hB p ht⟩ c g
  exact ⟨ρ, hρ, fun t ht => (h t ht).trans (spectralBranchLaplace_eq_real ρ t).symm⟩

/-- The delayed energy representation (A7) for the actual compact cubic orbit
on a critical Ising tangent. Its first orbit label carries the native reflection. -/
theorem exists_cubic_yukawaFourier_energy (ν : CriticalState) (p : NormalizationProbe)
    {a : ℕ → ℝ} {μ : FieldLaw} (ha : IsMesh a) (hw : WeightedCorrelationGrowth ν p a)
    (hm : ProbeMomentsConverge ν p a μ) (m : FieldMirror) {v : Point 2} (hv : PacketNormal m v)
    (r : CubicLabel) (hr : ∀ x : Point 2, r.pointEquiv x = m.reflect x)
    (transverse : EuclideanSpace ℝ (Fin 2) →L[ℝ] Point 2)
    (hy : ∀ y, m.reflect (transverse y) = transverse y)
    {k : ℕ} {n : Fin k → ℕ} (c : Fin k → ℂ) (f : (i : Fin k) → Fin (n i) → RealTest)
    (hf : ∀ i j, HasCompactSupport (f i j : Point 2 → ℝ)) :
    let C := fun (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) g h =>
      spectralPacketCorrelation μ c (CubicLabel.orbitFamily f) (t • v + transverse y)
        (r.orbitLabelEquiv g) h
    ∃ A₀ : ℝ, 0 < A₀ ∧ ∀ A, A₀ ≤ A → ∀ (mass : ℝ), 0 < mass → ∀ (q : EuclideanSpace ℝ (Fin 2))
      (ι : Type) [Fintype ι] (d : ι → ℂ) (g : ι → CubicLabel),
      ∃ ρ : FiniteMeasure ℝ, (∀ᵐ E ∂ρ.toMeasure, mass ≤ E) ∧ ∀ t : ℝ, 0 ≤ t →
        (∑ i, ∑ j, star (d i) * d j * delayedYukawaFourier C mass A q t (g i) (g j)) =
          spectralBranchLaplace ρ t := by
  dsimp only
  obtain ⟨A₀, hA₀, hData⟩ := exists_cubic_spatialPacket_from_delay ν p ha hw hm m hv r hr
    transverse.toLinearMap.toAddMonoidHom hy c f hf
  obtain ⟨B, hB⟩ := exists_bound_spectralPacketCorrelation_of_tangent ν p ha hw hm c
    (CubicLabel.orbitFamily f)
  refine ⟨A₀, hA₀, fun A hA mass hmass q ι _ d g => ?_⟩
  have hGram := (hData A hA).1
  apply exists_delayedYukawaFourier_energy (hA₀.trans_le hA) (B := B) _ _ hGram hmass q d g
  · exact fun t y i j => hB (t • v + transverse y) (r.orbitLabelEquiv i) j
  · intro i j
    exact (continuous_spectralPacketCorrelation_of_tangent ha hw hm c (CubicLabel.orbitFamily f)
      (r.orbitLabelEquiv i) j).comp
      ((continuous_fst.smul continuous_const).add (transverse.continuous.comp continuous_snd))

end ConstructiveQFT.Model.Ising3D.ScalingLimit
