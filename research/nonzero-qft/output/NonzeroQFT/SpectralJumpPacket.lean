module

public import NonzeroQFT.SpectralJumpPacketFiber
public import NonzeroQFT.SpectralPacketJoint

/-!
# Coordinate support for regularized polynomial packet measures

A single delayed joint measure represents a polarization before
regularization. Its Yukawa fibers obey the two coordinate energy bounds
whenever the actual Fourier entries have the corresponding wedge traces.
-/

@[expose] public section
noncomputable section

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open MeasureTheory Set NonzeroQFT OsterwalderSchraderAxiom

local notation "P" => EuclideanSpace ℝ (Fin 2)

/-- The joint Laplace representation of the actual finite orbit persists in
every regularized fiber and obeys the coordinate bound furnished by the wedge
extension of the real Fourier trace. -/
theorem exists_cubic_joint_packet_measure_yukawaFiber_support (ν : CriticalState)
    (probe : NormalizationProbe) {a : ℕ → ℝ} {μ : FieldLaw} (ha : IsMesh a)
    (hw : WeightedCorrelationGrowth ν probe a) (hm : ProbeMomentsConverge ν probe a μ)
    (mirror : FieldMirror) {v : Point 2} (hv : PacketNormal mirror v)
    (r : CubicLabel) (hr : ∀ x : Point 2, r.pointEquiv x = mirror.reflect x)
    (hσ : Function.Involutive r.orbitLabelEquiv)
    (transverse : P →L[ℝ] Point 2)
    (hy : ∀ y : P, mirror.reflect (transverse y) = transverse y)
    {k : ℕ} {n : Fin k → ℕ} (c : Fin k → ℂ)
    (f : (i : Fin k) → Fin (n i) → RealTest)
    (hf : ∀ i j, HasCompactSupport (f i j : Point 2 → ℝ))
    (hwedge : let C := fun (t : ℝ) (y : P) i j =>
        spectralPacketCorrelation μ c (CubicLabel.orbitFamily f) (t • v + transverse y) i j
      ∀ (m : ℝ), 0 < m → ∀ (p : P) (j : Fin 2), p j ≠ 0 →
        ∃ F : (ℂ × ℂ) → CubicLabel → CubicLabel → ℂ,
          (∀ i l, DifferentiableOn ℂ (fun z => F z i l) spectralFrequencyWedge) ∧
          ∀ q : ℝ, |q| < |p j| → q ≠ 0 → ∀ i l,
            F (spectralDiagonalPair |p j| (q : ℂ)) i l =
              spectralBranchFourier (packetYukawaTimeSlices C m p) q i l) :
    ∃ A₀ : ℝ, 0 < A₀ ∧ ∀ A, A₀ ≤ A →
      let K := fun t y i j => spectralPacketCorrelation μ c (CubicLabel.orbitFamily f)
        ((A + t) • v + transverse y) (r.orbitLabelEquiv i) j
      ∀ d : CubicLabel → ℂ, ∃ ρ : FiniteMeasure (ℝ × P),
        (∀ᵐ q ∂ρ.toMeasure, 0 ≤ q.1) ∧
        (∀ t, 0 ≤ t → ∀ y, packetEnergyFourier ρ t y = packetMatrixQuadratic K d t y) ∧
        ∀ (m : ℝ), 0 < m → ∀ (p : P) (j : Fin 2),
          (yukawaShellFiber ρ.toMeasure m A p).support ⊆ Ici |p j| := by
  dsimp only at hwedge ⊢
  let C (t : ℝ) (y : P) (i j : CubicLabel) :=
    spectralPacketCorrelation μ c (CubicLabel.orbitFamily f) (t • v + transverse y) i j
  obtain ⟨A₀, hA₀, hmeasure⟩ :=
    exists_cubic_joint_packet_measure ν probe ha hw hm mirror hv r hr transverse hy c f hf
  obtain ⟨B, hB⟩ := exists_bound_spectralPacketCorrelation_of_tangent ν probe ha hw hm c
    (CubicLabel.orbitFamily f)
  have hbound : ∀ t y i j, ‖C t y i j‖ ≤ B :=
    fun t y i j => hB (t • v + transverse y) i j
  have hcont (i j : CubicLabel) : Continuous (fun x : ℝ × P => C x.1 x.2 i j) :=
    (continuous_spectralPacketCorrelation_of_tangent ha hw hm c (CubicLabel.orbitFamily f) i j).comp
      ((continuous_fst.smul continuous_const).add (transverse.continuous.comp continuous_snd))
  have hreflect (t : ℝ) (y : P) (i j : CubicLabel) :
      C (-t) y i j = C t y (r.orbitLabelEquiv i) (r.orbitLabelEquiv j) := by
    unfold C
    have hx : mirror.reflect (t • v + transverse y) = (-t) • v + transverse y := by
      rw [map_add, map_smul, hv.reflected, hy, smul_neg, neg_smul]
    rw [← hx]
    exact r.spectralPacketCorrelation_reflect mirror hr ν.2 ha.1 hm c f _ i j
  refine ⟨A₀, hA₀, fun A hA d => ?_⟩
  obtain ⟨ρ, hρ, hρLaplace⟩ := hmeasure A hA d
  obtain ⟨ρ', hρ', hρLaplace'⟩ := hmeasure A hA (d ∘ r.orbitLabelEquiv)
  refine ⟨ρ, hρ, hρLaplace, ?_⟩
  intro m hmass p j
  by_cases hzero : p j = 0
  · apply Measure.support_subset_of_isClosed isClosed_Ici
    filter_upwards [ae_yukawaShellFiber_energy_ge hρ hmass A p] with E hE
    simpa [hzero] using hmass.le.trans hE
  · obtain ⟨F, hF, htrace⟩ := hwedge m hmass p j hzero
    exact support_yukawaShellFiber_of_polarization_wedge (C := C) hσ hmass
      (hA₀.le.trans hA) (abs_pos.mpr hzero) hbound hcont hreflect d hρ hρ'
      hρLaplace hρLaplace' p hF htrace

end ConstructiveQFT.Model.Ising3D.ScalingLimit
