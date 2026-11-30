module

public import NonzeroQFT.SpectralBranchAssembly
public import NonzeroQFT.SpectralBranchPolarize
public import NonzeroQFT.SpectralPacketFourierEnergy
public import NonzeroQFT.SpectralPacketCovariance

/-! The regularized Ising correlations provide one-normal Fourier branch data. -/

@[expose] public section
noncomputable section

open MeasureTheory NonzeroQFT
open scoped BigOperators

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open OsterwalderSchraderAxiom

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The ordinary transverse Fourier slices of a Yukawa-regularized correlation. -/
def packetYukawaTimeSlices {G : Type*} (C : ℝ → Plane → G → G → ℂ)
    (m : ℝ) (p : Plane) (t : ℝ) (i j : G) : ℂ :=
  yukawaCorrelationFourier (fun u y => C u y i j) m t p

theorem packetYukawaTimeSlices_reflection {G : Type*}
    {C : ℝ → Plane → G → G → ℂ} {σ : G → G}
    (hc : ∀ t y i j, C (-t) y i j = C t y (σ i) (σ j))
    (m : ℝ) (p : Plane) (t : ℝ) (i j : G) :
    packetYukawaTimeSlices C m p (-t) i j = packetYukawaTimeSlices C m p t (σ i) (σ j) := by
  unfold packetYukawaTimeSlices yukawaCorrelationFourier
  apply integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [hc, show yukawaSlice m (-t) y = yukawaSlice m t y by simp [yukawaSlice]]

theorem integrable_packetYukawaTimeSlices {G : Type*}
    {C : ℝ → Plane → G → G → ℂ} {B m : ℝ} (hm : 0 < m)
    (hbound : ∀ t y i j, ‖C t y i j‖ ≤ B)
    (hcont : ∀ i j, Continuous (fun x : ℝ × Plane => C x.1 x.2 i j))
    (p : Plane) (i j : G) : Integrable (fun t => packetYukawaTimeSlices C m p t i j) volume := by
  have hc := continuous_yukawaCorrelationFourier (fun t y => C t y i j) hm
    (fun t y => hbound t y i j) (hcont i j)
  have ht : Continuous (fun t => packetYukawaTimeSlices C m p t i j) :=
    hc.comp (continuous_id.prodMk continuous_const)
  simpa [spectralBranchPhase] using integrable_spectralBranchPhase_of_decay hm
    ht.aestronglyMeasurable (fun t => norm_yukawaCorrelationFourier_le _ hm
      (fun t y => hbound t y i j) t p) 0

/-- A positive Laplace law for every delayed reflected polarization gives all the
polarized branch entries at the same delay, uniformly in the transverse momentum. -/
theorem exists_yukawaSpectralSliceData {G : Type} [Fintype G] [DecidableEq G]
    {C : ℝ → Plane → G → G → ℂ} {σ : G → G} (hσ : Function.Involutive σ)
    {A B m : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hm : 0 < m)
    (hbound : ∀ t y i j, ‖C t y i j‖ ≤ B)
    (hcont : ∀ i j, Continuous (fun x : ℝ × Plane => C x.1 x.2 i j))
    (hreflect : ∀ t y i j, C (-t) y i j = C t y (σ i) (σ j))
    (henergy : ∀ p (d : G → ℂ), ∃ ρ : FiniteMeasure ℝ,
      (∀ᵐ E ∂ρ.toMeasure, m ≤ E) ∧ ∀ t : ℝ, 0 ≤ t →
        (∑ i, ∑ j, star (d i) * d j * packetYukawaTimeSlices C m p (A + t) (σ i) j) =
          spectralBranchLaplace ρ t) :
    ∃ D : SpectralSliceData (Fin 4) (packetYukawaTimeSlices C m) m,
      D.A = A ∧ D.σ = σ := by
  let K := B / (2 * m)
  have hK : 0 ≤ K := by positivity
  have hdecay (p : Plane) (t : ℝ) (i j : G) :
      ‖packetYukawaTimeSlices C m p t i j‖ ≤ K * Real.exp (-m * |t|) :=
    norm_yukawaCorrelationFourier_le _ hm (fun t y => hbound t y i j) t p
  have hKbound (p : Plane) (t : ℝ) (i j : G) :
      ‖packetYukawaTimeSlices C m p t i j‖ ≤ K := by
    refine (hdecay p t i j).trans ?_
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hm.le) (abs_nonneg t))) hK
  obtain ⟨ρ, hρ, hlap, hmass⟩ := exists_spectralBranchPolarizedMeasures
    (H := fun p t i j => packetYukawaTimeSlices C m p (A + t) (σ i) j)
    henergy (fun p i j => hKbound p (A + 0) (σ i) j)
  refine ⟨{
    A := A
    K := K
    M := 4 * K
    delay_nonneg := hA
    coeff_nonneg := hK
    mass_nonneg := by positivity
    σ := σ
    involutive := hσ
    c := packetPolarizationCoeff
    ρ := ρ
    energy_ge := hρ
    reflection := fun p t i j => packetYukawaTimeSlices_reflection hreflect m p t i j
    laplace := fun p t ht i j => by simpa only [hσ i] using hlap p t ht (σ i) j
    integrable := integrable_packetYukawaTimeSlices hm hbound hcont
    central_bound := fun p i j t _ => hKbound p t i j
    mass_bound := hmass
  }, rfl, rfl⟩

/-- A compact cubic orbit gives the actual data of one fixed native normal and
any sufficiently large delay. The same delay works for all transverse momenta
and all Yukawa masses, and the positive scalar laws retain the original orbit weights. -/
theorem exists_cubic_yukawaSpectralSliceData (ν : CriticalState) (p : NormalizationProbe)
    {a : ℕ → ℝ} {μ : FieldLaw} (ha : IsMesh a) (hw : WeightedCorrelationGrowth ν p a)
    (hm : ProbeMomentsConverge ν p a μ) (mirror : FieldMirror)
    {v : Point 2} (hv : PacketNormal mirror v) (r : CubicLabel)
    (hr : ∀ x : Point 2, r.pointEquiv x = mirror.reflect x)
    (hσ : Function.Involutive r.orbitLabelEquiv)
    (transverse : Plane →L[ℝ] Point 2) (hy : ∀ y, mirror.reflect (transverse y) = transverse y)
    {k : ℕ} {n : Fin k → ℕ} (c : Fin k → ℂ) (f : (i : Fin k) → Fin (n i) → RealTest)
    (hf : ∀ i j, HasCompactSupport (f i j : Point 2 → ℝ)) :
    let C := fun (t : ℝ) (y : Plane) i j =>
      spectralPacketCorrelation μ c (CubicLabel.orbitFamily f) (t • v + transverse y) i j
    ∃ A₀ : ℝ, 0 < A₀ ∧ ∀ A, A₀ ≤ A → ∀ m : ℝ, 0 < m →
      ∃ D : SpectralSliceData (Fin 4) (packetYukawaTimeSlices C m) m,
        D.A = A ∧ D.σ = r.orbitLabelEquiv ∧
        ∀ q (d : CubicLabel → ℂ), ∃ ρ : FiniteMeasure ℝ,
          (∀ᵐ E ∂ρ.toMeasure, m ≤ E) ∧ ∀ t : ℝ, 0 ≤ t →
            (∑ i, ∑ j, star (d i) * d j *
                packetYukawaTimeSlices C m q (A + t) (r.orbitLabelEquiv i) j) =
              spectralBranchLaplace ρ t := by
  dsimp only
  let C := fun (t : ℝ) (y : Plane) i j =>
    spectralPacketCorrelation μ c (CubicLabel.orbitFamily f) (t • v + transverse y) i j
  obtain ⟨A₀, hA₀, hE⟩ := exists_cubic_yukawaFourier_energy ν p ha hw hm mirror hv r hr
    transverse hy c f hf
  obtain ⟨B, hB⟩ := exists_bound_spectralPacketCorrelation_of_tangent ν p ha hw hm c
    (CubicLabel.orbitFamily f)
  have hBn : 0 ≤ B := (norm_nonneg _).trans (hB 0 (CubicLabel.coordinate 0) (CubicLabel.coordinate 0))
  have hcont (i j : CubicLabel) : Continuous (fun x : ℝ × Plane => C x.1 x.2 i j) :=
    (continuous_spectralPacketCorrelation_of_tangent ha hw hm c (CubicLabel.orbitFamily f) i j).comp
      ((continuous_fst.smul continuous_const).add (transverse.continuous.comp continuous_snd))
  have hreflect (t : ℝ) (y : Plane) (i j : CubicLabel) :
      C (-t) y i j = C t y (r.orbitLabelEquiv i) (r.orbitLabelEquiv j) := by
    unfold C
    have hx : mirror.reflect (t • v + transverse y) = (-t) • v + transverse y := by
      rw [map_add, map_smul, hv.reflected, hy, smul_neg, neg_smul]
    rw [← hx]
    exact r.spectralPacketCorrelation_reflect mirror hr ν.2 ha.1 hm c f _ i j
  refine ⟨A₀, hA₀, fun A hA m hmass => ?_⟩
  have hm' (q : Plane) (d : CubicLabel → ℂ) :
      ∃ ρ : FiniteMeasure ℝ, (∀ᵐ E ∂ρ.toMeasure, m ≤ E) ∧ ∀ t : ℝ, 0 ≤ t →
        (∑ i, ∑ j, star (d i) * d j *
            packetYukawaTimeSlices C m q (A + t) (r.orbitLabelEquiv i) j) = spectralBranchLaplace ρ t :=
    hE A hA m hmass q CubicLabel d id
  obtain ⟨D, hDA, hDσ⟩ := exists_yukawaSpectralSliceData hσ (hA₀.le.trans hA) hBn hmass
    (C := C) (fun t y i j => hB (t • v + transverse y) i j) hcont hreflect hm'
  exact ⟨D, hDA, hDσ, hm'⟩

end ConstructiveQFT.Model.Ising3D.ScalingLimit
