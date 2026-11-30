module

public import NonzeroQFT.SpectralPacketEnergy
public import NonzeroQFT.SpectralPacketOrbit
public import NonzeroQFT.SpectralPacketCorrelation
public import NonzeroQFT.SpectralPacketSupport

/-! The delayed, reflected matrix of the finite cubic orbit of a compact field polynomial. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open MeasureTheory OsterwalderSchraderAxiom
open scoped NNReal

/-- Finite Gram positivity for all nonnegative times and all transverse sample positions.
The first label of the *ordinary* correlation is permuted by the native reflection. -/
def HasSpatialPacketPositivity {G Y : Type*} [Sub Y] (K : ℝ → Y → G → G → ℂ) : Prop :=
  ∀ (ι : Type) [Fintype ι] (d : ι → ℂ) (s : ι → ℝ), (∀ r, 0 ≤ s r) →
    ∀ (y : ι → Y) (g : ι → G),
    let Q := ∑ r, ∑ u, star (d r) * d u * K (s r + s u) (y u - y r) (g r) (g u)
    Q.im = 0 ∧ 0 ≤ Q.re

/-- Every delay beyond a single compact-support threshold suffices.
The positive delay is chosen once for the compact cubic orbit. For this same delay,
(i) all its space-time Gram matrices are positive, and (ii) every finite superposition of
transverse translates admits an ordinary positive energy measure. -/
theorem exists_cubic_spatialPacket_from_delay (ν : CriticalState) (p : NormalizationProbe)
    {a : ℕ → ℝ} {μ : FieldLaw} (ha : IsMesh a) (hw : WeightedCorrelationGrowth ν p a)
    (hm : ProbeMomentsConverge ν p a μ) (m : FieldMirror) {v : Point 2} (hv : PacketNormal m v)
    (r : CubicLabel) (hr : ∀ x : Point 2, r.pointEquiv x = m.reflect x)
    {Y : Type*} [AddCommGroup Y] (transverse : Y →+ Point 2)
    (hy : ∀ y : Y, m.reflect (transverse y) = transverse y)
    {k : ℕ} {n : Fin k → ℕ} (c : Fin k → ℂ) (f : (i : Fin k) → Fin (n i) → RealTest)
    (hf : ∀ i j, HasCompactSupport (f i j : Point 2 → ℝ)) :
    ∃ A₀ : ℝ, 0 < A₀ ∧ ∀ A, A₀ ≤ A →
      let K := fun t y g h => spectralPacketCorrelation μ c (CubicLabel.orbitFamily f)
        ((A + t) • v + transverse y) (r.orbitLabelEquiv g) h
      HasSpatialPacketPositivity K ∧
      ∀ (ι : Type) [Fintype ι] (d : ι → ℂ) (y : ι → Y) (g : ι → CubicLabel),
        ∃ ρ : FiniteMeasure ℝ≥0, ∀ t : ℝ, 0 ≤ t →
          (∑ i, ∑ j, star (d i) * d j * K t (y j - y i) (g i) (g j)) =
            ((∫ E : ℝ≥0, Real.exp (-t * E) ∂ρ.toMeasure : ℝ) : ℂ) := by
  let F := CubicLabel.orbitFamily f
  obtain ⟨A₀, hA₀, h₀⟩ := hv.exists_support_delay F (CubicLabel.hasCompactSupport_orbitFamily hf)
  refine ⟨A₀, hA₀, fun A hA => ?_⟩
  have hside (g : CubicLabel) (i : Fin k) (j : Fin (n i)) (s : ℝ) (hs : 0 ≤ s)
      (y : Point 2) (hy : m.reflect y = y) (x : Point 2) (hx : m.level x ≤ 0) :
      shiftProbe ((A / 2 + s) • v + y) (F g i j) x = 0 := by
    have heq : A / 2 + s = A₀ / 2 + ((A - A₀) / 2 + s) := by ring
    rw [heq]
    exact h₀ g i j _ (by linarith) y hy x hx
  have hT := translationInvariantMoments_of_tangent ν p ha hw hm
  have hI (l : ℕ) (g : Fin l → RealTest) := (hm l g).1
  have hRP : HasPolynomialMirrorPositivity μ m.level m.reflect := m.tangent_polynomialPositivity ν.property ha.1 hm
  constructor
  · intro ι _ d s hs y g
    have h := spatial_polynomialPacket_gram m hT hRP hI c d (fun i => F (g i))
      (fun i => (A / 2 + s i) • v + transverse (y i))
      (fun i j l => hside (g i) j l (s i) (hs i) _ (hy (y i)))
    simpa only [F, spectralPacketCorrelation, m.delayed_displacement hv.reflected, hy,
      CubicLabel.reflectTest_orbitFamily r m hr, map_sub, add_assoc] using h
  · intro ι _ d y g
    have h := exists_spatial_polynomialPacket_energy ν p ha hw hm m hv.isForwardNormal c d
      (fun i => F (g i)) (fun i => (A / 2) • v + transverse (y i))
      (fun i j l => by simpa only [add_zero] using hside (g i) j l 0 le_rfl _ (hy (y i)))
    obtain ⟨ρ, hρ⟩ := h
    refine ⟨ρ, fun t ht => ?_⟩
    have heq (i j : ι) : t • v + ((A / 2) • v + transverse (y j)) -
        m.reflect ((A / 2) • v + transverse (y i)) = (A + t) • v + transverse (y j - y i) := by
      have hdisp := m.delayed_displacement hv.reflected A 0 t (transverse (y i)) (transverse (y j)) (hy (y i))
      simpa only [add_zero, zero_smul, zero_add, add_smul, map_sub, add_assoc, add_left_comm, add_comm] using hdisp
    simpa only [F, spectralPacketCorrelation, heq, CubicLabel.reflectTest_orbitFamily r m hr] using hρ t ht

/-- The positive delay is chosen once for the compact cubic orbit. For this same delay,
(i) all its space-time Gram matrices are positive, and (ii) every finite superposition of
transverse translates admits an ordinary positive energy measure. -/
theorem exists_cubic_spatialPacket (ν : CriticalState) (p : NormalizationProbe)
    {a : ℕ → ℝ} {μ : FieldLaw} (ha : IsMesh a) (hw : WeightedCorrelationGrowth ν p a)
    (hm : ProbeMomentsConverge ν p a μ) (m : FieldMirror) {v : Point 2} (hv : PacketNormal m v)
    (r : CubicLabel) (hr : ∀ x : Point 2, r.pointEquiv x = m.reflect x)
    {Y : Type*} [AddCommGroup Y] (transverse : Y →+ Point 2)
    (hy : ∀ y : Y, m.reflect (transverse y) = transverse y)
    {k : ℕ} {n : Fin k → ℕ} (c : Fin k → ℂ) (f : (i : Fin k) → Fin (n i) → RealTest)
    (hf : ∀ i j, HasCompactSupport (f i j : Point 2 → ℝ)) :
    ∃ A : ℝ, 0 < A ∧
      let K := fun t y g h => spectralPacketCorrelation μ c (CubicLabel.orbitFamily f)
        ((A + t) • v + transverse y) (r.orbitLabelEquiv g) h
      HasSpatialPacketPositivity K ∧
      ∀ (ι : Type) [Fintype ι] (d : ι → ℂ) (y : ι → Y) (g : ι → CubicLabel),
        ∃ ρ : FiniteMeasure ℝ≥0, ∀ t : ℝ, 0 ≤ t →
          (∑ i, ∑ j, star (d i) * d j * K t (y j - y i) (g i) (g j)) =
            ((∫ E : ℝ≥0, Real.exp (-t * E) ∂ρ.toMeasure : ℝ) : ℂ) := by
  obtain ⟨A, hA, h⟩ := exists_cubic_spatialPacket_from_delay ν p ha hw hm m hv r hr transverse hy c f hf
  exact ⟨A, hA, h A le_rfl⟩

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
