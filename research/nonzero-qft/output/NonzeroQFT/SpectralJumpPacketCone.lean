module

public import NonzeroQFT.SpectralBranchNativeWedge
public import NonzeroQFT.SpectralConeFromFibers
public import NonzeroQFT.SpectralJumpPacket
public import NonzeroQFT.SpectralPacketUndelay
public import NonzeroQFT.SpectralTubeIntegral

/-!
# Coordinate spectral cone for the actual polynomial packet

Both signed diagonal wedges imply the Yukawa fiber bounds. The positive
shell argument passes these bounds to the original joint law, and shifting
the polynomial forward in time preserves its spectral support.
-/

@[expose] public section
noncomputable section

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open MeasureTheory Set NonzeroQFT OsterwalderSchraderAxiom

local notation "P" => EuclideanSpace ℝ (Fin 2)

/-- The delayed joint spectral measure of every polarization of the compact
cubic orbit lies in the coordinate cone of the native coordinate frame. -/
theorem exists_coordinate_joint_packet_measure_cone (ν : CriticalState)
    (probe : NormalizationProbe) {a : ℕ → ℝ} {μ : FieldLaw} (ha : IsMesh a)
    (hw : WeightedCorrelationGrowth ν probe a) (hm : ProbeMomentsConverge ν probe a μ)
    (j : Fin 3) {k : ℕ} {n : Fin k → ℕ} (c : Fin k → ℂ)
    (f : (i : Fin k) → Fin (n i) → RealTest)
    (hf : ∀ i l, HasCompactSupport (f i l : Point 2 → ℝ)) :
    ∃ A₀ : ℝ, 0 < A₀ ∧ ∀ A, A₀ ≤ A →
      let K := fun t (y : P) i l => spectralPacketCorrelation μ c (CubicLabel.orbitFamily f)
        ((A + t) • Pi.single j 1 + coordinatePacketTransverse j y)
        ((CubicLabel.coordinate j).orbitLabelEquiv i) l
      ∀ d : CubicLabel → ℂ, ∃ ρ : FiniteMeasure (ℝ × P),
        (∀ᵐ q ∂ρ.toMeasure, 0 ≤ q.1) ∧
        (∀ t, 0 ≤ t → ∀ y, packetEnergyFourier ρ t y = packetMatrixQuadratic K d t y) ∧
        ρ.toMeasure.support ⊆ coordinateSpectralCone := by
  obtain ⟨A₀, hA₀, hmeasure⟩ :=
    exists_cubic_joint_packet_measure_yukawaFiber_support ν probe ha hw hm
      (coordinateFieldMirror j) (coordinate_packetNormal j)
      (CubicLabel.coordinate j) (CubicLabel.coordinate_pointEquiv j)
      (CubicLabel.coordinate_orbitLabelEquiv_involutive j) (coordinatePacketTransverse j)
      (coordinatePacketTransverse_reflect j) c f hf (by
        dsimp only
        intro m hmass p i hi
        obtain ⟨F, hF, htrace⟩ :=
          exists_cubic_yukawa_coordinateWedge ν probe ha hw hm c f hf j i p hi hmass
        have hC : packetFrameCorrelation (coordinatePacketProductFrame j)
            (spectralPacketCorrelation μ c (CubicLabel.orbitFamily f)) =
            fun t y i l => spectralPacketCorrelation μ c (CubicLabel.orbitFamily f)
              (t • Pi.single j 1 + coordinatePacketTransverse j y) i l := by
          funext t y i l
          rw [packetFrameCorrelation, coordinatePacketProductFrame_apply]
        refine ⟨F, hF, fun q hq _ g h => ?_⟩
        simpa only [hC] using htrace q hq g h)
  refine ⟨A₀, hA₀, fun A hA d => ?_⟩
  obtain ⟨ρ, hρ, hrepr, hfiber⟩ := hmeasure A hA d
  exact ⟨ρ, hρ, hrepr, support_coordinateCone_of_fiberGaps hρ (hA₀.trans_le hA)
    (fun mass hmass p i _ => hfiber mass hmass p i)⟩

/-- The joint law of a compact polynomial in the positive coordinate half-space
satisfies the coordinate energy bounds without a prior time displacement. -/
theorem exists_coordinate_halfSpace_joint_packet_measure_cone (ν : CriticalState)
    (probe : NormalizationProbe) {a : ℕ → ℝ} {μ : FieldLaw} (ha : IsMesh a)
    (hw : WeightedCorrelationGrowth ν probe a) (hm : ProbeMomentsConverge ν probe a μ)
    (j : Fin 3) {k : ℕ} {n : Fin k → ℕ} (c : Fin k → ℂ)
    (f : (i : Fin k) → Fin (n i) → RealTest)
    (hf : ∀ i l, HasCompactSupport (f i l : Point 2 → ℝ))
    (hhalf : ∀ i l x, (coordinateFieldMirror j).level x ≤ 0 → f i l x = 0) :
    ∃ ρ : FiniteMeasure (ℝ × P), ρ.toMeasure.support ⊆ coordinateSpectralCone ∧
      ∀ t, 0 ≤ t → ∀ y, packetEnergyFourier ρ t y =
        mirrorPolynomialPair μ c
          (fun i l => shiftProbe (t • Pi.single j 1 + coordinatePacketTransverse j y) (f i l))
          (fun i l => (coordinateFieldMirror j).reflectTest (f i l)) := by
  obtain ⟨A, hA, hdelayed⟩ := exists_coordinate_joint_packet_measure_cone ν probe ha hw hm j c f hf
  obtain ⟨τ, hτ, hτrepr, hτcone⟩ := hdelayed A le_rfl (Pi.single CubicLabel.identity 1)
  obtain ⟨ρ, _, hρrepr, hρsupport⟩ := exists_halfSpace_packet_same_support ν probe ha hw hm
    (coordinateFieldMirror j) (coordinate_packetNormal j) (CubicLabel.coordinate j)
    (CubicLabel.coordinate_pointEquiv j) (coordinatePacketTransverse j)
    (coordinatePacketTransverse_reflect j) c f hhalf
  exact ⟨ρ, (hρsupport A hA.le τ hτ hτrepr).trans_subset hτcone, hρrepr⟩

/-- The scalar diagonal matrix coefficient of the actual half-space polynomial
has a bounded holomorphic continuation to the coordinate tube. -/
theorem exists_coordinate_halfSpace_packet_tube (ν : CriticalState)
    (probe : NormalizationProbe) {a : ℕ → ℝ} {μ : FieldLaw} (ha : IsMesh a)
    (hw : WeightedCorrelationGrowth ν probe a) (hm : ProbeMomentsConverge ν probe a μ)
    (j : Fin 3) {k : ℕ} {n : Fin k → ℕ} (c : Fin k → ℂ)
    (f : (i : Fin k) → Fin (n i) → RealTest)
    (hf : ∀ i l, HasCompactSupport (f i l : Point 2 → ℝ))
    (hhalf : ∀ i l x, (coordinateFieldMirror j).level x ≤ 0 → f i l x = 0) :
    ∃ ρ : FiniteMeasure (ℝ × P), ρ.toMeasure.support ⊆ coordinateSpectralCone ∧
      let F := spectralTubeTransform ρ.toMeasure
      DifferentiableOn ℂ F {z | 0 < coordinateTubeMargin 0 z} ∧
      (∀ z, 0 ≤ coordinateTubeMargin 0 z → ‖F z‖ ≤ ρ.toMeasure.real univ) ∧
      ∀ (t : ℝ), 0 ≤ t → ∀ (y : P),
        F ![(t : ℂ), (y 0 : ℝ), (y 1 : ℝ)] =
          mirrorPolynomialPair μ c
            (fun i l => shiftProbe (t • Pi.single j 1 + coordinatePacketTransverse j y) (f i l))
            (fun i l => (coordinateFieldMirror j).reflectTest (f i l)) := by
  obtain ⟨ρ, hρ, hrepr⟩ :=
    exists_coordinate_halfSpace_joint_packet_measure_cone ν probe ha hw hm j c f hf hhalf
  refine ⟨ρ, hρ, differentiableOn_spectralTubeTransform _ hρ,
    fun _ hz => norm_spectralTubeTransform_le _ hρ hz, fun t ht y => ?_⟩
  rw [spectralTubeTransform_real]
  exact hrepr t ht y

end ConstructiveQFT.Model.Ising3D.ScalingLimit
