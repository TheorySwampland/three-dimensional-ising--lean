module

public import NonzeroQFT.SpectralPacketJoint

/-! The undelayed joint energy and transverse momentum law on a native half-space. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open MeasureTheory Set OsterwalderSchraderAxiom

local notation "P" => EuclideanSpace ℝ (Fin 2)

/-- A polynomial smeared on the positive half-space has a single positive joint
energy and momentum measure for all forward normal and transverse translations. -/
theorem exists_halfSpace_joint_packet_measure (ν : CriticalState) (p : NormalizationProbe)
    {a : ℕ → ℝ} {μ : FieldLaw} (ha : IsMesh a) (hw : WeightedCorrelationGrowth ν p a)
    (hm : ProbeMomentsConverge ν p a μ) (m : FieldMirror) {v : Point 2} (hv : PacketNormal m v)
    (transverse : P →L[ℝ] Point 2) (hy : ∀ y : P, m.reflect (transverse y) = transverse y)
    {k : ℕ} {n : Fin k → ℕ} (c : Fin k → ℂ) (f : (i : Fin k) → Fin (n i) → RealTest)
    (hf : ∀ i j x, m.level x ≤ 0 → f i j x = 0) :
    ∃ σ : FiniteMeasure (ℝ × P), (∀ᵐ q ∂σ.toMeasure, 0 ≤ q.1) ∧
      ∀ t : ℝ, 0 ≤ t → ∀ y : P, packetEnergyFourier σ t y =
        mirrorPolynomialPair μ c (fun i j => shiftProbe (t • v + transverse y) (f i j))
          (fun i j => m.reflectTest (f i j)) := by
  let K (t : ℝ) (y : P) (_ _ : Unit) := mirrorPolynomialPair μ c
    (fun i j => shiftProbe (t • v + transverse y) (f i j))
    (fun i j => m.reflectTest (f i j))
  have hside (s : ℝ) (hs : 0 ≤ s) (y : P) (i : Fin k) (j : Fin (n i))
      (x : Point 2) (hx : m.level x ≤ 0) :
      shiftProbe (s • v + transverse y) (f i j) x = 0 := by
    rw [shiftProbe_apply]
    apply hf
    rw [hv.level_sub, hv.level_add, hv.level_smul, hv.level_eq_zero_of_fixed (hy y), add_zero]
    exact sub_nonpos.mpr (hx.trans (mul_nonneg hs hv.positive.le))
  have hT := translationInvariantMoments_of_tangent ν p ha hw hm
  have hI (l : ℕ) (g : Fin l → RealTest) := (hm l g).1
  have hRP : HasPolynomialMirrorPositivity μ m.level m.reflect :=
    m.tangent_polynomialPositivity ν.property ha.1 hm
  have hpos : HasSpatialPacketPositivity K := by
    intro ι _ d s hs y g
    have h := spatial_polynomialPacket_gram m hT hRP hI c d (fun _ : ι => f)
      (fun i => s i • v + transverse (y i)) (fun i => hside (s i) (hs i) (y i))
    have hdisp (i j : ι) : (s j • v + transverse (y j)) - m.reflect (s i • v + transverse (y i)) =
        (s i + s j) • v + transverse (y j - y i) := by
      simpa only [zero_div, zero_add, map_sub] using
        m.delayed_displacement hv.reflected 0 (s i) (s j) (transverse (y i))
          (transverse (y j)) (hy (y i))
    simpa only [K, hdisp] using h
  have hE : HasSpatialPacketEnergies K := by
    intro ι _ d y g
    obtain ⟨ρ, hρ⟩ := exists_spatial_polynomialPacket_energy ν p ha hw hm m hv.isForwardNormal
      c d (fun _ : ι => f) (fun i => transverse (y i))
      (fun i => by simpa only [zero_smul, zero_add] using hside 0 le_rfl (y i))
    refine ⟨ρ, fun t ht => ?_⟩
    simpa only [K, hy, add_sub_assoc, map_sub] using hρ t ht
  let F (b : Bool) (i : Fin k) (j : Fin (n i)) :=
    if b then f i j else m.reflectTest (f i j)
  have hK (t : ℝ) (y : P) : packetMatrixQuadratic K (fun _ => 1) t y =
      spectralPacketCorrelation μ c F (t • v + transverse y) false true := by
    simp [packetMatrixQuadratic, K, spectralPacketCorrelation, F]
  have hc : Continuous (fun w : ℝ × P => packetMatrixQuadratic K (fun _ => 1) w.1 w.2) := by
    simp only [hK]
    exact (continuous_spectralPacketCorrelation_of_tangent ha hw hm c F false true).comp
      ((continuous_fst.smul continuous_const).add (transverse.continuous.comp continuous_snd))
  obtain ⟨B, hB⟩ := exists_bound_spectralPacketCorrelation_of_tangent ν p ha hw hm c F
  obtain ⟨ρ, hρ⟩ := exists_packetPowerFourier_of_spatialPacket hpos hE (fun _ => 1) hc
    ⟨B, fun t y => (hK t y) ▸ hB (t • v + transverse y) false true⟩
  have hcont : ContinuousWithinAt (fun t => packetPowerFourier ρ t 0) (Ici 0) 0 :=
    ((hc.comp (continuous_id.prodMk continuous_const)).continuousWithinAt).congr_of_mem
      (fun t ht => hρ t ht 0) le_rfl
  refine ⟨packetEnergyMeasure ρ, ae_nonneg_packetEnergyMeasure ρ, fun t ht y => ?_⟩
  rw [packetEnergyFourier_packetEnergyMeasure ρ hcont t y, hρ t ht y, hK]
  simp [spectralPacketCorrelation, F]

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
