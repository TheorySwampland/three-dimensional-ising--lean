module

public import UniqueCFT.Conformal.Domain.PlaneCutoff

/-! A bounded algebra commuting with the time translates of local
plane multipliers commutes with every magnetic field localized in
the corresponding spacetime cylinder. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum.Wick

open QFTInfra.Foundation QFTInfra.WightmanAxiom QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory Coupling Entropy.Planar UniqueCFT.Geometry
open Diamond.Domain.Magnetic

attribute [local instance] plane_le

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {R : WightmanFamily 2} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hR : IsWightmanReconstruction μ R)

theorem localAlg_of_readings {N : VonNeumannAlgebra (GNS.space R)}
    {K : Set ℂ} {I : Set ℝ} {O : Set (Point 2)}
    (h : ∀ z ∈ O, Plane.planar (Plane.foot z) ∈ K ∧ z 0 ∈ I)
    (hmem : ∀ s ∈ I, ∀ M ∈ readings globalGerm (localGerm K) μ.toMeasure,
      (Edge.clock R).U s * (identification hμ hR).symm.conjStarAlgEquiv M *
        (Edge.clock R).U (-s) ∈ N) :
    Edge.localAlg R O ≤ N := by
  let D := traceProfile hμ
  apply D.localAlg_of_translated hR
  intro f hf s n
  let M := (Plane.record (D.reading.measurable f s) n).op
  change (Edge.clock R).U s * (identification hμ hR).symm.conjStarAlgEquiv M *
    (Edge.clock R).U (-s) ∈ N
  by_cases hs : s ∈ I
  · apply hmem s hs
    apply D.cutoff_mem_readings hf.1
    intro x hx
    have hh := (h _ (hf.2 (Plane.section_support f s hx))).1
    rwa [Plane.foot_join] at hh
  · have hz : D.reading.value f s = 0 := by
      apply Plane.reading_zero_of_no_section
      intro z hz he
      exact hs (he ▸ (h z (hf.2 hz)).2)
    rw [show M = 0 from Plane.cutoff_op_zero D.reading hz n,map_zero,mul_zero,zero_mul]
    exact zero_mem _

theorem cylinder_commutant (N : VonNeumannAlgebra (GNS.space R))
    {K : Set ℂ} {I : Set ℝ} {U : Set Wedge.Point}
    (h : ∀ p ∈ U, planeSwap (Pulse.position p) ∈ K ∧ Pulse.time p ∈ I)
    (hcom : ∀ s ∈ I, ∀ M ∈ readings globalGerm (localGerm K) μ.toMeasure,
      ∀ X ∈ N, Commute X ((Edge.clock R).U s *
        (identification hμ hR).symm.conjStarAlgEquiv M * (Edge.clock R).U (-s))) :
    N ≤ (Edge.localAlg R (Diamond.nullFrame ⁻¹' U)).commutant := by
  have hi : Edge.localAlg R (Diamond.nullFrame ⁻¹' U) ≤ N.commutant := by
    apply localAlg_of_readings hμ hR (K := K) (I := I)
    · intro z hz
      have h' := h _ hz
      have he := Plane.planar_nullFrame (z 0) (Plane.foot z)
      rw [Plane.join_foot] at he
      rw [← he,← Plane.time_nullFrame z]
      exact h'
    · exact fun s hs M hm => VonNeumannAlgebra.mem_commutant_iff.mpr
        fun X hX => hcom s hs M hm X hX
  intro X hX
  exact VonNeumannAlgebra.mem_commutant_iff.mpr fun Y hY =>
    (VonNeumannAlgebra.mem_commutant_iff.mp (hi hY) _ hX).symm

theorem localAlg_commutant (N : VonNeumannAlgebra (GNS.space R)) (b : ℂ)
    {r T : ℝ} (_hr : 0 < r) (_ht : 0 < T) (U : Set Wedge.Point) (_ho : IsOpen U)
    (h : ∀ p ∈ U, ‖Pulse.position p - b‖ < r ∧ |Pulse.time p| < T)
    (hcom : ∀ s : ℝ, |s| < T →
      ∀ M ∈ readings globalGerm (localGerm (Metric.ball (planeSwap b) r)) μ.toMeasure,
      ∀ X ∈ N, Commute X ((GNS.timeGroup R Diamond.time).U s *
        (identification hμ hR).symm.conjStarAlgEquiv M * (GNS.timeGroup R Diamond.time).U (-s))) :
    N ≤ (Edge.localAlg R (Diamond.nullFrame ⁻¹' U)).commutant := by
  refine cylinder_commutant hμ hR N (K := Metric.ball (planeSwap b) r)
    (I := {s | |s| < T}) (fun p hp => ⟨?_,(h p hp).2⟩) hcom
  rw [Metric.mem_ball,planeSwap_isometry.dist_eq,dist_eq_norm]
  exact (h p hp).1

end UniqueCFT.GNS.Spectrum.Wick
end
