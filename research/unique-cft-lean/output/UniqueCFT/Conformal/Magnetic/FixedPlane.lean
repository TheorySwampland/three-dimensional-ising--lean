module

public import UniqueCFT.Conformal.Magnetic.PlaneDifference

/-! Return the symmetrized plane approximation to the original
Wightman space. The reality constraint is retained on its vacuum vector
in the plane representation, as needed for the signed heat estimate. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Magnetic

open Filter Coupling Entropy.Planar GNS.Spectrum.Wick StripWindow.Interior
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology InnerProductSpace

variable {μ : FieldLaw} {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {R : WightmanFamily 2} {hμ : IsSubsequentialScalingLimit ν p a μ}
    {hR : IsWightmanReconstruction μ R} {D : Records μ} {V : ℝ → Set ℂ}
    {g : ℝ → ℝ} {Y : ℝ → GNS.space R} {ε : ℝ}

private theorem transport_self {E H : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (e : E ≃ₗᵢ[ℂ] H) {T : E →L[ℂ] E} (h : IsSelfAdjoint T) :
    IsSelfAdjoint (e.conjStarAlgEquiv T) := by
  rw [IsSelfAdjoint,← map_star,h.star_eq]

theorem BoundedDerivative.fixed_plane
    (h : BoundedDerivative (GNS.vacuum R) (fun t => planeReading hμ hR D (V t)) g Y ε)
    (hy : ∀ᶠ t : ℝ in 𝓝[>] 0, (planeConjugation μ).act (identification hμ hR (Y t)) =
      identification hμ hR (Y t)) :
    ∃ B : ℝ → GNS.space R →L[ℂ] GNS.space R, ∃ C : ℝ, 0 < C ∧
      (∀ᶠ t : ℝ in 𝓝[>] 0, B t ∈ planeReading hμ hR D (V t) ∧ IsSelfAdjoint (B t) ∧
        ⟪GNS.vacuum R, B t (GNS.vacuum R)⟫_ℂ = 0 ∧
        ‖B t‖ ≤ C * g t * t ^ (-ε) * (1 + |Real.log t|) ∧
        (planeConjugation μ).act (identification hμ hR (B t (GNS.vacuum R))) =
          identification hμ hR (B t (GNS.vacuum R))) ∧
      Tendsto (fun t => B t (GNS.vacuum R) - Y t) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨B,C,hC,hB,ht⟩ := h.real_plane (ν := ν) hy
  let e := identification hμ hR
  have he : e (GNS.vacuum R) = vacuum globalGerm μ.toMeasure := identification_vacuum hμ hR
  have he' : e.symm (vacuum globalGerm μ.toMeasure) = GNS.vacuum R := by
    rw [← he,e.symm_apply_apply]
  have hb (t : ℝ) : e.symm.conjStarAlgEquiv (B t) (GNS.vacuum R) =
      e.symm (B t (vacuum globalGerm μ.toMeasure)) := by
    change e.symm (B t (e (GNS.vacuum R))) = _
    rw [he]
  refine ⟨fun t => e.symm.conjStarAlgEquiv (B t),C,hC,?_,?_⟩
  · filter_upwards [hB] with t hh
    obtain ⟨hm,hs,hv,hn,hf⟩ := hh
    refine ⟨represent_mem e.symm hm,?_,?_,(conjugated_norm_le e.symm _).trans hn,?_⟩
    · exact transport_self _ hs
    · rw [hb,← he',e.symm.inner_map_map,hv]
    · rw [hb]
      change (planeConjugation μ).act (e (e.symm _)) = e (e.symm _)
      rw [e.apply_symm_apply]
      exact hf
  · have hc := (e.symm.continuous.tendsto 0).comp ht
    rw [map_zero] at hc
    refine hc.congr fun t => ?_
    change e.symm (B t _ - e (Y t)) = _
    rw [map_sub,e.symm_apply_apply,hb]

end UniqueCFT.Magnetic
end
