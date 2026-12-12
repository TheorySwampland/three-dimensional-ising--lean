module

public import AtlasTangent.ClipDensity
public import AtlasTangent.Selection
public import ConstructiveQFT.Model.Ising3D.Definition
import NonzeroQFT.RegularityCut
import NonzeroQFT.HankelPacket

/-! Polynomial clustering for the same field as the fourth-order witness.
The cocompact filter is on spacetime, with no restriction on direction. -/

@[expose] public section
noncomputable section
namespace AtlasTangent

open ConstructiveQFT.Model.Ising3D.ScalingLimit ConstructiveQFT.OsterwalderSchraderAxiom
open Filter MeasureTheory
open scoped Topology

variable {ν : CriticalState} {N : ℕ → ℕ} {μ : FieldLaw}

/-- Remove the clips using the translation-uniform error bound from A. -/
theorem covariance_zero (ht : FourthTangent ν N μ) (hd : SelectedPointwiseDecay ν N)
    {n m : ℕ} (f : Fin n → RealTest) (g : Fin m → RealTest) :
    Tendsto (mixedMomentCovariance μ f g) (cocompact (Point 2)) (𝓝 0) := by
  obtain ⟨M, _, hr, he, _⟩ := ht.qft.2.2.1
  obtain ⟨C, _, herr⟩ := exists_uniform_clippedMomentCovariance_error hr he f g
  have hC : Tendsto (fun B : ℝ => C / B) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨B, hB, hsmall⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    (hC.eventually_lt_const (half_pos hε))).exists
  have hl := clipCluster ht.tangent ht.moments hd hr he (zero_le_one.trans hB) f g
  filter_upwards [Metric.tendsto_nhds.mp hl (ε / 2) (half_pos hε)] with v hv
  apply lt_of_le_of_lt (dist_triangle _ (clippedMomentCovariance μ B f g v) _)
  rw [Real.dist_eq (mixedMomentCovariance _ _ _ _)]
  exact (add_lt_add ((herr B hB v).trans_lt hsmall) hv).trans_eq (add_halves ε)

/-- A product of two monomials is a single mixed moment. -/
private theorem append_eq {n m : ℕ} (f : Fin n → RealTest) (g : Fin m → RealTest) :
    mixedMoment μ (Fin.append f g) =
      ∫ ω, (∏ i, ω (f i)) * ∏ j, ω (g j) ∂μ.toMeasure := by
  simp only [mixedMoment, Fin.prod_univ_add, Fin.append_left, Fin.append_right]

/-- Stationarity identifies the second marginal. The quantified family h in
the original problem is determined pointwise by g and the translation. -/
theorem polynomialCluster (ht : FourthTangent ν N μ) (hd : SelectedPointwiseDecay ν N) :
    ConstructiveQFT.Model.Ising3D.PolynomialCluster μ := by
  intro n m f g h hh
  have hshift (v : Point 2) : h v = fun i => shiftProbe v (g i) :=
    funext fun i => SchwartzMap.ext (hh v i)
  have hstationary := ht.tangent.translationInvariantMoments_reciprocalMesh
    (ν := ν) (N := N)
  have hlim := (covariance_zero ht hd f g).add_const (mixedMoment μ f * mixedMoment μ g)
  rw [zero_add] at hlim
  refine hlim.congr fun v => ?_
  rw [hshift, ← append_eq]
  change mixedMoment μ (Fin.append f (fun i => shiftProbe v (g i))) -
    mixedMoment μ f * mixedMoment μ (fun i => shiftProbe v (g i)) + _ = _
  rw [hstationary m g v, sub_add_cancel]

/-- Homogeneity of each mixed moment transports the clustering assertion
under a constant change of the field unit. -/
theorem polynomialCluster_smul
    (hμ : ConstructiveQFT.Model.Ising3D.PolynomialCluster μ) (c : ℝ) :
    ConstructiveQFT.Model.Ising3D.PolynomialCluster (μ.map (fun ω => c • ω)) := by
  intro n m f g h hh
  have hlim := (hμ n m f g h hh).const_mul (c ^ (n + m))
  change Tendsto _ _ (𝓝 (mixedMoment _ f * mixedMoment _ g))
  rw [mixedMoment_fieldLaw_smul, mixedMoment_fieldLaw_smul, mul_mul_mul_comm, ← pow_add]
  refine hlim.congr fun v => ?_
  rw [← append_eq, ← append_eq, mixedMoment_fieldLaw_smul]

end AtlasTangent
end
