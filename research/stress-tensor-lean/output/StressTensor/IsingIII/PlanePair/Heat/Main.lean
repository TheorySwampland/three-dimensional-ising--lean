module

public import StressTensor.IsingIII.PlanePair.Heat.Fourth
public import StressTensor.IsingIII.RealTime.Unit.Plane
import IsingI.Auxiliary

/-! # Two sharp-time multiplications after any positive heat time

After a finite spatial partition each cell is smaller than the time
separation. The local comparison applies to the square of a cell
reading, since it is itself a local L² observation. This supplies the
weighted fourth moments before projecting to the true initial plane.
The two windows need not be disjoint.
-/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.PlanePair

open MeasureTheory Filter UniqueCFT UniqueCFT.GNS.Spectrum
open UniqueCFT.Diamond.Domain.Magnetic
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

attribute [local instance] Wick.plane_le

private theorem weighted_of_square {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}
    {f : Lp ℝ 2 ρ} {w : Lp ℂ 2 ρ} {C : ℝ}
    (h : MemLp (fun ω => f ω ^ 2) 2 ρ) (hj : Plane.JointBound (h.toLp _) w C) :
    WeightedSquare w f := by
  obtain ⟨z,hz,_⟩ := hj
  apply MemLp.ae_eq _ (Lp.memLp z).norm
  filter_upwards [hz,h.coeFn_toLp] with ω he he'
  change ‖z ω‖ = f ω ^ 2 * ‖w ω‖
  change z ω = (h.toLp _) ω • w ω at he
  rw [he, he', norm_smul, Real.norm_of_nonneg (sq_nonneg _)]

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
  {R : WightmanFamily 2}

/-- The receiving vector tests the fourth moment of every real spatial
trace, for the very same Euclidean law and reconstruction. -/
theorem weighted_trace (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hR : IsWightmanReconstruction μ R) (F : Plane.Profile) (u : Plane.trials)
    {t : ℝ} (ht : 0 < t) (x : GNS.space R) :
    WeightedSquare (Wick.receiving hμ hR t x) (F.limit hμ u) := by
  obtain ⟨K,hK⟩ := EuclideanField.subsequential_limit_has_correlation_kernel ν p a μ hμ
  let D := F.regular_radial hμ hK
  obtain ⟨L,B,hu⟩ := Plane.exists_placed u
  have hs (q) (hq : u.val q ≠ 0) : ‖q‖ ≤ L := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hu.support q hq
  obtain ⟨I,hI,c,v,_,hv,he⟩ := Plane.partition hu.pos (lt_min ht one_pos) (min_le_right _ _)
    u hu.bounded hs
  obtain ⟨C,_,hc⟩ := Plane.exists_cell_bound hμ hR
  rw [he, D.limit_sum v]
  apply WeightedSquare.sum _ _ (Lp.memLp _).aestronglyMeasurable
  intro i _
  have hv' : Plane.Placed (v i) (c i) t B :=
    ⟨ht, (hv i).bounded, fun q hq =>
      Metric.closedBall_subset_closedBall (min_le_left _ _) ((hv i).support q hq)⟩
  have hm := mem_lpMeas_iff_aestronglyMeasurable.mp (D.limit_cell hv')
  have hsq := trace_square hμ F (v i)
  have hlocal : hsq.toLp _ ∈ lpMeas ℝ ℝ (Coupling.localField (Plane.cell (c i) t)) 2 μ.toMeasure :=
    mem_lpMeas_iff_aestronglyMeasurable.mpr ((hm.pow 2).congr hsq.coeFn_toLp.symm)
  exact weighted_of_square hsq (hc ht (c i) _ hlocal x)

/-- A heat-regularized vector belongs to the domain of the ordered pair
of real sharp-time multiplications in the original magnetic Hilbert space. -/
theorem heat_pair (M : RealTime.Unit.Model μ R p)
    (hμ : IsSubsequentialScalingLimit ν p a (Probe.law μ p))
    (F : Plane.Profile) (u v : Plane.trials) {t : ℝ} (ht : 0 < t) (x : GNS.space R) :
    ∃ y z : GNS.space R, Plane.Product (F.limit hμ v)
      (M.identification hμ ((timeHeat R).T t x)) (M.identification hμ y) ∧
      Plane.Product (F.limit hμ u) (M.identification hμ y) (M.identification hμ z) := by
  obtain ⟨K,hK⟩ := EuclideanField.subsequential_limit_has_correlation_kernel ν p a _ hμ
  let D := F.regular_radial hμ hK
  have hm (w : Plane.trials) : AEStronglyMeasurable[Coupling.globalGerm]
      (F.limit hμ w) (Probe.law μ p).toMeasure :=
    lpMeas.aestronglyMeasurable (D.onTrials w)
  have hw (w : Plane.trials) : WeightedSquare (M.receiving hμ t x) (F.limit hμ w) :=
    weighted_trace hμ M.reconstruction F w ht (M.J x)
  obtain ⟨y,z,hy,hz⟩ := projected_pair (x := M.receiving hμ t x) (hm u) (hm v) (hw u) (hw v)
  refine ⟨(M.identification hμ).symm y, (M.identification hμ).symm z, ?_⟩
  rw [M.project hμ ht.le, LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]
  exact ⟨hy,hz⟩

end StressTensor.IsingIII.PlanePair
