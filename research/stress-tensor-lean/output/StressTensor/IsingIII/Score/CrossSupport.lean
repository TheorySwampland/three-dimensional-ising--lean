module

public import StressTensor.Shear.Fusion.Probe
public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Definition.MagneticLimit
import UniqueCFT.Field.RadialBump
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Unit-mass profiles at fixed, distinct centers may have different
shapes. After transport, their product shrinks to the center configuration. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Score

open MeasureTheory Filter Metric QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTInfra.WightmanAxiom (WightmanFamily)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (IsUnitBumpAt)
open StressTensor.Shear.Fusion (transport transport_apply)
open scoped Topology

/-- Dilation by a positive scale followed by translation preserves mass and
scales a support bound about the origin by the same factor. -/
theorem transport_bump {f : RealTest} {B : ℝ} (hf : IsUnitBumpAt f 0 B)
    (p : Point 2) {s : ℝ} (hs : 0 < s) :
    IsUnitBumpAt (transport p hs f) p (s * B) := by
  refine ⟨fun y => mul_nonneg (by positivity) (hf.nonneg _), ?_, ?_⟩
  · let : Measure.IsAddHaarMeasure (volume : Measure (Point 2)) :=
      Measure.pi.isAddHaarMeasure (fun _ : Fin 3 => (volume : Measure ℝ))
    have hd : Module.finrank ℝ (Point 2) = 3 := by simp [Point]
    simp only [transport_apply]
    rw [integral_const_mul, integral_sub_right_eq_self (fun y => f (s⁻¹ • y)),
      Measure.integral_comp_inv_smul volume (fun y => f y) s, hd,
      abs_of_pos (pow_pos hs 3), smul_eq_mul, hf.mass, mul_one, inv_mul_cancel₀ (by positivity)]
  intro y hy
  rw [Function.mem_support, transport_apply] at hy
  have hz := hf.support (right_ne_zero_of_mul hy)
  rw [mem_closedBall, dist_zero_right] at hz
  rw [mem_closedBall, dist_eq_norm]
  calc
    _ = ‖s • s⁻¹ • (y - p)‖ := by rw [smul_inv_smul₀ hs.ne']
    _ = s * ‖s⁻¹ • (y - p)‖ := by rw [norm_smul, Real.norm_of_nonneg hs.le]
    _ ≤ _ := mul_le_mul_of_nonneg_left hz hs.le

/-- The separated kernel is recovered from any finite family of compact,
nonnegative unit-mass profiles by sending their common scale to zero. -/
theorem transported_moment_tendsto {μ : FieldLaw} {K : CorrelationKernel} {n : ℕ}
    {x : Config 2 n} (hK : RepresentsSeparatedMoments μ K) (hx : Function.Injective x)
    (f : Fin n → RealTest) (hc : ∀ i, HasCompactSupport (f i : Point 2 → ℝ))
    (hn : ∀ i y, 0 ≤ f i y) (hm : ∀ i, (∫ y, f i y) = 1) :
    Tendsto (fun s : Set.Ioi (0 : ℝ) =>
      mixedMoment μ (fun i => transport (x i) s.property (f i))) atBot (𝓝 (K n x)) := by
  choose b hb using fun i => (hc i).isCompact.isBounded.subset_closedBall (0 : Point 2)
  obtain ⟨D, hD⟩ := (Set.finite_range b).bddAbove
  let B := max D 1
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hf (i : Fin n) : IsUnitBumpAt (f i) 0 B :=
    ⟨hn i, hm i, (subset_tsupport _).trans ((hb i).trans (closedBall_subset_closedBall
      ((hD (Set.mem_range_self i)).trans (le_max_left _ _))))⟩
  let F (s : Set.Ioi (0 : ℝ)) (i : Fin n) := transport (x i) s.property (f i)
  have hF (s : Set.Ioi (0 : ℝ)) (i : Fin n) : IsUnitBumpAt (F s i) (x i) (s.val * B) :=
    transport_bump (hf i) (x i) s.property
  have hs (s : Set.Ioi (0 : ℝ)) :
      tsupport (UniqueCFT.productWeight (F s)) ⊆ closedBall x (s.val * B) := by
    apply closure_minimal _ isClosed_closedBall
    intro y hy
    apply (dist_pi_le_iff (mul_pos s.property hB).le).mpr
    intro i
    exact (hF s i).support (Finset.prod_ne_zero_iff.mp (Function.mem_support.mp hy)
      i (Finset.mem_univ i))
  refine UniqueCFT.tendsto_mixed_moment_of_shrinking_support hK hx F
    (fun s y => Finset.prod_nonneg fun i _ => (hF s i).nonneg _) ?_ ?_ ?_
  · intro s
    unfold UniqueCFT.productWeight
    rw [integral_fintype_prod_volume_eq_prod]
    exact Finset.prod_eq_one fun i _ => (hF s i).mass
  · intro s
    exact (isCompact_closedBall x (s.val * B)).of_isClosed_subset (isClosed_tsupport _) (hs s)
  · intro U hU
    obtain ⟨ε, hε, hu⟩ := nhds_basis_closedBall.mem_iff.mp hU
    filter_upwards [eventually_le_atBot (⟨ε / B, div_pos hε hB⟩ : Set.Ioi (0 : ℝ))] with s h
    exact (hs s).trans ((closedBall_subset_closedBall ((le_div_iff₀ hB).mp h)).trans hu)

end StressTensor.IsingIII.Score
end
