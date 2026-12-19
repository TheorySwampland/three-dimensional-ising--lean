module

public import StressTensor.Joint.Probe.Product
public import StressTensor.Shear.Matrix.Cluster
public import UniqueCFT.Lattice.Signed.Local
import UniqueCFT.Lattice.Signed.Proof
import UniqueCFT.Lattice.TwoPoint.Power
import UniqueCFT.Analysis.Signed.Vector
import UniqueCFT.Analysis.Signed.Convergence
import IsingI.Auxiliary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Decoupling one shrinking centered reading. The other readings may
collide with one another. Only a fixed gap from the first center matters. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.EvenPair.Decay

open Filter MeasureTheory UniqueCFT UniqueCFT.Radial UniqueCFT.Coupling
open QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology RealInnerProductSpace

open UniqueCFT.Signed
open Joint.Probe (packet packet_ae packet_local)

def Uniform (μ : FieldLaw) (F : ℝ → Ambient μ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ᵐ ω ∂μ.toMeasure, |F t ω| ≤ C

structure Centered (μ : FieldLaw) (x : Point 2) (F : ℝ → Ambient μ) : Prop where
  bound : Uniform μ F
  mean : ∀ᶠ t in 𝓝[>] (0 : ℝ), (∫ ω, F t ω ∂μ.toMeasure) = 0
  support : ∀ᶠ t in 𝓝[>] (0 : ℝ), F t ∈ localSpace μ (Metric.ball x (2*t))

structure Remote (μ : FieldLaw) (x : Point 2) (G : ℝ → Ambient μ) : Prop where
  bound : Uniform μ G
  support : ∃ R : ℝ, 0 < R ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ),
    G t ∈ localSpace μ {u | R ≤ dist u x}

variable {μ : FieldLaw} {x y : Point 2} {F G H : ℝ → Ambient μ}

theorem Uniform.capped (h : Uniform μ F) : ∀ᶠ t in 𝓝[>] (0 : ℝ), Bounded (F t) := by
  obtain ⟨C, _, hc⟩ := h
  exact hc.mono fun _ ht => ⟨C, ht⟩

theorem Uniform.packet (hf : Uniform μ F) (hg : Uniform μ G) :
    Uniform μ (fun t => Joint.Probe.packet (μ := μ) (F t) (G t)) := by
  obtain ⟨A, ha, hF⟩ := hf
  obtain ⟨B, hb, hG⟩ := hg
  refine ⟨A*B, mul_nonneg ha hb, ?_⟩
  filter_upwards [hF, hG] with t ht ht'
  filter_upwards [ht, ht', packet_ae (μ := μ) (F := F t) ⟨A,ht⟩ (G t)] with ω hu hv he
  rw [he, abs_mul]
  exact mul_le_mul hu hv (abs_nonneg _) ha

theorem Centered.remote (hy : Centered μ y G) (hxy : x ≠ y) : Remote μ x G := by
  have hd := dist_pos.mpr hxy
  refine ⟨hy.bound, dist x y / 2, half_pos hd, ?_⟩
  filter_upwards [hy.support, (tendsto_id.mono_left nhdsWithin_le_nhds).eventually_lt_const
    (show 0 < dist x y / 4 by positivity)] with t ht hs
  apply localSpace_mono μ _ ht
  intro u hu
  change dist x y / 2 ≤ dist u x
  change t < dist x y / 4 at hs
  have he := dist_triangle x u y
  rw [dist_comm x u] at he
  linarith only [hs, he, Metric.mem_ball.mp hu]

theorem Remote.packet (hf : Remote μ x F) (hg : Remote μ x G) :
    Remote μ x (fun t => Joint.Probe.packet (μ := μ) (F t) (G t)) := by
  obtain ⟨R, hr, hR⟩ := hf.support
  obtain ⟨S, hs, hS⟩ := hg.support
  refine ⟨hf.bound.packet hg.bound, min R S, lt_min hr hs, ?_⟩
  filter_upwards [hR, hS, hf.bound.capped] with t ht ht' hb
  exact packet_local hb (localSpace_mono μ (fun _ h => (min_le_left R S).trans h) ht)
    (localSpace_mono μ (fun _ h => (min_le_right R S).trans h) ht')

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {Δ : ℝ}
    (hμ : IsSubsequentialScalingLimit ν p a μ) (hs : IsScaleCovariant μ Δ) (hΔ : 0 < Δ)
include hμ hs hΔ

theorem cost_zero {K : CorrelationKernel} (hK : RepresentsSeparatedMoments μ K)
    {R : ℝ} (hR : 0 < R) :
    Tendsto (fun t : ℝ => Real.sqrt (radial K R / radial K (2*t))) (𝓝[>] 0) (𝓝 0) := by
  have ht : Tendsto (fun t : ℝ => 2*t) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using (show Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) from
      nhdsWithin_le_nhds).const_mul 2
  have hd : 0 < 2*Δ := by positivity
  have hl := ((ht.rpow_const (Or.inr hd.le)).const_mul (R ^ (-2*Δ))).sqrt
  rw [Real.zero_rpow hd.ne', mul_zero, Real.sqrt_zero] at hl
  refine hl.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have ht' : 0 < 2*t := by positivity
  rw [TwoPoint.radial_power hμ hs hK hR, TwoPoint.radial_power hμ hs hK ht',
    mul_div_mul_right _ _ (TwoPoint.radial_pos hμ hK zero_lt_one).ne', div_eq_mul_inv,
    ← Real.rpow_neg ht'.le, neg_mul, neg_neg]

theorem Centered.inner_zero (hf : Centered μ x F) (hg : Remote μ x G) :
    Tendsto (fun t => ⟪F t, G t⟫) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  obtain ⟨K, hK⟩ := EuclideanField.subsequential_limit_has_correlation_kernel ν p a μ hμ
  obtain ⟨b, C, ζ, _, hc, _, he⟩ := exists_local_determinant ν (Mixing.signedDeterminant ν)
  obtain ⟨A, ha, hF⟩ := hf.bound
  obtain ⟨B, _, hG⟩ := hg.bound
  obtain ⟨R, hr, hR⟩ := hg.support
  have hl := (((cost_zero hμ hs hΔ hK hr).const_mul C).mul_const A).mul_const B
  rw [mul_zero, zero_mul, zero_mul] at hl
  have ht : Tendsto (fun t : ℝ => b*(2*t)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using ((show Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) from
      nhdsWithin_le_nhds).const_mul 2).const_mul b
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hl
  filter_upwards [self_mem_nhdsWithin, ht.eventually_lt_const hr, hF, hG, hR, hf.mean, hf.support]
    with t (ht : 0 < t) ht' hb hb' hg' hz hf'
  have hu := Reading.of_vector hf'
  have hv := Reading.of_vector hg'
  have hd := (he hμ hK x (by positivity : 0 < 2*t) ht' _ _
    (fun _ h => (Metric.mem_ball.mp h).le) (fun _ h => h)).pair hu hv
  have hh := hd.2
  rw [Pair, cov_of_centered hz, integral_product] at hh
  rw [Real.norm_eq_abs]
  exact hh.trans (mul_le_mul
    (mul_le_mul_of_nonneg_left (hu.size_le hb) (mul_nonneg hc.le (Real.sqrt_nonneg _)))
    (hv.size_le hb') (size_nonneg _ _) (mul_nonneg (mul_nonneg hc.le (Real.sqrt_nonneg _)) ha))

/-- Extract the left leg from the product before applying the mixing estimate. -/
theorem Centered.product_zero (hf : Centered μ x F) (hg : Remote μ x G) (hh : Remote μ x H) :
    Tendsto (fun t => ⟪packet (μ := μ) (F t) (G t), H t⟫) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  refine (hf.inner_zero hμ hs hΔ (hg.packet hh)).congr' ?_
  filter_upwards [hf.bound.capped, hg.bound.capped] with t hf' hg'
  exact (Shear.Element.packet_inner hf' hg' _).symm

theorem Centered.product_zero' (hf : Centered μ x F) (hg : Remote μ x G) (hh : Remote μ x H) :
    Tendsto (fun t => ⟪packet (μ := μ) (G t) (F t), H t⟫) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  refine (hf.product_zero hμ hs hΔ hg hh).congr' ?_
  filter_upwards [hf.bound.capped, hg.bound.capped] with t hf' hg'
  exact congrArg (fun v => ⟪v, H t⟫) (Shear.Element.packet_swap hf' hg')

#check @Uniform
#print axioms Uniform
#check @Centered
#print axioms Centered
#check @Remote
#print axioms Remote
#check @Uniform.capped
#print axioms Uniform.capped
#check @Uniform.packet
#print axioms Uniform.packet
#check @Centered.remote
#print axioms Centered.remote
#check @Remote.packet
#print axioms Remote.packet
#check @cost_zero
#print axioms cost_zero
#check @Centered.inner_zero
#print axioms Centered.inner_zero
#check @Centered.product_zero
#print axioms Centered.product_zero
#check @Centered.product_zero'
#print axioms Centered.product_zero'

end StressTensor.IsingIII.EvenPair.Decay
end
