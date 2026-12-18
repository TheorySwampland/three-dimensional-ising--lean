module

public import StressTensor.RadialAnalytic.Probe
public import StressTensor.Shear.Matrix.Vacuum
import UniqueCFT.Conformal.DistributionMoment
import UniqueCFT.Conformal.Flow
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! Identify the coefficient of a separated two-point law with the
squared norm of the magnetic sphere vector. The two small windows are
removed in succession, without requiring a uniform convergence rate
for exterior projection. -/

@[expose] public section
noncomputable section
namespace StressTensor.Shear.Element

open Filter MeasureTheory QFTInfra.Foundation UniqueCFT.Radial
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit (IsUnitBumpAt)
open Joint Fusion
open UniqueCFT (wardProduct tsupport_wardProduct hasCompactSupport_wardProduct
  contDiff_wardProduct integral_wardProduct isOpen_distinct_config)
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ τ r s b : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ) (hcf : IsConformalField μ Δ)
    {hm : Lower.Magnetic μ Δ} {V : Point 2 → ℝ → Ambient μ} {K : CorrelationKernel}
    {x y : Point 2}

theorem bumps_approximate {n : ℕ} {z : Config 2 n} (hK : RepresentsSeparatedMoments μ K)
    (hz : Function.Injective z) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ f : Fin n → RealTest, (∀ i, IsUnitBumpAt (f i) (z i) δ) →
      |mixedMoment μ f - K n z| ≤ ε := by
  have ho := (isOpen_distinct_config n).mem_nhds hz
  have ht := ((hK.choose_spec.2 n).1.contDiffAt ho).continuousAt
  obtain ⟨δ,hδ,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (Filter.Eventually.and (show ∀ᶠ y in 𝓝 z, Function.Injective y from ho)
      (Metric.tendsto_nhds.mp ht ε hε))
  refine ⟨δ,hδ,fun f hf => ?_⟩
  have hc := hasCompactSupport_wardProduct (f := f) fun i => (hf i).hasCompactSupport
  have hs : tsupport (wardProduct f) ⊆ Metric.closedBall z δ := by
    intro u hu
    apply Metric.mem_closedBall.mpr
    apply (dist_pi_le_iff hδ.le).mpr
    exact fun i => Metric.mem_closedBall.mp ((closure_minimal (hf i).support
      Metric.isClosed_closedBall) (tsupport_wardProduct f hu i))
  obtain ⟨hi,he⟩ := integral_wardProduct hK hc fun u hu => (hb (hs hu)).1
  have hu (c : ℝ) : (∫ u, c * wardProduct f u) = c := by
    unfold wardProduct
    rw [integral_const_mul,integral_fintype_prod_volume_eq_prod]
    simp only [fun i => (hf i).mass,Finset.prod_const_one,mul_one]
  have hp : Integrable (wardProduct f) volume :=
    (contDiff_wardProduct _).continuous.integrable_of_hasCompactSupport hc
  rw [← he, ← hu (K n z), ← integral_sub hi (hp.const_mul _)]
  refine (abs_integral_le_integral_abs).trans (le_trans ?_ (hu ε).le)
  apply integral_mono (hi.sub (hp.const_mul _)).abs (hp.const_mul ε)
  intro u
  change |K n u * wardProduct f u - K n z * wardProduct f u| ≤ ε * wardProduct f u
  by_cases h : u ∈ tsupport (wardProduct f)
  · have hu' : 0 ≤ wardProduct f u := Finset.prod_nonneg fun i _ => (hf i).nonneg _
    have hd := (hb (hs h)).2
    rw [Real.dist_eq] at hd
    rw [← sub_mul,abs_mul,abs_of_nonneg hu']
    exact mul_le_mul_of_nonneg_right hd.le hu'
  simp [image_eq_zero_of_notMem_tsupport h]

theorem MagneticProbes.limit_point (hp : MagneticProbes hm V τ)
    {f : ℕ → RealTest} (hf : Pinches x f) (hr : 0 < r)
    {G : Ambient μ} (hG : G ∈ localSpace μ (outsideAt x r)) :
    Tendsto (fun n => ⟪probe hm (f n),G⟫) atTop (𝓝 ⟪point hμ hcf.1 (unit V τ) x r,G⟫) := by
  rw [hp.point_pair hμ hcf hr hG]
  exact hp.limit hf r hr G hG

theorem MagneticProbes.separated_pair (hp : MagneticProbes hm V τ)
    (hK : RepresentsSeparatedMoments μ K) (hr : 0 < r) (hs : 0 < s)
    (hsep : r+s ≤ radius (x-y)) :
    ⟪point hμ hcf.1 (unit V τ) x r,point hμ hcf.1 (unit V τ) y s⟫ =
      K 2 ![x,y] := by
  have hxy : x ≠ y := by
    rintro rfl
    simp only [sub_self,radius_is_norm,WithLp.toLp_zero,norm_zero] at hsep
    linarith
  have hi : Function.Injective (![x,y] : Fin 2 → Point 2) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact (hxy hij).elim
    · exact (hxy hij.symm).elim
    rfl
  obtain ⟨f,hf⟩ := exists_pinches x
  obtain ⟨g,hg⟩ := exists_pinches y
  have hy : y ∈ outsideAt x r := by
    change r < radius (y-x)
    rw [radius_sub]; linarith
  have ho : IsOpen (outsideAt x r) := by apply isOpen_lt continuous_const; unfold radius; fun_prop
  obtain ⟨ρ,hρ,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hy)
  have hx := localSpace_mono μ (separated_ball
    (show s+r ≤ radius (y-x) by rw [add_comm,radius_sub]; exact hsep))
    (point_inside hμ hcf.1 (unit V τ) x hr)
  rw [real_inner_comm]
  apply sub_eq_zero.mp
  apply abs_nonpos_iff.mp
  apply le_of_forall_pos_le_add
  intro ε hε
  rw [zero_add]
  obtain ⟨δ,hδ,hd⟩ := bumps_approximate hK hi hε
  apply le_of_tendsto ((hp.limit_point hμ hcf hg hs hx).sub_const _).abs
  filter_upwards [hg δ hδ,hg ρ hρ] with j hj hj'
  have hjx := probe_local hm hj'.hasCompactSupport
    ((closure_minimal hj'.support Metric.isClosed_closedBall).trans hb)
  rw [real_inner_comm]
  apply le_of_tendsto ((hp.limit_point hμ hcf hf hr hjx).sub_const _).abs
  filter_upwards [hf δ hδ] with i hi'
  rw [probe_inner]
  apply hd
  intro k
  fin_cases k
  · exact hi'
  exact hj

include hμ hcf in
theorem MagneticProbes.unit_norm_sq (hp : MagneticProbes hm V τ)
    (hK : RepresentsSeparatedMoments μ K) (hk : Lower.PairPower K Δ b) :
    ‖unit V τ‖^2 = b := by
  let z := axis 0
  have hz := radius_axis 0
  have hz' : radius (0-z) = 1 := by rw [radius_sub,sub_zero]; exact hz
  have hn : (0:Point 2) ≠ z := by
    intro he
    rw [he,sub_self] at hz'
    simp [radius] at hz'
  have h := hp.separated_pair hμ hcf (x := 0) (y := z) hK
    (show (0:ℝ)<1/2 by norm_num) (show (0:ℝ)<1/2 by norm_num) (by rw [hz']; norm_num)
  rw [point_two hμ hcf (hp.mode hμ hcf) (hp.reflect hμ hcf) (by norm_num)
    (by show (1/2:ℝ) ≤ radius (axis 0)/2; rw [hz]),hk _ _ hn,hz',Real.one_rpow,one_mul,
    show radius z = 1 from hz,Real.one_rpow,mul_one] at h
  exact h

end StressTensor.Shear.Element
end
