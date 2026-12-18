module

public import StressTensor.Shear.Matrix.Probe
public import StressTensor.Shear.Matrix.Bound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A unit magnetic state is obtained by projecting at radius one.
Its homogeneity and rotational invariance follow from transporting
shrinking windows, independently of all stress information. -/

@[expose] public section
noncomputable section
namespace StressTensor.Shear.Element

open MeasureTheory Filter UniqueCFT.Radial UniqueCFT.Coupling QFTInfra.Foundation Submodule
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.Joint StressTensor.Shear.Fusion
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {μ μ₀ : FieldLaw} {Δ r τ : ℝ} {z : ℝ → NormalizationFactor} {R : WightmanFamily 2}
    {V : Point 2 → ℝ → Ambient μ} {x : Point 2} {f : ℕ → RealTest}
    (hμ : IsSubsequentialScalingLimit ν p a μ) (hcf : IsConformalField μ Δ)
    {hm : Lower.Magnetic μ Δ} {G : Ambient μ}

def unit (V : Point 2 → ℝ → Ambient μ) (τ : ℝ) : Space μ :=
  (sphere μ).orthogonalProjectionOnto (τ • V 0 (1/4))

include hμ hcf in
theorem MagneticProbes.unit_pair (hp : MagneticProbes hm V τ)
    (hG : G ∈ localSpace μ (outside 1)) :
    ⟪(unit V τ).val,G⟫ = ⟪τ • V 0 (1/4),G⟫ := by
  have hi : τ • V 0 (1/4) ∈ localSpace μ (inside 1) := by
    apply Submodule.smul_mem
    refine localSpace_mono μ ?_ ((hp.law 0).inside _ (1/2) (by norm_num) (by norm_num))
    intro y hy
    rw [Metric.mem_ball,dist_zero_right] at hy
    exact (radius_bound y).trans_lt (by linarith)
  rw [separation hμ hcf _ hi _ hG,← inner_starProjection_left_eq_right,
    starProjection_eq_self_iff.mpr ((sphere μ).starProjection_apply_mem _)]
  rfl

include hμ hcf in
theorem MagneticProbes.unit_limit (hp : MagneticProbes hm V τ)
    (hf : Pinches 0 f) (hG : G ∈ localSpace μ (outside 1)) :
    Tendsto (fun n => ⟪probe hm (f n),G⟫) atTop (𝓝 ⟪(unit V τ).val,G⟫) := by
  rw [hp.unit_pair hμ hcf hG]
  exact hp.limit hf 1 one_pos G (by rwa [outsideAt_zero])

theorem MagneticProbes.point_pair (hp : MagneticProbes hm V τ) (hr : 0 < r)
    (hG : G ∈ localSpace μ (outsideAt x r)) :
    ⟪point hμ hcf.1 (unit V τ) x r,G⟫ = ⟪τ • V x (r/4),G⟫ := by
  obtain ⟨f,hf⟩ := exists_pinches 0
  have hg := unplace_outside hμ hcf.1 hr hG
  have ht := hp.unit_limit hμ hcf hf hg
  have ht' := pinch_transport hf x hr
  rw [smul_zero,add_zero] at ht'
  have he := (place hμ hcf.1 x r).inner_map_map (unit V τ).val (unplace hμ hcf.1 x r G)
  rw [place_unplace] at he
  rw [point,real_inner_smul_left,he]
  refine tendsto_nhds_unique ((ht.const_mul ((r^Δ)⁻¹)).congr fun n => ?_)
    (hp.limit ht' r hr G hG)
  rw [← (place hμ hm.scale x r).inner_map_map,place_unplace,probe_transport hμ hm x hr,
    real_inner_smul_left,inv_mul_cancel_left₀ (Real.rpow_pos_of_pos hr Δ).ne']

include hμ in
theorem MagneticProbes.mode (hp : MagneticProbes hm V τ) :
    Mode hcf.1 Δ (unit V τ) := by
  intro t ht
  let r := Real.exp (-t)
  have hr : 0 < r := Real.exp_pos _
  have hb : r ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  apply ext_inner_right ℝ
  intro v
  have hg : v.val ∈ localSpace μ (outsideAt 0 1) := by
    rw [outsideAt_zero]
    exact below_outside μ v.property
  have hg' : v.val ∈ localSpace μ (outsideAt 0 r) :=
    localSpace_mono μ (fun _ h => hb.trans_lt h) hg
  obtain ⟨f,hf⟩ := exists_pinches 0
  have he := tendsto_nhds_unique (hp.limit hf r hr _ hg')
    (hp.unit_limit hμ hcf hf (below_outside μ v.property))
  rw [← hp.point_pair hμ hcf hr hg',point,place_apply,shiftLp_zero,real_inner_smul_left] at he
  rw [S_inner,real_inner_smul_left (unit V τ) v (Real.exp (-t*Δ))]
  rw [← show ⟪(unit V τ).val,v.val⟫ = ⟪unit V τ,v⟫ from rfl,← he]
  simp only [r,Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp,neg_neg,
    mul_inv_cancel_left₀ (Real.exp_pos _).ne']

include hcf in
theorem MagneticProbes.reflect (hp : MagneticProbes hm V τ) (y : Point 2) :
    reflect hμ y (unit V τ) = unit V τ := by
  obtain ⟨f,hf⟩ := exists_pinches 0
  have hg := pinch_reflect hf y
  rw [mirror_zero] at hg
  apply ext_inner_right ℝ
  intro v
  rw [← (UniqueCFT.Radial.reflect hμ y).inner_map_map
    (UniqueCFT.Radial.reflect hμ y _) v,reflect_twice]
  refine tendsto_nhds_unique ((hp.unit_limit hμ hcf hf
      (below_outside μ (UniqueCFT.Radial.reflect hμ y v).property)).congr fun n => ?_)
    (hp.unit_limit hμ hcf hg (below_outside μ v.property))
  rw [reflect_val,← (reflectLp hμ y).inner_map_map _ (reflectLp hμ y v.val),
    reflectLp_twice,probe_reflect]
  rfl

end StressTensor.Shear.Element
end
