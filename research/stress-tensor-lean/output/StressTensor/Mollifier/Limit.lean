module

public import StressTensor.Mollifier.Derivative
public import StressTensor.Mollifier.Jet
public import StressTensor.Bump.Main

/-! Approximation in any finite order fixed by a reading on a
single compact neighborhood of the test support. -/

@[expose] public section
noncomputable section
namespace StressTensor.Mollifier

open Filter MeasureTheory QFTInfra.Foundation Metric
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open ConstructiveQFT.Model.Ising3D.ScalingLimit (IsUnitBumpAt)
open scoped Topology ContDiff Pointwise

variable {H : Point 2 → Tensor} {L : (Point 2 → Tensor) → ℝ}
    {K : Set (Point 2)} {N : ℕ} {φ : RealTest} {δ : ℝ}

theorem common_support (hδ : 0 < δ) (hsub : tsupport H + closedBall 0 δ ⊆ K) :
    tsupport H ⊆ K := fun x hx =>
  hsub (Set.mem_add.mpr ⟨x,hx,0,mem_closedBall_self hδ.le,add_zero _⟩)

theorem Order.tendsto (ho : Order L K N) (hL : Linear L)
    (hH : IsTensorTest H) (hδ : 0 < δ) (hsub : tsupport H + closedBall 0 δ ⊆ K)
    {ψ : ℝ → RealTest} (hψ : ∀ r : ℝ, 0 < r → IsUnitBumpAt (ψ r) 0 r) :
    Tendsto (fun r => L (smear (ψ r) H)) (𝓝[>] 0) (𝓝 (L H)) := by
  obtain ⟨C,hC,hb⟩ := ho
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hc : 0 < C + 1 := by positivity
  have he : 0 < ε / (C + 1) := div_pos hε hc
  obtain ⟨d,hd,hd'⟩ := smear_estimate hH N he
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hd),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ)] with r hr hr' hr''
  have hu := hψ r hr
  have ht := smear_test hu hH
  have hk := (smear_support (hu.mono (le_of_lt hr'')) hH.1).trans hsub
  have h₁ := hb _ (test_sub ht hH 1) (support_sub hk (common_support hδ hsub) 1) _ he.le
  rw [Real.dist_eq,← one_mul (L H),← hL _ _ ht hH]
  refine lt_of_le_of_lt (h₁ ?_) ?_
  · intro i j n hn x
    simp only [one_smul,Matrix.sub_apply]
    rw [fun_iteratedFDeriv_sub_apply
      ((ht.2.2 i j).contDiffAt.of_le (by simp)) ((hH.2.2 i j).contDiffAt.of_le (by simp))]
    exact hd' _ (hu.mono (le_of_lt hr')) i j n hn x
  exact (mul_lt_mul_of_pos_right (lt_add_one C) he).trans_eq (mul_div_cancel₀ ε hc.ne')

theorem Order.bump (ho : Order L K N) (hL : Linear L)
    (hH : IsTensorTest H) (hδ : 0 < δ) (hsub : tsupport H + closedBall 0 δ ⊆ K) :
    Tendsto (fun r => L (smear (Bump.φ r) H)) (𝓝[>] 0) (𝓝 (L H)) :=
  ho.tendsto hL hH hδ hsub (fun _ hr => Bump.unit hr)

end StressTensor.Mollifier
end
