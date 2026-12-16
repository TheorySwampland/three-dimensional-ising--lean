module

public import UniqueCFT.Lattice.Signed.SinhApproximation
import UniqueCFT.Lattice.Signed.Distance
import UniqueCFT.Lattice.Signed.RankOne

/-!
# Vanishing normalized magnetic minors

An outer-product approximation at arbitrary fixed precision controls
the determinant at the square of the magnetic scale.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mixing

open Filter IsingI.BoxHit QFTModel.Ising3D
open scoped Topology

private theorem minor_div (x y z w d : ℝ) :
    (x*w-y*z)/d^2 = x/d*(w/d)-y/d*(z/d) := by
  rw [sub_div,div_mul_div_comm,div_mul_div_comm,sq]

theorem SinhApproximation.determinant {ν : CriticalState} (hs : SinhApproximation ν) :
    SinhDeterminant ν := by
  intro p f g h k hf hg hh hk n m hn hm
  obtain ⟨C,_,hC⟩ := hs p f g h k hf hg hh hk n m hn hm
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  let δ := min 1 ((ε/2)/(4*C^2+2))
  have hd : 0 < δ := by unfold δ; positivity
  have hδ : δ * (4*C^2+2) ≤ ε/2 :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  filter_upwards [hC δ hd,hn.eventually (eventually_gt_atTop 0),
    (SignedPivot.far_tendsto hn hm).eventually (eventually_gt_atTop 0)] with i hi h₁ h₂
  obtain ⟨A,A',B,B',ha,ha',hb,hb',hx,hy,hz,hw⟩ := hi
  have he : (Real.sqrt (density ν (m i)) / Real.sqrt (density ν (n i)))^2 =
      density ν (m i) / density ν (n i) := by
    rw [div_pow,Real.sq_sqrt (density_pos ν h₂).le,Real.sq_sqrt (density_pos ν h₁).le]
  rw [Real.dist_eq,sub_zero,spinDet,← he,minor_div]
  exact (minor_of_outer_product (min_le_left _ _) ha ha' hb hb' hx hy hz hw).trans_lt
    (hδ.trans_lt (half_lt_self hε))

end UniqueCFT.Mixing
end
