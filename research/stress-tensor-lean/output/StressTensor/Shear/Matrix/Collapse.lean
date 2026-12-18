module

public import StressTensor.Shear.Matrix.Single
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A pair inserted at scale r is compressed to the first fixed sphere
around its center by the *same* radial semigroup, at time -log (4r/b). -/

@[expose] public section
noncomputable section
namespace StressTensor.Shear.Element

open MeasureTheory UniqueCFT.Radial UniqueCFT.Coupling QFTInfra.Foundation Submodule
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open StressTensor.Joint.Probe
open Real (log)
open scoped Classical RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {μ : FieldLaw} {Δ b r s : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hcf : IsConformalField μ Δ) {m : Space μ} {z u : Point 2} {A F : Ambient μ}

theorem enlarged (hr : 0 < r) (hb : 4*r ≤ b) (hi : A ∈ localSpace μ (inside 4))
    (z : Point 2) :
    place hμ hcf.1 z r A ∈ localSpace μ (insideAt z b) := by
  refine localSpace_mono μ ?_ (place_local hμ hcf.1 z hr hi)
  rintro _ ⟨q,hq,rfl⟩
  change radius (r • q + z - z) < b
  rw [add_sub_cancel_right,radius_scale hr]
  exact (mul_lt_mul_of_pos_left (show radius q < 4 from hq) hr).trans_le
    ((mul_comm r 4).trans_le hb)

theorem project_smaller (hr : 0 < r) (hb : 4*r ≤ b) (hi : A ∈ localSpace μ (inside 4))
    (z : Point 2) :
    (sphereAt μ z b).starProjection (place hμ hcf.1 z r A) =
      place hμ hcf.1 z b (S hcf.1 (-log (4*r/b)) (shell hcf.1 4 A)).val := by
  have hb' : 0 < b := (mul_pos (by norm_num) hr).trans_le hb
  have ht : 0 ≤ -log (4*r/b) := neg_nonneg.mpr
    (Real.log_nonpos (by positivity) ((div_le_one hb').mpr hb))
  apply (unplace hμ hcf.1 z b).injective
  rw [← unplace_projection hμ hcf.1 z hb',unplace_place,compress hμ hcf ht (by norm_num) hi,
    shell_apply,unplace_apply,place_apply,shiftLp_add,neg_add_cancel,shiftLp_zero,
    ← move_add,← move_add]
  rw [Real.log_div (by positivity) hb'.ne',Real.log_mul (by norm_num) hr.ne',
    show log 4 + -(log 4 + log r - log b) = log b + -log r by ring]
  rfl

theorem mapped_cluster (hm : Mode hcf.1 Δ m) (hu : radius u < 2)
    (hr : 0 < r) (hb : 4*r ≤ b) (hs : 0 < s) (hd : s+s ≤ radius u)
    (hF : F ∈ localSpace μ (outsideAt z b)) :
    r^(2*Δ) * ⟪packet (μ := μ) (point hμ hcf.1 m z (r*s))
      (point hμ hcf.1 m (z+r • u) (r*s)),F⟫ =
    read hμ hcf.1 z b F (S hcf.1 (-log (4*r/b)) (pair hμ hcf.1 m u)) := by
  have hi := cluster_inside hμ hcf.1 hm hu hs hs hd
  have hb' : 0 < b := (mul_pos (by norm_num) hr).trans_le hb
  rw [← real_inner_smul_left,← place_cluster hμ hcf.1 hm z u hr hs,
    project_pair hμ hcf hb' (enlarged hμ hcf hr hb hi z) hF,
    project_smaller hμ hcf hr hb hi,read_apply,pair_width hμ hcf hm hu hs hs hd]

theorem pair_placed (hu : 0 < radius u) (hu' : radius u < 2) (hr : 0 < r)
    (hb : 4*r ≤ b) (hs : 0 < s) (hd : s+s ≤ radius u) (z : Point 2) :
    Placed {z} [z+r • u,z].toFinset b (r*s) := by
  have hr' := mul_pos hr hs
  have he : r*s + r*radius u ≤ b := by
    rw [← mul_add,mul_comm]
    exact (mul_le_mul_of_nonneg_right (by linarith : s + radius u ≤ 4) hr.le).trans hb
  have hf : r*s + r*s ≤ r*radius u := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left hd hr.le
  refine ⟨hr',?_,?_⟩
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact ⟨z,Finset.mem_singleton_self _,by rwa [add_sub_cancel_left,radius_scale hr]⟩
    · exact ⟨q,Finset.mem_singleton_self _,by
        rw [sub_self,show radius (0:Point 2) = 0 by simp [radius]]
        linarith only [hr',he,mul_pos hr hu]⟩
  intro q hq w hw hne
  simp at hq hw
  rcases hq with rfl | rfl <;> rcases hw with rfl | rfl
  · exact (hne rfl).elim
  · rwa [add_sub_cancel_left,radius_scale hr]
  · rw [radius_sub,add_sub_cancel_left,radius_scale hr]
    exact hf
  exact (hne rfl).elim

end StressTensor.Shear.Element
end
