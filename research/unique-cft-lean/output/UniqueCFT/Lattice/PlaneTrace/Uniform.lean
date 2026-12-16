module

public import UniqueCFT.Lattice.PlaneTrace.Tree

/-!
# A uniform variance bound through all levels of the tree

At every level the ratio of the child's radius to the parent's is
2/5. Its power 3/2 is strictly greater than 1/4. This absorbs the four
diagonal terms after averaging, leaving room for the separated pairs.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.PlaneTrace

open Filter MeasureTheory Metric QFTInfra.Foundation PlaneRemoval
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

def weight (r : ℝ) := r ^ (3/2 : ℝ)

theorem weight_pos {r : ℝ} (hr : 0 < r) : 0 < weight r := Real.rpow_pos_of_pos hr _

theorem weight_shrink : 1/4 < weight shrink := by
  have h := shrink_pos
  have hw : weight shrink ^ 2 = shrink ^ 3 := by
    rw [weight, ← Real.rpow_mul_natCast h.le]
    norm_num
  apply lt_of_pow_lt_pow_left₀ 2 (weight_pos h).le
  rw [hw]
  norm_num [shrink]

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {μ : FieldLaw} {K : CorrelationKernel}

theorem radial_bound (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hK : RepresentsSeparatedMoments μ K) :
    ∃ D : ℝ, 0 < D ∧ ∀ r : ℝ, 0 < r → r ≤ 1 → radial K r ≤ D / weight r := by
  obtain ⟨β,C,_,hβ,hC,hb⟩ := TwoPoint.radial_power_lower ν
  refine ⟨C * radial K 1,mul_pos hC (TwoPoint.radial_pos hμ hK zero_lt_one),?_⟩
  intro r hr hs
  have h := hb hμ hK r 1 hr hs
  rw [div_one] at h
  rw [le_div_iff₀ (weight_pos hr),mul_comm]
  exact (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge hr hs hβ.le)
    (TwoPoint.radial_pos hμ hK hr).le).trans h

/-- An arbitrary depth and an arbitrary center use the same bound. -/
theorem thin_uniform (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hK : RepresentsSeparatedMoments μ K) :
    ∃ A : ℝ, 0 < A ∧ ∀ (n : ℕ) (x : Point 2) (r : ℝ), 0 < r → r ≤ 1 →
      ∃ f : RealTest, Thin f x r (shrink^n*r) ∧ second μ f ≤ A / weight r := by
  obtain ⟨D,hD,hd⟩ := radial_bound hμ hK
  obtain ⟨E,hE,he⟩ := bump_bound hμ hK
  have hq := sub_pos.mpr weight_shrink
  let A := max (E*D) (D / (weight shrink - 1/4))
  have hA : 0 < A := (mul_pos hE hD).trans_le (le_max_left _ _)
  have hrec : A/4 + D ≤ A * weight shrink := by
    have h : D ≤ A * (weight shrink - 1/4) := (div_le_iff₀ hq).mp (le_max_right _ _)
    linarith only [h]
  refine ⟨A,hA,?_⟩
  intro n
  induction n with
  | zero =>
    intro x r hr hs
    rw [pow_zero,one_mul]
    have hb := bump_unit x r hr
    refine ⟨bump x r hr,⟨hb,?_⟩,?_⟩
    · exact fun y hy => (dist_pi_le_iff hr.le).mp (mem_closedBall.mp (hb.support hy)) 0
    · refine (he x r hr).trans ((mul_le_mul_of_nonneg_left (hd r hr hs) hE.le).trans ?_)
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (le_max_left _ _) (weight_pos hr).le
  | succ n ih =>
    intro x r hr hs
    have hp := mul_pos shrink_pos hr
    have hu := (mul_le_of_le_one_left hr.le shrink_lt.le).trans hs
    choose f hf hb using fun i => ih (child x r i) _ hp hu
    have hz : shrink^(n+1)*r = shrink^n*(shrink*r) := by rw [pow_succ,mul_assoc]
    rw [hz]
    refine ⟨blend f,Thin.blend hr hf,(blend_bound hμ hK hr hf hb).trans ?_⟩
    refine (add_le_add_right (hd _ hp hu) _).trans ?_
    have hm : weight (shrink*r) = weight shrink * weight r :=
      Real.mul_rpow shrink_pos.le hr.le
    have hw := weight_pos hr
    have hw' := weight_pos shrink_pos
    rw [hm]
    calc
      _ = (A/4 + D) / (weight shrink * weight r) := by ring
      _ ≤ (A * weight shrink) / (weight shrink * weight r) :=
        div_le_div_of_nonneg_right hrec (by positivity)
      _ = _ := by field_simp

end UniqueCFT.PlaneTrace
end
