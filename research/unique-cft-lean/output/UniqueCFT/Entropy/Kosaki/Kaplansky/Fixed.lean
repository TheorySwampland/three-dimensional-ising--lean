module

public import UniqueCFT.Entropy.Kosaki.Kaplansky.Orbit
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! An inverse of the graph transform on the open unit ball.
For a strict contraction `x`, the map `a ↦ x (1 + a* a) / 2` is a
strict contraction on the unit ball of the bicommutant. Its fixed
point recovers the exact target with its sharp norm bound. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Kosaki.Kaplansky

open Set Metric
open scoped NNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {S : StarSubalgebra ℝ (H →L[ℝ] H)} {x : H →L[ℝ] H}

def bicommutant (S : StarSubalgebra ℝ (H →L[ℝ] H)) : StarSubalgebra ℝ (H →L[ℝ] H) :=
  StarSubalgebra.centralizer ℝ (StarSubalgebra.centralizer ℝ (S : Set (H →L[ℝ] H)) : Set (H →L[ℝ] H))

theorem bicommutant_set (S : StarSubalgebra ℝ (H →L[ℝ] H)) :
    (bicommutant S : Set (H →L[ℝ] H)) = (S : Set (H →L[ℝ] H)).centralizer.centralizer := by
  rw [bicommutant, StarSubalgebra.coe_centralizer_centralizer,
    StarMemClass.star_coe_eq, Set.union_self]

def step (x a : H →L[ℝ] H) := (1/2 : ℝ) • (x * (1 + star a * a))

theorem step_mem (hx : x ∈ S) {a : H →L[ℝ] H} (ha : a ∈ S) : step x a ∈ S :=
  S.smul_mem (mul_mem hx (add_mem (one_mem S) (mul_mem (star_mem ha) ha))) _

theorem norm_step {a : H →L[ℝ] H} (ha : ‖a‖ ≤ 1) : ‖step x a‖ ≤ ‖x‖ := by
  have ho : ‖(1 : H →L[ℝ] H)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have he : ‖star a * a‖ ≤ 1 := by
    apply (norm_mul_le _ _).trans
    rw [show ‖star a‖ = ‖a‖ from ContinuousLinearMap.adjoint.norm_map _]
    exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans ha
  have hh : ‖1 + star a * a‖ ≤ 2 := (norm_add_le _ _).trans (by linarith only [ho, he])
  have hu := (norm_mul_le x _).trans (mul_le_mul_of_nonneg_left hh (norm_nonneg x))
  rw [step, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2)]
  linarith only [hu]

theorem step_lip (x a b : H →L[ℝ] H) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    dist (step x a) (step x b) ≤ ‖x‖ * dist a b := by
  have h₁ := norm_mul_le (star a) (a - b)
  have h₂ := norm_mul_le (star (a - b)) b
  rw [show ‖star a‖ = ‖a‖ from ContinuousLinearMap.adjoint.norm_map _] at h₁
  rw [show ‖star (a - b)‖ = ‖a - b‖ from ContinuousLinearMap.adjoint.norm_map _] at h₂
  have he : ‖star a * a - star b * b‖ ≤ 2 * ‖a - b‖ := by
    rw [show star a * a - star b * b = star a * (a - b) + star (a - b) * b by
      rw [star_sub, mul_sub, sub_mul, sub_add_sub_cancel]]
    refine (norm_add_le _ _).trans ?_
    rw [two_mul]
    exact add_le_add (h₁.trans (mul_le_of_le_one_left (norm_nonneg _) ha))
      (h₂.trans (mul_le_of_le_one_right (norm_nonneg _) hb))
  rw [dist_eq_norm, dist_eq_norm, step, step, ← smul_sub, ← mul_sub,
    add_sub_add_left_eq_sub, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2)]
  have hi := (norm_mul_le x _).trans (mul_le_mul_of_nonneg_left he (norm_nonneg x))
  linarith only [hi]

theorem fixed_in_bicommutant (hx : x ∈ (S : Set (H →L[ℝ] H)).centralizer.centralizer)
    (hn : ‖x‖ < 1) :
    ∃ a ∈ (S : Set (H →L[ℝ] H)).centralizer.centralizer, step x a = a := by
  rw [← bicommutant_set] at hx ⊢
  let K := {a : H →L[ℝ] H | a ∈ bicommutant S ∧ ‖a‖ ≤ 1}
  have hc : IsClosed K := by
    have hS : IsClosed (bicommutant S : Set (H →L[ℝ] H)) := by
      rw [bicommutant_set]; exact Set.isClosed_centralizer _
    exact hS.inter (isClosed_le continuous_norm continuous_const)
  have hm : MapsTo (step x) K K := fun _ ha => ⟨step_mem hx ha.1, (norm_step ha.2).trans hn.le⟩
  have hd : ContractingWith ‖x‖₊ (hm.restrict (step x) K K) := by
    refine ⟨hn, LipschitzWith.of_dist_le_mul (fun a b => ?_)⟩
    exact step_lip x _ _ a.property.2 b.property.2
  have hz : (0 : H →L[ℝ] H) ∈ K := ⟨zero_mem _, by simp⟩
  obtain ⟨a, ha, he, _⟩ := ContractingWith.exists_fixedPoint' hc.isComplete hm hd hz
    (edist_ne_top _ _)
  exact ⟨a, ha.1, he⟩

end UniqueCFT.Entropy.Kosaki.Kaplansky
end
