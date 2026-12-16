module

public import UniqueCFT.Entropy.Planar.Partition.Bisection
import Mathlib.Tactic.Ring

/-! Every element of a concrete von Neumann algebra is a norm limit of
linear combinations of projections in that algebra. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar.Partition

open Filter
open scoped Topology
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Z : VonNeumannAlgebra H} {a : Op H}

/-- The span of the projections in a concrete algebra. -/
def projectionSpan (Z : VonNeumannAlgebra H) : Submodule ℂ (Op H) :=
  Submodule.span ℂ {p | p ∈ Z ∧ IsStarProjection p}

theorem sign_mem_span (ha : a ∈ Z) : sign a ∈ projectionSpan Z := by
  have hp : cut a ∈ projectionSpan Z := Submodule.subset_span ⟨cut_mem ha, cut_proj a⟩
  have hi : (1 : Op H) ∈ projectionSpan Z :=
    Submodule.subset_span ⟨one_mem _, IsStarProjection.one _⟩
  exact sub_mem hi (add_mem hp hp)

/-- The error after n dyadic steps is at most the initial norm times 2⁻ⁿ. -/
theorem approximate_self (ha : a ∈ Z) (h : IsSelfAdjoint a) (n : ℕ) :
    ∃ b ∈ projectionSpan Z, ‖a - b‖ ≤ ‖a‖ * (1 / 2 : ℝ) ^ n := by
  induction n generalizing a with
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | succ n ih =>
    let c := (‖a‖ / 2) • sign a
    have hc : c ∈ Z := by
      unfold c
      rw [← Complex.coe_smul]
      exact Z.smul_mem (sign_mem ha) _
    have hcs : c ∈ projectionSpan Z := by
      unfold c
      rw [← Complex.coe_smul]
      exact (projectionSpan Z).smul_mem _ (sign_mem_span ha)
    have hc' : IsSelfAdjoint c := IsSelfAdjoint.smul (by simp [IsSelfAdjoint]) (sign_self a)
    obtain ⟨b, hb, he⟩ := ih (sub_mem ha hc) (h.sub hc')
    refine ⟨c + b, add_mem hcs hb, ?_⟩
    rw [← sub_sub]
    apply he.trans
    apply (mul_le_mul_of_nonneg_right (bisect h) (by positivity : 0 ≤ (1 / 2 : ℝ) ^ n)).trans
    rw [pow_succ]
    exact le_of_eq (by ring)

theorem self_mem_closure (ha : a ∈ Z) (h : IsSelfAdjoint a) :
    a ∈ (projectionSpan Z).topologicalClosure := by
  change a ∈ closure (projectionSpan Z : Set (Op H))
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  have ht : Tendsto (fun n : ℕ => ‖a‖ * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := ‖a‖)).mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  obtain ⟨b, hb, he⟩ := approximate_self ha h n
  exact ⟨b, hb, by rw [dist_eq_norm]; exact he.trans_lt hn⟩

theorem mem_closure_span (ha : a ∈ Z) : a ∈ (projectionSpan Z).topologicalClosure := by
  have hr : (realPart a : Op H) ∈ Z := by
    rw [realPart_apply_coe, ← Complex.coe_smul]
    exact Z.smul_mem (add_mem ha (star_mem ha)) _
  have hi : (imaginaryPart a : Op H) ∈ Z := by
    rw [imaginaryPart_apply_coe, ← Complex.coe_smul]
    exact Z.smul_mem (Z.smul_mem (sub_mem ha (star_mem ha)) _) _
  rw [← realPart_add_I_smul_imaginaryPart a]
  exact add_mem (self_mem_closure hr (realPart a).property)
    ((projectionSpan Z).topologicalClosure.smul_mem _ (self_mem_closure hi (imaginaryPart a).property))

theorem commute_of_projections {x : Op H}
    (h : ∀ p ∈ Z, IsStarProjection p → Commute p x) : x ∈ Z.commutant := by
  apply VonNeumannAlgebra.mem_commutant_iff.mpr
  intro a ha
  have hc : IsClosed {b : Op H | b * x = x * b} :=
    isClosed_eq (continuous_id.mul continuous_const) (continuous_const.mul continuous_id)
  refine closure_minimal (s := (projectionSpan Z : Set (Op H))) ?_ hc (mem_closure_span ha)
  intro b hb
  change Commute b x
  change b ∈ Submodule.span ℂ {p | p ∈ Z ∧ IsStarProjection p} at hb
  induction hb using Submodule.span_induction with
  | mem p hp => exact h _ hp.1 hp.2
  | zero => exact Commute.zero_left _
  | add _ _ _ _ hu hv => exact hu.add_left hv
  | smul c _ _ hv => exact hv.smul_left c

end UniqueCFT.Entropy.Planar.Partition
end
