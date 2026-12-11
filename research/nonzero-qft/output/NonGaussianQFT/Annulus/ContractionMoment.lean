module

public import NonGaussianQFT.Annulus.Step
public import NonGaussianQFT.Annulus.VisitBasic

/-! The first two moments of a shell count under the avoidance-weighted source mass.
A single marking step retains at least half of that mass. The loss controls the first
moment up to a quadratic error. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.Annulus

open Grid

variable (m : Mark) (ν : CriticalState) (h : ¬ HasSupervolumeSusceptibility ν)
    (x b : Site) (r : ℕ)

include h

private theorem sourceLimit_mul_count {F : Obs} (hf : LocalObs F) :
    sourceLimit x b (fun K => F K * count ν x r K) =
      ∑ y ∈ sites x r, weight ν x r y * sourceLimit x b (fun K => F K * visits y K) := by
  let H (y : Site) (K : Finset Site) := weight ν x r y * (F K * visits y K)
  have he (K : Finset Site) : F K * count ν x r K = ∑ y ∈ sites x r, H y K := by
    rw [count_eq_sum_visits, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  simp_rw [he]
  rw [sourceLimit_sum ν h x b (sites x r) H
    (fun y _ => (hf.mul (LocalObs.visits y)).const_mul _)]
  exact Finset.sum_congr rfl fun y _ =>
    sourceLimit_const_mul ν h x b _ (hf.mul (LocalObs.visits y))

namespace Mark

/-- A count is a weighted sum of single visits. -/
theorem source_count :
    sourceLimit x b (fun K => m.keep K * count ν x r K) =
      ∑ y ∈ sites x r, weight ν x r y * m.first x b y :=
  sourceLimit_mul_count ν h x b r m.localObs_keep

/-- In the second moment every pair of visited sites is counted, including coincident sites. -/
theorem source_count_sq :
    sourceLimit x b (fun K => m.keep K * (count ν x r K) ^ 2) =
      ∑ y ∈ sites x r, ∑ z ∈ sites x r,
        weight ν x r y * (weight ν x r z * m.second x b y z) := by
  have hsq (K : Finset Site) :
      m.keep K * (count ν x r K) ^ 2 = m.keep K * count ν x r K * count ν x r K := by ring
  simp_rw [hsq]
  rw [sourceLimit_mul_count ν h x b r (m.localObs_keep.mul (count_local ν x r))]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hswap (K : Finset Site) :
      m.keep K * count ν x r K * visits y K = m.keep K * visits y K * count ν x r K :=
    mul_right_comm _ _ _
  simp_rw [hswap]
  rw [sourceLimit_mul_count ν h x b r (m.localObs_keep.mul (LocalObs.visits y)),
    Finset.mul_sum]
  simp only [second, mul_assoc]

/-- With probability one half the new step adds no marks. -/
theorem half_long_le_union_step :
    m.long x b / 2 ≤ (m.union (step ν x r)).long x b := by
  rw [long, long, div_eq_mul_inv, ← sourceLimit_mul_const ν h x b _ m.localObs_keep]
  apply sourceLimit_mono ν h x b (m.localObs_keep.mul_const _) (localObs_keep _)
  intro K
  rw [keep_union]
  apply mul_le_mul_of_nonneg_left _ (m.keep_nonneg K)
  simpa only [one_div] using half_le_step_keep ν x r K

/-- The elementary exponential lower bound, integrated against the surviving source mass. -/
theorem source_count_le_loss (a : ℝ) (ha : 0 < a) (ha' : a ≤ 1) :
    a * sourceLimit x b (fun K => m.keep K * count ν x r K) ≤
      2 * (m.long x b - (m.union (step ν x r)).long x b) +
        a ^ 2 * sourceLimit x b (fun K => m.keep K * (count ν x r K) ^ 2) := by
  have h₁ := m.localObs_keep.mul (count_local ν x r)
  have h₂ := m.localObs_keep.mul ((count_local ν x r).comp (fun t => t ^ 2))
  have hd := m.localObs_keep.sub (m.union (step ν x r)).localObs_keep
  rw [long, long, ← sourceLimit_const_mul ν h x b a h₁,
    ← sourceLimit_sub ν h x b m.localObs_keep (m.union (step ν x r)).localObs_keep,
    ← sourceLimit_const_mul ν h x b 2 hd, ← sourceLimit_const_mul ν h x b (a ^ 2) h₂,
    ← sourceLimit_add ν h x b (hd.const_mul 2) (h₂.const_mul _)]
  apply sourceLimit_mono ν h x b (h₁.const_mul _) ((hd.const_mul _).add (h₂.const_mul _))
  intro K
  rw [keep_union]
  linarith only [mul_le_mul_of_nonneg_left (one_sub_step_keep_lower ν x r K a ha ha')
    (m.keep_nonneg K)]

end Mark
end ConstructiveQFT.Model.Ising3D.ScalingLimit.Annulus
end
