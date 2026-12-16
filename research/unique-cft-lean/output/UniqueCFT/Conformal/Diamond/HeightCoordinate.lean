module

public import UniqueCFT.Conformal.Diamond.Geometry
public import UniqueCFT.Conformal.Diamond.HeightLimit

/-! Real coordinates for a finite height window. A sample is written
(u,m₁,m₂), where u is the height and each m component has absolute
value at most one. The proof only uses the containing square. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond

open MeasureTheory Set Filter QFTInfra.Foundation
open scoped Topology

/-- A bounded patch of the future hyperboloid will suffice. -/
def smallPatch : Set (Point 2) :=
  {n | 0 < n 0 - |n 1| - |n 2| ∧ n 0 + |n 1| + |n 2| < 2}

theorem smallPatch_mem : smallPatch ∈ 𝓝 time := by
  have hl : Continuous (fun n : Point 2 => n 0 - |n 1| - |n 2|) := by fun_prop
  have hu : Continuous (fun n : Point 2 => n 0 + |n 1| + |n 2|) := by fun_prop
  exact inter_mem (hl.continuousAt.eventually
    (lt_mem_nhds (show 0 < time 0 - |time 1| - |time 2| by norm_num [time])))
    (hu.continuousAt.eventually
      (gt_mem_nhds (show time 0 + |time 1| + |time 2| < 2 by norm_num [time])))

/-- Height support, relaxed from the unit circle to its containing square. -/
def admissible (ω : Point 2) : Prop := 0 < ω 0 ∧ |ω 1| ≤ 1 ∧ |ω 2| ≤ 1

/-- Directional height numerator. -/
def angular (ω n : Point 2) : ℝ := n 0 + n 1 * ω 1 + n 2 * ω 2

/-- Inverse height in the specified direction, linear in that direction. -/
def heightRay (ω : Point 2) : Point 2 →ₗ[ℝ] ℝ where
  toFun n := angular ω n / ω 0
  map_add' n m := by
    simp only [angular, Pi.add_apply]
    ring
  map_smul' t n := by
    simp only [angular, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

theorem measurable_heightRay (n : Point 2) : Measurable fun ω => heightRay ω n := by
  change Measurable (fun ω : Point 2 => (n 0 + n 1 * ω 1 + n 2 * ω 2) / ω 0)
  fun_prop

@[simp] theorem heightRay_time (ω : Point 2) : heightRay ω time = (ω 0)⁻¹ := by
  change angular ω time / ω 0 = _
  simp [angular, time]

private theorem angular_bound {ω : Point 2} (hω : admissible ω) (n : Point 2) :
    n 0 - |n 1| - |n 2| ≤ angular ω n ∧ angular ω n ≤ n 0 + |n 1| + |n 2| := by
  have h (j : Fin 3) (hj : |ω j| ≤ 1) : |n j * ω j| ≤ |n j| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hj
  obtain ⟨h₁, h₁'⟩ := abs_le.mp (h 1 hω.2.1)
  obtain ⟨h₂, h₂'⟩ := abs_le.mp (h 2 hω.2.2)
  unfold angular
  constructor <;> linarith

theorem heightRay_bound {ω : Point 2} (hω : admissible ω) (n : Point 2) :
    |heightRay ω n| ≤ (|n 0| + |n 1| + |n 2|) * heightRay ω time := by
  obtain ⟨hl, hu⟩ := angular_bound hω n
  change |angular ω n / ω 0| ≤ _
  rw [heightRay_time, abs_div, abs_of_pos hω.1, ← div_eq_mul_inv]
  apply div_le_div_of_nonneg_right _ hω.1.le
  rw [abs_le]
  constructor <;> linarith [le_abs_self (n 0), neg_le_abs (n 0)]

theorem heightRay_small {ω n : Point 2} (hω : admissible ω) (hn : n ∈ smallPatch) :
    0 ≤ heightRay ω n ∧ heightRay ω n ≤ 2 * heightRay ω time := by
  obtain ⟨hl, hu⟩ := angular_bound hω n
  change 0 ≤ angular ω n / ω 0 ∧ angular ω n / ω 0 ≤ _
  rw [heightRay_time, ← div_eq_mul_inv]
  exact ⟨div_nonneg (hn.1.le.trans hl) hω.1.le,
    div_le_div_of_nonneg_right (hu.trans hn.2.le) hω.1.le⟩

/-- Convert the subgraph used in the height representation to a tail
at a fixed proper length, including any atom on the graph. -/
theorem heightRay_tail {μ : Measure (Point 2)} (h : ∀ᵐ ω ∂μ, admissible ω)
    (n : Point 2) {l : ℝ} (hl : 0 < l) :
    μ.real {ω | l ≤ heightRay ω n} =
      μ.real {ω | 0 < ω 0 ∧ ω 0 ≤ angular ω n / l} := by
  apply measureReal_congr
  filter_upwards [h] with ω hω
  change l ≤ angular ω n / ω 0 ↔ 0 < ω 0 ∧ ω 0 ≤ angular ω n / l
  rw [le_div_iff₀ hω.1, le_div_iff₀ hl, and_iff_right hω.1, mul_comm]

end UniqueCFT.Diamond
end
