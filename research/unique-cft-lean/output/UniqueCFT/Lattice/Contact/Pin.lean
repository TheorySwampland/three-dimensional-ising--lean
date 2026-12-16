module

public import UniqueCFT.Lattice.Contact.Trace
public import UniqueCFT.Lattice.Contact.Positive
import NonGaussianQFT.Deletion.DSSFieldUpdate

/-! Positive fields on the patch boundary dominate the absolute value
of an outside spin mean under any boundary condition. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Contact

open scoped Classical
open Filter Topology ConstructiveQFT.Model.Ising3D.ScalingLimit.DSS
open UniqueCFT.Mixing
variable {V B : Type*} [Fintype V] {J : V → V → ℝ} {K : B → B → ℝ}
    {S : Finset B} (e : Patch J K S)

omit [Fintype V] in
theorem Patch.pattern (η : ↥S → Bool) :
    ∃ w : ↥(S.map e.vertex) → Bool, ∀ σ : V → Bool,
      ((fun x : ↥(S.map e.vertex) => σ x.val) = w ↔ e.record σ = η) := by
  let u (i : B) := if hi : i ∈ S then η ⟨i, hi⟩ else false
  let τ := e.replace (fun _ => false) u
  have he : e.record τ = η := by
    unfold τ
    rw [Patch.record_replace]
    funext i
    simp [u, i.property]
  refine ⟨fun i => τ i.val, fun σ => ?_⟩
  rw [← he]
  constructor
  · intro h
    funext i
    exact congrFun h ⟨e.vertex i.val, Finset.mem_map_of_mem _ i.property⟩
  · intro h
    funext i
    obtain ⟨j, hj, he'⟩ := Finset.mem_map.mp i.property
    exact he' ▸ (show σ (e.vertex j) = τ (e.vertex j) from congrFun h ⟨j, hj⟩)

theorem abs_mean_pattern_le (hJ : ∀ u v, 0 ≤ J u v) (T : Finset V)
    (w : ↥T → Bool) {t : ℝ} (ht : 0 ≤ t) (x : V) :
    |mean J (patternField T w t) x| ≤ mean J (pinField T t) x := by
  have he : -pinField T t ≤ patternField T w t ∧ patternField T w t ≤ pinField T t := by
    constructor <;> intro i
    · by_cases hi : i ∈ T
      · simp only [Pi.neg_apply, patternField, pinField, hi, ↓reduceDIte, ↓reduceIte]
        simpa using mul_le_mul_of_nonneg_right (neg_one_le_sgn (w ⟨i, hi⟩)) ht
      · simp [patternField, pinField, hi]
    · by_cases hi : i ∈ T
      · simp only [patternField, pinField, hi, ↓reduceDIte, ↓reduceIte]
        exact mul_le_of_le_one_left ht (sgn_le_one _)
      · simp [patternField, pinField, hi]
  exact abs_le.mpr ⟨by rw [← mean_neg]; exact mean_mono J hJ _ _ he.1 x,
    mean_mono J hJ _ _ he.2 x⟩

theorem Patch.pinned_mean_bound (hJ : ∀ u v, 0 ≤ J u v)
    (x : V) {M : ℝ} (hM : ∀ t : ℝ, 0 < t → mean J (pinField (S.map e.vertex) t) x ≤ M)
    (η : ↥S → Bool) :
    |e.pinned η (fun σ => sgn (σ x))| ≤ M * e.pinned η (fun _ => 1) := by
  obtain ⟨w, hw⟩ := e.pattern η
  have he (F : (V → Bool) → ℝ) : observed J (S.map e.vertex) w F = e.pinned η F := by
    simp only [observed, Patch.pinned, hw]
  have hlim := (tendsto_pattern_average J _ w (fun σ => sgn (σ x))).abs
  rw [he, he, abs_div, abs_of_pos (e.pinned_pos η)] at hlim
  rw [← div_le_iff₀ (e.pinned_pos η)]
  apply le_of_tendsto hlim
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  exact (abs_mean_pattern_le hJ _ w ht.le x).trans (hM t ht)

end UniqueCFT.Contact
end
