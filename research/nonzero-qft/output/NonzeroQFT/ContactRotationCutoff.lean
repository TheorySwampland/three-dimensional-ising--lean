module

public import NonzeroQFT.ContactSeparation
public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! A smooth cutoff localizes the error of a compact joint test to a tube around the
coincidence diagonals. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open ConstructiveQFT.OsterwalderSchraderAxiom
open scoped ContDiff

/-- Remove all coincidences from the topological support of a compact joint test.
The error is bounded by the original test and vanishes unless two insertions are within
the prescribed distance. -/
theorem exists_compact_test_away_from_coincidences {n : ℕ} (f : Test 2 n)
    (hf : HasCompactSupport (f : Config 2 n → ℂ)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ g : Test 2 n, HasCompactSupport (g : Config 2 n → ℂ) ∧
      Disjoint (tsupport (g : Config 2 n → ℂ)) (coincidenceLocus 2 n) ∧
      (∀ x, ‖(f - g) x‖ ≤ ‖f x‖) ∧
      tsupport ((f - g) : Config 2 n → ℂ) ⊆ tsupport (f : Config 2 n → ℂ) ∧
      ∀ x, (f - g) x ≠ 0 → ∃ i j : Fin n, i ≠ j ∧ ‖x i - x j‖ ≤ δ := by
  have hin : separationClosed n δ ⊆ separationOpen n (δ / 2) :=
    fun _ hx i j hij => (half_lt_self hδ).trans_le (hx i j hij)
  obtain ⟨ψ, hψ, hunit, hsupp, hone⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    (isOpen_separationOpen n (δ / 2)) (isClosed_separationClosed n δ) hin
  let φ : Config 2 n → ℂ := fun x => (ψ x : ℂ) * f x
  have hc : HasCompactSupport φ := hf.mul_left
  have hd : ContDiff ℝ ∞ φ := (Complex.ofRealCLM.contDiff.comp hψ).mul f.smooth'
  let g : Test 2 n := hc.toSchwartzMap hd
  have hfactor (x : Config 2 n) : (f - g) x = ((1 - ψ x : ℝ) : ℂ) * f x := by
    change f x - (ψ x : ℂ) * f x = _
    push_cast
    ring
  have hbound (x : Config 2 n) : ‖(f - g) x‖ ≤ ‖f x‖ := by
    have hr := hunit ⟨x, rfl⟩
    rw [hfactor, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hr.2)]
    exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ hr.1)
  refine ⟨g, hc, ?_, hbound, ?_, ?_⟩
  · have hsub : Function.support (g : Config 2 n → ℂ) ⊆ Function.support ψ := by
      intro x hx hzero
      apply hx
      change (ψ x : ℂ) * f x = 0
      simp [hzero]
    rw [hsupp] at hsub
    apply (disjoint_separationClosed_coincidenceLocus n (half_pos hδ)).mono_left
    exact (closure_mono hsub).trans (closure_separationOpen_subset n (δ / 2))
  · apply closure_mono
    intro x hx hzero
    apply hx
    have hb : ‖(f - g) x‖ ≤ 0 := (hbound x).trans_eq (by rw [hzero, norm_zero])
    simpa only [sub_apply, Pi.sub_apply] using norm_le_zero_iff.mp hb
  · intro x hx
    by_contra! h
    have hfar : x ∈ separationClosed n δ := fun i j hij => (h i j hij).le
    exact hx (by simp [hfactor, (hone x).mp hfar])

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
