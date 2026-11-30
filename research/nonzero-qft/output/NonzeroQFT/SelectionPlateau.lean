module

public import ConstructiveQFT.Model.Ising3D.ScalingLimit.Foundation.ContinuumField
public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! A positive-time Schwartz test that detects a macroscopic slab of lattice displacements. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open ConstructiveQFT.OsterwalderSchraderAxiom Set Metric

private theorem exists_positive_plateau :
    ∃ f : RealTest, HasCompactSupport (f : Point 2 → ℝ) ∧
      tsupport (f : Point 2 → ℝ) ⊆ {x | 0 < x 0} ∧
      (∀ x, 0 ≤ f x) ∧ ∀ x, ‖x‖ ≤ 2 → 1 / 16 ≤ x 0 → f x = 1 := by
  let U : Set (Point 2) := ball 0 3 ∩ {x | 1 / 32 < x 0}
  let K : Set (Point 2) := closedBall 0 2 ∩ {x | 1 / 16 ≤ x 0}
  have hU : IsOpen U :=
    isOpen_ball.inter (isOpen_lt continuous_const (continuous_apply 0))
  have hK : IsClosed K :=
    isClosed_closedBall.inter (isClosed_le continuous_const (continuous_apply 0))
  have hKU : K ⊆ U := by
    intro x hx
    exact ⟨closedBall_subset_ball (by norm_num) hx.1, lt_of_lt_of_le (by norm_num : (1/32 : ℝ) < 1/16) hx.2⟩
  obtain ⟨g, hg, hrange, hsupport, hone⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) hU hK hKU
  have hbound : tsupport g ⊆ closedBall 0 3 ∩ {x : Point 2 | 1 / 32 ≤ x 0} := by
    unfold tsupport
    rw [hsupport]
    refine closure_minimal ?_
      (isClosed_closedBall.inter (isClosed_le continuous_const (continuous_apply 0)))
    intro x hx
    exact ⟨ball_subset_closedBall hx.1, (show 1/32 < x 0 from hx.2).le⟩
  have hcompact : HasCompactSupport g :=
    (isCompact_closedBall (0 : Point 2) 3).of_isClosed_subset (isClosed_tsupport _) fun x hx =>
      (hbound hx).1
  refine ⟨hcompact.toSchwartzMap hg, hcompact, ?_, fun x => (hrange ⟨x, rfl⟩).1, ?_⟩
  · intro x hx
    exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 32) (hbound hx).2
  · intro x hx ht
    exact (hone x).mp ⟨by simpa using hx, ht⟩

/-- At inverse mesh size at least sixteen, a fixed positive-time test is one at both
endpoints of a reflected pair for a cubic number of base sites, simultaneously for
all displacements in the positive-time half of the outer slab. -/
theorem exists_selection_plateau :
    ∃ f : RealTest, HasCompactSupport (f : Point 2 → ℝ) ∧
      tsupport (f : Point 2 → ℝ) ⊆ {x | 0 < x 0} ∧
      (∀ x, 0 ≤ f x) ∧ ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 16 ≤ N →
        ∃ A : Finset Site, c * (N : ℝ) ^ 3 ≤ A.card ∧
          ∀ h ∈ box N, ((N / 2 : ℕ) : ℤ) < h 0 → ∀ x ∈ A,
            1 ≤ reflectTest f (latticePoint (N : ℝ)⁻¹ x) *
              f (latticePoint (N : ℝ)⁻¹ (x + h)) := by
  obtain ⟨f, hfc, hft, hfn, hf⟩ := exists_positive_plateau
  refine ⟨f, hfc, hft, hfn, (1 / 8) ^ 3, by norm_num, ?_⟩
  intro N hN
  let k := N / 8
  let I : Finset ℤ := Finset.Icc (-2 * (k : ℤ)) (-(k : ℤ))
  let A : Finset Site := Fintype.piFinset (fun _ => I)
  have hk : k = N / 8 := rfl
  have hpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  refine ⟨A, ?_, ?_⟩
  · have hI : I.card = k + 1 := by
      simp only [I, Int.card_Icc]
      omega
    have hA : A.card = (k + 1) ^ 3 := by simp [A, hI]
    have hn : N ≤ 8 * (k + 1) := by omega
    have hr : (N : ℝ) ≤ 8 * ((k : ℝ) + 1) := by exact_mod_cast hn
    rw [hA]
    push_cast
    rw [← mul_pow]
    gcongr
    linarith
  · intro h hh ht x hx
    have hh' (i : Fin 3) : -(N : ℤ) ≤ h i ∧ h i ≤ (N : ℤ) :=
      Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hh i)
    have hx' (i : Fin 3) : -2 * (k : ℤ) ≤ x i ∧ x i ≤ -(k : ℤ) :=
      Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hx i)
    have hnorm (v : ℤ) (hlo : -2 * (N : ℤ) ≤ v) (hhi : v ≤ 2 * (N : ℤ)) :
        ‖(N : ℝ)⁻¹ * (v : ℝ)‖ ≤ 2 := by
      rw [Real.norm_eq_abs, abs_le, mul_comm, ← div_eq_mul_inv]
      constructor
      · apply (le_div_iff₀ hpos).mpr
        exact_mod_cast hlo
      · apply (div_le_iff₀ hpos).mpr
        exact_mod_cast hhi
    have htime (v : ℤ) (hv : (N : ℤ) ≤ 16 * v) :
        1 / 16 ≤ (N : ℝ)⁻¹ * (v : ℝ) := by
      rw [mul_comm, ← div_eq_mul_inv, le_div_iff₀ hpos]
      have hv' : (N : ℝ) ≤ 16 * (v : ℝ) := by exact_mod_cast hv
      linarith
    have href : f (timeReflection 2 (latticePoint (N : ℝ)⁻¹ x)) = 1 := by
      apply hf
      · apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)).mpr
        intro i
        have hi := hx' i
        by_cases hz : i = 0
        · subst i
          simpa [timeReflection, latticePoint] using hnorm (x 0) (by omega) (by omega)
        · simpa [timeReflection, latticePoint, hz] using hnorm (x i) (by omega) (by omega)
      · have hi := hx' 0
        simpa [timeReflection, latticePoint] using htime (-x 0) (by omega)
    have htrans : f (latticePoint (N : ℝ)⁻¹ (x + h)) = 1 := by
      apply hf
      · apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)).mpr
        intro i
        have hi := hx' i
        have hj := hh' i
        exact hnorm (x i + h i) (by omega) (by omega)
      · have hi := hx' 0
        exact htime (x 0 + h 0) (by omega)
    simp [reflectTest_apply, href, htrans]

end ConstructiveQFT.Model.Ising3D.ScalingLimit
