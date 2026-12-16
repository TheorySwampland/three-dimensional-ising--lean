module

public import UniqueCFT.Analysis.HarmonicPuncture

/-! Two Coulomb bounds with distinct poles imply global boundedness on
their common domain. One bound alone would allow a simple pole. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open QFTInfra.Foundation QFTModel.Ising3D.QuantumFieldTheory

/-- The norm of a point in the product space is its maximum coordinate. -/
theorem norm_le_euclidean_radius (x : Point 2) : ‖x‖ ≤ radius x := by
  apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
  intro i
  rw [Real.norm_eq_abs]
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  exact Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

/-- The sum of distances to two distinct poles stays uniformly positive. -/
theorem pair_radius_lower (p y z : Point 2) :
    ‖y - z‖ ≤ radius (p - y) + radius (p - z) := by
  have h : y - z = -(p - y) + (p - z) := by abel
  calc
    ‖y - z‖ = ‖-(p - y) + (p - z)‖ := by rw [h]
    _ ≤ ‖-(p - y)‖ + ‖p - z‖ := norm_add_le _ _
    _ ≤ _ := by
      rw [norm_neg]
      exact add_le_add (norm_le_euclidean_radius _) (norm_le_euclidean_radius _)

/-- A nonnegative subharmonic function bounded by two Coulomb profiles
with different centers must vanish throughout its punctured domain. -/
theorem harmonic_zero_of_two_profiles {ι : Type*} [Fintype ι]
    (v : ι → Point 2) {u : Point 2 → ℝ} {y z : Point 2} (hyz : y ≠ z)
    (hreg : ∀ p, (∀ i, p ≠ v i) → ContDiffAt ℝ 2 u p ∧ 0 ≤ laplacian3 u p)
    {b c : ℝ} (hupper : ∀ p, (∀ i, p ≠ v i) →
      0 ≤ u p ∧ u p * radius (p - y) ≤ b ∧ u p * radius (p - z) ≤ c)
    {x : Point 2} (hx : ∀ i, x ≠ v i) : u x = 0 := by
  have hd : 0 < ‖y - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyz)
  refine le_antisymm (harmonic_le_zero_of_finite_punctures v hreg
    (le_max_left 0 ((b + c) / ‖y - z‖)) ?_ ?_ hx) (hupper x hx).1
  · intro p hp
    obtain ⟨hu, h₁, h₂⟩ := hupper p hp
    apply le_trans _ (le_max_right _ _)
    apply (le_div_iff₀ hd).mpr
    exact (mul_le_mul_of_nonneg_left (pair_radius_lower p y z) hu).trans
      (by rw [mul_add]; exact add_le_add h₁ h₂)
  · intro ε hε
    refine ⟨‖y‖ + |b| / ε + 1, ?_⟩
    intro p hp hdist
    have hr : |b| / ε < radius (p - y) := by
      refine lt_of_lt_of_le ?_ ((norm_sub_norm_le p y).trans (norm_le_euclidean_radius _))
      linarith
    have hr' : 0 < radius (p - y) := lt_of_le_of_lt (by positivity) hr
    apply (mul_le_mul_iff_left₀ hr').mp
    have hh := (div_lt_iff₀ hε).mp hr
    rw [mul_comm _ ε] at hh
    exact (hupper p hp).2.1.trans ((le_abs_self _).trans hh.le)

end UniqueCFT
end
