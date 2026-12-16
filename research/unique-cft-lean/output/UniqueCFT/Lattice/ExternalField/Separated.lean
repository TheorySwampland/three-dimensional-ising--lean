module

public import UniqueCFT.Lattice.ExternalField.Critical
public import UniqueCFT.Lattice.ExternalField.Cover
import IsingI.Correction.Cover
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Blocks of bounded diameter relative to their separation

Cover the near block by small cubes. Each active cube is far from the
entire other block, and the number of cubes depends only on the ratio
of the diameter to the separation. Changing their spins one cube at a
time gives a bound independent of the number of spins.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mixing

open scoped Classical
open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open IsingI WireBound

/-- A single scale factor gives a numerical bound on every cube-to-exterior
cross ratio, uniformly in the domain and the external field. -/
theorem exists_exterior_two (ν : CriticalState) :
    ∃ b : ℕ, 2 ≤ b ∧ ∀ (D : Finset Site) (o : Site) (r : ℕ), 0 < r →
      ∀ S T : Finset ↥D, (∀ i ∈ S, latticeRadius (i.val - o) ≤ r) →
        (∀ i ∈ T, b * r ≤ latticeRadius (i.val - o)) → ∀ g : ↥D → ℝ,
        CrossRatioBound (blockWeight (Harnack.coupling (graph D)) g S T) 2 := by
  obtain ⟨a, C, ha, _, h⟩ := exists_exterior_crossRatio ν
  obtain ⟨c, _, hsmall⟩ := exists_density_cost_le_half ν C
  refine ⟨max a c, ha.trans (le_max_left _ _), ?_⟩
  intro D o r hr S T hS hT g
  have hsmall' := hsmall r _ hr (Nat.mul_le_mul_right r (le_max_right a c))
  exact (h D o r _ hr (Nat.mul_le_mul_right r (le_max_left a c)) S T hS hT g).mono
    (blockWeight_nonneg _ _ _ _) (by linarith only [hsmall'])

/-- An explicit count of the patches needed inside a cube of radius
`k * r`. Only the far block needs to be separated from the near block,
not from the entire enclosing cube. -/
theorem exists_cover_crossRatio (ν : CriticalState) :
    ∃ b : ℕ, 1 ≤ b ∧ ∀ (D : Finset Site) (o : Site) (k r : ℕ), 0 < k → 0 < r →
      ∀ S T : Finset ↥D, (∀ i ∈ S, latticeRadius (i.val - o) ≤ k * r) →
        (∀ i ∈ S, ∀ j ∈ T, b * r ≤ latticeRadius (j.val - i.val)) → ∀ g : ↥D → ℝ,
        CrossRatioBound (blockWeight (Harnack.coupling (graph D)) g S T)
          (2 ^ (125 * k ^ 3)) := by
  obtain ⟨a, _, h⟩ := exists_exterior_two ν
  refine ⟨a + 1, by omega, ?_⟩
  intro D o k r hk hr S T hS hT g
  obtain ⟨O, _, hcov, hcard⟩ := Correction.exists_cover o hr (Nat.le_mul_of_pos_left r hk)
  have hO : O.card ≤ 125 * k ^ 3 := by
    have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
    have hb : (O.card : ℝ) ≤ 125 * (k : ℝ) ^ 3 := by
      apply le_of_mul_le_mul_right _ (pow_pos hr' 3)
      rw [Nat.cast_mul, mul_pow, ← mul_assoc] at hcard
      exact hcard
    exact_mod_cast hb
  let P (x : Site) := S.filter fun i => latticeRadius (i.val - x) ≤ r
  let I := O.filter fun x => (P x).Nonempty
  have hST : Disjoint S T := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    have hn := hT i hi i hj
    have hpos := Nat.mul_pos (Nat.succ_pos a) hr
    have hself : latticeRadius (i.val - i.val) ≤ 0 :=
      mem_box_iff_latticeRadius_le.mp (by simp [box]; rfl)
    exact hpos.not_ge (hn.trans hself)
  have hP : ∀ x ∈ I, P x ⊆ S := fun _ _ => Finset.filter_subset _ _
  have hc : ∀ i ∈ S, ∃ x ∈ I, i ∈ P x := by
    intro i hi
    obtain ⟨x, hx, hix⟩ := hcov i.val (mem_cube.mpr (hS i hi))
    have hip : i ∈ P x := Finset.mem_filter.mpr ⟨hi, mem_box_iff_latticeRadius_le.mp hix⟩
    exact ⟨x, Finset.mem_filter.mpr ⟨hx, ⟨i, hip⟩⟩, hip⟩
  have hw : ∀ x ∈ I, ∀ f, CrossRatioBound
      (blockWeight (Harnack.coupling (graph D)) f (P x) T) 2 := by
    intro x hx
    obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hx).2
    obtain ⟨hiS, hix⟩ := Finset.mem_filter.mp hi
    apply h D x r hr (P x) T (fun _ hi' => (Finset.mem_filter.mp hi').2)
    intro j hj
    have hji := hT i hiS j hj
    have hd := radius_triangle j.val x i.val
    rw [radius_symm x i.val] at hd
    rw [add_mul, one_mul] at hji
    omega
  have hbound := crossRatioBound_of_cover _ g S T hST I P (fun _ => 2) hP hc
    (fun _ _ => by norm_num) hw
  rw [Finset.prod_const] at hbound
  exact hbound.mono (blockWeight_nonneg _ _ _ _)
    (pow_le_pow_right₀ (by norm_num) ((Finset.card_filter_le _ _).trans hO))

/-- At any fixed diameter-to-separation ratio all block tables have a
uniform cross-ratio bound beyond a fixed lattice cutoff. -/
theorem exists_separated_crossRatio (ν : CriticalState) (k : ℕ) (hk : 0 < k) :
    ∃ (b : ℕ) (C : ℝ), 1 ≤ b ∧ 1 ≤ C ∧
      ∀ (D : Finset Site) (o : Site) (R : ℕ), b ≤ R →
      ∀ S T : Finset ↥D, (∀ i ∈ S, latticeRadius (i.val - o) ≤ k * R) →
        (∀ i ∈ S, ∀ j ∈ T, R ≤ latticeRadius (j.val - i.val)) → ∀ g : ↥D → ℝ,
        CrossRatioBound (blockWeight (Harnack.coupling (graph D)) g S T) C := by
  obtain ⟨b, hb, h⟩ := exists_cover_crossRatio ν
  refine ⟨b, 2 ^ (125 * (k * (2 * b)) ^ 3), hb, one_le_pow₀ (by norm_num), ?_⟩
  intro D o R hR S T hS hT g
  let r := R / b
  have hr : 0 < r := Nat.div_pos hR hb
  have hrR : b * r ≤ R := Nat.mul_div_le _ _
  have hRr : R ≤ 2 * b * r := by
    have h₁ := Nat.mod_lt R hb
    have h₂ : R % b + b * r = R := Nat.mod_add_div R b
    have h₃ := Nat.le_mul_of_pos_right b hr
    rw [mul_assoc]
    omega
  refine h D o (k * (2 * b)) r (by positivity) hr S T ?_ ?_ g
  · intro i hi
    rw [mul_assoc]
    exact (hS i hi).trans (Nat.mul_le_mul_left k hRr)
  · exact fun i hi j hj => hrR.trans (hT i hi j hj)

end UniqueCFT.Mixing
end
