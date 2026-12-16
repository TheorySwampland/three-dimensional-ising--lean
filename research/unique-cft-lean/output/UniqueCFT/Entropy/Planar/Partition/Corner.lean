module

public import UniqueCFT.Entropy.Planar.Matrix.Columns
public import UniqueCFT.Entropy.Planar.Basis.Definition
import UniqueCFT.Geometry.Wedge.Translation
import Mathlib.Analysis.CStarAlgebra.GelfandDuality
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

/-! Diagonal extension of an abelian corner along countably many matrix units. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar.CountableUnits

open Filter
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : VonNeumannAlgebra H} (u : CountableUnits S)

theorem entry_ext {a b : Op H}
    (h : ∀ i j, u.e 0 i * a * u.e j 0 = u.e 0 i * b * u.e j 0) : a = b := by
  apply u.ext
  intro j
  apply star_injective
  apply u.ext
  intro i
  apply star_injective
  simp only [star_mul, star_star, u.star_unit]
  have ht := congrArg (fun x => u.e i 0 * x * u.e 0 j) (h i j)
  simp only [← mul_assoc, u.mul_unit, ite_true] at ht
  simpa only [mul_assoc, u.mul_unit, ite_true] using ht

private theorem diag_ortho (a : Op H) {i j : ℕ} (h : i ≠ j) :
    IsStarOrtho (u.e i 0 * a * u.e 0 i) (u.e j 0 * a * u.e 0 j) := by
  constructor <;>
    simp only [star_mul, u.star_unit, mul_assoc, ← mul_assoc (u.e 0 i) (u.e j 0),
      ← mul_assoc (u.e 0 j) (u.e i 0), u.mul_unit, ite_eq_right h, ite_eq_right h.symm,
      zero_mul, mul_zero]

private theorem diag_bound {a : Op H} (ha : ‖a‖ ≤ 1) (s : Finset ℕ) :
    ‖∑ i ∈ s, u.e i 0 * a * u.e 0 i‖ ≤ 1 := by
  change ‖∑ i ∈ s, u.e i 0 * a * u.e 0 i‖₊ ≤ (1 : NNReal)
  rw [IsStarOrtho.nnNorm_sum (s := s) (f := fun i => u.e i 0 * a * u.e 0 i)
    (fun _ _ _ _ hij => u.diag_ortho a hij)]
  apply Finset.sup_le
  intro i _
  change ‖u.e i 0 * a * u.e 0 i‖ ≤ 1
  refine le_trans (norm_mul_le _ _) ((mul_le_of_le_one_left (norm_nonneg _) ?_).trans
    (u.norm_unit _ _))
  exact le_trans (norm_mul_le _ _) ((mul_le_of_le_one_left (norm_nonneg _) (u.norm_unit _ _)).trans ha)

/-- Extend a corner entry to a diagonal operator in the original algebra. -/
theorem exists_diagonal {a : Op H} (ha : a ∈ S) :
    ∃ z ∈ S, ∀ i, z * u.e i i = u.e i 0 * a * u.e 0 i := by
  by_cases he : a = 0
  · exact ⟨0, zero_mem _, fun _ => by simp [he]⟩
  let b := (‖a‖⁻¹ : ℂ) • a
  have hb : ‖b‖ ≤ 1 := (norm_smul_inv_norm he).le
  have hbs : b ∈ S := S.smul_mem ha _
  let f := fun n => ∑ i ∈ Finset.range n, u.e i 0 * b * u.e 0 i
  have hcol (j : ℕ) : ∀ᶠ n in atTop, f n * u.e j j = u.e j 0 * b * u.e 0 j := by
    filter_upwards [eventually_gt_atTop j] with n hn
    unfold f
    rw [Finset.sum_mul, Finset.sum_eq_single_of_mem j
      (Finset.mem_range.mpr hn)]
    · simp only [mul_assoc, u.mul_unit, ite_true]
    · intro i _ hij
      simp only [mul_assoc, u.mul_unit, ite_eq_right hij, mul_zero]
  obtain ⟨z, hz⟩ := u.strong_exists (f := f) (fun n => u.diag_bound hb _) (fun i => ⟨_, hcol i⟩)
  have hzs : z ∈ S := Geometry.Wedge.mem_of_strong (A := f)
    (Eventually.of_forall fun _ => sum_mem fun i _ =>
      mul_mem (mul_mem (u.mem _ _) hbs) (u.mem _ _)) hz
  refine ⟨(‖a‖ : ℂ) • z, S.smul_mem hzs _, fun i => ?_⟩
  rw [smul_mul_assoc, u.strong_column hz (hcol i)]
  have hn : (‖a‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr he
  simp only [b, mul_smul_comm, smul_mul_assoc, smul_inv_smul₀ hn]

private theorem diagonal_column {z a : Op H}
    (hz : ∀ i, z * u.e i i = u.e i 0 * a * u.e 0 i) (i : ℕ) :
    z * u.e i 0 = u.e i 0 * (u.e 0 0 * a * u.e 0 0) := by
  have he := congrArg (fun x => x * u.e i 0) (hz i)
  simpa only [mul_assoc, ← mul_assoc (u.e i 0) (u.e 0 0), u.mul_unit, ite_true] using he

private theorem diagonal_row {z a : Op H}
    (hz : ∀ i, z * u.e i i = u.e i 0 * a * u.e 0 i) (i : ℕ) :
    u.e 0 i * z = u.e 0 0 * a * u.e 0 0 * u.e 0 i := by
  apply u.ext
  intro j
  rw [mul_assoc, hz]
  by_cases hij : i = j
  · subst j
    simp only [mul_assoc, ← mul_assoc (u.e 0 i) (u.e i 0), u.mul_unit, ite_true]
  · simp only [mul_assoc, ← mul_assoc (u.e 0 i) (u.e j 0), u.mul_unit,
      ite_true, ite_eq_right hij, mul_zero, zero_mul]

theorem corner_entry (a : Op H) (i j : ℕ) :
    u.e 0 0 * (u.e 0 i * a * u.e j 0) * u.e 0 0 = u.e 0 i * a * u.e j 0 := by
  simp only [mul_assoc, ← mul_assoc (u.e 0 0) (u.e 0 i), u.mul_unit, ite_true]

/-- In an abelian corner every entry extends to a central element. -/
theorem corner_lift (h : AbelianCorner (u.e 0 0) S) (a : Op H) (ha : a ∈ S) :
    ∃ z ∈ PulseWord.Algebra.meet S S.commutant, u.e 0 0 * a * u.e 0 0 = z * u.e 0 0 := by
  obtain ⟨z, hz, hd⟩ := u.exists_diagonal ha
  refine ⟨z, ⟨hz, VonNeumannAlgebra.mem_commutant_iff.mpr ?_⟩, (hd 0).symm⟩
  intro b hb
  apply u.entry_ext
  intro i j
  have hc := (h (u.e 0 i * b * u.e j 0)
    (mul_mem (mul_mem (u.mem _ _) hb) (u.mem _ _)) a ha).eq
  rw [u.corner_entry] at hc
  rw [← mul_assoc, mul_assoc (u.e 0 i * b), u.diagonal_column hd,
    ← mul_assoc (u.e 0 i) z, u.diagonal_row hd]
  simpa only [mul_assoc] using hc

/-- Commuting with a corner lift and with the matrix units suffices. -/
theorem generated_of_corner (Z : VonNeumannAlgebra H)
    (hcorner : ∀ a ∈ S, ∃ z ∈ Z, u.e 0 0 * a * u.e 0 0 = z * u.e 0 0)
    (x : Op H) (hx : ∀ i j, u.e i j * x = x * u.e i j) (hz : x ∈ Z.commutant) :
    x ∈ S.commutant := by
  apply VonNeumannAlgebra.mem_commutant_iff.mpr
  intro a ha
  apply u.entry_ext
  intro i j
  obtain ⟨z, hzs, he⟩ := hcorner (u.e 0 i * a * u.e j 0)
    (mul_mem (mul_mem (u.mem _ _) ha) (u.mem _ _))
  rw [u.corner_entry] at he
  have hc : Commute z x := VonNeumannAlgebra.mem_commutant_iff.mp hz _ hzs
  rw [← mul_assoc, mul_assoc (u.e 0 i * a), ← hx, ← mul_assoc, he,
    ← mul_assoc (u.e 0 i) x, hx]
  rw [mul_assoc x, mul_assoc x, he]
  exact hc.mul_left (hx 0 0)

end UniqueCFT.Entropy.Planar.CountableUnits
end
