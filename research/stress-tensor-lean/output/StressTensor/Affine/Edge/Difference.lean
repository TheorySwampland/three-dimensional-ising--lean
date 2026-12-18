module

public import StressTensor.Affine.Edge.Signed
public import StressTensor.Affine.Edge.Square
import IsingI.Harnack.Cut

/-! Summation by parts for one low coefficient, with the mask extended
by zero off the cell. The resulting coefficients see precisely the jump
sites of the extended mask. Boundary faces and internal changes are both
included. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Edge

open QFTModel.Ising3D UniqueCFT.Sharp UniqueCFT.Entropy
open StressTensor.Affine.Translation
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open IsingI.Harnack (radius_triangle radius_symm)

variable {D T : Finset Site} {κ : Type} [DecidableEq κ] {b : Site → ℝ} {h : Site}

def sites (π : ↥D → κ) (k : κ) : Finset Site := (cell π k).image Subtype.val

theorem sites_card (π : ↥D → κ) (k : κ) : (sites π k).card = (cell π k).card :=
  Finset.card_image_of_injective _ Subtype.val_injective

theorem sites_subset (π : ↥D → κ) (k : κ) : sites π k ⊆ D := by
  intro i hi
  obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hi
  exact u.property

def masked (T : Finset Site) (b : Site → ℝ) (i : Site) := if i ∈ T then b i else 0

def jump (T : Finset Site) (b : Site → ℝ) (h i : Site) :=
  masked T b (i-h) - masked T b i

def boundary (T : Finset Site) (b : Site → ℝ) (h : Site) : Finset Site :=
  (T ∪ T.image (· + h)).filter (fun i => jump T b h i ≠ 0)

theorem mem_boundary {i : Site} : i ∈ boundary T b h ↔ jump T b h i ≠ 0 := by
  rw [boundary, Finset.mem_filter]
  refine and_iff_right_of_imp fun hj => ?_
  by_cases hi : i ∈ T
  · exact Finset.mem_union_left _ hi
  have hu : i - h ∈ T := by
    by_contra hn
    exact hj (by simp [jump, masked, hi, hn])
  exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, hu, sub_add_cancel _ _⟩)

theorem jump_bound {B : ℝ} (hB : 0 ≤ B) (hb : ∀ i ∈ T, |b i| ≤ B) (i : Site) :
    |jump T b h i| ≤ 2 * B := by
  have hw (j : Site) : |masked T b j| ≤ B := by
    by_cases hj : j ∈ T
    · simpa only [masked, ite_eq_left hj] using hb j hj
    simpa only [masked, ite_eq_right hj, abs_zero] using hB
  rw [jump, two_mul]
  exact (abs_sub _ _).trans (add_le_add (hw _) (hw _))

theorem boundary_diameter {s : ℝ} (hd : ∀ i ∈ T, ∀ j ∈ T, (latticeRadius (j-i) : ℝ) + 1 ≤ s)
    (hh : latticeRadius h ≤ 1) :
    ∀ i ∈ boundary T b h, ∀ j ∈ boundary T b h, (latticeRadius (j-i) : ℝ) ≤ s := by
  have hc (i : Site) (hi : i ∈ T) (j : Site) (hj : j ∈ T) :
      (latticeRadius (j+h-i) : ℝ) ≤ s := by
    have hr := radius_triangle (j+h) j i
    rw [add_sub_cancel_left] at hr
    exact (Nat.cast_le.mpr (hr.trans (Nat.add_le_add_right hh _))).trans
      (by simpa only [Nat.cast_add, Nat.cast_one, add_comm] using hd i hi j hj)
  intro i hi j hj
  have hu := Finset.mem_union.mp (Finset.mem_filter.mp hi).1
  have hv := Finset.mem_union.mp (Finset.mem_filter.mp hj).1
  rcases hu with hi | hi <;> rcases hv with hj | hj
  · exact (le_add_of_nonneg_right zero_le_one).trans (hd i hi j hj)
  · obtain ⟨j', hj', rfl⟩ := Finset.mem_image.mp hj
    exact hc i hi j' hj'
  · obtain ⟨i', hi', rfl⟩ := Finset.mem_image.mp hi
    rw [radius_symm]
    exact hc j hj i' hi'
  obtain ⟨i', hi', rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨j', hj', rfl⟩ := Finset.mem_image.mp hj
  rw [add_sub_add_right_eq_sub]
  exact (le_add_of_nonneg_right zero_le_one).trans (hd i' hi' j' hj')

theorem difference (T : Finset Site) (b : Site → ℝ) (h : Site) (σ : SpinConfiguration) :
    smear (boundary T b h) (jump T b h) σ =
      ∑ i ∈ T, b i * (spinValue σ (i+h) - spinValue σ i) := by
  let U := T.image (· + h)
  have hL : (∑ i ∈ T ∪ U, masked T b (i-h) * spinValue σ i) =
      ∑ i ∈ T, b i * spinValue σ (i+h) := by
    rw [← Finset.sum_subset (show U ⊆ T ∪ U from Finset.subset_union_right) (by
      intro i _ hi
      have he : i-h ∉ T := fun hm => hi (Finset.mem_image.mpr ⟨_, hm, sub_add_cancel _ _⟩)
      simp [masked, he])]
    unfold U
    rw [Finset.sum_image (show Set.InjOn (· + h) (T : Set Site) from fun _ _ _ _ => add_right_cancel)]
    exact Finset.sum_congr rfl fun i hi => by simp [masked, hi]
  have hR : (∑ i ∈ T ∪ U, masked T b i * spinValue σ i) =
      ∑ i ∈ T, b i * spinValue σ i := by
    rw [← Finset.sum_subset (show T ⊆ T ∪ U from Finset.subset_union_left)
      (by intro i _ hi; simp [masked, hi])]
    exact Finset.sum_congr rfl fun i hi => by simp [masked, hi]
  have hs : (∑ i ∈ boundary T b h, jump T b h i * spinValue σ i) =
      ∑ i ∈ T ∪ U, jump T b h i * spinValue σ i := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
    rw [show jump T b h i = 0 from not_ne_iff.mp (mt mem_boundary.mpr hi), zero_mul]
  rw [smear, hs]
  simp only [jump, sub_mul, Finset.sum_sub_distrib, hL, hR, mul_sub]

theorem coeff_difference (π : ↥D → κ) (k : κ) (b : Site → ℝ) (h : Site)
    (hh : ∀ i ∈ D, i + h ∈ stencil D) (s : ℝ) (σ : SpinConfiguration) :
    s * coeff π k (shifted D b h (readPattern (stencil D) σ) -
        signal D b (readPattern (stencil D) σ)) =
      smear (boundary (sites π k) b h)
        (fun i => s / Real.sqrt (sites π k).card * jump (sites π k) b h i) σ := by
  have hs (u : Finset Site) (w : Site → ℝ) (c : ℝ) :
      smear u (fun i => c * w i) σ = c * smear u w σ := by
    simp only [smear, Finset.mul_sum, mul_assoc]
  rw [hs, difference, sites_card, sites, Finset.sum_image Subtype.val_injective.injOn,
    shifted_read D b h hh, signal_read, coeff]
  have he (i : Site) : spinValue (fun x => σ (x + h)) i = spinValue σ (i+h) := rfl
  simp only [PiLp.sub_apply, rawSignal, he, mul_sub]
  ring

end StressTensor.Affine.Edge
end
