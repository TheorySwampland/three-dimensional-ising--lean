module

public import StressTensor.Affine.Partition.Geometry
public import StressTensor.Affine.Translation.Shift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Finite localization of a velocity on a lattice cube. The same finite set of
centres works for every velocity at a given scale and every subset of that cube. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Partition

open Filter QFTInfra.Foundation QFTModel.Ising3D
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)

theorem localized_difference {a b f g A B : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hB : 0 ≤ B) (hf : a ≠ 0 → |f| ≤ A) (hg : b ≠ 0 → |g| ≤ A)
    (hd : a ≠ 0 → b ≠ 0 → |f-g| ≤ B) :
    |a*f-b*g| ≤ |a-b| * A + B := by
  by_cases ha : a = 0
  · by_cases he : b = 0
    · simp [ha, he, hB]
    rw [ha, zero_mul, zero_sub, zero_sub, abs_neg, abs_neg, abs_mul]
    exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (hg he) (abs_nonneg _)) hB
  refine (mul_difference ..).trans (add_le_add
    (mul_le_mul_of_nonneg_left (hf ha) (abs_nonneg _)) ?_)
  by_cases he : b = 0
  · simpa [he] using hB
  rw [abs_of_nonneg hb]
  exact (mul_le_of_le_one_left (abs_nonneg _) hb').trans (hd ha he)

theorem difference_cost {l L : ℝ} {w s : ℕ} (hl : 0 < l) (hL : 0 ≤ L)
    (hw : 0 < (w:ℝ)) (hs : l*s ≤ 8*(w:ℝ)) (x i j : Site) :
    |weight w x i - weight w x j| * (L*s) + L*latticeRadius (i-j) ≤
      (1+24/l)*L*latticeRadius (i-j) := by
  have hh : (s:ℝ)/w ≤ 8/l := by rw [div_le_div_iff₀ hw hl]; linarith
  let R : ℝ := latticeRadius (i-j)
  have hR : 0 ≤ R := Nat.cast_nonneg _
  calc
    _ ≤ 3*(R/w)*(L*s)+L*R :=
      add_le_add_left (mul_le_mul_of_nonneg_right (weight_dif hw x i j) (by positivity)) _
    _ = (1+3*((s:ℝ)/w))*L*R := by ring
    _ ≤ (1+3*(8/l))*L*R := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith only [hh]) hL) hR
    _ = _ := by dsimp [R]; ring

/-- The velocity need only have the stated bounds on the enlarged cube.
The coordinatewise Lipschitz bound on each piece holds on the entire lattice. -/
theorem partition (l : ℝ) (hl : 0 < l) (hl' : l ≤ 1) :
    ∃ H C : ℝ, 0 < H ∧ 0 < C ∧ ∀ᶠ s : ℕ in atTop, ∀ M : ℝ, 1 ≤ M →
      ∀ o : Site, ∀ D : Finset Site, (∀ i ∈ D, (latticeRadius (i-o):ℝ) ≤ M*s) →
      ∀ L : ℝ, 0 ≤ L → ∀ v : Site → Point 2,
      (∀ i, (latticeRadius (i-o):ℝ) ≤ (M+1)*s → ∀ d, |v i d| ≤ L*s) →
      (∀ i j, (latticeRadius (i-o):ℝ) ≤ (M+1)*s →
        (latticeRadius (j-o):ℝ) ≤ (M+1)*s → ∀ d, |v i d - v j d| ≤ L*latticeRadius (i-j)) →
      ∃ (J : Finset Site) (u : Site → Site → Point 2), (J.card : ℝ) ≤ C*M^3 ∧
      (∀ i ∈ D, ∑ x ∈ J, u x i = v i) ∧
      (∀ x ∈ J, ∀ i d, |u x i d| ≤ H*L*s) ∧
      (∀ x ∈ J, ∀ i j d, |u x i d-u x j d| ≤ H*L*latticeRadius (i-j)) ∧
      (∀ x ∈ J, ∀ i, l*s/2 ≤ (latticeRadius (i-x):ℝ) → u x i=0) := by
  refine ⟨1+24/l, (16/l+3)^3, by positivity, by positivity, ?_⟩
  filter_upwards [mesh hl] with s hs
  obtain ⟨w, hw, h₁, h₂⟩ := hs
  intro M hM o D hD L hL v hv hd
  obtain ⟨J, hj, hsum, hx⟩ := cover hl hM hw h₁ o
  have hloc (x : Site) (h : x ∈ J) (i : Site) (hi : weight w x i ≠ 0) :
      (latticeRadius (i-o):ℝ) ≤ (M+1)*s := local_support hl' hw h₂ (hx x h) hi
  refine ⟨J, fun x i => weight w x i • v i, hj, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [← Finset.sum_smul, hsum i (hD i hi), one_smul]
  · intro x h i d
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (weight_nonneg ..)]
    by_cases hi : weight w x i = 0
    · rw [hi, zero_mul]
      positivity
    refine (mul_le_of_le_one_left (abs_nonneg _) (weight_le hw x i)).trans
      ((hv i (hloc x h i hi) d).trans ?_)
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hL
      (le_add_of_nonneg_right (by positivity))) (by positivity)
  · intro x h i j d
    simp only [Pi.smul_apply, smul_eq_mul]
    refine (localized_difference (weight_nonneg ..) (weight_le hw x j) (by positivity)
      (fun hi => hv i (hloc x h i hi) d) (fun hj => hv j (hloc x h j hj) d)
      (fun hi hj => hd i j (hloc x h i hi) (hloc x h j hj) d)).trans ?_
    exact difference_cost hl hL hw h₁ x i j
  · intro x _ i hi
    simp only [weight_zero hw x i (by linarith), zero_smul]

theorem translation (l : ℝ) (hl : 0 < l) (hl' : l ≤ 1) :
    ∃ H C : ℝ, 0 < H ∧ 0 < C ∧ ∀ᶠ s : ℕ in atTop, ∀ M : ℝ, 1 ≤ M →
      ∀ o : Site, ∀ D : Finset Site, (∀ i ∈ D, (latticeRadius (i-o):ℝ) ≤ M*s) →
      ∀ d : Fin 3, ∃ (J : Finset Site) (u : Site → Site → Point 2), (J.card : ℝ) ≤ C*M^3 ∧
      (∀ i ∈ D, ∑ x ∈ J, u x i = Translation.translation s d i) ∧
      (∀ x ∈ J, ∀ i d, |u x i d| ≤ H*s) ∧
      (∀ x ∈ J, ∀ i j d, |u x i d-u x j d| ≤ H*latticeRadius (i-j)) ∧
      (∀ x ∈ J, ∀ i, l*s/2 ≤ (latticeRadius (i-x):ℝ) → u x i=0) := by
  obtain ⟨H, C, hH, hC, h⟩ := partition l hl hl'
  refine ⟨H, C, hH, hC, ?_⟩
  filter_upwards [h] with s hs
  intro M hM o D hD d
  have hb (i : Site) (_ : (latticeRadius (i-o):ℝ) ≤ (M+1)*s) (e : Fin 3) :
      |Translation.translation s d i e| ≤ (1:ℝ)*s := by
    simp only [Translation.translation, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    split <;> simp
  simpa only [mul_one] using hs M hM o D hD 1 zero_le_one (Translation.translation s d) hb
    (fun i j _ _ e => by simp [Translation.translation])

end StressTensor.Affine.Partition
end
