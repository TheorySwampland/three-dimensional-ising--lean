module

public import UniqueCFT.Entropy.Record.Gram
public import UniqueCFT.Entropy.Record.Factor
public import UniqueCFT.Entropy.Mutual.Limit

/-!
# Mixing of the two endpoint labels

The distribution on labels can be a many-to-one image of the full
record. A scalar bound by the product of its marginals transfers to the
corresponding mixture of unit rank-one product states.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Mutual

open Matrix
open scoped Classical Kronecker MatrixOrder

variable {I A B U V : Type*} [Fintype I]

/-- Distribution of a label under a finite measure. -/
def labelMass (q : I → ℝ) (l : I → A) (a : A) : ℝ :=
  ∑ i, if l i = a then q i else 0

theorem labelMass_nonneg {q : I → ℝ} (hq : ∀ i, 0 ≤ q i) (l : I → A) (a : A) :
    0 ≤ labelMass q l a :=
  Finset.sum_nonneg fun i _ => by split; exact hq i; exact le_rfl

variable [Fintype A] [Fintype B]

theorem sum_labelMass (q : I → ℝ) (l : I → A) :
    ∑ a, labelMass q l a = ∑ i, q i := by
  unfold labelMass
  rw [Finset.sum_comm]
  simp

theorem sum_by_label {W : Type*} [AddCommMonoid W] [Module ℝ W]
    (q : I → ℝ) (l : I → A) (f : A → W) :
    ∑ i, q i • f (l i) = ∑ a, labelMass q l a • f a := by
  simp only [labelMass, Finset.sum_smul]
  rw [Finset.sum_comm (s := Finset.univ (α := A))]
  simp only [ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

theorem product_mixture (p : A → ℝ) (q : B → ℝ)
    (a : A → U → ℝ) (b : B → V → ℝ) :
    (∑ i, p i • outer (a i)) ⊗ₖ (∑ j, q j • outer (b j)) =
    ∑ ij : A × B, (p ij.1 * q ij.2) • (outer (a ij.1) ⊗ₖ outer (b ij.2)) := by
  ext ⟨u, v⟩ ⟨x, y⟩
  rw [Fintype.sum_prod_type, kronecker_apply, Matrix.sum_apply, Matrix.sum_apply, Finset.sum_mul]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, kronecker_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm _ _ _ _

/-- Separate records for the two endpoints obey a classical density bound. -/
def LabelBound (q : I → ℝ) (l : I → A) (r : I → B) (C : ℝ) : Prop :=
  ∀ a b, labelMass q (fun i => (l i, r i)) (a, b) ≤ C * (labelMass q l a * labelMass q r b)

variable [Fintype U] [Fintype V]

theorem productBound_of_mixture {l : I → A} {r : I → B} {q : I → ℝ}
    {C : ℝ} (hq : ∀ i, 0 ≤ q i) (hq₁ : ∑ i, q i = 1)
    (h : LabelBound q l r C) {a : A → U → ℝ} {b : B → V → ℝ}
    (ha : ∀ i, ∑ u, a i u ^ 2 = 1) (hb : ∀ j, ∑ v, b j v ^ 2 = 1) :
    ProductBound (∑ i, q i • outer (fun x : U × V => a (l i) x.1 * b (r i) x.2)) C := by
  refine ⟨∑ i, labelMass q l i • outer (a i), ∑ j, labelMass q r j • outer (b j),
    sum_outer_posSemidef _ (labelMass_nonneg hq _),
    sum_outer_trace ((sum_labelMass _ _).trans hq₁) ha,
    sum_outer_posSemidef _ (labelMass_nonneg hq _),
    sum_outer_trace ((sum_labelMass _ _).trans hq₁) hb, ?_⟩
  simp only [outer_tensor]
  rw [sum_by_label q (fun i => (l i, r i))
      (fun ij => outer (a ij.1) ⊗ₖ outer (b ij.2)), product_mixture, Finset.smul_sum]
  refine Finset.sum_le_sum ?_
  rintro ⟨i, j⟩ _
  rw [smul_smul, Matrix.le_iff, ← sub_smul]
  exact ((outer_posSemidef _).kronecker (outer_posSemidef _)).smul (sub_nonneg.mpr (h i j))

end UniqueCFT.Entropy.Mutual
end
