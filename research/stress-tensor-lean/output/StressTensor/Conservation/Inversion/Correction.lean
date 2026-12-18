module

public import StressTensor.Conservation.Inversion.Frame

/-! Derivatives of the two polynomial reflection factors. In three
dimensions the two indices contribute 8 and 2 after contraction with a
symmetric traceless tensor. Their sum cancels the derivative of the fifth
power of squared radius. -/

@[expose] public section
noncomputable section
namespace StressTensor.Conservation.Inversion

open QFTInfra.Foundation UniqueCFT

def productGradient (x : Point 2) (i j b d : Fin 3) : ℝ :=
  frameGradient x i d d * frame x j b + frame x i d * frameGradient x j b d

def contraction (x : Point 2) (T : Fin 3 → Fin 3 → ℝ) (d b : Fin 3) : ℝ :=
  ∑ i, ∑ j, frame x i d * frame x j b * T i j

theorem commute (f : Fin 3 → Fin 3 → Fin 3 → ℝ) :
    (∑ d, ∑ i, ∑ j, f d i j) = ∑ i, ∑ j, ∑ d, f d i j := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private theorem diagonal_gradient (x : Point 2) (i d : Fin 3) :
    frameGradient x i d d = -2 * x i := by
  by_cases h : d = i
  · subst d
    simp only [frameGradient, delta, ite_true]
    ring
  simp only [frameGradient, delta, ite_true, ite_eq_right h, ite_eq_right (Ne.symm h)]
  ring

private theorem delta_contract (f : Fin 3 → ℝ) (i : Fin 3) :
    (∑ d, f d * delta d i) = f i := by simp [delta]

private theorem gradient_sum (x : Point 2) (i j b : Fin 3) :
    (∑ d, frame x i d * frameGradient x j b d) =
      -2 * x i * frame x j b - 2 * x j * frame x i b - 2 * sqLength x * x b * delta i j := by
  have h (d : Fin 3) :
      frame x i d * frameGradient x j b d =
        2 * delta j b * (x d * frame x i d) -
        2 * x b * (frame x i d * delta d j) - 2 * x j * (frame x i d * delta d b) := by
    unfold frameGradient
    ring
  simp only [h, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_radial,
    delta_contract (frame x i)]
  unfold frame
  ring

theorem product_gradient_sum (x : Point 2) (i j b : Fin 3) :
    (∑ d, productGradient x i j b d) =
      -8 * x i * frame x j b - 2 * x j * frame x i b - 2 * sqLength x * x b * delta i j := by
  simp only [productGradient, diagonal_gradient, Finset.sum_add_distrib,
    gradient_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

private theorem contraction_radial (x : Point 2) (T : Fin 3 → Fin 3 → ℝ) (b : Fin 3) :
    (∑ d, x d * contraction x T d b) =
      -sqLength x * ∑ i, ∑ j, x i * frame x j b * T i j := by
  unfold contraction
  simp only [Finset.mul_sum]
  rw [commute]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [← mul_assoc, ← Finset.sum_mul, sum_radial]

theorem correction (x : Point 2) (T : Fin 3 → Fin 3 → ℝ)
    (hs : ∀ i j, T i j = T j i) (ht : ∑ i, T i i = 0) (b : Fin 3) :
    sqLength x * (∑ i, ∑ j, (∑ d, productGradient x i j b d) * T i j) =
      10 * ∑ d, x d * contraction x T d b := by
  have hswap : (∑ i, ∑ j, x j * frame x i b * T i j) =
      ∑ i, ∑ j, x i * frame x j b * T i j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hs j i]
  have htr : (∑ i, ∑ j, delta i j * T i j) = 0 := by simpa [delta] using ht
  have hsplit : (∑ i, ∑ j, (∑ d, productGradient x i j b d) * T i j) =
      (-8) * (∑ i, ∑ j, x i * frame x j b * T i j) -
        2 * (∑ i, ∑ j, x j * frame x i b * T i j) -
        (2 * sqLength x * x b) * (∑ i, ∑ j, delta i j * T i j) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [product_gradient_sum]
    ring
  rw [hsplit, hswap, htr, contraction_radial]
  ring

end StressTensor.Conservation.Inversion
end
