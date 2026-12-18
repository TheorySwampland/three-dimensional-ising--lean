module

public import StressTensor.Conservation.Inversion.Chain
public import StressTensor.Conservation.Inversion.Correction

/-! Calculate the divergence after pulling a tensor through inversion
and clearing the two frame denominators. This step handles only scalar
component functions and does not assume an Ising realization. -/

@[expose] public section
noncomputable section
namespace StressTensor.Conservation.Inversion

open QFTInfra.Foundation UniqueCFT

abbrev Components := Fin 3 → Fin 3 → Point 2 → ℝ

def divergence (F : Components) (x : Point 2) (b : Fin 3) : ℝ :=
  ∑ i, slope x i (F i b)

def pullback (G : Components) (d b : Fin 3) (x : Point 2) : ℝ :=
  contraction x (fun i j => G i j (Kelvin.inv x)) d b

variable {x : Point 2} {g : Point 2 → ℝ} {G : Components}

private theorem product_diff (x : Point 2) (i j b d : Fin 3) :
    DifferentiableAt ℝ (fun z => frame z i d * frame z j b) x :=
  (frame_diff x i d).mul (frame_diff x j b)

private theorem product_slope (x : Point 2) (i j b d : Fin 3) :
    slope x d (fun z => frame z i d * frame z j b) = productGradient x i j b d := by
  rw [slope_product d (frame_diff x i d) (frame_diff x j b), slope_frame, slope_frame]
  rfl

private theorem term_div (hx : x ≠ 0)
    (hg : DifferentiableAt ℝ g (Kelvin.inv x)) (i j b : Fin 3) :
    (∑ d, slope x d (fun z => frame z i d * frame z j b * g (Kelvin.inv z))) =
      (∑ d, productGradient x i j b d) * g (Kelvin.inv x) +
        slope (Kelvin.inv x) i g * frame x j b := by
  have he (d : Fin 3) :
      slope x d (fun z => frame z i d * frame z j b * g (Kelvin.inv z)) =
        productGradient x i j b d * g (Kelvin.inv x) +
        (frame x i d * slope x d (fun u => g (Kelvin.inv u))) * frame x j b := by
    rw [slope_product d (product_diff x i j b d)
      (g := fun z => g (Kelvin.inv z)) (hg.comp x (differentiable_inv hx)), product_slope]
    ring
  simp only [he, Finset.sum_add_distrib, ← Finset.sum_mul, chain hx hg]

private theorem slope_pullback (hx : x ≠ 0)
    (hg : ∀ i j, DifferentiableAt ℝ (G i j) (Kelvin.inv x)) (d b : Fin 3) :
    slope x d (pullback G d b) =
      ∑ i, ∑ j, slope x d (fun z => frame z i d * frame z j b * G i j (Kelvin.inv z)) := by
  let B (i j : Fin 3) (z : Point 2) := frame z i d * frame z j b * G i j (Kelvin.inv z)
  have h (i j : Fin 3) : DifferentiableAt ℝ (B i j) x :=
    (product_diff x i j b d).mul ((hg i j).comp x (differentiable_inv hx))
  have hs (i : Fin 3) : DifferentiableAt ℝ (fun z => ∑ j, B i j z) x :=
    DifferentiableAt.fun_sum fun j _ => h i j
  change slope x d (fun z => ∑ i, ∑ j, B i j z) = _
  rw [slope_sum d (f := fun i z => ∑ j, B i j z) hs]
  exact Finset.sum_congr rfl fun i _ => slope_sum d (h i)

/-- Divergence of the unnormalized pullback splits into a term from
the frame gradients and the transported divergence. -/
theorem divergence_pullback (hx : x ≠ 0)
    (hg : ∀ i j, DifferentiableAt ℝ (G i j) (Kelvin.inv x)) (b : Fin 3) :
    divergence (pullback G) x b =
      (∑ i, ∑ j, (∑ d, productGradient x i j b d) * G i j (Kelvin.inv x)) +
      ∑ j, divergence G (Kelvin.inv x) j * frame x j b := by
  unfold divergence
  simp only [slope_pullback hx hg]
  rw [commute]
  simp only [term_div hx (hg _ _), Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  simp only [Finset.sum_mul]

/-- The derivative of a conformal density of dimension three cancels
the only remaining term in the divergence of the pullback. -/
theorem pullback_identity (hx : x ≠ 0)
    (hg : ∀ i j, DifferentiableAt ℝ (G i j) (Kelvin.inv x))
    (hs : ∀ i j, G i j (Kelvin.inv x) = G j i (Kelvin.inv x))
    (ht : ∑ i, G i i (Kelvin.inv x) = 0) (b : Fin 3) :
    sqLength x * divergence (pullback G) x b =
      10 * (∑ d, x d * pullback G d b x) +
      sqLength x * (∑ j, divergence G (Kelvin.inv x) j * frame x j b) := by
  rw [divergence_pullback hx hg, mul_add, correction x (fun i j => G i j (Kelvin.inv x)) hs ht]
  rfl

end StressTensor.Conservation.Inversion
end
