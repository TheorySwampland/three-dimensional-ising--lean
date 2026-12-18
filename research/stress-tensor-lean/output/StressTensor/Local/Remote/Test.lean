module
public import StressTensor.Ward.Noise
import UniqueCFT.Conformal.ObservationBoundGaussian

/-! Wick-ordered quadratic and cosine tests of the same whitened
report. The subtraction and the exponential remove only the standard
Gaussian instrumental noise. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local.Remote

open Filter MeasureTheory ProbabilityTheory UniqueCFT.Observation.Gaussian
open scoped RealInnerProductSpace ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def wick (u v y : E) : ℝ := ⟪u,y⟫ * ⟪v,y⟫ - ⟪u,v⟫

def cosine (u y : E) : ℝ := Real.exp (‖u‖^2/2) * Real.cos ⟪u,y⟫

theorem wick_continuous (u v : E) : Continuous (wick u v) := by
  unfold wick
  fun_prop

theorem cosine_continuous (u : E) : Continuous (cosine u) := by
  unfold cosine
  fun_prop

theorem cosine_bound (u y : E) : |cosine u y| ≤ Real.exp (‖u‖^2/2) := by
  rw [cosine, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem is_wick (u v : E) :
    Ward.Wick (fun i : Bool => if i then v else u) {false,true} (wick u v) := by
  let q := fun i : Bool => if i then v else u
  have hl : Ward.Wick q {true} (fun y => ⟪v,y⟫) := by
    simpa [q] using Ward.Wick.insert (i := true) (by simp)
      (Ward.Wick.empty q) (G := fun _ _ => 1) (fun _ => by simpa using Ward.Wick.empty q)
  let G : Bool → E → ℝ := fun i y => if i then 1 else ⟪v,y⟫
  have hg : ∀ i, Ward.Wick q (({true} : Finset Bool).erase i) (G i) := by
    intro i
    cases i
    · simpa [G] using hl
    simpa [G] using Ward.Wick.empty q
  have hw := Ward.Wick.insert (i := false) (by simp) hl hg
  unfold wick
  simpa [q, G, real_inner_comm u v] using hw

theorem wick_moments (u v s : E) (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp (fun y => wick u v (y+s)) p (stdGaussian E) :=
  (is_wick u v).moments s p hp

theorem cosine_moments (u s : E) (p : ℝ≥0∞) (_hp : p ≠ ∞) :
    MemLp (fun y => cosine u (y+s)) p (stdGaussian E) := by
  refine MemLp.of_bound ((cosine_continuous u).comp
    (continuous_id.add continuous_const)).aestronglyMeasurable (Real.exp (‖u‖^2/2)) ?_
  exact Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact cosine_bound _ _

theorem wick_integrable (u v s : E) :
    Integrable (fun y => wick u v (y+s)) (stdGaussian E) :=
  (is_wick u v).integrable s

theorem cosine_integrable (u s : E) :
    Integrable (fun y => cosine u (y+s)) (stdGaussian E) :=
  (cosine_moments u s 1 (by simp)).integrable le_rfl

theorem wick_recover (u v s : E) :
    (∫ y, wick u v (y+s) ∂stdGaussian E) = ⟪u,s⟫ * ⟪v,s⟫ := by
  simpa using (is_wick u v).recover s

theorem cosine_recover (u s : E) :
    (∫ y, cosine u (y+s) ∂stdGaussian E) = Real.cos ⟪u,s⟫ := by
  simp only [cosine, inner_add_right, add_comm ⟪u,_⟫ ⟪u,s⟫]
  rw [integral_const_mul, integral_cos_add_inner, ← mul_assoc, ← Real.exp_add, neg_div,
    add_neg_cancel, Real.exp_zero, one_mul]

end StressTensor.Local.Remote
end
