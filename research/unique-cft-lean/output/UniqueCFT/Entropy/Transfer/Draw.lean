module

public import UniqueCFT.Entropy.Transfer.Joint
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Ring

/-!
# Independent endpoint samples on a common probability space

The joint table used to define a density differs from the law of its two
independent input samples. We keep both laws visible in the integral formula.
-/

@[expose] public section
noncomputable section

namespace UniqueCFT.Entropy.Transfer

open MeasureTheory

variable {Ω A B P Q : Type*} [MeasurableSpace Ω] [Fintype A] [Fintype B]

/-- A realization of the product of the two endpoint marginals. -/
structure Draw (μ : Measure Ω) (T : A → B → ℝ) where
  left : Ω → A
  right : Ω → B
  measurable : ∀ F : A → B → ℝ, Measurable (fun ω => F (left ω) (right ω))
  integral : ∀ F : A → B → ℝ, (∫ ω, F (left ω) (right ω) ∂μ) =
    ∑ b, col T b * ∑ a, row T a * F a b

variable {μ : Measure Ω} {T : A → B → ℝ}

lemma sum_cell_mul [Fintype P] (p : A → ℝ) (π : A → P) (f : P → ℝ) :
    (∑ i, cell p π i * f i) = ∑ a, p a * f (π a) := by
  simp_rw [← cell_mul_obs]
  exact sum_cell _ _

/-- A finite partition of each draw produces the product of the two
coarsened marginal laws. -/
def Draw.observe [Fintype P] [Fintype Q] (D : Draw μ T) (π : A → P) (σ : B → Q) :
    Draw μ (coarse T π σ) where
  left := π ∘ D.left
  right := σ ∘ D.right
  measurable F := D.measurable (fun a b => F (π a) (σ b))
  integral F := by
    change (∫ ω, F (π (D.left ω)) (σ (D.right ω)) ∂μ) = _
    rw [D.integral (fun a b => F (π a) (σ b))]
    simp_rw [col_coarse, row_coarse, sum_cell_mul]

/-- Every function on a finite alphabet is bounded. -/
lemma exists_abs_bound (F : A → B → ℝ) : ∃ C : ℝ, ∀ a b, |F a b| ≤ C := by
  refine ⟨∑ i, ∑ j, |F i j|, ?_⟩
  intro a b
  exact (Finset.single_le_sum (f := fun j => |F a j|) (fun j _ => abs_nonneg _)
    (Finset.mem_univ b)).trans (Finset.single_le_sum (f := fun i => ∑ j, |F i j|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ a))

namespace Draw

variable [IsFiniteMeasure μ] (D : Draw μ T)

theorem mem (F : A → B → ℝ) : MemLp (fun ω => F (D.left ω) (D.right ω)) 2 μ := by
  obtain ⟨C, hC⟩ := exists_abs_bound F
  exact MemLp.of_bound (D.measurable F).aestronglyMeasurable C
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hC _ _)

/-- A finite table evaluated on the two independent samples as an L² vector. -/
def lift (F : A → B → ℝ) : Lp ℝ 2 μ := (D.mem F).toLp _

theorem lift_ae (F : A → B → ℝ) :
    D.lift F =ᵐ[μ] (fun ω => F (D.left ω) (D.right ω)) :=
  (D.mem F).coeFn_toLp

theorem dist_sq (F G : A → B → ℝ) :
    dist (D.lift F) (D.lift G) ^ 2 =
      ∑ b, col T b * ∑ a, row T a * (F a b - G a b) ^ 2 := by
  rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, L2.inner_def,
    ← D.integral (fun a b => (F a b - G a b) ^ 2)]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (D.lift F) (D.lift G), D.lift_ae F, D.lift_ae G]
    with ω h hF hG
  simp only [h, Pi.sub_apply, hF, hG, Real.inner_apply, sq]

theorem dist_observe_sq [Fintype P] [Fintype Q] (π : A → P) (σ : B → Q) :
    dist (D.lift (density T))
      ((D.observe π σ).lift (density (coarse T π σ))) ^ 2 = jointError T π σ :=
  D.dist_sq (density T) (fun a b => density (coarse T π σ) (π a) (σ b))

end Draw
end UniqueCFT.Entropy.Transfer
end
