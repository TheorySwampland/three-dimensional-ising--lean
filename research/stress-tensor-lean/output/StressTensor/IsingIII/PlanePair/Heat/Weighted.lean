module

public import UniqueCFT.Conformal.Domain.PlaneMatrix
import Mathlib.Tactic.Linarith

/-! # Two successive multipliers before projection

It suffices that the square of each real reading times the receiving
vector be square integrable. This condition survives finite sums and
controls both the first and the mixed multiplication. The projection
identity then supplies the two graph pairs on the initial plane.
-/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.PlanePair

open MeasureTheory Filter UniqueCFT
open UniqueCFT.Diamond.Domain.Magnetic

variable {Ω : Type*} {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω] {μ : Measure Ω}
  {w : Ω → ℂ} {f g : Lp ℝ 2 μ}

/-- The fourth moment tested with the density `‖w‖²`, written as an
ordinary square-integrability condition. -/
def WeightedSquare (w : Ω → ℂ) (f : Lp ℝ 2 μ) : Prop :=
  MemLp (fun ω => f ω ^ 2 * ‖w ω‖) 2 μ

theorem WeightedSquare.zero (w : Ω → ℂ) : WeightedSquare w (0 : Lp ℝ 2 μ) := by
  apply MemLp.ae_eq _ (MemLp.zero (ε := ℝ))
  filter_upwards [Lp.coeFn_zero ℝ 2 μ] with ω hω
  simp only [hω, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_mul]

private theorem WeightedSquare.of_le {u : Lp ℝ 2 μ}
    (hf : WeightedSquare w f) (hg : WeightedSquare w g) (hw : AEStronglyMeasurable w μ)
    (hu : ∀ᵐ ω ∂μ, u ω ^ 2 ≤ 2 * (f ω ^ 2 + g ω ^ 2)) : WeightedSquare w u := by
  unfold WeightedSquare at *
  refine ((hf.add hg).const_mul 2).mono'
    (((Lp.memLp u).aestronglyMeasurable.pow 2).mul hw.norm) ?_
  filter_upwards [hu] with ω hω
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (norm_nonneg _)), Pi.add_apply,
    ← add_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hω (norm_nonneg _)

theorem WeightedSquare.add (hf : WeightedSquare w f) (hg : WeightedSquare w g)
    (hw : AEStronglyMeasurable w μ) : WeightedSquare w (f + g) := by
  apply hf.of_le hg hw
  filter_upwards [Lp.coeFn_add f g] with ω hω
  rw [hω, Pi.add_apply]
  exact add_sq_le

theorem WeightedSquare.sub (hf : WeightedSquare w f) (hg : WeightedSquare w g)
    (hw : AEStronglyMeasurable w μ) : WeightedSquare w (f - g) := by
  apply hf.of_le hg hw
  filter_upwards [Lp.coeFn_sub f g] with ω hω
  rw [hω, Pi.sub_apply, sub_eq_add_neg]
  simpa only [neg_sq] using (add_sq_le (a := f ω) (b := -g ω))

theorem WeightedSquare.sum {ι : Type*} (S : Finset ι) (v : ι → Lp ℝ 2 μ)
    (hw : AEStronglyMeasurable w μ) (h : ∀ i ∈ S, WeightedSquare w (v i)) :
    WeightedSquare w (∑ i ∈ S, v i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using WeightedSquare.zero (μ := μ) w
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj)) hw

theorem WeightedSquare.single (hf : WeightedSquare w f) (hw : MemLp w 2 μ) :
    MemLp (fun ω => f ω • w ω) 2 μ := by
  unfold WeightedSquare at hf
  refine (hf.add hw.norm).mono' ((Lp.memLp f).aestronglyMeasurable.smul hw.aestronglyMeasurable) ?_
  refine Eventually.of_forall fun ω => ?_
  rw [norm_smul, Real.norm_eq_abs, Pi.add_apply]
  have h : |f ω| ≤ f ω ^ 2 + 1 := by
    nlinarith [sq_nonneg (|f ω| - 1), sq_abs (f ω), sq_nonneg (f ω)]
  simpa only [add_mul, one_mul] using mul_le_mul_of_nonneg_right h (norm_nonneg (w ω))

theorem WeightedSquare.mixed (hf : WeightedSquare w f) (hg : WeightedSquare w g)
    (hw : AEStronglyMeasurable w μ) : MemLp (fun ω => f ω • g ω • w ω) 2 μ := by
  unfold WeightedSquare at hf hg
  refine (hf.add hg).mono' ((Lp.memLp f).aestronglyMeasurable.smul
    ((Lp.memLp g).aestronglyMeasurable.smul hw)) ?_
  refine Eventually.of_forall fun ω => ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, Pi.add_apply,
    ← add_mul, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  nlinarith [sq_nonneg (|f ω| - |g ω|), sq_abs (f ω), sq_abs (g ω),
    sq_nonneg (f ω), sq_nonneg (g ω)]

theorem projected_pair [Fact (m ≤ m₀)] [IsFiniteMeasure μ]
    {x : Lp ℂ 2 μ} (hf : AEStronglyMeasurable[m] f μ) (hg : AEStronglyMeasurable[m] g μ)
    (hfx : WeightedSquare x f) (hgx : WeightedSquare x g) :
    ∃ y z : Entropy.Planar.Space m μ,
      Plane.Product g ((lpMeas ℂ ℂ m 2 μ).orthogonalProjectionOnto x) y ∧
      Plane.Product f y z := by
  let P := (lpMeas ℂ ℂ m 2 μ).orthogonalProjectionOnto
  have hy := hgx.single (Lp.memLp x)
  have hz := hfx.mixed hgx (Lp.memLp x).aestronglyMeasurable
  let Y := hy.toLp _
  let Z := hz.toLp _
  refine ⟨P Y, P Z, Plane.projection_product hg hy.coeFn_toLp, Plane.projection_product hf ?_⟩
  filter_upwards [hy.coeFn_toLp, hz.coeFn_toLp] with ω he he'
  change Z ω = f ω • Y ω
  exact he'.trans (congrArg (fun v : ℂ => f ω • v) he.symm)

end StressTensor.IsingIII.PlanePair
