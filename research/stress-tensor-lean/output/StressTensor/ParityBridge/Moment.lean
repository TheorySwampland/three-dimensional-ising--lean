module

public import StressTensor.ParityBridge.WindowBase
public import StressTensor.Separation.Pairing
public import StressTensor.Route.Polynomial.Regular.Basic
import UniqueCFT.Field.Coupling.Shift
import Mathlib.MeasureTheory.Integral.Prod

/-! A fixed-radius translated bump has the same absolute moments at
every measurable center. Joint product integrability therefore holds
even with coincidences or unbounded sets of centers of finite measure. -/

@[expose] public section
noncomputable section
namespace StressTensor.Cone

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory UniqueCFT.Coupling StressTensor.Separation
open StressTensor.Orbit (Seed bump bump_shift measurable_bump_eval)

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {X : Type*} [MeasurableSpace X] {P : Measure X} [IsFiniteMeasure P]
    {n : ℕ} (r : Seed) (s : ℝ) (hs : 0 < s)

theorem measurable_center {x : X → Point 2} (hx : Measurable x) :
    Measurable (fun z : TemperedField × X => z.1 (bump r s hs (x z.2))) := by
  have h := (measurable_bump_eval r s hs 0).comp ((hx.comp measurable_snd).prodMk measurable_fst)
  simpa only [Function.comp_def, act_zero] using h

theorem integrable_center_power (hμ : IsSubsequentialScalingLimit ν p a μ)
    {x : X → Point 2} (hx : Measurable x) (n : ℕ) :
    Integrable (fun z : TemperedField × X => |z.1 (bump r s hs (x z.2))| ^ n)
      (μ.toMeasure.prod P) := by
  refine (integrable_prod_iff' ((measurable_center r s hs hx).abs.pow_const n).aestronglyMeasurable).mpr
    ⟨.of_forall fun y => ?_,?_⟩
  · simpa only [Fin.prod_const, ← abs_pow] using
      ((UniqueCFT.field_product_memLp hμ
        (fun _ : Fin n => bump r s hs (x y))).integrable (by norm_num)).abs
  let F (ω : TemperedField) := ‖|ω (bump r s hs 0)| ^ n‖
  have hm : Measurable F :=
    (((continuous_eval_const (bump r s hs 0)).measurable.abs.pow_const n).norm)
  refine (integrable_const (∫ ω, F ω ∂μ.toMeasure)).congr (.of_forall fun y => ?_)
  have hp := shift_preserving hμ (x y)
  have he := integral_map (μ := μ.toMeasure) hp.measurable.aemeasurable hm.aestronglyMeasurable
  rw [hp.map_eq] at he
  simp only [F, UniqueCFT.Coupling.shift_apply] at he
  simpa only [F, bump_shift r s hs (x y)] using he

private theorem product_le_power_sum (v : Fin n → ℝ) :
    |∏ i, v i| ≤ 1 + ∑ i, |v i| ^ n := by
  cases n with
  | zero => simp
  | succ n =>
    obtain ⟨i,hi,h⟩ := Finset.exists_max_image Finset.univ (fun j => |v j|)
      Finset.univ_nonempty
    rw [Finset.abs_prod]
    refine le_trans (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) h) ?_
    rw [Fin.prod_const]
    exact le_add_of_nonneg_of_le zero_le_one
      (Finset.single_le_sum (f := fun j => |v j| ^ (n+1))
        (fun _ _ => pow_nonneg (abs_nonneg _) _) hi)

theorem integrable_center_product (hμ : IsSubsequentialScalingLimit ν p a μ)
    {x : Fin n → X → Point 2} (hx : ∀ i, Measurable (x i)) :
    Integrable (fun z : TemperedField × X => ∏ i, z.1 (bump r s hs (x i z.2)))
      (μ.toMeasure.prod P) := by
  have hm := Finset.measurable_fun_prod Finset.univ fun i _ => measurable_center r s hs (hx i)
  have hi := (integrable_const (μ := μ.toMeasure.prod P) (1 : ℝ)).add
    (integrable_finsetSum Finset.univ fun i _ => integrable_center_power r s hs hμ (hx i) n)
  refine hi.mono' hm.aestronglyMeasurable (.of_forall fun z => ?_)
  rw [Real.norm_eq_abs]
  exact product_le_power_sum (fun i => z.1 (bump r s hs (x i z.2)))

end StressTensor.Cone
end
