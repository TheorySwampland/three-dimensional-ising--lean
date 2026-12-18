module

public import StressTensor.Cone.Observed
public import UniqueCFT.Analysis.Signed.Map
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Weak pairing of uniformly bounded orbit-amplitude multipliers with
continuous, possibly unbounded field polynomials. Only the second moment
of the polynomial has to be controlled. -/

@[expose] public section
noncomputable section
namespace StressTensor.Cone

open Filter MeasureTheory UniqueCFT UniqueCFT.Coupling UniqueCFT.Transfer
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open StressTensor.Route
open scoped Topology BoundedContinuousFunction

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {r : Realization ν p a μ} {F : TemperedField → ℝ} {W : ℕ → SpinConfiguration → ℝ}
    {M : ℝ}

/-- Multiplication by a bounded continuous field test on the common realization. -/
theorem bounded_limit (hF : AEStronglyMeasurable F μ.toMeasure)
    (hw : ∀ n, ReadsSquares coordinate (W n)) (hb : ∀ n σ, W n σ ∈ Set.Icc 0 M)
    (ht : TendstoInMeasure (law μ) (fun n => W n ∘ r.spin n) atTop (F ∘ Prod.fst))
    (g : TemperedField →ᵇ ℝ) :
    Tendsto (fun n => ∫ σ, g (normalizedMagnetization ν p (a n) σ) * W n σ ∂ν.val.toMeasure)
      atTop (𝓝 (∫ ω, g ω * F ω ∂μ.toMeasure)) := by
  let Y n := fun ω => g (r.field n ω) * W n (r.spin n ω)
  let X := fun ω : Coupling.Space => g ω.1 * F ω.1
  have hs n : AEStronglyMeasurable (fun σ => g (normalizedMagnetization ν p (a n) σ) *
        W n σ) ν.val.toMeasure :=
    (g.continuous.measurable.comp (normalized_measurable ν p (r.limit.1.1 n))).aestronglyMeasurable.mul
      (square_measurable (hw n) ν)
  have hm n : AEStronglyMeasurable (Y n) (law μ) :=
    (hs n).comp_quasiMeasurePreserving (r.measure n).quasiMeasurePreserving
  have hn : TendstoInMeasure (law μ) Y atTop X :=
    StripWindow.Likelihood.binary_in_measure (· * ·) (field_sample r g) ht hm
      (.of_forall fun _ _ _ ha hb' => ha.mul hb')
  have hi : Tendsto (fun n => ∫ ω, Y n ω ∂law μ) atTop (𝓝 (∫ ω, X ω ∂law μ)) := by
    apply tendsto_of_subseq_tendsto
    intro k hk
    obtain ⟨s,_,ht'⟩ := (hn.comp hk).exists_seq_tendsto_ae
    refine ⟨s,?_⟩
    refine tendsto_integral_of_dominated_convergence (F := Y ∘ k ∘ s) (f := X)
      (fun _ => ‖g‖ * M) (fun _ => hm _) (integrable_const _) ?_ ht'
    intro n
    refine Eventually.of_forall fun ω => ?_
    dsimp only [Function.comp_apply,Y]
    rw [norm_mul]
    refine mul_le_mul (g.norm_coe_le_norm _) ?_ (norm_nonneg _) (norm_nonneg _)
    rw [Real.norm_eq_abs,abs_of_nonneg (hb _ _).1]
    exact (hb _ _).2
  have hX : Signed.Lifted Prod.fst (law μ) μ.toMeasure X (fun ω => g ω * F ω) :=
    ⟨g.continuous.aestronglyMeasurable.mul hF,EventuallyEq.rfl⟩
  rw [hX.integral (limit_law μ)] at hi
  exact hi.congr fun n => Signed.Lifted.integral ⟨hs n,EventuallyEq.rfl⟩ (r.measure n)

def clip (b z : ℝ) : ℝ := max (-b) (min z b)

theorem clip_bound {b : ℝ} (hb : 0 ≤ b) (z : ℝ) : |clip b z| ≤ b :=
  abs_le.mpr ⟨le_max_left _ _,max_le (by linarith) (min_le_right _ _)⟩

theorem clip_eventually (z : ℝ) : ∀ᶠ n : ℕ in atTop, clip n z = z := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |z|)] with n hn
  exact (congrArg (max (-(n : ℝ))) (min_eq_left (abs_le.mp hn).2)).trans
    (max_eq_right (abs_le.mp hn).1)

private theorem clip_error {b : ℝ} (hb : 0 < b) (z : ℝ) :
    z ≤ clip b z + z^2 / b := by
  by_cases hz : z ≤ b
  · rw [clip,min_eq_left hz]
    exact (le_max_right _ _).trans (le_add_of_nonneg_right (by positivity))
  rw [clip,min_eq_right (le_of_not_ge hz),max_eq_right (by linarith)]
  apply le_add_of_nonneg_of_le hb.le
  rw [le_div_iff₀ hb,sq]
  exact mul_le_mul_of_nonneg_left (le_of_not_ge hz) (by linarith)

theorem clip_weighted {b x : ℝ} (hb : 0 < b) (hx : x ∈ Set.Icc 0 M) (z : ℝ) :
    z*x ≤ clip b z*x + (M/b)*z^2 := by
  calc
    _ ≤ (clip b z + z^2/b)*x := mul_le_mul_of_nonneg_right (clip_error hb z) hx.1
    _ ≤ _ := by
      rw [add_mul]
      exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left hx.2 (show 0 ≤ z^2/b by positivity)).trans_eq
        (by ring))

theorem clip_abs (z : ℝ) {b : ℝ} (hb : 0 ≤ b) : |clip b z| ≤ |z| := by
  rcases le_total b |z| with hz|hz
  · exact (clip_bound hb _).trans hz
  · rw [clip,min_eq_left (abs_le.mp hz).2,max_eq_right (abs_le.mp hz).1]

end StressTensor.Cone
end
