module

public import StressTensor.IsingIII.EvenPair.Truncate.Operator
import UniqueCFT.Conformal.Magnetic.TraceMoment

/-! The translated trace has the same quadratic tail as the original
trace. The sixth-moment Wick estimate applies directly at its center. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.EvenPair.Truncate

open Filter MeasureTheory Metric UniqueCFT UniqueCFT.GNS.Spectrum
open UniqueCFT.Diamond.Domain UniqueCFT.Diamond.Domain.Magnetic
open QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology InnerProductSpace

attribute [local instance] Wick.plane_le
open UniqueCFT.Coupling

theorem tail_integrable {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}
    {b : ℝ} (hb : 0 ≤ b) (f : Lp ℝ 2 ρ) :
    Integrable (fun ω => |Modular.truncate b (f ω) - f ω| ^ 2) ρ := by
  have hm := (Lp.memLp f).aestronglyMeasurable
  have ht := (Modular.truncate_continuous b).comp_aestronglyMeasurable hm
  refine (Lp.memLp f).integrable_sq.mono'
    ((continuous_abs.comp_aestronglyMeasurable (ht.sub hm)).pow 2) ?_
  filter_upwards with ω
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs (f ω)]
  apply pow_le_pow_left₀ (abs_nonneg _)
  rw [(truncate_error hb _).2]
  exact max_le (abs_nonneg _) (sub_le_self _ hb)

variable {ν : CriticalState} {μ : FieldLaw} {R : WightmanFamily 2}
    {p : NormalizationTest} {a : ℕ → ℝ} {K : CorrelationKernel}
    (M : RealTime.Unit.Model μ R p)
    (hμ : IsSubsequentialScalingLimit ν p a (Probe.law μ p))
    (F : Plane.Profile) (hK : RepresentsSeparatedMoments (Probe.law μ p) K)

include hK in
theorem sixth_moment (X : Plane.Place) (n : ℕ) :
    Integrable (fun ω => F.limit hμ (Point.window X n) ω ^ 6) (Probe.law μ p).toMeasure ∧
    (∫ ω, F.limit hμ (Point.window X n) ω ^ 6 ∂(Probe.law μ p).toMeasure) ≤
      15 * ‖F.limit hμ (Point.window X n)‖ ^ 6 := by
  have h := F.limit_even hμ hK (Point.window X n)
    (fun x => (Plane.pointTrial_unit n).nonneg (x - X)) 3
  norm_num [Nat.factorial, ← pow_mul] at h
  exact h

def vacuumError (h : ℝ) : ℝ :=
  ‖Plane.logCutoff F hμ hK M.reconstruction h (GNS.vacuum M.S) -
    Plane.standardVector F hμ hK M.reconstruction h‖

theorem moved_tail (X : Plane.Place) (n : ℕ) :
    (∫ ω, |Modular.truncate (Plane.logHeight K (HeatField.scale n))
      (F.limit hμ (Point.window X n) ω) - F.limit hμ (Point.window X n) ω|^2
      ∂(Probe.law μ p).toMeasure) = vacuumError M hμ F hK (HeatField.scale n) ^ 2 := by
  rw [vacuumError, Plane.logCutoff_error, Plane.standardWindow_eq (HeatField.scale_mem n).1,
    Point.window, F.limit_move hμ hK]
  let f := F.limit hμ (Plane.pointTrial n)
  have hp := shift_preserving hμ (Plane.join 0 X)
  have hm := (tail_integrable (Plane.logHeight_nonneg K (HeatField.scale n)) f).aestronglyMeasurable
  have he := integral_map hp.measurable.aemeasurable
    (f := fun ω => |Modular.truncate (Plane.logHeight K (HeatField.scale n)) (f ω) - f ω|^2)
    (by rw [hp.map_eq]; exact hm)
  rw [hp.map_eq] at he
  refine Eq.trans ?_ he.symm
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_compMeasurePreserving f hp] with ω hω
  exact congrArg (fun x : ℝ => |Modular.truncate (Plane.logHeight K (HeatField.scale n)) x - x|^2)
    hω

theorem cost_bound (r : ℝ) (X : Plane.Place) (n : ℕ) :
    let f := F.limit hμ (Point.window X n)
    let b := Plane.logHeight K (HeatField.scale n)
    Integrable (fun ω => cost r b (f ω)) (Probe.law μ p).toMeasure ∧
      (∫ ω, cost r b (f ω) ∂(Probe.law μ p).toMeasure) ≤
        2 * ((r⁻¹ * vacuumError M hμ F hK (HeatField.scale n))^2 + r^2 * (15 * ‖f‖^6)) := by
  intro f b
  have ht := tail_integrable (Plane.logHeight_nonneg K (HeatField.scale n)) f
  obtain ⟨hi,hb⟩ := sixth_moment hμ F hK X n
  refine ⟨((ht.const_mul ((r⁻¹)^2)).add (hi.const_mul (r^2))).const_mul 2, ?_⟩
  unfold cost
  rw [integral_const_mul, integral_add (ht.const_mul _) (hi.const_mul _),
    integral_const_mul, integral_const_mul]
  unfold f
  rw [moved_tail M hμ F hK, mul_pow]
  exact mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hb (sq_nonneg _))) zero_le_two

#check @tail_integrable
#print axioms tail_integrable
#check @sixth_moment
#print axioms sixth_moment
#check @vacuumError
#print axioms vacuumError
#check @moved_tail
#print axioms moved_tail
#check @cost_bound
#print axioms cost_bound

end StressTensor.IsingIII.EvenPair.Truncate
end
