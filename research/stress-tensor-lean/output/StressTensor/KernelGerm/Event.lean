module

public import StressTensor.KernelGerm.Weak
public import StressTensor.KernelGerm.Likelihood

/-! Test a weak residual by an inner event times one likelihood kernel.
The limiting test is measured in a controllable enlargement of the inner
region. Only the projection of the residual onto this enlargement enters
the estimate. -/

@[expose] public section
noncomputable section
namespace StressTensor.KernelGerm

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open UniqueCFT UniqueCFT.Transfer UniqueCFT.Mixing UniqueCFT.Entropy.Kosaki
open UniqueCFT.Coupling (localField localField_le law limit_law)
open UniqueCFT.Observation.Gaussian
open StressTensor.KernelScale (space)
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {A T : ℕ → Finset Site} {U V : Set (Point 2)} {r : Realization ν p a μ}
    {k : ℕ → ℕ} {x y : Lp ℝ 2 μ.toMeasure} {s : Set TemperedField}
    {F B : ℕ → SpinConfiguration → ℝ}

/-- A bounded microscopic representative of the local event.
Convergence is needed only on the subsequence used for this event. -/
structure EventAt (r : Realization ν p a μ) (A : ℕ → Finset Site) (k : ℕ → ℕ)
    (s : Set TemperedField) (B : ℕ → SpinConfiguration → ℝ) : Prop where
  reads : ∀ n, SpinLocal (A n) (B n)
  bound : ∀ n τ, |B n τ| ≤ 1
  limit : ∀ᵐ ω ∂law μ, Tendsto (fun n => B (k n) (r.spin (k n) ω)) atTop
    (𝓝 (s.indicator (fun _ => (1 : ℝ)) ω.1))

theorem EventAt.comp (h : EventAt r A k s B) {j : ℕ → ℕ} (hj : Tendsto j atTop atTop) :
    EventAt r A (k ∘ j) s B :=
  ⟨h.reads, h.bound, h.limit.mono fun _ hω => hω.comp hj⟩

theorem realize_event (r : Realization ν p a μ) (hc : Covers a A U)
    (hk : Tendsto k atTop atTop) (hs : MeasurableSet[localField U] s) :
    ∃ (B : ℕ → SpinConfiguration → ℝ) (i : ℕ → ℕ),
      StrictMono i ∧ EventAt r A (k ∘ i) s B := by
  obtain ⟨B, b, e, h₁, h₂, h₃, h₄, h₅⟩ := recover_event r hc hs
  obtain ⟨i, hi, ht⟩ := ae_sample (r := r) h₄ h₃ hk
  refine ⟨B, i, hi, h₁, h₂, ?_⟩
  filter_upwards [ht, h₅] with ω hω he
  rw [← he]
  exact hω

theorem envelope_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Coupling.Space → E} {u : E} {b v : Lp ℝ 2 μ.toMeasure}
    (h : ∀ᵐ ω ∂law μ, |bulkMap μ b ω| ≤ kernel (X ω) u)
    [MeasurableSpace E] [BorelSpace E] (hm : Measurable X) :
    |⟪b, v⟫| ≤ envelope (law μ) X (bulkMap μ v) u := by
  have hi := ((Lp.memLp (bulkMap μ v)).integrable (by norm_num)).abs
  have hc : Integrable (fun ω => |bulkMap μ v ω| * kernel (X ω) u) (law μ) := by
    refine (hi.mul_const (Real.exp (‖u‖ ^ 2 / 2))).mono'
      (hi.aestronglyMeasurable.mul
        ((continuous_shift_kernel u).measurable.comp hm).aestronglyMeasurable) ?_
    refine ae_of_all _ fun ω => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_pos (kernel_pos _ _)]
    exact mul_le_mul_of_nonneg_left (kernel_le _ _) (abs_nonneg _)
  rw [← (bulkMap μ).inner_map_map b v, L2.inner_def]
  refine abs_integral_le_integral_abs.trans (integral_mono_ae
    (L2.integrable_inner (bulkMap μ b) (bulkMap μ v)).abs hc ?_)
  filter_upwards [h] with ω hω
  rw [Real.inner_apply, abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left hω (abs_nonneg _)

end StressTensor.KernelGerm
end
