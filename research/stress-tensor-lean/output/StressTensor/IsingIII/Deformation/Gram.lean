module

public import StressTensor.IsingIII.Deformation.Gram.Bound
public import StressTensor.IsingIII.Score.Estimate
import StressTensor.Measurement.Axis
import Mathlib.Tactic.Positivity

/-! The number of centers is chosen before the common positive scale.
Both windows in each pair may depend on this scale and on the center.
A single transported majorant controls the diagonal and all crossings. -/

@[expose] public section
namespace StressTensor.IsingIII.Deformation

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTInfra.WightmanAxiom (WightmanFamily)
open scoped Topology
open StressTensor.Shear.Fusion (transport)

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {W : RealTest}

private theorem cross_envelope (h : IsMagneticCFTLimit ν z μ R Δ)
    (hW : Score.Window W) {m : ℕ} {x : Fin m → Point 2} (hx : Function.Injective x)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s : Set.Ioi (0 : ℝ) in atBot, ∀ i j, i ≠ j →
      (s.val ^ (2 * Δ) * mixedMoment μ
        ![transport (x i) s.property W, transport (x j) s.property W]) ^ 2 ≤ ε := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases hij : i = j
  · exact Eventually.of_forall fun _ hne => (hne hij).elim
  have ht := (Score.cross_zero h (Measurement.dimension_pos h) (hx.ne hij)
    hW.compact hW.compact hW.nonneg hW.nonneg hW.mass hW.mass).pow 2
  rw [zero_pow (by decide : 2 ≠ 0)] at ht
  exact (ht.eventually_lt_const hε).mono fun _ hs _ => hs.le

/-- The covariance sum of the normalized window products is at most
linear in their number. Only the majorant and its amplitude enter L. -/
theorem gram_envelope (h : IsMagneticCFTLimit ν z μ R Δ) (hW : Score.Window W)
    (B : ℝ) (hB : 0 < B) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (m : ℕ), 0 < m → ∀ (x : Fin m → Point 2), Function.Injective x →
      ∀ᶠ s : Set.Ioi (0 : ℝ) in atBot, ∀ f g : Fin m → RealTest,
        (∀ i, f i ≠ 0 ∧ g i ≠ 0) →
        (∀ i y, 0 ≤ f i y ∧ f i y ≤ B * transport (x i) s.property W y) →
        (∀ i y, 0 ≤ g i y ∧ g i y ≤ B * transport (x i) s.property W y) →
        ∑ i, ∑ j, (s.val ^ (2 * Δ)) ^ 2 * Score.gram μ (f i) (g i) (f j) (g j) ≤
          (m : ℝ) * L := by
  refine ⟨2 * (B ^ 2 * mixedMoment μ ![W,W]) ^ 2 + 1, by positivity, ?_⟩
  intro m hm x hx
  have hb : 0 < 2 * (B ^ 2) ^ 2 := mul_pos zero_lt_two (pow_pos (pow_pos hB _) _)
  have hε : 0 < (m : ℝ)⁻¹ / (2 * (B ^ 2) ^ 2) :=
    div_pos (inv_pos.mpr (Nat.cast_pos.mpr hm)) hb
  filter_upwards [cross_envelope h hW hx hε] with s hs f g hn hf hg
  have hentry (i j : Fin m) := gram_le_envelope h (s.val ^ (2 * Δ)) (hn i) (hn j)
    (hf i) (hg i) (hf j) (hg j)
  refine Score.matrix_bound hm _ ?_ ?_
  · intro i
    exact (hentry i i).trans_eq (by rw [Score.pair_transport h])
  intro i j hij
  refine (hentry i j).trans ?_
  rw [mul_pow (B ^ 2), ← mul_assoc, mul_comm]
  exact (le_div_iff₀ hb).mp (hs i j hij)

end StressTensor.IsingIII.Deformation
