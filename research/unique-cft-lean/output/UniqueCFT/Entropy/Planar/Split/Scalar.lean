module

public import UniqueCFT.Entropy.Planar.Split.Intermediate
public import UniqueCFT.Entropy.Planar.Corner
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

/-! A density that makes the inner ring independent of the far
exterior supplies a smaller projection. The original inner correction
reduces window readings to ring readings. The new projection then
reduces them to scalars. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar

open MeasureTheory Filter

variable {α : Type*} {m n v E Z : MeasurableSpace α} [m₀ : MeasurableSpace α]
    {μ : Measure α} [Fact (m ≤ m₀)] [IsProbabilityMeasure μ] {q r g f : α → ℝ}

omit [IsProbabilityMeasure μ] in
theorem RecordBound.op_const (hf : RecordBound μ m f) {c : ℝ}
    (he : f =ᵐ[μ] fun _ => c) : hf.op = (c : ℂ) • (1 : Op (Space m μ)) := by
  apply operator_ext
  intro x
  filter_upwards [hf.op_ae x,he,Lp.coeFn_smul (c : ℂ) x.val] with ω h hω hs
  rw [h,hω]
  exact hs.symm

omit [Fact (m ≤ m₀)] [IsProbabilityMeasure μ] in
/-- A square root with positive lower and finite upper bounds gives a
two-sided density bound in the standard normalization. -/
theorem RecordBound.square_bound (hg : RecordBound μ m g)
    (hl : ∃ b : ℝ, 0 < b ∧ ∀ᵐ x ∂μ, b ≤ g x) :
    ∃ K : ℝ, 0 < K ∧ ∀ᵐ x ∂μ, 1 / K ≤ (g * g) x ∧ (g * g) x ≤ K := by
  obtain ⟨b,hb,hb'⟩ := hl
  obtain ⟨C,hC⟩ := (hg.mul hg).bound
  have ht := mul_pos hb hb
  refine ⟨max (1 / (b*b)) C,lt_of_lt_of_le (one_div_pos.mpr ht) (le_max_left _ _),?_⟩
  filter_upwards [hb',hC] with ω hω hc
  refine ⟨?_,(le_abs_self _).trans (hc.trans (le_max_right _ _))⟩
  have he := one_div_le_one_div_of_le (one_div_pos.mpr ht) (le_max_left (1 / (b*b)) C)
  rw [one_div_one_div] at he
  exact he.trans (mul_self_le_mul_self hb.le hω)

namespace Correction

omit [Fact (m ≤ m₀)] in
theorem of_product (hz : Z ≤ m) (hg : RecordBound μ m g)
    (hl : ∃ b : ℝ, 0 < b ∧ ∀ᵐ x ∂μ, b ≤ g x)
    (hr : Reference μ E Z ⊥ (g * g)) :
    Correction m Z μ (g * g) :=
  ⟨hz,(hg.mul hg).measurable,hg.square_bound hl,hr.normalized bot_le⟩

omit [IsProbabilityMeasure μ] in
theorem root_square_eq (c : Correction m Z μ (g * g)) (hg : RecordBound μ m g)
    (hl : ∃ b : ℝ, 0 < b ∧ ∀ᵐ x ∂μ, b ≤ g x) : c.root.op = hg.op := by
  obtain ⟨b,hb,hb'⟩ := hl
  apply RecordBound.op_congr
  exact hb'.mono fun _ hω => Real.sqrt_mul_self (hb.le.trans hω)

private theorem scalar_commutes {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {B P : Op H} (h : Commute B P) (c : ℂ) : Commute B ((c • (1 : Op H)) * P) := by
  apply ContinuousLinearMap.ext
  intro x
  change B (c • P x) = c • P (B x)
  rw [map_smul]
  exact congrArg (c • ·) (DFunLike.congr_fun h.eq x)

private theorem left_of_sub {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {P Q : Op H} (hp : IsSelfAdjoint P) (hq : IsSelfAdjoint Q)
    (h : P * Q = Q) : Q * P = Q := by
  simpa only [star_mul,hp.star_eq,hq.star_eq] using congrArg star h

theorem scalar_ring (c : Correction m Z μ r) (hr : Reference μ E Z ⊥ r)
    (B : Op (Space m μ)) (hb : Commute B c.op) (x : Op (Space m μ))
    (hx : x ∈ readings m E μ) : Commute B (c.op * x * c.op) := by
  obtain ⟨f,hf,hE,rfl⟩ := hx
  rw [c.compress hr bot_le hf hE, RecordBound.op_const _ (EventuallyEq.of_eq (condExp_bot _))]
  exact scalar_commutes hb _

theorem scalar_window (a : Correction m n μ q) (c : Correction m Z μ r)
    (ha : Reference μ v n E q) (he : E ≤ n) (hr : Reference μ E Z ⊥ r)
    (hsub : a.op * c.op = c.op)
    (B : Op (Space m μ)) (hb : Commute B c.op) (x : Op (Space m μ))
    (hx : x ∈ readings m v μ) : Commute B (c.op * x * c.op) := by
  have hleft := left_of_sub a.selfAdjoint c.selfAdjoint hsub
  obtain ⟨f,hf,hv,rfl⟩ := hx
  let d := (hf.cond E).mono (he.trans a.sub)
  have hd : d.op ∈ readings m E μ := ⟨_,d,(hf.cond E).measurable,rfl⟩
  have ht : c.op * hf.op * c.op = c.op * d.op * c.op := by
    calc
      _ = c.op * (a.op * hf.op * a.op) * c.op := by
        rw [← mul_assoc, ← mul_assoc, hleft, mul_assoc (c.op * hf.op) a.op c.op, hsub]
      _ = _ := by rw [a.compress ha he hf hv,mul_assoc, mul_assoc, hsub]; rfl
  rw [ht]
  exact c.scalar_ring hr B hb _ hd

end Correction
end UniqueCFT.Entropy.Planar
end
