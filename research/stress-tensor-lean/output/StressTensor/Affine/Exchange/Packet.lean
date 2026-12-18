module

public import StressTensor.Affine.Exchange.Gain
public import StressTensor.Affine.Exchange.Taylor

/-! Finite weighted columns, including the parity of their linear
Taylor part under a simultaneous inversion of the row and grid offset. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Exchange

open MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D
open UniqueCFT.Mixing (SpinLocal)
open UniqueCFT.Report.Response (size size_nonneg)

variable {ι : Type*} [Fintype ι] {S T : Finset Site}
    {F : ι → Reading} {G : Reading} {ν : CriticalState} {C B : ℝ}

def packet (w : ι → ℝ) (F : ι → Reading) : Reading := fun σ => ∑ i, w i * F i σ

theorem packet_local (w : ι → ℝ) (h : ∀ i, SpinLocal S (F i)) :
    SpinLocal S (packet w F) := by
  intro σ τ e
  exact Finset.sum_congr rfl fun i _ => congrArg (w i * ·) (h i σ τ e)

theorem packet_even (w : ι → ℝ) (h : ∀ i, EvenSpin (F i)) :
    EvenSpin (packet w F) :=
  fun σ => Finset.sum_congr rfl fun i _ => congrArg (w i * ·) (h i σ)

theorem packet_mean (w : ι → ℝ) (h : ∀ i, SpinLocal S (F i))
    (hc : ∀ i, (∫ σ, F i σ ∂ν.val.toMeasure) = 0) :
    (∫ σ, packet w F σ ∂ν.val.toMeasure) = 0 := by
  unfold packet
  rw [integral_finsetSum _ (fun i _ => ((h i).integrable ν.val).const_mul _)]
  simp only [integral_const_mul, hc, mul_zero, Finset.sum_const_zero]

theorem packet_pair (ν : CriticalState) (w : ι → ℝ) (h : ∀ i, SpinLocal S (F i))
    (hg : SpinLocal T G) :
    pairing ν (packet w F) G = ∑ i, w i * pairing ν (F i) G := by
  simp only [pairing, packet, Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum _ (fun i _ => (((h i).product hg).integrable ν.val).const_mul _)]
  simp only [integral_const_mul]

theorem packet_size (ν : CriticalState) (w : ι → ℝ) (h : ∀ i, SpinLocal S (F i)) :
    size ν (packet w F) ≤ ∑ i, |w i| * size ν (F i) := by
  have hi (i : ι) := ((h i).abs.integrable ν.val).const_mul |w i|
  have hl := (packet_local w h).abs.integrable ν.val
  have he : (∫ σ, ∑ i, |w i| * |F i σ| ∂ν.val.toMeasure) = ∑ i, |w i| * size ν (F i) := by
    rw [integral_finsetSum _ (fun i _ => hi i)]
    simp only [integral_const_mul, size]
  rw [← he]
  refine integral_mono hl (integrable_finsetSum _ (fun i _ => hi i)) ?_
  intro σ
  change |∑ i, w i * F i σ| ≤ _
  exact (Finset.abs_sum_le_sum_abs _ Finset.univ).trans_eq
    (Finset.sum_congr rfl fun i _ => abs_mul _ _)

theorem packet_size_bound (ν : CriticalState) {w g : ι → ℝ} (h : ∀ i, SpinLocal S (F i))
    (hw : ∀ i, |w i| ≤ C * g i) (hc : 0 ≤ C)
    (hg : (∑ i, g i * size ν (F i)) ≤ B) :
    size ν (packet w F) ≤ C * B := by
  apply (packet_size ν w h).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left hg hc)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hw i) (size_nonneg ν _)

theorem packet_split (w u v : ι → ℝ) (c : ℝ) (hw : ∀ i, w i = c * u i + v i)
    (F : ι → Reading) :
    packet w F = c • packet u F + packet v F := by
  funext σ
  simp only [packet, hw, add_mul, mul_assoc, Finset.sum_add_distrib, Pi.smul_apply,
    Pi.add_apply, smul_eq_mul, Finset.mul_sum]

theorem packet_split_pair (ν : CriticalState) (w u v : ι → ℝ) (c : ℝ)
    (hw : ∀ i, w i = c * u i + v i) (h : ∀ i, SpinLocal S (F i)) (hg : SpinLocal T G) :
    pairing ν (packet w F) G =
      c * pairing ν (packet u F) G + pairing ν (packet v F) G := by
  rw [packet_pair ν w h hg, packet_pair ν u h hg, packet_pair ν v h hg]
  simp only [hw, add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]

/-- Inversion pairs rows, possibly with rows of a different offset. The
test need not be symmetric, since its derivative is fixed at the column. -/
theorem first_inversion (ρ : Point 2 → ℝ) (s R : ℝ) (x : ι → Site) (y : Site)
    (e : Equiv.Perm ι) (hx : ∀ i, x (e i) = y + (y - x i))
    (hf : ∀ i σ, F i (fun t => σ (y + (y-t))) = F (e i) σ) :
    InversionOdd y (packet (fun i => first ρ s R (x i) y) F) := by
  intro σ
  unfold packet
  rw [← Equiv.sum_comp e (fun i => first ρ s R (x i) y * F i σ), ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hx, first_odd, hf, neg_mul, neg_neg]

end StressTensor.Affine.Exchange
end
