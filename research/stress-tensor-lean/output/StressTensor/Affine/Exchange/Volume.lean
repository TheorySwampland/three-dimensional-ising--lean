module

public import StressTensor.Affine.Exchange.Aggregate

/-! Three powers are spent on the column count. Six powers are spent
on errors before the Taylor step, leaving a temporary translation
loss of seven powers on boxes in the small-volume regime. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Exchange

open QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Mixing (SpinLocal)
open UniqueCFT.Report.Response (size size_nonneg)

def transient (R : ℝ) (s t : ℕ) (η κ : ℝ) :=
  ((t:ℝ)/R)^η + (R/t)^7*(s:ℝ)^(-κ)

def total (K C E B c J L : ℝ) :=
  2 * (27*27*(2*K*C*allowance B) + 27*729*(3*C*E*pairConstant B c J)) + 27*C*L

variable {ν : CriticalState} {A : Tensor} {s t r k : ℕ} {p c J K E B C L R κ : ℝ}
    {ρ : RealTest} {T : Finset Site} {G : Reading}

theorem total_nonneg (hK : 0 ≤ K) (hC : 0 ≤ C) (hE : 0 ≤ E) (hB : 0 ≤ B)
    (c : ℝ) (hJ : 0 ≤ J) (hL : 0 ≤ L) : 0 ≤ total K C E B c J L := by
  have := allowance_nonneg hB
  have := pairConstant_nonneg hB hJ c
  unfold total
  positivity

theorem Widths.powers (h : Widths R s t) (hp : p < 3/2) (κ : ℝ) :
    let U := transient R s t (p-1) κ
    (R/t)^3 * ((t:ℝ)/R)^(p+2) ≤ U ∧ (R/t)^6 * pairLoss R s t κ ≤ U ∧
      (R/t)^3 * ((t:ℝ)/R)^4 ≤ U := by
  have hr := h.pos
  have ht := h.odd'.pos
  have hu : 0 < (t:ℝ)/R := by positivity
  have hh : (t:ℝ)/R ≤ 1 := (div_le_one hr).mpr (by linarith [h.large])
  have hm : R/t*((t:ℝ)/R) = 1 := by field_simp
  have he := Real.rpow_le_rpow_of_exponent_ge hu hh (by linarith : p-1 ≤ 1)
  have hf := Real.rpow_le_rpow_of_exponent_ge hu hh (by linarith : p-1 ≤ 4)
  rw [Real.rpow_one] at he
  rw [Real.rpow_ofNat] at hf
  have hn : 0 ≤ (R/t)^7*(s:ℝ)^(-κ) := by positivity
  dsimp only [transient, pairLoss]
  refine ⟨?_,?_,?_⟩
  · rw [show p + 2 = 3 + (p-1) by ring, Real.rpow_add hu, Real.rpow_ofNat, ← mul_assoc,
      ← mul_pow, hm, one_pow, one_mul]
    exact le_add_of_nonneg_right hn
  · rw [mul_add, show (10:ℕ) = 6+4 by rfl, pow_add, ← mul_assoc, ← mul_pow, hm, one_pow,
      one_mul, ← mul_assoc, ← pow_succ]
    exact add_le_add_left hf _
  rw [pow_succ ((t:ℝ)/R) 3, ← mul_assoc, ← mul_pow, hm, one_pow, one_mul]
  exact he.trans (le_add_of_nonneg_right hn)

theorem small_volume (h : Widths R s t) (a : Radius r R t k c) (gain : Gain ν r K p)
    (he : Exterior ν E R) (hE : 0 ≤ E) (hd : Decay ν A s t B) (hf : Distant ν A R s t c B)
    (hj : Moving ν A R s t J κ) (hJ : 0 ≤ J) (hc : WindowBound ρ C)
    (hi : ∀ z ∈ tsupport (ρ : Point 2 → ℝ), ‖z‖ < 1/8)
    (hT : Outside R T) (hg : SpinLocal T G) (hL : 0 ≤ L) (hl : ColumnAt ν A R s t G L) :
    |full ν ρ A R t G - full ν ρ A R s G| ≤
      total K C E B c J L * transient R s t (p-1) κ * size ν G := by
  have hK := gain.pos
  have hC := hc.nonneg
  have hG := size_nonneg ν G
  have := allowance_nonneg hd.nonneg
  have := pairConstant_nonneg hd.nonneg hJ c
  let P := 27*27*(2*K*C*allowance B)
  let Q := 27*729*(3*C*E*pairConstant B c J)
  let U := transient R s t (p-1) κ
  obtain ⟨hp,hq,hl'⟩ := h.powers gain.upper κ
  have hb (m : Mode) :
      |average m (outerBox R) s t (term ν ρ A R m s t G)| ≤ (P+Q) * U * size ν G := by
    apply (aggregate_le h a gain he hE hd hf hj hJ hc hi hT hg m).trans
    have hp' := mul_le_mul_of_nonneg_left hp (by unfold P; positivity : 0 ≤ P)
    have hq' := mul_le_mul_of_nonneg_left hq (by unfold Q; positivity : 0 ≤ Q)
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right (add_le_add hp' hq') hG).trans_eq
      (by unfold U; ring))
    unfold P Q
    ring
  have hu : |correction ν (outerBox R) s t (motion ρ A R) G| ≤ 27*C*L * U * size ν G := by
    apply (correction_le h hc hi hL hl).trans
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl'
      (by positivity : 0 ≤ 27*C*L)) hG)
    ring
  exact (full_le ν A h hi hg).trans ((add_le_add (add_le_add (hb .grid) (hb .upgrade)) hu).trans_eq
    (by unfold total P Q U; ring))

end StressTensor.Affine.Exchange
end
