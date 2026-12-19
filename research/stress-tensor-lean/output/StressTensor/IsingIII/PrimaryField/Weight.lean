module

public import StressTensor.IsingIII.PrimaryField.Orbit
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The weights in the magnetic transmission identity coincide with
the factors in a single primary insertion at zero. The calculation
uses only positive scales and special conformal transformations on
their finite domains. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.PrimaryField

open Filter Set QFTInfra.Foundation UniqueCFT
open QFTModel.Ising3D hiding box Site
open QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Radial
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.PrimaryField
  (Index Kernel IsPrimaryKernel Reads NoHigherSpin)
open RadialSpin.Intrinsic
open scoped Topology

variable {n ℓ : ℕ} {Δ r : ℝ} {Y : Config 2 n} {c : Point 2} {K : Kernel ℓ}

theorem weight_outward (Δ : ℝ) (hr : 0 < r) (hY : Y ∈ box n) :
    weight Δ (r⁻¹ • Y) = ((r ^ Δ)^n)^2 * weight Δ Y := by
  have hi := inv_pos.mpr hr
  have he : ((r⁻¹)^2)^(-Δ) = (r^Δ)^2 := by
    rw [← Real.rpow_natCast_mul hi.le, mul_neg, Real.rpow_neg hi.le, Real.inv_rpow hr.le,
      inv_inv, mul_comm (↑(2:ℕ) : ℝ) Δ, Real.rpow_mul_natCast hr.le]
  have hx (i : Fin n) : sqLength ((r⁻¹ • Y) i) ^ (-Δ) =
      (r^Δ)^2 * sqLength (Y i) ^ (-Δ) := by
    rw [Pi.smul_apply,sqLength_smul,Real.mul_rpow (sq_nonneg _)
      (sqLength_pos (far_ne (box_radius hY i))).le,he]
  simp only [weight,hx,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  rw [← pow_mul,← pow_mul,mul_comm 2 n]

theorem conformal_weight (Δ : ℝ) (hY : Y ∈ box n)
    (hd : ∀ i, 0 < specialDenom c (Y i)) :
    weight Δ Y = (∏ i, specialDenom c (Y i) ^ (-Δ)) *
      weight Δ (fun i => specialMap c (Y i)) := by
  rw [weight,weight,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hx := sqLength_pos (far_ne (box_radius hY i))
  rw [sqLength_specialMap (hd i), Real.div_rpow hx.le (hd i).le,
    mul_div_cancel₀ _ (Real.rpow_pos_of_pos (hd i) (-Δ)).ne']

theorem kernel_outward (hK : IsPrimaryKernel Δ ℓ K) (hY : Y ∈ box n)
    (hr : 0 < r) (hr' : r ≤ 1) (v : Index ℓ) :
    K n v (r⁻¹ • Y) = ((r ^ ((ℓ:ℝ)+1) * (r ^ Δ)^n : ℝ) : ℂ) * K n v Y := by
  have hx := box_scale hY hr hr'
  have he := hK.dilation n _ (box_injective hx) (fun i => far_ne (box_radius hx i)) r hr v
  change _ = ((r ^ ((ℓ:ℝ)+1+(n:ℝ)*Δ) : ℝ) : ℂ) * K n v (r • (r⁻¹ • Y)) at he
  rw [smul_inv_smul₀ hr.ne',Real.rpow_add hr,mul_comm (n:ℝ) Δ,Real.rpow_mul_natCast hr.le] at he
  exact he

theorem kernel_special (hK : IsPrimaryKernel Δ ℓ K) (hY : Y ∈ box n)
    (hd : ∀ i, 0 < specialDenom c (Y i)) (v : Index ℓ) :
    (weight Δ (fun i => specialMap c (Y i)) : ℂ) * K n v Y =
      (weight Δ Y : ℂ) * K n v (fun i => specialMap c (Y i)) := by
  have he : K n v Y = ((∏ i, specialDenom c (Y i) ^ (-Δ) : ℝ) : ℂ) *
      K n v (fun i => specialMap c (Y i)) :=
    hK.conformal n _ (box_injective hY) (fun i => far_ne (box_radius hY i)) c hd v
  rw [he,conformal_weight Δ hY hd,Complex.ofReal_mul]
  ring

theorem kernel_orbit (hK : IsPrimaryKernel Δ ℓ K) (hY : Y ∈ box n)
    (hr : 0 < r) (hr' : r ≤ 1)
    (hd : ∀ i, 0 < specialDenom (-c) (r⁻¹ • Y i)) (v : Index ℓ) :
    ((weight Δ Y * (r ^ Δ)^n : ℝ) : ℂ) * K n v (orbit c r Y) =
      ((weight Δ (orbit c r Y) * r ^ ((ℓ:ℝ)+1) : ℝ) : ℂ) * K n v Y := by
  have hx := box_scale hY hr hr'
  have he : (weight Δ (orbit c r Y) : ℂ) * K n v (r⁻¹ • Y) =
      (weight Δ (r⁻¹ • Y) : ℂ) * K n v (orbit c r Y) :=
    kernel_special hK hx (c := -c) hd v
  rw [kernel_outward hK hY hr hr',weight_outward Δ hr hY] at he
  have hn := Complex.ofReal_ne_zero.mpr (pow_ne_zero n (Real.rpow_pos_of_pos hr Δ).ne')
  apply mul_left_cancel₀ hn
  simp only [Complex.ofReal_mul,Complex.ofReal_pow] at he ⊢
  exact Eq.trans (by ring) (he.symm.trans (by ring))

end StressTensor.IsingIII.PrimaryField
end

set_option pp.proofs true

#check @StressTensor.IsingIII.PrimaryField.weight_outward
#check @StressTensor.IsingIII.PrimaryField.conformal_weight
#check @StressTensor.IsingIII.PrimaryField.kernel_outward
#check @StressTensor.IsingIII.PrimaryField.kernel_special
#check @StressTensor.IsingIII.PrimaryField.kernel_orbit

#print axioms StressTensor.IsingIII.PrimaryField.weight_outward
#print axioms StressTensor.IsingIII.PrimaryField.conformal_weight
#print axioms StressTensor.IsingIII.PrimaryField.kernel_outward
#print axioms StressTensor.IsingIII.PrimaryField.kernel_special
#print axioms StressTensor.IsingIII.PrimaryField.kernel_orbit
