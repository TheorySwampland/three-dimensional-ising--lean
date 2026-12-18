module

public import StressTensor.Sign.Reading
public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Definition
import StressTensor.ThreePoint.Weight
import StressTensor.Magnetic
import Mathlib.Algebra.Order.Round

/-! The prescribed three-point law fixes the sign of both calibration
constants. Reciprocal integer mesh is used only to test the signs of the
same coefficients that occur in the full real mesh limit. -/

@[expose] public section
noncomputable section
namespace StressTensor.Sign

open Filter Matrix MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.Measurement (shear shear_contract shear_lattice)
open scoped Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {ℓ : ℝ × ℝ}
    {Δ : ℝ} {K : MixedKernel} {n : ℕ}

open QFTInfra.WightmanAxiom (WightmanFamily)

def above : Point 2 := ![0,0,1]

def offset (u v : ℤ) : Point 2 := ![(u:ℝ),(v:ℝ),0]

private theorem sample_above (n : ℕ) :
    sample ![above] (n:ℝ)⁻¹ = ![Route.axis n] := by
  funext i j
  fin_cases i
  fin_cases j <;> simp [sample,roundSite,above,Route.axis,div_inv_eq_mul]

private theorem sample_offset (u v : ℤ) (n : ℕ) :
    sample ![offset u v,-offset u v] (n:ℝ)⁻¹ = sites u v n := by
  have hp (w : ℤ) : round ((w:ℝ) * n) = w * (n:ℤ) := by
    simpa using round_intCast (α := ℝ) (w * n)
  have hn (w : ℤ) : round (-((w:ℝ) * n)) = -(w * (n:ℤ)) := by
    simpa using round_intCast (α := ℝ) (-(w * n))
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [sample,roundSite,offset,sites,Route.xy,div_inv_eq_mul,hp,hn]

private theorem above_ne (u v : ℤ) (h : u ≠ 0 ∨ v ≠ 0) :
    above ≠ offset u v ∧ above ≠ -offset u v ∧ offset u v ≠ -offset u v := by
  refine ⟨?_, ?_, ?_⟩
  · intro he
    have hi := congrFun he 2
    norm_num [above,offset] at hi
  · intro he
    have hi := congrFun he 2
    norm_num [above,offset] at hi
  intro he
  have h₀ := congrFun he 0
  have h₁ := congrFun he 1
  simp only [offset,Pi.neg_apply,Matrix.cons_val_zero,Matrix.cons_val_one] at h₀ h₁
  rcases h with h | h
  · exact h (by exact_mod_cast show (u:ℝ) = 0 by linarith only [h₀])
  exact h (by exact_mod_cast show (v:ℝ) = 0 by linarith only [h₁])

theorem limit_reading (hl : HasSeparatedLimit ν z ℓ K) (h3 : HasMagneticThreePoint Δ K)
    (hd : 0 < Δ) (A : Tensor) (u v : ℤ) (h : u ≠ 0 ∨ v ≠ 0) :
    ∃ b : ℝ, b < 0 ∧ Tendsto (reading ν z ℓ A u v) atTop
      (𝓝 (b * contract A (threePointTensor above (offset u v) (-offset u v)))) := by
  obtain ⟨hx,hy,hxy⟩ := above_ne u v h
  have hs := hl 1 2 ![above] ![offset u v,-offset u v] (separated_triple hx hy hxy)
    ![A] (sample _) (sample _) (fun _ ha => ⟨nearest _ ha,nearest _ ha⟩)
  rw [h3 _ _ _ hx hy hxy] at hs
  have ht : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝[>] 0) :=
    tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop
  refine ⟨-(3*Δ)/(8*Real.pi) * ThreePoint.weight Δ above (offset u v) (-offset u v),
    mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (neg_neg_of_pos (by positivity))
      (by positivity)) (ThreePoint.weight_pos Δ hx hy hxy), (hs.comp ht).congr ?_⟩
  intro n
  rw [Function.comp_apply,sample_above,sample_offset]
  rfl

private theorem ordered (hl : HasSeparatedLimit ν z ℓ K) (h3 : HasMagneticThreePoint Δ K)
    (hd : 0 < Δ) (A : Tensor) (u v s t : ℤ) (h : u ≠ 0 ∨ v ≠ 0) (h' : s ≠ 0 ∨ t ≠ 0)
    (hp : 0 < contract A (threePointTensor above (offset u v) (-offset u v)))
    (hn : contract A (threePointTensor above (offset s t) (-offset s t)) < 0) :
    ∃ n : ℕ, 0 < n ∧ reading ν z ℓ A u v n < reading ν z ℓ A s t n := by
  obtain ⟨a,ha,hu⟩ := limit_reading hl h3 hd A u v h
  obtain ⟨b,hb,hs⟩ := limit_reading hl h3 hd A s t h'
  have h₁ := hu.eventually_lt_const (mul_neg_of_neg_of_pos ha hp)
  have h₂ := hs.eventually_const_lt (mul_pos_of_neg_of_neg hb hn)
  exact ((eventually_gt_atTop (0:ℕ)).and
    ((h₁.and h₂).mono (fun _ he => he.1.trans he.2))).exists

theorem positive (hl : HasSeparatedLimit ν z ℓ K) (h3 : HasMagneticThreePoint Δ K)
    (hd : 0 < Δ) : 0 < ℓ.1 ∧ 0 < ℓ.2 := by
  constructor
  · obtain ⟨n,hn,h⟩ := ordered hl h3 hd shear 1 0 0 1 (by decide) (by decide)
      (by rw [shear_contract]; norm_num [above,offset,threePointTensor,
        UniqueCFT.radius_sq_eq_dotProduct,dotProduct,Fin.sum_univ_succ,vecMulVec_apply,
        Matrix.one_apply])
      (by rw [shear_contract]; norm_num [above,offset,threePointTensor,
        UniqueCFT.radius_sq_eq_dotProduct,dotProduct,Fin.sum_univ_succ,vecMulVec_apply,
        Matrix.one_apply])
    exact pos_bond hn h
  obtain ⟨n,hn,h⟩ := ordered hl h3 hd cross 1 1 1 (-1) (by decide) (by decide)
    (by rw [cross,contract_single]; norm_num [above,offset,threePointTensor,
      UniqueCFT.radius_sq_eq_dotProduct,dotProduct,Fin.sum_univ_succ,vecMulVec_apply,
      Matrix.one_apply])
    (by rw [cross,contract_single]; norm_num [above,offset,threePointTensor,
      UniqueCFT.radius_sq_eq_dotProduct,dotProduct,Fin.sum_univ_succ,vecMulVec_apply,
      Matrix.one_apply])
  exact pos_face hn h

theorem positive_of_stress {μ : FieldLaw} {R : WightmanFamily 2} {T : StressInsertion} {C : ℝ}
    (h : IsMagneticCFTLimit ν z μ R Δ) (hT : IsStressEnergyTensor ν z μ Δ ℓ T C) :
    0 < ℓ.1 ∧ 0 < ℓ.2 :=
  positive hT.separatedLimit hT.magneticThreePoint
    (lt_trans (by norm_num : (0:ℝ) < 1/2) (dimension_bounds h.1.1 h.2.1.nonzero h.2.2.1).1)

end StressTensor.Sign
end
