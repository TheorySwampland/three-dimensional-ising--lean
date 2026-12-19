module

public import StressTensor.IsingIII.DoubleCone.Patch.Basic
public import StressTensor.IsingIII.DoubleCone.EuclideanKernel.Main
public import StressTensor.IsingIII.DoubleCone.Unitary.Main
public import StressTensor.IsingIII.OPE.Buffered.Magnetic.Limit
import UniqueCFT.Field.ReflectionBump

/-! Gram preservation for the common Euclidean positive-time charts. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.DoubleCone

open Matrix QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D
open QFTInfra.WightmanAxiom (WightmanFamily)
open UniqueCFT UniqueCFT.GNS.Spectrum
open StressTensor.IsingIII.OPE.Buffered.Magnetic (Ordered vector gram vector_empty)
open scoped InnerProductSpace ComplexConjugate

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {n m : ℕ} {X : Config 2 n} {Y : Config 2 m}

theorem timeReflection_eq (x : Point 2) : QFTInfra.OsterwalderSchraderAxiom.timeReflection 2 x = theta x := by
  funext i
  fin_cases i <;> simp [QFTInfra.OsterwalderSchraderAxiom.timeReflection, theta]

def pointWeight (Δ : ℝ) (X : Config 2 n) : ℝ := ∏ i, euclideanScale (X i) ^ Δ

theorem pointWeight_pos (Δ : ℝ) (hX : Ordered X) : 0 < pointWeight Δ X :=
  Finset.prod_pos fun i _ => Real.rpow_pos_of_pos
    (euclideanScale_pos (time_ne_ex (hX.1 i))) _

theorem reflected_weight (Δ : ℝ) (X : Config 2 n) (Y : Config 2 m) :
    pointWeight Δ (Fin.append (fun i => QFTInfra.OsterwalderSchraderAxiom.timeReflection 2 (X i)) Y) =
      pointWeight Δ X * pointWeight Δ Y := by
  simp only [pointWeight, Fin.prod_univ_add (a := n) (b := m), Fin.append_left,
    Fin.append_right, timeReflection_eq, euclideanScale_theta]

theorem reflected_image (X : Config 2 n) (Y : Config 2 m) :
    h ∘ Fin.append (fun i => QFTInfra.OsterwalderSchraderAxiom.timeReflection 2 (X i)) Y =
      Fin.append (fun i => QFTInfra.OsterwalderSchraderAxiom.timeReflection 2 ((h ∘ X) i)) (h ∘ Y) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [Function.comp_apply, Fin.append_left, timeReflection_eq, h_theta]
  · simp only [Function.comp_apply, Fin.append_right]

private theorem reflected_off_pole (hX : Ordered X) (hY : Ordered Y) :
    ∀ i, Fin.append (fun j => QFTInfra.OsterwalderSchraderAxiom.timeReflection 2 (X j)) Y i ≠ ex := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_)
  · rw [Fin.append_left, timeReflection_eq]
    intro he
    have hz : -(X j 0) = 0 := congrFun he 0
    exact (hX.1 j).ne' (neg_eq_zero.mp hz)
  · rw [Fin.append_right]
    exact time_ne_ex (hY.1 j)

variable (hσ : IsMagneticCFTLimit ν z μ R Δ)

/-- The two ordered clusters may have unrelated lengths. Neither cluster
contains a stress insertion, so the comparison uses only magnetic data. -/
theorem point_gram (hX : X ∈ patch n) (hY : Y ∈ patch m) :
    ⟪(pointWeight Δ X : ℂ) • vector hσ (h ∘ X),
      (pointWeight Δ Y : ℂ) • vector hσ (h ∘ Y)⟫_ℂ =
        ⟪vector hσ X, vector hσ Y⟫_ℂ := by
  obtain ⟨J, hJ, hc, _⟩ := hσ.2.2.1.2
  have he := euclidean_magnetic_of_covariant hc
    (reflected_append_injective hX.1.1 hY.1.1 hX.1.injective hY.1.injective)
    (reflected_off_pole hX.1 hY.1)
  rw [reflected_image, ← pointWeight, reflected_weight] at he
  rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    gram hσ hJ hX.2 hY.2, gram hσ hJ hX.1 hY.1, he, Complex.ofReal_mul,
    Complex.ofReal_mul, mul_assoc]

abbrev PatchWord := Σ n : ℕ, patch n

def original (u : PatchWord) : GNS.space R := vector hσ u.2.val

def moved (u : PatchWord) : GNS.space R :=
  (pointWeight Δ u.2.val : ℂ) • vector hσ (h ∘ u.2.val)

theorem sameGram : Wick.SameGram (original hσ) (moved hσ) :=
  fun u v => point_gram hσ u.2.property v.2.property

#check @timeReflection_eq
#print axioms timeReflection_eq
#check @pointWeight_pos
#print axioms pointWeight_pos
#check @reflected_weight
#print axioms reflected_weight
#check @reflected_image
#print axioms reflected_image
#check @point_gram
#print axioms point_gram
#check @sameGram
#print axioms sameGram

end StressTensor.IsingIII.DoubleCone
end
