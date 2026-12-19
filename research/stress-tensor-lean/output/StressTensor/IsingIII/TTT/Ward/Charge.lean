module

public import StressTensor.IsingIII.TTT.Realization
public import StressTensor.IsingIII.TTT.Basis
public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.DilationCharge.Definition
import StressTensor.IsingIII.WardCharge.Main
import StressTensor.Sampling

/-! Only a single stress spectator is needed. The two-point
normalization fixes the right side for a reflected spectator test. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.TTT.Ward

open Filter Matrix MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint
open StressTensor.TwoPoint
open scoped Topology

open DilationCharge
open QFTInfra.WightmanAxiom (WightmanFamily)

/-- The diagonal TT specialization of the local dilation law.
The spectator polarization is reflected to remove the inversion in TT. -/
def HasTTCharge (K : Kernel) (C : ℝ) : Prop :=
  ∀ (y : Point 2), y ≠ 0 → ∀ B : Tensor, B.IsSymm → B.trace = 0 →
    ∀ f : RealTest, IsCutoff (m := 0) f 0 ![y] Fin.elim0 →
      (∫ u, K ![u, 0, y] ![strainWindow f 0 u, B, transform (inversionMatrix y) B]) =
        3 * (C / radius y ^ 6 * contract B B)

private theorem cons_pair {E : Type*} (a b : E) : Fin.cons a ![b] = ![a, b] := by
  funext i
  fin_cases i <;> rfl

private theorem cons_triple {E : Type*} (a b c : E) : Fin.cons a ![b, c] = ![a, b, c] := by
  funext i
  fin_cases i <;> rfl

/-- This uses the charge of the very same insertion as the two-point law. -/
theorem charge_of_stress {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} (h : IsMagneticCFTLimit ν z μ R Δ)
    {ℓ : ℝ × ℝ} (hD : 0 < ℓ.1) (hF : 0 < ℓ.2) {T : StressInsertion} {C : ℝ}
    (hC : 0 < C) (hT : IsStressEnergyTensor ν z μ Δ ℓ T C) :
    HasTTCharge (ofMixed T.kernel) C := by
  intro y hy B hs ht f hf
  have hsep : IsSeparated (Fin.cons 0 ![y]) (Fin.elim0 : Config 2 0) := by
    rw [cons_pair, separated_iff]
    refine ⟨?_, Function.injective_of_subsingleton _, fun _ j => j.elim0⟩
    intro i j he
    fin_cases i <;> fin_cases j <;> simp_all
  have hq := (stress_dilation_charge ν z μ R Δ h ℓ hD hF T C hC hT 0 ![y]
    Fin.elim0 hsep ![transform (inversionMatrix y) B] B f hf).2
  have hp := (hT.stressTwoPoint y hy B (transform (inversionMatrix y) B) hs ht
    (transform_symm _ hs) ((transform_trace (reflection_orthogonal hy) B).trans ht)).1
  rw [reflection_transform hy] at hp
  simp only [integrand, cons_pair, cons_triple, hp] at hq
  exact hq

end StressTensor.IsingIII.TTT.Ward
end
