module

public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint.Definition
import StressTensor.Conservation.Order

/-! Restriction of a single mixed realization. Simultaneous permutation is a
consequence of its separated lattice limit. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.TTT

open Matrix QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint
open QFTModel.Ising3D

private theorem separated {x : Config 2 3} (hx : Function.Injective x) :
    IsSeparated x (Fin.elim0 : Config 2 0) := by
  exact separated_iff.mpr ⟨hx, Function.injective_of_subsingleton _, fun _ j => j.elim0⟩

/-- No change of field, kernel or calibration is made when taking the
pure three-stress restriction. -/
theorem admissible_of_stress {ν : CriticalState} {z : ℝ → NormalizationFactor}
    {μ : FieldLaw} {Δ : ℝ} {ℓ : ℝ × ℝ} {T : StressInsertion} {C : ℝ}
    (hT : IsStressEnergyTensor ν z μ Δ ℓ T C) : IsAdmissible (ofMixed T.kernel) where
  smooth A := (hT.smooth 3 0 A).comp (contDiffOn_id.prodMk
    (contDiffOn_const (c := (Fin.elim0 : Config 2 0)))) (fun _ hx => separated hx)
  symmetricTraceless x hx := hT.symmetricTraceless 3 0 x Fin.elim0 (separated hx)
  permute x hx A σ := Conservation.kernel_reindex hT.separatedLimit (separated hx)
    A σ (Equiv.refl _)
  conserved x hx := hT.conserved 3 0 x Fin.elim0 (separated hx)
  similarity x hx A Q v r hQ hr := by
    have he := (hT.primary 3 0 x Fin.elim0 (separated hx) A).1 Q v r hQ hr
    rw [show (fun j : Fin 0 => r • Q.mulVec (Fin.elim0 j) + v) = Fin.elim0 from
      Subsingleton.elim _ _] at he
    norm_num [ofMixed] at he ⊢
    exact he
  inversion x hx A hn := by
    have he := (hT.primary 3 0 x Fin.elim0 (separated hx) A).2 hn (fun j => j.elim0)
    rw [show (fun j : Fin 0 => (radius (Fin.elim0 j) ^ 2)⁻¹ • (Fin.elim0 j : Point 2)) =
      Fin.elim0 from Subsingleton.elim _ _] at he
    simpa only [ofMixed, Fin.prod_univ_zero, mul_one] using he

end StressTensor.IsingIII.TTT
end
