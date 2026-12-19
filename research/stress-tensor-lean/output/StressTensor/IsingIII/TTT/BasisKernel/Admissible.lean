module

public import StressTensor.IsingIII.TTT.BasisKernel.Pullback
public import StressTensor.IsingIII.TTT.BasisKernel.Kernel
public import StressTensor.IsingIII.TTT.BasisKernel.Permute
public import StressTensor.IsingIII.TTT.BasisKernel.Primary

/-! All six kinematic laws of the constructed three-point kernel.
Permutation transports middle-slot conservation as an equality of germs,
so no differentiation on coincidence diagonals is used. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.TTT.BasisKernel

open Matrix QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint
open StressTensor.TwoPoint

open Filter
open scoped Topology

variable (p q : ℝ) {u x y : Point 2}

private theorem first_div (hux : u ≠ x) (huy : u ≠ y) (hxy : x ≠ y)
    (B C : Tensor) (b : Fin 3) :
    (∑ d : Fin 3, fderiv ℝ (fun z => value p q z x y (single d b 1) B C)
      u (Pi.single d 1)) = 0 := by
  refine Eq.trans (Finset.sum_congr rfl ?_) (value_div p q hux.symm hxy huy B C b)
  intro d _
  have he : (fun z => value p q z x y (single d b 1) B C) =ᶠ[𝓝 u]
      (fun z => value p q x z y B (single d b 1) C) := by
    filter_upwards [eventually_ne_nhds hux, eventually_ne_nhds huy] with z hzx hzy
    exact (value_swap₁₂ p q hzx hzy hxy _ _ _).symm
  rw [he.fderiv_eq]

private theorem last_div (hux : u ≠ x) (huy : u ≠ y) (hxy : x ≠ y)
    (A B : Tensor) (b : Fin 3) :
    (∑ d : Fin 3, fderiv ℝ (fun z => value p q u x z A B (single d b 1))
      y (Pi.single d 1)) = 0 := by
  refine Eq.trans (Finset.sum_congr rfl ?_) (value_div p q huy hux hxy.symm A B b)
  intro d _
  have he : (fun z => value p q u x z A B (single d b 1)) =ᶠ[𝓝 y]
      (fun z => value p q u z x A (single d b 1) B) := by
    filter_upwards [eventually_ne_nhds huy.symm, eventually_ne_nhds hxy.symm] with z hzu hzx
    exact value_swap₂₃ p q hzu.symm hux hzx _ _ _
  rw [he.fderiv_eq]

theorem kernel_conserved (x : Config 2 3) (hx : Function.Injective x)
    (A : Fin 3 → Tensor) (i b : Fin 3) :
    (∑ d : Fin 3, fderiv ℝ (fun u : Point 2 =>
      kernel p q (Function.update x i u) (Function.update A i (single d b 1)))
      (x i) (Pi.single d 1)) = 0 := by
  have h₁ := hx.ne (by decide : (0 : Fin 3) ≠ 1)
  have h₂ := hx.ne (by decide : (0 : Fin 3) ≠ 2)
  have h₃ := hx.ne (by decide : (1 : Fin 3) ≠ 2)
  fin_cases i <;> simp [kernel_apply]
  · exact first_div p q h₁ h₂ h₃ (A 1) (A 2) b
  · exact value_div p q h₁ h₂ h₃ (A 0) (A 2) b
  · exact last_div p q h₁ h₂ h₃ (A 0) (A 1) b

/-- Every real pair of amplitudes yields a reflection-covariant, smooth,
symmetric, traceless, conserved three-stress kernel. -/
theorem admissible : IsAdmissible (kernel p q) where
  smooth A := value_smooth p q (A 0) (A 1) (A 2)
  symmetricTraceless x _ := kernel_symmetricTraceless p q x
  permute x hx A σ := value_permute p q x hx A σ
  conserved := kernel_conserved p q
  similarity x hx A Q v r hQ hr :=
    value_similarity p q (hx.ne (by decide : (0 : Fin 3) ≠ 1)) (hx.ne (by decide))
      (hx.ne (by decide : (1 : Fin 3) ≠ 2)) (A 0) (A 1) (A 2) hQ hr v
  inversion x hx A hn := by
    rw [Fin.prod_univ_three]
    exact value_inversion p q (hx.ne (by decide : (0 : Fin 3) ≠ 1))
      (hx.ne (by decide : (0 : Fin 3) ≠ 2)) (hx.ne (by decide : (1 : Fin 3) ≠ 2))
      (A 0) (A 1) (A 2) (hn 0) (hn 1) (hn 2)

end StressTensor.IsingIII.TTT.BasisKernel
end
