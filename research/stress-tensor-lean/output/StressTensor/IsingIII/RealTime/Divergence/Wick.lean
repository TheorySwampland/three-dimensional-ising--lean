module

public import StressTensor.IsingIII.RealTime.Divergence.Main
public import StressTensor.IsingIII.RealTime.Form

/-! Conservation of the phased Euclidean matrix in the open time slab.
Each temporal tensor index contributes a factor of -i. Hence the
temporal derivative appears with coefficient i, before continuation. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Divergence

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT UniqueCFT.Radial UniqueCFT.Coupling
open StressTensor.IsingIII.RadialSpin.Odd
open scoped Topology InnerProductSpace
open UniqueCFT.Diamond.Domain.Magnetic.Plane (foot)

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ}
    {h : IsMagneticCFTLimit ν z μ R Δ} {p : NormalizationTest} {ha : IsVanishingMesh a}
    (D : Source h p ha) (M : Unit.Model μ R p) {l r b ρ : ℝ} {x v : Point 2}

def wick (l r : ℝ) (i j : Fin 3) (x : Point 2) : GNS.space R →L[ℂ] GNS.space R :=
  phase i j • value D M l r i j x

theorem wick_eq (i j : Fin 3) (hl : l < x 0) (hr : x 0 < r) :
    wick D M l r i j x = D.gap M (foot x) i j (sub_pos.mpr hl) (sub_pos.mpr hr) := by
  rw [wick, value_eq D M i j hl hr, Source.gap]

theorem wick_analytic (i j : Fin 3) (hl : l < x 0) (hr : x 0 < r) :
    AnalyticAt ℝ (wick D M l r i j) x :=
  (analyticAt_const (v := phase i j)).fun_smul (analytic M D i j hl hr)

theorem wick_symmetric (i j : Fin 3) (hl : l < x 0) (hr : x 0 < r) :
    wick D M l r i j x = wick D M l r j i x := by
  have he : phase i j = phase j i := by unfold phase; rw [add_comm (if i = 0 then 1 else 0 : ℕ)]
  rw [wick, wick, he, symmetric D M i j hl hr]

theorem wick_traceless (hl : l < x 0) (hr : x 0 < r) :
    wick D M l r 0 0 x = ∑ k : Fin 2, wick D M l r k.succ k.succ x := by
  have he := traceless D M hl hr
  rw [Fin.sum_univ_succ] at he
  have h₁ : phase 0 0 = -1 := by norm_num [phase, Complex.I_sq]
  have h₂ (k : Fin 2) : phase k.succ k.succ = 1 := by simp [phase]
  simp only [wick, h₁, h₂, one_smul, neg_one_smul]
  exact neg_eq_of_add_eq_zero_right he

theorem wick_slope (i j : Fin 3) (hl : l < x 0) (hr : x 0 < r) (v : Point 2) :
    HasLineDerivAt ℝ (wick D M l r i j)
      (phase i j • lineDeriv ℝ (value D M l r i j) x v) x v := by
  have hd := hasLineDerivAt D M i j hl hr v
  unfold HasLineDerivAt at hd ⊢
  exact hd.const_smul (phase i j)

theorem wick_deriv (i j : Fin 3) (hl : l < x 0) (hr : x 0 < r) (v : Point 2) :
    HasLineDerivAt ℝ (wick D M l r i j)
      (lineDeriv ℝ (wick D M l r i j) x v) x v := by
  have hd := wick_slope D M i j hl hr v
  rwa [hd.lineDeriv]

theorem phase_time (j : Fin 3) : Complex.I * phase 0 j = phase 1 j := by
  let n : ℕ := if j = 0 then 1 else 0
  change Complex.I * (-Complex.I)^(1+n) = (-Complex.I)^(0+n)
  rw [zero_add, pow_add, pow_one, ← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]

theorem phase_space (k : Fin 2) (j : Fin 3) : phase k.succ j = phase 1 j := by
  simp [phase]

theorem wick_divergence (j : Fin 3) (hl : l < x 0) (hr : x 0 < r) :
    Complex.I • lineDeriv ℝ (wick D M l r 0 j) x (Pi.single 0 1) +
      (∑ k : Fin 2, lineDeriv ℝ (wick D M l r k.succ j) x (Pi.single k.succ 1)) = 0 := by
  have he := divergence D M j hl hr
  rw [Fin.sum_univ_succ] at he
  simp_rw [fun i => (wick_slope D M i j hl hr (Pi.single i 1)).lineDeriv,
    fun k => phase_space k j]
  rw [smul_smul, phase_time, ← Finset.smul_sum, ← smul_add, he, smul_zero]

theorem matrix_wick_deriv (i j : Fin 3) (hl : l < x 0) (hr : x 0 < r) (v : Point 2)
    (ξ η : GNS.space R) :
    HasLineDerivAt ℝ (fun q => ⟪ξ, wick D M l r i j q η⟫_ℂ)
      ⟪ξ, lineDeriv ℝ (wick D M l r i j) x v η⟫_ℂ x v :=
  ((matrix ξ η).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0
    (wick_deriv D M i j hl hr v)

theorem matrix_wick_divergence (j : Fin 3) (hl : l < x 0) (hr : x 0 < r) (ξ η : GNS.space R) :
    Complex.I * lineDeriv ℝ (fun q => ⟪ξ, wick D M l r 0 j q η⟫_ℂ) x (Pi.single 0 1) +
      (∑ k : Fin 2, lineDeriv ℝ (fun q => ⟪ξ, wick D M l r k.succ j q η⟫_ℂ) x
        (Pi.single k.succ 1)) = 0 := by
  simp_rw [fun i => (matrix_wick_deriv D M i j hl hr (Pi.single i 1) ξ η).lineDeriv]
  simpa only [map_add, map_smul, map_sum, map_zero, smul_eq_mul, matrix_apply] using
    congrArg (matrix ξ η) (wick_divergence D M j hl hr)

end StressTensor.IsingIII.RealTime.Divergence
end
