module

public import StressTensor.IsingIII.WardCharge.Observable.Local.Flux.Physical
public import StressTensor.IsingIII.WardCharge.Conformal.Main
import StressTensor.Conservation.Inversion.Kernel
import StressTensor.Sampling
import Mathlib.Tactic.Ring

/-! In a purely magnetic background, a single symmetric stress
polarization contracts with the derivative of a cutoff. The finite
set of insertion points does not affect the integrated identity. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Ward

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WickRotationReconstruction (wickRotate)
open QFTInfra.WightmanAxiom (WightmanFamily JointField)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime
  (SeparatedKernel stressComponent)
open ConformalCharge (Generator velocity dilation strainWindow integrand)
open WardCharge (ConstantNear)
open WardCharge
open WardCharge.Observable.Local
open scoped Topology ContDiff
open Conservation.Inversion (first_expansion first_apply component_symm)

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {ℓ : ℝ × ℝ} {T : StressInsertion} {C : ℝ}
    {n : ℕ} {Λ : Type*} {K : SeparatedKernel Λ} {σ : Λ}
    {τ : JointField.TensorLabel 2 Λ} {x : Config 2 n}

theorem strain_sum (A : Fin 3 → Fin 3 → ℝ) (ha : ∀ i j, A i j = A j i)
    (d v : Point 2) :
    (∑ i, ∑ j, ((v i * d j + v j * d i) / 2) * A i j) =
      ∑ i, d i * ∑ j, v j * A i j := by
  let B (i j : Fin 3) := d i * (v j * A i j)
  have he (i j : Fin 3) :
      ((v i * d j + v j * d i) / 2) * A i j = (B i j + B j i) / 2 := by
    unfold B
    rw [ha j i]
    ring
  simp only [he,← Finset.sum_div,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => B j i)]
  simp only [B,Finset.mul_sum]
  ring

theorem separated_empty (hx : Function.Injective x) : IsSeparated ![] x :=
  separated_iff.mpr ⟨Function.injective_of_subsingleton _,hx,fun i => Fin.elim0 i⟩

theorem separated_single (hx : Function.Injective x) {u : Point 2} (hu : u ∉ Set.range x) :
    IsSeparated (Fin.cons u (![] : Config 2 0)) x := by
  let : Subsingleton (Fin (0+1)) := inferInstanceAs (Subsingleton (Fin 1))
  refine separated_iff.mpr ⟨Function.injective_of_subsingleton _,hx,?_⟩
  intro i j
  have hi : i = 0 := Subsingleton.elim _ _
  rw [hi,Fin.cons_zero]
  exact fun he => hu ⟨j,he.symm⟩

theorem density_eq (ht : IsSymmetricTraceless T.kernel) (hx : Function.Injective x)
    {u : Point 2} (hu : u ∉ Set.range x)
    (hs : ∀ i j, stressComponent K τ (fun _ : Fin n => σ) x u i j =
      (T.kernel 1 n ![u] x ![Matrix.single i j 1] : ℂ))
    (g : Generator) (χ : RealTest) :
    Flux.density (Flux.physical K τ (fun _ => σ) x g) χ u =
      (integrand T.kernel ![] x ![] g χ u : ℂ) := by
  let A := fun i j : Fin 3 => Conservation.Inversion.component T.kernel ![] x ![] i j u
  have ha (i j) : A i j = A j i := component_symm ht (separated_single hx hu) ![] i j
  have he (i j) : stressComponent K τ (fun _ : Fin n => σ) x u i j = (A i j : ℂ) :=
    hs i j
  rw [integrand,← first_apply,first_expansion]
  have h := strain_sum A ha (fun i => partialTest i χ u) (velocity g u)
  simp only [Flux.density,Flux.physical,he]
  simpa only [Complex.ofReal_sum,Complex.ofReal_mul] using! congrArg Complex.ofReal h.symm

theorem charge_eq (ht : IsSymmetricTraceless T.kernel) (hx : Function.Injective x)
    (hs : ∀ u, u ∉ Set.range x → ∀ i j,
      stressComponent K τ (fun _ : Fin n => σ) x u i j =
        (T.kernel 1 n ![u] x ![Matrix.single i j 1] : ℂ))
    (g : Generator) (χ : RealTest) :
    Flux.charge (Flux.physical K τ (fun _ => σ) x g) χ =
      (Conformal.charge T.kernel ![] x ![] g χ : ℂ) := by
  have hh : ∀ᵐ u : Point 2, u ∉ Set.range x := by
    rw [ae_iff]
    simpa only [not_not,Set.ofPred_mem_eq] using (Set.finite_range x).measure_zero (volume : Measure (Point 2))
  rw [Flux.charge, Conformal.charge,← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [hh] with u hu
  exact density_eq ht hx hu (hs u hu) g χ

end StressTensor.IsingIII.RealTime.Ward
end

set_option pp.proofs true

#check @StressTensor.IsingIII.RealTime.Ward.strain_sum
#check @StressTensor.IsingIII.RealTime.Ward.separated_empty
#check @StressTensor.IsingIII.RealTime.Ward.separated_single
#check @StressTensor.IsingIII.RealTime.Ward.density_eq
#check @StressTensor.IsingIII.RealTime.Ward.charge_eq

#print axioms StressTensor.IsingIII.RealTime.Ward.strain_sum
#print axioms StressTensor.IsingIII.RealTime.Ward.separated_empty
#print axioms StressTensor.IsingIII.RealTime.Ward.separated_single
#print axioms StressTensor.IsingIII.RealTime.Ward.density_eq
#print axioms StressTensor.IsingIII.RealTime.Ward.charge_eq
