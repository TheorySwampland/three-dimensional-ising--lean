module

public import StressTensor.Lower.Window.Integral
public import StressTensor.Unit.Channel
import Mathlib.Tactic.Linarith

/-! An exterior experiment for one polarization. Its value is measured
directly against the magnetic pair, before passing to a separated
three-point kernel. -/

@[expose] public section
noncomputable section
namespace StressTensor.Probe

open MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped RealInnerProductSpace

structure Detector {μ : FieldLaw} (B : Lower.Insertion μ) (j : Unit.Channel) where
  ρ : RealTest
  f : Fin 2 → RealTest
  family : IsCompactFamily f
  compact : HasCompactSupport ⇑ρ
  inner : ∀ x ∈ tsupport ⇑ρ, ‖x‖ < 1 / 8
  outer : ∀ i, ∀ y ∈ tsupport ⇑(f i), 1 / 2 < ‖y‖
  nonzero : (∫ x, Lower.Window.response B (fun x => ρ x • j.polarization) f (1/4) x) ≠ 0

namespace Detector

variable {μ : FieldLaw} {B : Lower.Insertion μ} {j : Unit.Channel}
    (D : Detector B j)

def H (x : Point 2) : Tensor := D.ρ x • j.polarization

def value : ℝ := ∫ x, Lower.Window.response B D.H D.f (1/4) x

theorem value_ne : D.value ≠ 0 := D.nonzero

theorem test : IsTensorTest D.H := by
  have hs : j.polarization.IsSymm := by
    cases j
    · exact Measurement.shear_symmetric
    exact Measurement.symmetricProbe_symm 1
  refine ⟨D.compact.smul_right (f' := fun _ => j.polarization), ?_, ?_⟩
  · intro x
    show (D.H x).transpose = _
    rw [H, Matrix.transpose_smul, hs.eq]
  intro i k
  exact (D.ρ.smooth _).mul (contDiff_const (c := j.polarization i k))

theorem clear : Lower.Clear D.H D.f (1/4) := by
  intro x hx i y hy
  have hi := D.inner x (tsupport_smul_subset_left ⇑D.ρ (fun _ => j.polarization) hx)
  linarith only [hi, D.outer i y hy, norm_le_norm_sub_add y x]

theorem response_eq {Δ : ℝ} (hm : Lower.Magnetic μ Δ) (hl : Lower.Linear B)
    (j : Unit.Channel) (ρ : RealTest) (f : Fin 2 → RealTest) (x : Point 2) :
    Lower.Window.response B (fun x => ρ x • j.polarization) f (1/4) x =
      ρ x * ⟪B x (1/4) j.polarization, hm.vector (f 0) (f 1)⟫ := by
  obtain ⟨T, hT⟩ := hl x (1/4) (by norm_num)
  unfold Lower.Window.response Lower.pairing
  rw [← hm.vector_pair, hT, hT, map_smul, real_inner_smul_left]

theorem value_eq {Δ : ℝ} (hm : Lower.Magnetic μ Δ) (hl : Lower.Linear B) :
    D.value = ∫ x, D.ρ x * ⟪B x (1/4) j.polarization, hm.vector (D.f 0) (D.f 1)⟫ :=
  integral_congr_ae (Filter.Eventually.of_forall (response_eq hm hl j D.ρ D.f))

end Detector
end StressTensor.Probe
end
