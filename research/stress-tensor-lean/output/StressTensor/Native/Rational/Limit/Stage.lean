module

public import StressTensor.Native.Cut.Project
public import StressTensor.Probe.Coarse.Width
public import StressTensor.Affine.Rotated.Cut
public import StressTensor.Bump.Main
import StressTensor.Probe.Detection.Point
import StressTensor.Unit.Magnetic

/-! For a fixed relative width, one can make every grid width an odd
multiple of the prescribed reflection denominator without changing
the physical resolution or cutoff. The physical test is kept fixed. -/

@[expose] public section
noncomputable section
namespace StressTensor.Native.Rational.Limit

open Filter MeasureTheory QFTInfra.Foundation UniqueCFT.Radial
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.Affine StressTensor.Native.Fourier
open UniqueCFT.Mixing (SpinLocal)
open UniqueCFT.Report.Response (size)
open scoped Topology

variable (d : Cut.Stage) {q : ℕ}

def regrid (hq : Odd q) : Cut.Stage where
  R := d.R
  s n := Probe.Coarse.width q d.δ (d.R n)
  δ := d.δ
  M := d.M
  pos := d.pos
  grow := d.grow
  wide := (Probe.Coarse.width_tendsto hq d.positive).comp d.grow
  odd := .of_forall fun _ => Probe.Coarse.width_odd hq _ _
  ratio := (Probe.Coarse.width_ratio hq d.positive).comp d.grow
  positive := d.positive
  cutoff := d.cutoff
  margin := d.margin

def frame (hq : Odd q) {y : Point 2} (hy : Rotated.IntegralAt q (householder y))
    (n : ℕ) : Rotated.Frame ((regrid d hq).s n) where
  U := householder y
  orthogonal := householder_orthogonal y
  integral := hy.of_dvd (dvd_mul_right q _)

theorem test_outer (f : UnitTest) (x : Point 2) (hx : x ∈ tsupport (f.val : Point 2 → ℝ)) :
    1/2 < ‖x‖ :=
  Probe.exterior_norm (f.property.2 hx)

theorem sensor_outside (z : ℝ → NormalizationFactor) (b : Bool) (f : UnitTest) (n : ℕ) :
    ∃ T, Outside (d.R n) T ∧ SpinLocal T (d.sensor z b f.val n) := by
  obtain ⟨T, hT, ho⟩ := Unit.magnetic_outer z (d.pos n) (f := fun _ : Fin 1 => f.val)
    (fun _ => f.property.1) (fun _ => test_outer f)
  refine ⟨T, ho, fun σ τ he => congrArg (wave b) ?_⟩
  simpa only [Unit.magnetic, Fintype.prod_unique] using hT σ τ he

theorem sensor_size (ν : CriticalState) (z : ℝ → NormalizationFactor)
    (b : Bool) (f : UnitTest) (n : ℕ) :
    size ν (d.sensor z b f.val n) ≤ 1 := by
  have h := (d.sensor_mem ν z b f.val n).integrable (by norm_num)
  refine (integral_mono h.abs (integrable_const 1) (fun _ => wave_bound b _)).trans_eq ?_
  simp

def ordinary (ν : CriticalState) (z : ℝ → NormalizationFactor) (A : Tensor)
    (f : UnitTest) (n : ℕ) :=
  Affine.cut ν (Bump.φ 1) A (d.sensor z false f.val n) (d.R n) (d.s n) d.M

def rotated (ν : CriticalState) (z : ℝ → NormalizationFactor) (A : Tensor)
    (f : UnitTest) (M : ℕ) (F : ∀ n, Rotated.Frame (d.s n)) (n : ℕ) :=
  (F n).cut ν A (Bump.φ 1) (d.R n) (d.sensor z false f.val n) M

end StressTensor.Native.Rational.Limit
end
