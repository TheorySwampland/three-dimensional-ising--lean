module

public import UniqueCFT.Conformal.Modular.Locality.Sample
public import UniqueCFT.Conformal.Diamond.Geometry

/-! Exchange the normal of the Euclidean projection with the direction
separating the two planar supports. Time translations in the original
frame become translations along the first spatial axis. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum.Wick.Locality

open Coupling QFTInfra.Foundation QFTModel.Ising3D

def height (e : Circle) (z : ℂ) : ℝ := ((e : ℂ) * z).im

def tilt (e : Circle) : Rigid where
  Q := !![0,1,0; (e : ℂ).im,0,(e : ℂ).re; (e : ℂ).re,0,-(e : ℂ).im]
  orthogonal := by
    have he : (e : ℂ).re * (e : ℂ).re + (e : ℂ).im * (e : ℂ).im = 1 :=
      Circle.normSq_coe e
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ] <;>
      linarith
  shift := 0

def leftTurn (e : Circle) (α : ℝ) (ω : TemperedField) :=
  (tilt e).sample (tick (-α) (timeMirror.sample ω))

def rightTurn (e : Circle) (β : ℝ) (ω : TemperedField) :=
  (tilt e).sample (tick (-β) ω)

theorem tilt_motion (e : Circle) (x : Point 2) :
    (tilt e).motion x =
      ![x 1,(e : ℂ).im * x 0 + (e : ℂ).re * x 2,(e : ℂ).re * x 0 - (e : ℂ).im * x 2] := by
  rw [Rigid.motion_apply]
  funext i
  fin_cases i <;> simp [tilt,dotProduct,Fin.sum_univ_succ]
  ring

theorem tilt_height (e : Circle) (x : Point 2) :
    height e ⟨(tilt e).motion x 1,(tilt e).motion x 2⟩ = x 0 := by
  have he : (e : ℂ).re * (e : ℂ).re + (e : ℂ).im * (e : ℂ).im = 1 :=
    Circle.normSq_coe e
  simp [tilt_motion,height]
  linear_combination (x 0) * he

theorem tilt_tick (e : Circle) (s : ℝ) (ω : TemperedField) :
    tick s ((tilt e).sample ω) = (tilt e).sample (Coupling.shift (s • Diamond.space 0) ω) := by
  ext f
  rw [tick,Coupling.shift_apply,Rigid.sample_apply,Rigid.sample_apply,Coupling.shift_apply]
  apply congrArg ω
  apply SchwartzMap.ext
  intro x
  rw [Rigid.pull_apply,SchwartzMap.compSubConstCLM_apply,SchwartzMap.compSubConstCLM_apply,
    Rigid.pull_apply]
  apply congrArg f
  rw [tilt_motion,tilt_motion]
  funext i
  fin_cases i <;> simp [timeShiftVec,Diamond.space]

end UniqueCFT.GNS.Spectrum.Wick.Locality
end
