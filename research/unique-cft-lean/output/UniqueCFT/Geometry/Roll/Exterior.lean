module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Complex.Basic

/-! Disk coordinates at the active end of a circular sweep. Forward
motion points along the real axis and the center of the orbit is at
the point with imaginary coordinate d. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Roll

open Set Real Metric

def g (x : ℝ) (z : ℂ) : ℂ := (z+x)/(1+x*z)

def center (d θ : ℝ) : ℂ := ⟨-(d*sin θ),d*(1-cos θ)⟩

def sweep (d ψ : ℝ) : Set ℂ :=
  {z | ∃ θ ∈ Icc 0 ψ, dist z (center d θ) < 1}

def rear (d ψ : ℝ) : Set ℂ := sweep d ψ \ closedBall 0 1

@[simp] theorem center_zero (d : ℝ) : center d 0 = 0 := by apply Complex.ext <;> simp [center]

@[fun_prop] theorem continuous_center (d : ℝ) : Continuous (center d) := by
  have hc : Continuous (fun θ : ℝ => (-(d*sin θ),d*(1-cos θ))) := by fun_prop
  exact Complex.equivRealProdCLM.symm.continuous.comp hc

theorem open_sweep (d ψ : ℝ) : IsOpen (sweep d ψ) := by
  have he : sweep d ψ = ⋃ θ ∈ Icc 0 ψ, ball (center d θ) 1 := by
    ext z
    simp [sweep]
  rw [he]
  exact isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_ball

theorem open_rear (d ψ : ℝ) : IsOpen (rear d ψ) :=
  (open_sweep _ _).sdiff isClosed_closedBall

end UniqueCFT.Geometry.Roll
end
