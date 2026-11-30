module

public import NonzeroQFT.TwoPointTubeChart
public import NonzeroQFT.SpectralPacketFrame
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! Coordinate changes for an angular chart whose time axis is either member
of the rotation plane. -/

@[expose] public section

noncomputable section

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open NonzeroQFT OsterwalderSchraderAxiom

/-- Place the chosen time axis first, followed by the untouched two transverse axes. -/
def twoPointTubeCoordinates (i : Fin 3) (z : Fin 3 → ℂ) : Fin 3 → ℂ :=
  Fin.cons (z i) (fun k : Fin 2 => z (i.succAbove k))

@[simp] theorem coordinateTubeMargin_twoPointTubeCoordinates (i : Fin 3) (z : Fin 3 → ℂ) :
    coordinateTubeMargin 0 (twoPointTubeCoordinates i z) = coordinateTubeMargin i z := by
  have hsum : ∑ k : Fin 2, |(z (i.succAbove k)).im| =
      ∑ k ∈ Finset.univ.erase i, |(z k).im| := by
    refine Finset.sum_bij (fun k _ => i.succAbove k) ?_ ?_ ?_ ?_
    · intro k _
      simp [Fin.succAbove_ne]
    · intro k _ l _ h
      exact Fin.succAbove_right_injective h
    · intro k hk
      obtain ⟨l, hl⟩ := Fin.exists_succAbove_eq (Finset.mem_erase.mp hk).1
      exact ⟨l, Finset.mem_univ l, hl⟩
    · intro k _
      rfl
  rw [coordinateTubeMargin_zero, coordinateTubeMargin, ← hsum, Fin.sum_univ_two]
  rfl

theorem differentiable_twoPointTubeCoordinates (i : Fin 3) :
    Differentiable ℂ (twoPointTubeCoordinates i) := by
  apply differentiable_pi.mpr
  intro k
  refine Fin.cases ?_ (fun j => ?_) k
  · exact differentiable_apply i
  · exact differentiable_apply (i.succAbove j)

/-- The complex angular action is holomorphic in the angle at each displacement. -/
theorem differentiable_complexPlaneAction (i j : Fin 3) (x : Fin 3 → ℂ) :
    Differentiable ℂ (fun z => complexPlaneAction i j z x) := by
  apply differentiable_pi.mpr
  intro k
  unfold complexPlaneAction
  split_ifs <;> fun_prop

/-- Swapping the two axes negates the angular parameter. -/
theorem complexPlaneAction_swap {i j : Fin 3} (hij : i ≠ j) (z : ℂ) (x : Fin 3 → ℂ) :
    complexPlaneAction j i (-z) x = complexPlaneAction i j z x := by
  funext k
  rcases eq_or_ne k i with rfl | hi
  · simp [complexPlaneAction, hij, Complex.cos_neg, Complex.sin_neg]
    ring
  rcases eq_or_ne k j with rfl | hj
  · simp [complexPlaneAction, Ne.symm hij, Complex.cos_neg, Complex.sin_neg]
    ring
  · simp [complexPlaneAction, hi, hj]

/-- A positive real time projection on one coordinate gives the exact tube
margin for the spectral transform in that coordinate frame. -/
theorem coordinateTubeMargin_twoPointAngularChart {i j : Fin 3} (hij : i ≠ j)
    (x : Point 2) (θ b : ℝ) (hpos : 0 ≤ (planeRotation i j θ).mulVec x i) :
    coordinateTubeMargin 0 (twoPointTubeCoordinates i
      (complexPlaneAction i j ((θ : ℂ) + b * Complex.I) (fun k => (x k : ℂ)))) =
      (planeRotation i j θ).mulVec x i * Real.exp (-|b|) := by
  rw [coordinateTubeMargin_twoPointTubeCoordinates]
  exact coordinateTubeMargin_complex_rotation hij x θ b hpos

/-- In real coordinates the splitting is inverse to physical assembly along
the coordinate normal and the two transverse directions. -/
theorem coordinatePacketTransverse_split (i : Fin 3) (x : Point 2) :
    x i • Pi.single i (1 : ℝ) + coordinatePacketTransverse i
      (WithLp.toLp 2 (fun j : Fin 2 => x (i.succAbove j))) = x := by
  ext k
  rcases Fin.eq_self_or_eq_succAbove i k with rfl | ⟨j, rfl⟩
  · simp
  · simp [Fin.succAbove_ne]

end ConstructiveQFT.Model.Ising3D.ScalingLimit
