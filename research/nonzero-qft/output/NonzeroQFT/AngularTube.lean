module

public import NonzeroQFT.AngularGeneration
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! Geometry of a complex angular displacement in the coordinate spectral tube. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

/-- Complexify the same two-coordinate action used in the real angular profiles. -/
def complexPlaneAction (i j : Fin 3) (z : ℂ) (x : Fin 3 → ℂ) (k : Fin 3) : ℂ :=
  if k = i then Complex.cos z * x i - Complex.sin z * x j
  else if k = j then Complex.sin z * x i + Complex.cos z * x j else x k

/-- Margin of the tube associated to the bounds H ≥ |Pₖ| on each transverse generator. -/
def coordinateTubeMargin (i : Fin 3) (x : Fin 3 → ℂ) : ℝ :=
  (x i).re - ∑ k ∈ Finset.univ.erase i, |(x k).im|

theorem complexPlaneAction_ofReal {i j : Fin 3} (hij : i ≠ j) (θ : ℝ) (x : Fin 3 → ℝ) :
    complexPlaneAction i j (θ : ℂ) (fun k => (x k : ℂ)) =
      fun k => (((planeRotation i j θ).mulVec x k : ℝ) : ℂ) := by
  funext k
  rcases eq_or_ne k i with rfl | hki
  · simp [complexPlaneAction, planeRotation, coordinatePlaneRotation_mulVec_left hij]
  rcases eq_or_ne k j with rfl | hkj
  · simp [complexPlaneAction, planeRotation, Ne.symm hij, coordinatePlaneRotation_mulVec_right hij]
  · simp [complexPlaneAction, hki, hkj, planeRotation, coordinatePlaneRotation_mulVec_other hki hkj]

theorem complexPlaneAction_add {i j : Fin 3} (hij : i ≠ j) (z w : ℂ) (x : Fin 3 → ℂ) :
    complexPlaneAction i j (z+w) x = complexPlaneAction i j z (complexPlaneAction i j w x) := by
  funext k
  rcases eq_or_ne k i with rfl | hki
  · simp [complexPlaneAction, Ne.symm hij, Complex.cos_add, Complex.sin_add]; ring
  rcases eq_or_ne k j with rfl | hkj
  · simp [complexPlaneAction, Ne.symm hij, Complex.cos_add, Complex.sin_add]; ring
  · simp [complexPlaneAction, hki, hkj]

/-- Along an imaginary rotation only the second coordinate of the rotation
plane contributes to the transverse imaginary displacement. -/
theorem coordinateTubeMargin_imaginary_rotation {i j : Fin 3} (hij : i ≠ j)
    (x : Fin 3 → ℝ) (hx : 0 ≤ x i) (b : ℝ) :
    coordinateTubeMargin i (complexPlaneAction i j ((b : ℂ) * Complex.I) (fun k => (x k : ℂ))) =
      x i * Real.exp (-|b|) := by
  let v := complexPlaneAction i j ((b : ℂ) * Complex.I) (fun k => (x k : ℂ))
  have h₁ : (v i).re = Real.cosh b * x i := by
    simp [v, complexPlaneAction, Complex.cos_mul_I, Complex.sin_mul_I,
      ← Complex.ofReal_cosh, ← Complex.ofReal_sinh, Complex.mul_re, Complex.mul_im]
  have h₂ : (v j).im = Real.sinh b * x i := by
    simp [v, complexPlaneAction, Ne.symm hij, Complex.cos_mul_I, Complex.sin_mul_I,
      ← Complex.ofReal_cosh, ← Complex.ofReal_sinh, Complex.mul_re, Complex.mul_im]
  have hsum : ∑ k ∈ Finset.univ.erase i, |(v k).im| = |(v j).im| := by
    apply Finset.sum_eq_single j
    · intro k hk hkj
      simp [v, complexPlaneAction, (Finset.mem_erase.mp hk).1, hkj]
    · simp [Ne.symm hij]
  change (v i).re - _ = _
  rw [hsum, h₁, h₂, abs_mul, abs_of_nonneg hx, ← sub_mul]
  have htrig : Real.cosh b - |Real.sinh b| = Real.exp (-|b|) := by
    by_cases hb : 0 ≤ b
    · rw [abs_of_nonneg hb, abs_of_nonneg (Real.sinh_nonneg_iff.mpr hb), Real.cosh_sub_sinh]
    · rw [abs_of_neg (lt_of_not_ge hb), abs_of_nonpos (Real.sinh_nonpos_iff.mpr (le_of_not_ge hb))]
      simp
  rw [htrig, mul_comm]

/-- Formula (A20) of the rotation audit gives a strictly positive margin at
every imaginary height above an angle with a positive real time gap. -/
theorem coordinateTubeMargin_complex_rotation {i j : Fin 3} (hij : i ≠ j)
    (x : Fin 3 → ℝ) (θ b : ℝ) (hgap : 0 ≤ (planeRotation i j θ).mulVec x i) :
    coordinateTubeMargin i (complexPlaneAction i j ((θ : ℂ) + b * Complex.I) (fun k => (x k : ℂ))) =
      (planeRotation i j θ).mulVec x i * Real.exp (-|b|) := by
  rw [add_comm, complexPlaneAction_add hij, complexPlaneAction_ofReal hij]
  exact coordinateTubeMargin_imaginary_rotation hij _ hgap b

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
