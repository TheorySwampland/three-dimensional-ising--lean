module

public import UniqueCFT.Conformal.Diamond.BoostGeometry
public import UniqueCFT.Conformal.Spectrum.Rotation
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic.Linarith

/-! A proper orthochronous Lorentz transformation in two space dimensions
is a rotation, a boost along the first spatial axis, and a rotation.
The construction uses the spatial part of the time column, also when
that part is zero. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Lorentz

open Matrix QFTInfra.Foundation.Minkowski UniqueCFT.Diamond UniqueCFT.GNS.Spectrum

#check @IsProperOrthochronous
#check @SpatialRotation.inverse
#check @SpatialRotation.proper
#check @boostMatrix_inverse
#check @boostMatrix_proper
#check @Real.sinh_surjective
#check @Complex.norm_mul_exp_arg_mul_I
#check @Circle.exp_surjective
#check @sq_eq_sq₀
#check @mul_eq_one_comm

variable {L M : Matrix (Fin 3) (Fin 3) ℝ}

theorem proper_mul (hL : IsProperLorentz L) (hM : IsProperLorentz M) :
    IsProperLorentz (L * M) := by
  constructor
  · calc
      _ = Mᵀ * (Lᵀ * metric ℝ 2 * L) * M := by simp only [transpose_mul, Matrix.mul_assoc]
      _ = _ := by rw [hL.1,hM.1]
  · rw [det_mul,hL.2,hM.2,one_mul]

theorem rotation_boost (a : Circle) (s : ℝ) :
    IsProperOrthochronous (SpatialRotation.matrix a * boostMatrix 0 s) := by
  have hb := boostMatrix_proper 0 s
  refine ⟨proper_mul (SpatialRotation.proper a).1 hb.1,?_⟩
  rw [Matrix.mul_apply]
  simpa [SpatialRotation.matrix, Fin.sum_univ_succ] using hb.2

theorem column_pair (hL : IsProperLorentz L) (i j : Fin 3) :
    -(L 0 i * L 0 j) + (L 1 i * L 1 j + L 2 i * L 2 j) = metric ℝ 2 i j := by
  have h : (Lᵀ * metric ℝ 2 * L) i j = metric ℝ 2 i j :=
    congrArg (fun A : Matrix (Fin 3) (Fin 3) ℝ => A i j) hL.1
  rw [Matrix.mul_apply] at h
  simpa [metric, Fin.sum_univ_succ] using h

/-- The determinant condition fixes the sign of the second spatial
column when the time column is the standard unit vector. -/
theorem stabilizer (hL : IsProperLorentz L)
    (h₀ : ∀ i, L i 0 = (1 : Matrix (Fin 3) (Fin 3) ℝ) i 0) :
    ∃ b : Circle, L = SpatialRotation.matrix b := by
  have h00 : L 0 0 = 1 := by simpa using h₀ 0
  have h10 : L 1 0 = 0 := by simpa [Matrix.one_apply] using h₀ 1
  have h20 : L 2 0 = 0 := by simpa [Matrix.one_apply] using h₀ 2
  have h01 : L 0 1 = 0 := by
    simpa [h00,h10,h20,metric] using column_pair hL 0 1
  have h02 : L 0 2 = 0 := by
    simpa [h00,h10,h20,metric] using column_pair hL 0 2
  have h11 := column_pair hL 1 1
  have h22 := column_pair hL 2 2
  have hd : L.det = 1 := hL.2
  rw [Matrix.det_fin_three L] at hd
  norm_num [h00,h10,h20,h01,h02,metric] at h11 h22 hd
  have hs : (L 2 2 - L 1 1)^2 + (L 2 1 + L 1 2)^2 = 0 := by
    nlinarith only [h11,h22,hd]
  obtain ⟨hd',hc'⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp hs
  have hd'' : L 2 2 = L 1 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp hd')
  have hc : L 2 1 = -L 1 2 := eq_neg_of_add_eq_zero_left (sq_eq_zero_iff.mp hc')
  let z : ℂ := ⟨L 1 1,L 1 2⟩
  have hz : ‖z‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [Complex.sq_norm,one_pow]
    change L 1 1 * L 1 1 + L 1 2 * L 1 2 = 1
    simpa [hc] using h11
  let b : Circle := ⟨z,mem_sphere_zero_iff_norm.mpr hz⟩
  refine ⟨b,?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [SpatialRotation.matrix,b,z,h00,h10,h20,h01,h02,hd'',hc]

theorem polar (x y : ℝ) :
    ∃ (a : Circle) (s : ℝ), (a : ℂ).re * Real.sinh s = x ∧
      -(a : ℂ).im * Real.sinh s = y := by
  let z : ℂ := ⟨x,-y⟩
  let a := Circle.exp z.arg
  have hz : (a : ℂ) * (‖z‖ : ℂ) = z := by
    rw [mul_comm]
    exact Complex.norm_mul_exp_arg_mul_I z
  obtain ⟨s,hs⟩ := Real.sinh_surjective ‖z‖
  refine ⟨a,s,?_,?_⟩
  · rw [hs]
    simpa only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero] using
      congrArg Complex.re hz
  · rw [hs,neg_mul,neg_eq_iff_eq_neg]
    simpa only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_add] using
      congrArg Complex.im hz

theorem time_column (hL : IsProperOrthochronous L) :
    ∃ (a : Circle) (s : ℝ), ∀ i, (SpatialRotation.matrix a * boostMatrix 0 s) i 0 = L i 0 := by
  obtain ⟨a,s,hx,hy⟩ := polar (L 1 0) (L 2 0)
  let A := SpatialRotation.matrix a * boostMatrix 0 s
  have hA : IsProperOrthochronous A := rotation_boost a s
  have h1 : A 1 0 = L 1 0 := by
    simpa [A,SpatialRotation.matrix,boostMatrix,Matrix.mul_apply,Fin.sum_univ_succ] using hx
  have h2 : A 2 0 = L 2 0 := by
    simpa [A,SpatialRotation.matrix,boostMatrix,Matrix.mul_apply,Fin.sum_univ_succ] using hy
  have h0 : A 0 0 = L 0 0 := by
    apply (sq_eq_sq₀ (zero_le_one.trans hA.2) (zero_le_one.trans hL.2)).mp
    have h := column_pair hA.1 0 0
    rw [h1,h2] at h
    nlinarith only [h,column_pair hL.1 0 0]
  refine ⟨a,s,?_⟩
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

theorem kak (hL : IsProperOrthochronous L) :
    ∃ (a b : Circle) (s : ℝ),
      L = SpatialRotation.matrix a * boostMatrix 0 s * SpatialRotation.matrix b := by
  obtain ⟨a,s,hcol⟩ := time_column hL
  let A := SpatialRotation.matrix a * boostMatrix 0 s
  let Q := boostMatrix 0 (-s) * SpatialRotation.matrix a⁻¹
  have hi : Q * A = 1 := by
    dsimp only [Q,A]
    rw [← Matrix.mul_assoc, Matrix.mul_assoc (boostMatrix 0 (-s)),
      SpatialRotation.inverse, mul_one, boostMatrix_inverse]
  have hq : IsProperLorentz Q :=
    proper_mul (boostMatrix_proper 0 (-s)).1 (SpatialRotation.proper a⁻¹).1
  have he (i : Fin 3) : (Q * L) i 0 = (1 : Matrix (Fin 3) (Fin 3) ℝ) i 0 := by
    calc
      _ = (Q * A) i 0 := by
        rw [Matrix.mul_apply,Matrix.mul_apply]
        exact Finset.sum_congr rfl fun j _ => congrArg (Q i j * ·) (hcol j).symm
      _ = _ := by rw [hi]
  obtain ⟨b,hb⟩ := stabilizer (proper_mul hq hL.1) he
  refine ⟨a,b,s,?_⟩
  change L = A * SpatialRotation.matrix b
  rw [← hb, ← Matrix.mul_assoc, mul_eq_one_comm.mp hi, one_mul]

/-- Multiplicative induction inside the proper orthochronous group. -/
theorem generated (C : Matrix (Fin 3) (Fin 3) ℝ → Prop)
    (hb : ∀ j s, C (boostMatrix j s))
    (hr : ∀ a : Circle, C (SpatialRotation.matrix a))
    (hm : ∀ L M, IsProperOrthochronous L → IsProperOrthochronous M →
      C L → C M → C (L * M)) (hL : IsProperOrthochronous L) : C L := by
  obtain ⟨a,b,s,rfl⟩ := kak hL
  exact hm _ _ (rotation_boost a s) (SpatialRotation.proper b)
    (hm _ _ (SpatialRotation.proper a) (boostMatrix_proper 0 s) (hr a) (hb 0 s)) (hr b)

theorem generated_exp (C : Matrix (Fin 3) (Fin 3) ℝ → Prop)
    (hb : ∀ j s, C (boostMatrix j s))
    (hr : ∀ t : ℝ, C (SpatialRotation.matrix (Circle.exp t)))
    (hm : ∀ L M, IsProperOrthochronous L → IsProperOrthochronous M →
      C L → C M → C (L * M)) (hL : IsProperOrthochronous L) : C L := by
  refine generated C hb ?_ hm hL
  intro a
  obtain ⟨t,rfl⟩ := Circle.exp_surjective a
  exact hr t

#check @proper_mul
#print axioms proper_mul
#check @rotation_boost
#print axioms rotation_boost
#check @column_pair
#print axioms column_pair
#check @stabilizer
#print axioms stabilizer
#check @polar
#print axioms polar
#check @time_column
#print axioms time_column
#check @kak
#print axioms kak
#check @generated
#print axioms generated
#check @generated_exp
#print axioms generated_exp

end StressTensor.IsingIII.RealTime.Lorentz
end
