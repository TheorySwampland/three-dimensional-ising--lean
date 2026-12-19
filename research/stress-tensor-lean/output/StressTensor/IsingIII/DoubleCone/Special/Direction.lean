module

public import StressTensor.IsingIII.DoubleCone.Special.Basic

/-! The chart sends the special direction centered at the right tip to
a constant translation. Its logarithmic scale derivative has the opposite sign. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.DoubleCone.Special

open Filter Set QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime
open UniqueCFT UniqueCFT.GNS.Spectrum
open FieldIdentity (LocalWord)
open scoped Topology ContDiff InnerProductSpace SchwartzMap

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {n m : ℕ} {a r : ℝ} {i : Fin 3}
    {O P : Set (Point 2)} {x y : Point 2} {f : RealTest}
    {F : Fin n → RealTest} {G : Fin m → RealTest}

def basis (i : Fin 3) : Point 2 := Pi.single i 1

def direction (i : Fin 3) : Point 2 := (2 : ℝ) • rho (basis i)

theorem field_tip (i : Fin 3) (x : Point 2) :
    field i 1 x = density i 1 x • (x - ex) + d x • basis i := by
  have he : (x - ex) 0 ^ 2 - (x - ex) 1 ^ 2 - (x - ex) 2 ^ 2 = -d x := by
    norm_num [ex,d]
    ring
  rw [field, Ward.special, density, one_smul, he, neg_smul, sub_neg_eq_add]
  rfl

def first (x v : Point 2) : ℝ :=
  2 * (-(x 0 * v 0) + (x 1 - 1) * v 1 + x 2 * v 2)

theorem first_field (x : Point 2) (i : Fin 3) :
    first x (field i 1 x) = density i 1 x * d x := by
  rw [field_tip]
  simp only [first, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, density, one_smul]
  fin_cases i <;> norm_num [basis, Ward.pairing, Pi.single_apply, ex, d] <;> ring

theorem direction_image (i : Fin 3) (hx : x ∈ cone) :
    (fderiv ℝ g x) (field i 1 x) = direction i := by
  have hd := d_pos hx
  rw [(deriv_g hd).fderiv]
  change scale x • (L x).mulVec (field i 1 x) = _
  have ho : (![x 0,x 1-1,x 2] : Point 2) = x - ex := by
    funext j
    fin_cases j <;> simp [ex]
  have hp : reflectionFactor x (field i 1 x) = density i 1 x :=
    (div_eq_iff hd.ne').mpr (first_field x i)
  rw [L_reflection, hp, ho, field_tip, add_sub_cancel_left]
  have hr : rho (d x • basis i) = d x • rho (basis i) := by
    funext j
    fin_cases j <;> simp [rho]
  rw [hr, smul_smul, scale, div_mul_cancel₀ _ hd.ne']
  rfl

theorem line (x v : Point 2) : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
  simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x

theorem denominator_line (x v : Point 2) :
    HasDerivAt (fun t : ℝ => d (x + t • v)) (first x v) 0 := by
  have hc (i : Fin 3) : HasDerivAt (fun t : ℝ => (x + t • v) i) (v i) 0 := by
    simpa only [one_mul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
      ((hasDerivAt_id' (0 : ℝ)).mul_const (v i)).const_add (x i)
  refine ((((hc 1).const_sub 1).fun_pow 2).fun_add ((hc 2).fun_pow 2) |>.fun_sub
    ((hc 0).fun_pow 2)).congr_deriv ?_
  norm_num [first]
  ring

theorem scale_tangent (i : Fin 3) (hx : x ∈ cone) :
    HasDerivAt (fun t : ℝ => scale (x + t • field i 1 x))
      (-(density i 1 x) * scale x) 0 := by
  have hd := d_pos hx
  refine ((hasDerivAt_const (0 : ℝ) (2 : ℝ)).fun_div (denominator_line x (field i 1 x))
    (by simpa using hd.ne')).congr_deriv ?_
  rw [first_field]
  simp only [scale, zero_smul, add_zero]
  field_simp
  ring

theorem scale_power_tangent (i : Fin 3) (hx : x ∈ cone) (p : ℝ) :
    HasDerivAt (fun t : ℝ => scale (x + t • field i 1 x) ^ p)
      (-(p * density i 1 x) * scale x ^ p) 0 := by
  have hp := scale_pos hx
  refine ((scale_tangent i hx).rpow_const (p := p)
    (.inl (by simpa using hp.ne'))).congr_deriv ?_
  rw [zero_smul, add_zero, Real.rpow_sub_one hp.ne']
  field_simp

#check @field_tip
#print axioms field_tip
#check @first_field
#print axioms first_field
#check @direction_image
#print axioms direction_image
#check @line
#print axioms line
#check @denominator_line
#print axioms denominator_line
#check @scale_tangent
#print axioms scale_tangent
#check @scale_power_tangent
#print axioms scale_power_tangent

end StressTensor.IsingIII.DoubleCone.Special
end
