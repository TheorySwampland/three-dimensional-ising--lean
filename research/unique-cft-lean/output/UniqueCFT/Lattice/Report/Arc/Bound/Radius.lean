module

public import UniqueCFT.Lattice.Report.Arc.Bound.Component
public import UniqueCFT.Lattice.Report.Null.Resampling.Estimate
import NonzeroQFT.AtlasUpperCubeGeometry
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Passing from the fine radius to the coarse radius costs a
fixed change of constants. Products over a coarse cube have degree
at most three times their degree in the number of sites. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Posterior

open QFTModel.Ising3D Null Radial
open ConstructiveQFT.Model.Ising3D.ScalingLimit (box_card_cast)
open scoped Classical TensorProduct

theorem coarse_growth {C : ℝ} (hc : 0 ≤ C) (d n j : ℕ) :
    C*(1+(size n j:ℝ))^d ≤ C*(1+(n:ℝ))^d*(1+(j:ℝ))^d := by
  have hs : ((n/2:ℕ):ℝ) ≤ (n:ℝ) := Nat.cast_le.mpr (Nat.div_le_self n 2)
  rw [mul_assoc,←mul_pow]
  apply mul_le_mul_of_nonneg_left _ hc
  apply pow_le_pow_left₀ (by positivity)
  rw [size,Nat.cast_add,Nat.cast_mul]
  linarith only [hs,Nat.cast_nonneg (α := ℝ) j]

theorem count_growth {C : ℝ} (hc : 0 ≤ C) (d j : ℕ) :
    C*(1+((box j).card:ℝ))^d ≤ C*9^d*(1+(j:ℝ))^(3*d) := by
  rw [pow_mul,mul_assoc,←mul_pow]
  apply mul_le_mul_of_nonneg_left _ hc
  apply pow_le_pow_left₀ (by positivity)
  rw [show ((box j).card:ℝ) = (2*(j:ℝ)+1)^3 from box_card_cast j]
  have hh : 1 ≤ (1+(j:ℝ))^3 := one_le_pow₀ (by simp)
  have ht := pow_le_pow_left₀ (by positivity : 0 ≤ 2*(j:ℝ)+1)
    (show 2*(j:ℝ)+1 ≤ 2*(1+(j:ℝ)) by linarith) 3
  linarith only [hh,ht]

variable {A Y : Type} [CommRing A] [Algebra ℝ A] [Fintype Y] {B : Null.Base A}
    (w : Weight) (a : Y) (q : A ⊗[ℝ] Space Y)

omit [Fintype Y] in
theorem fine_control (n : ℕ) {f : Resampling.Family Y ℝ} (hf : Resampling.Controlled w f) :
    Uniform (n := n) (Y := Y) w (fun j _ => f (size n j)) := by
  obtain ⟨d,C,hC,hf⟩ := hf
  refine ⟨d,C*(1+(n:ℝ))^d,by positivity,fun j _ => ⟨fun e z => ?_,?_⟩⟩
  · exact ((hf _).1 e z).trans (coarse_growth hC d n j)
  intro m hm e e' he z
  exact ((hf _).2 m hm e e' he z).trans (mul_le_mul_of_nonneg_right
    (coarse_growth hC d n j) (pow_nonneg (inv_nonneg.mpr w.pos.le) _))

theorem correction_component [FiniteDimensional ℝ A] (B : Null.Base A) (n : ℕ) :
    Component (n := n) (Y := Y) w (fun j _ => Resampling.correction B w a q (size n j)) :=
  fun l => fine_control w n (Resampling.correction_coordinates B w a q l)

end UniqueCFT.Report.Arc.Posterior
end
