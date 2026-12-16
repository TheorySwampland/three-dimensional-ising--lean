module

public import UniqueCFT.Lattice.Report.Null.Resampling.Compatibility
public import UniqueCFT.Lattice.Report.Null.Resampling.Normalize
import Mathlib.RingTheory.Nilpotent.Exp

/-! Detailed balance for the finite-algebra perturbation. The real
and nilpotent parts of both energy sums agree separately, and the
normalizers use the same exterior on both sides. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null.Resampling

open QFTModel.Ising3D Radial Instrument
open scoped Classical TensorProduct

variable {A Y : Type} [CommRing A] [Algebra ℝ A] [Fintype Y]
    (B : Base A) (w : Weight) (a : Y) (q : A ⊗[ℝ] Space Y)

private theorem exponential_mul (j i : ℕ) (x y : Site → Y) (z z' : Word Y j)
    (u u' : Word Y i)
    (h : delta B w a q j x z + delta B w a q i y u =
      delta B w a q j x z' + delta B w a q i y u') :
    exponential B w a q j x z * exponential B w a q i y u =
      exponential B w a q j x z' * exponential B w a q i y u' := by
  let : Module ℚ A := Module.compHom A (algebraMap ℚ ℝ)
  have hn (k e t) : IsNilpotent (delta B w a q k e t) :=
    ⟨B.order,zero_power B (residue_delta B w a q k e t)⟩
  have he (k e t) : exponential B w a q k e t = IsNilpotent.exp (delta B w a q k e t) := by
    rw [IsNilpotent.exp_eq_sum (zero_power B (residue_delta B w a q k e t))]
    refine Finset.sum_congr rfl fun r _ => ?_
    change _ = (algebraMap ℚ ℝ (r.factorial : ℚ)⁻¹) • (delta B w a q k e t)^r
    rw [map_inv₀,map_natCast]
  simp only [he]
  rw [←IsNilpotent.exp_add_of_commute (Commute.all _ _) (hn _ _ _) (hn _ _ _),
    ←IsNilpotent.exp_add_of_commute (Commute.all _ _) (hn _ _ _) (hn _ _ _),h]

theorem mass_cross_of_add {i j : ℕ} {x y : Site → Y} {z z' : Word Y j} {u u' : Word Y i}
    (hg : energy w a q j x z + energy w a q i y u =
      energy w a q j x z' + energy w a q i y u') :
    mass B w a q j x z * mass B w a q i y u =
      mass B w a q j x z' * mass B w a q i y u' := by
  have hr := congrArg B.residue.toLinearMap hg
  simp only [map_add,energy_apply] at hr
  have hp : p B w a q j x z * p B w a q i y u =
      p B w a q j x z' * p B w a q i y u' := by
    simp only [p,finite,realPart,div_mul_div_comm,←Real.exp_add,hr]
  have hd : delta B w a q j x z + delta B w a q i y u =
      delta B w a q j x z' + delta B w a q i y u' := by
    simp only [delta,realPart,sub_add_sub_comm,hg,←map_add,hr]
  have he := exponential_mul B w a q j i x y z z' u u' hd
  simp only [mass,correction,smul_mul_assoc,mul_smul_comm,smul_smul]
  rw [mul_comm,mul_comm (p B w a q j x z')] at hp
  rw [hp,mul_mul_mul_comm,mul_mul_mul_comm (reciprocal B w a q j x)
    (exponential B w a q j x z'),he]

theorem mass_cross (hc : Compatible w a q) {i j : ℕ} (hij : i ≤ j) (x : Site → Y)
    (z : Word Y j) (u : Word Y i) :
    mass B w a q j x z * mass B w a q i (overwrite (box j) x z) u =
      mass B w a q j x (renew z u) * mass B w a q i (overwrite (box j) x z) (part hij z) := by
  apply mass_cross_of_add B w a q
  rw [add_comm]
  exact (sub_eq_sub_iff_add_eq_add.mp (hc hij x z u)).symm

end UniqueCFT.Report.Null.Resampling
end
