module

public import UniqueCFT.Lattice.Report.Null.Resampling.Definition
import Mathlib.Algebra.Ring.GeomSum

/-! Exact normalization over the finite coefficient algebra. The
residue of the correction is one, so reduction gives precisely the
real Brook kernel. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null.Resampling

open QFTModel.Ising3D Radial
open scoped Classical TensorProduct

variable {A Y : Type} [CommRing A] [Algebra ℝ A] [Fintype Y]
    (B : Base A) (w : Weight) (a : Y) (q : A ⊗[ℝ] Space Y)
    (k : ℕ) (x : Site → Y) (z : Word Y k)

theorem zero_power {b : A} (hb : B.residue b = 0) : b^B.order = 0 := by
  have hi : b ∈ B.ideal := hb
  have ht := Ideal.pow_mem_pow hi B.order
  rw [Base.ideal,B.nil] at ht
  exact ht

theorem positive_order : 0 < B.order := by
  refine Nat.pos_of_ne_zero fun he => ?_
  have ht := zero_power B (map_zero B.residue)
  rw [he,pow_zero] at ht
  have hh := congrArg B.residue ht
  rw [map_one,map_zero] at hh
  exact one_ne_zero hh

theorem residue_delta : B.residue (delta B w a q k x z) = 0 := by
  rw [delta,map_sub,AlgHom.commutes,Algebra.algebraMap_self_apply]
  exact sub_eq_zero.mpr (energy_apply w a q k x z B.residue.toLinearMap)

theorem residue_exponential : B.residue (exponential B w a q k x z) = 1 := by
  rw [exponential,map_sum]
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (positive_order B))]
  · simp
  intro j _ hj
  rw [map_smul,map_pow,residue_delta,zero_pow hj,smul_zero]

theorem residue_normalizer : B.residue (normalizer B w a q k x) = 1 := by
  rw [normalizer,map_sum]
  simpa only [map_smul,residue_exponential,smul_eq_mul,mul_one] using
    (show (∑ z : Word Y k, p B w a q k x z) = 1 from p_total B w a q k x)

theorem reciprocal_mul : reciprocal B w a q k x * normalizer B w a q k x = 1 := by
  have he : B.residue (1-normalizer B w a q k x) = 0 := by
    rw [map_sub,map_one,residue_normalizer,sub_self]
  have hh := geom_sum_mul_neg (1-normalizer B w a q k x) B.order
  rw [sub_sub_cancel,zero_power B he,sub_zero] at hh
  exact hh

theorem residue_reciprocal : B.residue (reciprocal B w a q k x) = 1 := by
  have he := congrArg B.residue (reciprocal_mul B w a q k x)
  rwa [map_mul,residue_normalizer,mul_one,map_one] at he

theorem residue_correction : B.residue (correction B w a q k x z) = 1 := by
  rw [correction,map_mul,residue_reciprocal,residue_exponential,one_mul]

theorem residue_mass : B.residue (mass B w a q k x z) = p B w a q k x z := by
  rw [mass,map_smul,residue_correction,smul_eq_mul,mul_one]

theorem mass_total : ∑ y : Word Y k, mass B w a q k x y = 1 := by
  refine Eq.trans ?_ (reciprocal_mul B w a q k x)
  rw [normalizer,Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ =>
    (mul_smul_comm (p B w a q k x y) (reciprocal B w a q k x)
      (exponential B w a q k x y)).symm

end UniqueCFT.Report.Null.Resampling
end
