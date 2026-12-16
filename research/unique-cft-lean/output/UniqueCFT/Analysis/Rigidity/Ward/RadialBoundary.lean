module

public import UniqueCFT.Analysis.Rigidity.Ward.Velocity
public import UniqueCFT.Analysis.Rigidity.Profile.RadialCut
public import UniqueCFT.Analysis.Rigidity.Profile.Odd
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The velocity contribution at a cutoff is a logarithmic radial
weight plus a term odd in the local coordinate. No radial formula for
the underlying correlation function is needed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Ward

open MeasureTheory

variable {χ : Position → ℝ} {R ε : ℝ}

def RadialTest (χ : Position → ℝ) : Prop :=
  ∀ z w : Position, z ⬝ᵥ z = w ⬝ᵥ w → χ z = χ w

theorem radialCut_test : RadialTest Profile.radialCut := by
  intro z w hz
  simp only [Profile.radialCut,sq]
  rw [show ∑ i, z i * z i = ∑ i, w i * w i from hz]

theorem RadialTest.even (hr : RadialTest χ) (z : Position) : χ (-z) = χ z :=
  hr _ _ (neg_dotProduct_neg z z)

theorem RadialTest.tangent (hr : RadialTest χ) (hχ : Profile.Cutoff χ R)
    {z v : Position} (hv : z ⬝ᵥ v = 0) : fderiv ℝ χ z v = 0 := by
  have he : (fun t : ℝ => χ (z+t • v)) = fun t => χ (z+t • (-v)) := by
    funext t
    apply hr
    simp only [add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,neg_dotProduct,
      dotProduct_neg,dotProduct_comm v z,hv,smul_eq_mul]
    ring
  have hd (u : Position) : HasDerivAt (fun t : ℝ => χ (z+t • u)) (fderiv ℝ χ z u) 0 := by
    have ht := ((hasDerivAt_id' (0:ℝ)).smul_const u).const_add z
    rw [one_smul] at ht
    exact (hχ.smooth.differentiable (by simp) z).hasFDerivAt.comp_hasDerivAt_of_eq 0 ht (by simp)
  have hh := hd v
  rw [he] at hh
  have ha := hh.unique (hd (-v))
  rw [map_neg] at ha
  linarith only [ha]

theorem Velocity.radial_weight (Y : Velocity) (hχ : Profile.Cutoff χ R) (hr : RadialTest χ)
    (hε : ε ≠ 0) (p z : Position) :
    fderiv ℝ χ z (ε⁻¹ • (Y.field p - Y.field (p+ε • z))) =
      (Y.scale p - ε * (Y.b ⬝ᵥ z)) * fderiv ℝ χ z (-z) := by
  have ht : z ⬝ᵥ (ε⁻¹ • (Y.field p - Y.field (p+ε • z)) -
      (Y.scale p - ε * (Y.b ⬝ᵥ z)) • (-z)) = 0 := by
    rw [dotProduct_sub,← neg_sub (Y.field (p+ε • z)),smul_neg,dotProduct_neg,
      Y.radial_scaled p z hε,dotProduct_smul,dotProduct_neg,smul_eq_mul,mul_neg,sub_self]
  simpa only [map_sub,map_smul,smul_eq_mul,sub_eq_zero] using hr.tangent hχ ht

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem integral_shift_scale (F : Position → V) (p : Position) (hε : 0 < ε) :
    (∫ z, F z) = ε^3 • ∫ z, F (p+ε • z) := by
  have he : (∫ z, F (p+ε • z)) = (ε^3)⁻¹ • ∫ z, F (p+z) := by
    simpa only [Position,Profile.Vector,Module.finrank_pi,Fintype.card_fin] using
      Measure.integral_comp_smul_of_nonneg volume (fun z => F (p+z)) ε (hR := hε.le)
  rw [he,smul_inv_smul₀ (by positivity),integral_add_left_eq_self]

theorem radial_boundary (Y : Velocity) (hχ : Profile.Cutoff χ R) (hr : RadialTest χ)
    (hε : 0 < ε) (p : Position) (F : Position → V) :
    (∫ z, fderiv ℝ χ (ε⁻¹ • (z-p)) (ε⁻¹ • (Y.field p-Y.field z)) • F z) =
      ε^3 • ∫ z, ((Y.scale p - ε * (Y.b ⬝ᵥ z)) * fderiv ℝ χ z (-z)) • F (p+ε • z) := by
  rw [integral_shift_scale _ p hε]
  simp only [add_sub_cancel_left,inv_smul_smul₀ hε.ne',Y.radial_weight hχ hr hε.ne']

theorem radial_odd_cancel (Y : Velocity) (hχ : Profile.Cutoff χ R) (hr : RadialTest χ)
    {F : Position → V} (hF : ∀ z, F (-z) = F z) (ε : ℝ) :
    (∫ z, ((ε * (Y.b ⬝ᵥ z)) * fderiv ℝ χ z (-z)) • F z) = 0 := by
  let Q (z : Position) := (ε * (Y.b ⬝ᵥ z)) • (-z)
  have hq (z : Position) : Q (-z) = Q z := by
    unfold Q
    rw [dotProduct_neg,mul_neg,neg_smul,neg_neg,smul_neg]
  simpa only [Q,inv_one,one_smul,map_smul,smul_eq_mul] using
    hχ.odd_integral hr.even hq hF 1

end UniqueCFT.Rigidity.Ward
end
