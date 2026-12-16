module

public import UniqueCFT.Lattice.PlaneTrace.Scale
import UniqueCFT.Analysis.HarmonicProfile
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Pairing separated unit masses

The radial bounds depend on the two enclosing balls alone. The test
inside either ball may in particular be concentrated in a much thinner
slab or be an average over disjoint subballs.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.PlaneTrace

open Filter MeasureTheory Metric QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit (IsUnitBumpAt)

def joint (μ : FieldLaw) (f g : RealTest) :=
  ∫ ω : TemperedField, ω f * ω g ∂μ.toMeasure

private theorem radius_le (x : Point 2) : radius x ≤ 2 * ‖x‖ := by
  unfold radius
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  calc
    _ ≤ ∑ _i : Fin 3, ‖x‖^2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← sq_abs,← Real.norm_eq_abs]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm x i) _
    _ ≤ _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
      nlinarith [sq_nonneg ‖x‖]

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {μ : FieldLaw} {K : CorrelationKernel} {f g : RealTest}
    {x y : Point 2} {r : ℝ}

theorem joint_bounds (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hK : RepresentsSeparatedMoments μ K)
    (hf : IsUnitBumpAt f x r) (hg : IsUnitBumpAt g y r)
    (hr : 0 < r) (hs : 3*r ≤ dist x y) :
    radial K (2*(dist x y + 2*r)) ≤ joint μ f g ∧ joint μ f g ≤ radial K r := by
  let w := productWeight ![f,g]
  have he (z : Config 2 2) : w z = f (z 0) * g (z 1) := by
    simp [w,productWeight,Fin.prod_univ_two]
  have hp (z) : 0 ≤ w z := (he z).symm ▸ mul_nonneg (hf.nonneg _) (hg.nonneg _)
  have hw : (∫ z, w z) = 1 := by
    unfold w productWeight
    rw [integral_fintype_prod_volume_eq_prod,Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero,Matrix.cons_val_one,hf.mass,hg.mass,mul_one]
  have ht : tsupport w ⊆ closedBall (![x,y] : Config 2 2) r := by
    apply closure_minimal _ isClosed_closedBall
    intro z hz
    have hn := Function.mem_support.mp hz
    rw [he] at hn
    refine mem_closedBall.mpr ((dist_pi_le_iff hr.le).mpr ?_)
    intro i
    fin_cases i
    · exact mem_closedBall.mp (hf.support (left_ne_zero_of_mul hn))
    · exact mem_closedBall.mp (hg.support (right_ne_zero_of_mul hn))
  have hc : HasCompactSupport w :=
    (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure ht
  have hu (z : Config 2 2) (hz : z ∈ tsupport w) :
      z 0 ≠ z 1 ∧ r ≤ radius (z 1 - z 0) ∧
        radius (z 1 - z 0) ≤ 2*(dist x y + 2*r) := by
    have hd := (dist_pi_le_iff hr.le).mp (mem_closedBall.mp (ht hz))
    have hx : dist (z 0) x ≤ r := hd 0
    have hy : dist (z 1) y ≤ r := hd 1
    have hlo : r ≤ ‖z 1 - z 0‖ := by
      rw [← dist_eq_norm,dist_comm]
      linarith only [hs,hx,hy,dist_triangle_left x y (z 0),dist_triangle_right (z 0) y (z 1),
        dist_comm (z 1) y,dist_comm (z 0) x,dist_comm y (z 0)]
    have hhi : ‖z 1 - z 0‖ ≤ dist x y + 2*r := by
      rw [← dist_eq_norm,dist_comm]
      linarith only [hx,hy,dist_triangle (z 0) x (z 1),dist_triangle x y (z 1),
        dist_comm y (z 1)]
    refine ⟨?_,hlo.trans (norm_le_euclidean_radius _),
      (radius_le _).trans (mul_le_mul_of_nonneg_left hhi two_pos.le)⟩
    intro heq
    rw [heq,sub_self,norm_zero] at hlo
    exact hr.not_ge hlo
  have hs' (z : Config 2 2) (hz : z ∈ tsupport w) : Function.Injective z := by
    have hn := (hu z hz).1
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | exact (hn hij).elim | exact (hn hij.symm).elim
  have hrep := productWeight_integral hK ![f,g] hc hs'
  have hj : (∫ z, K 2 z * w z) = joint μ f g := by
    rw [show (∫ z, K 2 z * w z) = _ from hrep.2]
    simp [joint,mixedMoment,Fin.prod_univ_two]
  have hi : Integrable w volume := (continuous_productWeight _).integrable_of_hasCompactSupport hc
  have hpt (z : Config 2 2) :
      radial K (2*(dist x y + 2*r)) * w z ≤ K 2 z * w z ∧ K 2 z * w z ≤ radial K r * w z := by
    by_cases hz : w z = 0
    · simp [hz]
    obtain ⟨hne,hl,hh⟩ := hu z (subset_tsupport w hz)
    have hk : K 2 z = radial K (radius (z 1-z 0)) :=
      (congrArg (K 2) (show z = ![z 0,z 1] by funext i;fin_cases i <;> rfl)).trans
        (radial_pair (ν := ν) hμ hK hne)
    have hl' := hr.trans_le hl
    have ham := TwoPoint.radial_antitone (ν := ν) hμ hK
    rw [hk]
    exact ⟨mul_le_mul_of_nonneg_right (ham hl' (hl'.trans_le hh) hh) (hp _),
      mul_le_mul_of_nonneg_right (ham hr hl' hl) (hp _)⟩
  rw [← hj]
  constructor
  · have hl := integral_mono (hi.const_mul _) hrep.1 (fun z => (hpt z).1)
    rwa [integral_const_mul,hw,mul_one] at hl
  · have hl := integral_mono hrep.1 (hi.const_mul _) (fun z => (hpt z).2)
    rwa [integral_const_mul,hw,mul_one] at hl

end UniqueCFT.PlaneTrace
end
