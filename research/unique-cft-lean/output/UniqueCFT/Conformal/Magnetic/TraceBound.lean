module

public import UniqueCFT.Conformal.Domain.TraceMajorant
public import UniqueCFT.Lattice.TwoPoint.Profile
import Mathlib.Tactic.Ring

/-!
# A uniform spatial majorant for magnetic layers

Compare the radial kernel at the actual separation to its value at
the radius of the test. The strict sliding power supplies a fixed
integrable exponent on the plane, without invoking scale covariance.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Domain.Magnetic.Plane

open Filter MeasureTheory Set Metric QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {q : NormalizationTest} {a : ℕ → ℝ}
    {μ : FieldLaw} {K : CorrelationKernel}

def traceCost (K : CorrelationKernel) (r : ℝ) := r ^ (3/2 : ℝ) * radial K r

def RadialControl (K : CorrelationKernel) (D : ℝ) : Prop :=
  ∀ r d ρ : ℝ, 0 < r → 0 < d → d ≤ 2*r → d ≤ ρ →
    |radial K ρ| ≤ traceCost K r * D * d ^ (-2 * (3/4 : ℝ))

theorem exists_radial_control (hμ : IsSubsequentialScalingLimit ν q a μ)
    (hK : RepresentsSeparatedMoments μ K) : ∃ D : ℝ, 0 < D ∧ RadialControl K D := by
  obtain ⟨β,C,_,hβ,hC,hc⟩ := TwoPoint.radial_power_lower ν
  refine ⟨C * 2^(3/2 : ℝ), by positivity, ?_⟩
  intro r d ρ hr hd hr' hd'
  have hρ := hd.trans_le hd'
  have ht : 0 < 2*r := by positivity
  have he : (d/(2*r))^(3/2 : ℝ) * radial K ρ ≤ C * radial K r :=
    (mul_le_mul (Real.rpow_le_rpow_of_exponent_ge (div_pos hd ht)
        ((div_le_one ht).mpr hr') hβ.le)
      (TwoPoint.radial_antitone hμ hK hd hρ hd') (radial_nonneg hμ hK hρ)
      (Real.rpow_nonneg (div_nonneg hd.le ht.le) _)).trans
      ((hc hμ hK d _ hd hr').trans (mul_le_mul_of_nonneg_left
        (TwoPoint.radial_antitone hμ hK hr ht (by linarith : r ≤ 2*r)) hC.le))
  rw [Real.div_rpow hd.le ht.le, div_mul_eq_mul_div, div_le_iff₀
    (Real.rpow_pos_of_pos ht _), Real.mul_rpow (by norm_num) hr.le] at he
  rw [abs_of_nonneg (radial_nonneg hμ hK hρ),
    show -2*(3/4 : ℝ) = -(3/2) by norm_num, Real.rpow_neg hd.le, ← div_eq_mul_inv,
    le_div_iff₀ (Real.rpow_pos_of_pos hd _), traceCost]
  exact (mul_comm _ _).le.trans (he.trans_eq (by ring))

def radialPairing (K : CorrelationKernel) (u : trials) (z : Place × Place) (t : ℝ × ℝ) :=
  u.val z.1 * u.val z.2 * radial K (radius (join t.2 z.2 - join t.1 z.1))

def radialMajorant (K : CorrelationKernel) (D : ℝ) (p : Place) (r B : ℝ)
    (z : Place × Place) := traceCost K r * majorant (3/4) D p r B z

variable {u : trials} {p : Place} {D r B : ℝ}

theorem Placed.radial_bound (h : Placed u p r B) (hm : RadialControl K D)
    (hD : 0 < D) (hc : 0 ≤ traceCost K r) {z : Place × Place} (hz : z.1 ≠ z.2) (t : ℝ × ℝ) :
    |radialPairing K u z t| ≤ radialMajorant K D p r B z := by
  have hn : 0 ≤ radialMajorant K D p r B z := mul_nonneg hc (mul_nonneg (by positivity)
    (indicator_nonneg (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) _))
  by_cases hx : u.val z.1 = 0
  · simpa only [radialPairing,hx,zero_mul,abs_zero] using hn
  by_cases hy : u.val z.2 = 0
  · simpa only [radialPairing,hy,mul_zero,zero_mul,abs_zero] using hn
  have hx' := h.support _ hx
  have hy' := h.support _ hy
  have he : ‖z.2-z.1‖ ≤ 2*r := by
    rw [← dist_eq_norm,two_mul]
    exact (dist_triangle_right _ _ p).trans (add_le_add (mem_closedBall.mp hy')
      (mem_closedBall.mp hx'))
  have hmem : z ∈ closedBall (p,p) r := by
    rw [← closedBall_prod_same]
    exact ⟨hx',hy'⟩
  have hs := separation hz t
  have hu : |u.val z.1| * |u.val z.2| ≤ B^2 := by
    rw [sq]
    exact mul_le_mul (h.bounded _) (h.bounded _) (abs_nonneg _) ((abs_nonneg _).trans (h.bounded z.1))
  rw [radialPairing, abs_mul, abs_mul, radialMajorant, majorant, indicator_of_mem hmem, abs_of_pos hD]
  exact (mul_le_mul hu (hm _ _ _ h.pos hs.1 he hs.2) (abs_nonneg _) (sq_nonneg _)).trans_eq (by ring)

theorem radial_majorant_estimate (hμ : IsSubsequentialScalingLimit ν q a μ)
    (hK : RepresentsSeparatedMoments μ K) (D : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p r B, 0 < r → Integrable (radialMajorant K D p r B) ∧
      (∫ z, radialMajorant K D p r B z) ≤ (C * B * r^2 * Real.sqrt (radial K r))^2 := by
  obtain ⟨C,hC,he⟩ := majorant_estimate (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num) D
  refine ⟨C,hC,?_⟩
  intro p r B hr
  obtain ⟨hi,hb⟩ := he p r B hr
  refine ⟨hi.const_mul _, ?_⟩
  have hk := radial_nonneg hμ hK hr
  have hpow : r^(3/2 : ℝ) * (r^(2-(3/4 : ℝ)))^2 = (r^2)^2 := by
    rw [← Real.rpow_mul_natCast hr.le, ← Real.rpow_add hr, ← pow_mul]
    norm_num
  unfold radialMajorant
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left hb (show 0 ≤ traceCost K r by unfold traceCost; positivity)).trans_eq ?_
  rw [traceCost, mul_pow (C*B), mul_pow _ (Real.sqrt _), Real.sq_sqrt hk,
    mul_pow (C*B), ← hpow]
  ring

end UniqueCFT.Diamond.Domain.Magnetic.Plane
end
