module

public import UniqueCFT.Analysis.Rigidity.Ward.RemoteLimit
public import UniqueCFT.Analysis.Rigidity.Ward.RadialBoundary
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The exact annular increment of the unrestricted regulated
integral. Each term is supported in its own separated shell, so
the formula is valid before taking any asymptotic expansion. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Ward

open MeasureTheory Set Filter Metric
open Profile (Config Cutoff separation extend place exterior)
open scoped Topology

variable {ι E V : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {χ : Position → ℝ} {r a ε : ℝ} {x : Config ι} {K : Kernel (Option ι) E V}

theorem integrand_integrable [CompleteSpace V] (hK : RegularKernel K) (ht : TailKernel K)
    (hχ : Cutoff χ r) (he : 0 < ε) (hx : x ∈ clear ι r ε) (w : E) (v : ι → E) :
    Integrable (integrand χ ε K w x v) := by
  obtain ⟨c,M,hc,hM,hm⟩ := integrand_remote hK ht hχ he hx
    (show Tendsto (fun S : ℝ => S) atTop atTop from tendsto_id) tendsto_const_nhds w v
  obtain ⟨S,hS,hf,hg⟩ := ((eventually_gt_atTop 0).and hm).exists
  obtain ⟨_,_,hj⟩ := hχ.remove V (show 0 < 1+c by positivity)
  refine (hj M S _ hM hS hf ?_).1
  rw [show (3:ℝ)+(1+c) = 4+c by ring]
  exact hg

def ringIncrement (χ : Position → ℝ) (a ε : ℝ) (K : Kernel (Option ι) E V)
    (w : E) (x : Config ι) (v : ι → E) (i : ι) (z : Position) :=
  (χ ((a*ε)⁻¹ • (z-place x i)) - χ (ε⁻¹ • (z-place x i))) • K (extend x z) (extendSlots v w)

theorem ringIncrement_integrable (hK : RegularKernel K) (hχ : Cutoff χ r) (he : 0 < ε)
    (hg : (r+1)*ε < (separation ι).val x) (ha : a ∈ Ioo (0:ℝ) 1)
    (w : E) (v : ι → E) (i : ι) :
    Integrable (ringIncrement χ a ε K w x v i) := by
  have hp := mul_pos ha.1 he
  have h₁ : a*ε ≤ ε := mul_le_of_le_one_left he.le ha.2.le
  have hr := zero_lt_one.trans_le hχ.radius
  let A := closedBall (place x i) (r*ε) ∩ {z | a*ε ≤ dist z (place x i)}
  have hc : IsCompact A := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const (continuous_id'.dist continuous_const))
  have hs : MapsTo (extend x) A (separation (Option ι)).region := by
    intro z hz
    apply hp.trans_le
    refine Profile.separation_extend_iff.mpr ⟨?_,fun j => ?_⟩
    · nlinarith
    by_cases hj : j = i
    · subst j
      exact hz.2
    have hl := Profile.le_separation_iff.mp hg.le i j (Ne.symm hj)
    have hu := dist_triangle (place x i) z (place x j)
    have hz' := mem_closedBall.mp hz.1
    rw [dist_comm (place x i) z] at hu
    linarith
  have hf : Continuous (fun z => χ ((a*ε)⁻¹ • (z-place x i)) - χ (ε⁻¹ • (z-place x i))) :=
    (hχ.smooth.continuous.comp (by fun_prop)).sub (hχ.smooth.continuous.comp (by fun_prop))
  have hi : IntegrableOn (ringIncrement χ a ε K w x v i) A :=
    (hf.continuousOn.smul ((hK _).continuousOn.comp
      (Profile.continuous_extend x).continuousOn hs)).integrableOn_compact hc
  refine hi.integrable_of_forall_notMem_eq_zero fun z hz => ?_
  unfold ringIncrement
  by_cases h : ‖z-place x i‖ ≤ a*ε
  · rw [hχ.near hp h,hχ.near he (h.trans h₁),sub_self,zero_smul]
  have ht : r*ε < ‖z-place x i‖ := by
    rw [←dist_eq_norm] at h ⊢
    exact lt_of_not_ge fun hv => hz ⟨mem_closedBall.mpr hv,(lt_of_not_ge h).le⟩
  rw [hχ.far hp ((mul_le_mul_of_nonneg_left h₁ hr.le).trans_lt ht),
    hχ.far he ht,sub_self,zero_smul]

theorem regulated_diff [CompleteSpace V] (hK : RegularKernel K) (ht : TailKernel K)
    (hχ : Cutoff χ r) (he : 0 < ε) (hg : (r+1)*ε < (separation ι).val x)
    (ha : a ∈ Ioo (0:ℝ) 1) (w : E) (v : ι → E) :
    regulated χ (a*ε) K w x v - regulated χ ε K w x v =
      -(∑ i, ε^3 • ∫ z, (χ (a⁻¹ • z) - χ z) •
        K (extend x (place x i + ε • z)) (extendSlots v w)) := by
  have hr := zero_lt_one.trans_le hχ.radius
  have hx : x ∈ clear ι r (a*ε) :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left he.le ha.2.le) (by positivity)) hg
  have h₁ := integrand_integrable hK ht hχ (mul_pos ha.1 he) hx w v
  have h₂ := integrand_integrable hK ht hχ he (show x ∈ clear ι r ε from hg) w v
  have hi (i) (_ : i ∈ Finset.univ) := ringIncrement_integrable hK hχ he hg ha w v i
  have hv (z) : integrand χ (a*ε) K w x v z - integrand χ ε K w x v z =
      -(∑ i, ringIncrement χ a ε K w x v i z) := by
    simp only [integrand,exterior,ringIncrement,←sub_smul,←Finset.sum_smul,
      Finset.sum_sub_distrib,←neg_smul]
    congr 1
    abel
  unfold regulated
  rw [←integral_sub h₁ h₂]
  simp_rw [hv]
  rw [integral_neg,integral_finsetSum _ hi]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_shift_scale _ (place x i) he]
  simp only [ringIncrement,add_sub_cancel_left,mul_inv_rev,mul_comm ε⁻¹ a⁻¹,←smul_smul,
    inv_smul_smul₀ he.ne']

end UniqueCFT.Rigidity.Ward
end
