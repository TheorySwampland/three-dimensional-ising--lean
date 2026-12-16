module

public import UniqueCFT.Entropy.Inner.Far.Payment
public import UniqueCFT.Entropy.Inner.Far.Area
public import UniqueCFT.Entropy.Inner.Far.Complement
public import UniqueCFT.Entropy.Loop.Column.Mutual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The isolated-sector cost is split into a lateral conditional
information and the difference of two separated mutual informations.
Only bounded windows occur in the two contributions. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Far.Column

open Set MeasureTheory

variable {g : Column} {r M : ℝ} {S : Finset Site → ℝ}

theorem Valid.charge (h : g.Valid) (hs : StripEntropy S M)
    (he : ExteriorDecay S) (hf : FlipInvariant S) (hr : r ∈ Icc g.N (2*g.N)) :
    r * columnGap S g.β g.b r ≤
      2/g.ρ * (sideCost S g r +
        (mutualCost S (g.D r ∪ g.U r) (g.V r) - mutualCost S (g.D r) (g.V r))) := by
  have hi := h.track_control (h.scale.trans_le hr.1) (h.bill_measurable S r)
    (bill_bound hs.site g r) (integrable_columnPrice hs.site g.β g.b r)
    (columnPrice_nonneg S g.β g.b r) (by
      rintro ⟨p,θ⟩ ⟨hp,hθ⟩
      exact h.paired_price hs he hf hr (Ioo_subset_Icc_self hp) hθ)
  change g.ρ * (r/2 * columnGap S g.β g.b r) ≤ _ at hi
  have ha := hi.trans (h.track_bill hs he hr)
  rw [billCost,Sweep.Column.split S _ _ _ (g.V r)] at ha
  rw [div_mul_eq_mul_div,le_div_iff₀ h.depth_pos]
  unfold sideCost
  linarith only [ha]

theorem Valid.layer_charge (h : g.Valid) (hs : StripEntropy S M) (he : ExteriorDecay S)
    (hf : FlipInvariant S) {A C : ℝ}
    (hb : ∀ r ∈ Icc g.N (2*g.N), sideCost S g r ≤ A)
    {G : ℝ → ℝ} (hi : IntervalIntegrable G volume g.N (2*g.N))
    (hg : ∀ r ∈ Icc g.N (2*g.N), 0 ≤ G r ∧
      mutualCost S (g.D r ∪ g.U r) (g.V r) - mutualCost S (g.D r) (g.V r) ≤ G r)
    (hc : (∫ r in g.N..2*g.N, G r) ≤ C * g.ρ * (reach g.b)^2) :
    IntegrableOn (fun r => r * columnGap S g.β g.b r) (Icc g.N (2*g.N)) ∧
      (∫ r in Icc g.N (2*g.N), r * columnGap S g.β g.b r) ≤
        2/g.ρ * (g.N * A + C * g.ρ * (reach g.b)^2) := by
  have hu : g.N ≤ 2*g.N := by linarith only [h.scale]
  have hi' := (intervalIntegrable_iff_integrableOn_Icc_of_le hu).mp hi
  have hk : IntegrableOn (fun r => 2/g.ρ * (A + G r)) (Icc g.N (2*g.N)) :=
    ((integrable_const A).add hi').const_mul _
  have he' : (fun r => r * columnGap S g.β g.b r) ≤ᵐ[volume.restrict (Icc g.N (2*g.N))]
      (fun r => 2/g.ρ * (A + G r)) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    exact (h.charge hs he hf hr).trans (mul_le_mul_of_nonneg_left
      (add_le_add (hb r hr) (hg r hr).2) (div_nonneg zero_le_two h.depth_pos.le))
  have hk' : IntegrableOn (fun r => r * columnGap S g.β g.b r) (Icc g.N (2*g.N)) := by
    refine Integrable.mono_nonneg hk (measurable_id'.mul
      (measurable_columnGap S g.β g.b)).aestronglyMeasurable ?_ he'
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    exact mul_nonneg (h.scale.le.trans hr.1)
      (integral_nonneg (columnPrice_nonneg S g.β g.b r))
  refine ⟨hk',(integral_mono_ae hk' hk he').trans ?_⟩
  rw [integral_const_mul,integral_add (integrable_const A) hi',setIntegral_const,
    Real.volume_real_Icc,max_eq_left (sub_nonneg.mpr hu),smul_eq_mul,
    show 2*g.N-g.N=g.N by ring,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hu]
  exact mul_le_mul_of_nonneg_left (add_le_add_right hc _) (div_nonneg zero_le_two h.depth_pos.le)

end UniqueCFT.Entropy.Sweep.Inner.Far.Column
end
