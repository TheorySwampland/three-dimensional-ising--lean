module

public import UniqueCFT.Lattice.Report.Lift.Score
import NonzeroQFT.AtlasUpperCubeGeometry
import Mathlib.Tactic.Linarith

/-! A neighborhood of the admissible kernel has a common exponential
modulus for every central score. The same estimate controls the
approximation of a shifted score by a finite observation table. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Lift

open MeasureTheory QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Filter Projection
open ConstructiveQFT.Model.Ising3D.ScalingLimit (eventually_subset_box)
open scoped Topology RealInnerProductSpace Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p} {i : P.menu.I}
    {μ : FieldLaw} {K : Kernel P.menu.A} {L : Direction P i} {C : ℝ}
    {S : Finset Site} {j : Site} {m : ℕ} {mesh : ℕ → ℝ}

theorem ScoreBound.site_le (h : ScoreBound L C) (hc : 0 < C)
    (hμ : IsSubsequentialScalingLimit ν p mesh μ)
    (hk : Eligible P i μ K) (x : Site → P.menu.A) (hj : j ∈ S) :
    |siteValue μ K L S x j| ≤ C := by
  obtain ⟨u,_,he,hb⟩ := h.vector hc hk (x j)
  rw [siteValue_center hμ hk x hj he]
  have hm := mass_pos hk.support μ (move (-j) S) (shift j x)
  rw [mean,abs_div,abs_of_pos hm,div_le_iff₀ hm,←Real.norm_eq_abs,
    mass,←integral_const_mul]
  refine norm_integral_le_of_norm_le (((bounded_record hk.support μ _ _).integrable
    le_rfl).const_mul _) ?_
  filter_upwards [hb] with X hX
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Projection.positive K _ _ X)]
  exact mul_le_mul_of_nonneg_right hX (Projection.positive K _ _ X).le

theorem ScoreBound.gap (h : ScoreBound L C) (hc : 0 < C)
    (hμ : IsSubsequentialScalingLimit ν p mesh μ)
    (hk : Eligible P i μ K) (hr : Realized P μ K) (x y : Site → P.menu.A)
    (hj : j ∈ S) (hs : box m ⊆ move (-j) S) (hxy : ∀ l ∈ box m, shift j x l = y l) :
    |siteValue μ K L S x j - localResponse μ K L y| ≤
      C * Reach.budget 2 (box m) (box m) := by
  obtain ⟨u,hu,he,hb⟩ := h.vector hc hk (x j)
  have he' : x j = y 0 := by simpa [shift] using hxy 0 (zero_box m)
  rw [siteValue_center hμ hk x hj he,localResponse_eq hμ hk hr y hu (by rw [← he']; exact he)]
  have hm := P.menu.pos
  obtain ⟨_,hU⟩ := uniform hk.support hr hk.lower (by positivity)
    (Metric.isBounded_ball (x := 0) (r := P.menu.radius i))
  refine le_of_tendsto ((tendsto_const_nhds.sub (hU.limit hu y)).abs) ?_
  filter_upwards [eventually_subset_box (box m)] with n hn
  rw [mean_eq hk.support _ _ hu,mean_eq hk.support _ _ hu,← inner_sub_left]
  refine bounded_tail (k := 1) hk.support hr ?_ hc hu hb hs hn hxy
  intro z hz
  have hl := Metric.mem_ball.mp hz
  rw [dist_zero_right] at hl
  rw [Nat.cast_one]
  linarith only [hl,P.radius_lt i]

theorem ScoreBound.site_limit (h : ScoreBound L C) (hc : 0 < C)
    (hμ : IsSubsequentialScalingLimit ν p mesh μ)
    (hk : Eligible P i μ K) (hr : Realized P μ K) (x : Site → P.menu.A) :
    Tendsto (fun n => siteValue μ K L (box n) x 0) atTop (𝓝 (localResponse μ K L x)) := by
  obtain ⟨u,hu,he,_⟩ := h.vector hc hk (x 0)
  rw [localResponse_eq hμ hk hr x hu he]
  have hm := P.menu.pos
  obtain ⟨_,hU⟩ := uniform hk.support hr hk.lower (by positivity)
    (Metric.isBounded_ball (x := 0) (r := P.menu.radius i))
  refine (hU.limit hu x).congr fun n => ?_
  rw [siteValue_center hμ hk x (zero_box n) he]
  rw [show shift 0 x = x by funext k; simp [shift]]
  simp only [move,neg_zero,zero_add,Finset.image_id']

theorem ScoreBound.local_decay (h : ScoreBound L C) (hc : 0 < C)
    (hμ : IsSubsequentialScalingLimit ν p mesh μ) :
    ∃ D : ℝ, ∀ {K}, Eligible P i μ K → Realized P μ K →
      Decay ratio D (localResponse μ K L) := by
  obtain ⟨B,hB,hd⟩ := budget_bound 2
  refine ⟨C + C*B,fun {K} hk hr => ⟨ratio_pos,ratio_lt,by positivity,fun x => ?_,?_⟩⟩
  · refine (le_of_tendsto' (h.site_limit hc hμ hk hr x).abs
      (fun n => h.site_le hc hμ hk x (zero_box n))).trans ?_
    exact le_add_of_nonneg_right (by positivity)
  intro m x y hxy
  have hl : |localResponse μ K L x - localResponse μ K L y| ≤
      C * Reach.budget 2 (box m) (box m) := by
    refine le_of_tendsto (((h.site_limit hc hμ hk hr x).sub tendsto_const_nhds).abs) ?_
    filter_upwards [move_cofinal (-0) m] with n hn
    exact h.gap hc hμ hk hr x y (zero_box n) hn (by simpa [shift] using hxy)
  have he : (ratio^(m+1))^2 ≤ ratio^(m+1) := by
    rw [← pow_mul]
    exact pow_le_pow_of_le_one ratio_pos.le ratio_lt.le (by omega)
  refine hl.trans ((mul_le_mul_of_nonneg_left ((hd m).trans
    (mul_le_mul_of_nonneg_left he hB)) hc.le).trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hc.le) (pow_nonneg ratio_pos.le _)

end UniqueCFT.Report.Lift
end
