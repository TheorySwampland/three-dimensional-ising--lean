module

public import UniqueCFT.Analysis.Rigidity.Velocity.BallProfile
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Compactness of normalized profiles gives a radius and speed
bound independent of the shape of the configuration, including
collisions and zero offsets. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Ball

open Filter Set Metric
open scoped Topology Classical

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype ι] {F : E → ℝ} {ε : ℝ}

theorem compact_profile (hs : Simultaneous (Cloud E ι)) (hF : AnalyticAt ℝ F 0)
    (hz : F 0 = 0) (hn : ∀ x, 0 ≤ F x) (hε : 0 < ε)
    {S : Set (ι → E)} (hS : IsCompact S) :
    ∃ C ≥ (1:ℝ), ∀ᶠ z in 𝓝 (0:E × ℝ), ∀ q ∈ S, 0 ≤ z.2 → Fits F C ε z.2 z.1 q := by
  apply hS.induction_on (p := fun T => ∃ C ≥ (1:ℝ), ∀ᶠ z in 𝓝 (0:E × ℝ),
    ∀ q ∈ T, 0 ≤ z.2 → Fits F C ε z.2 z.1 q)
  · exact ⟨1,le_rfl,by simp⟩
  · rintro U V hu ⟨C,hC,h⟩
    exact ⟨C,hC,h.mono fun _ hv q hq => hv q (hu hq)⟩
  · rintro U V ⟨C,hC,h⟩ ⟨D,_,k⟩
    refine ⟨max C D,hC.trans (le_max_left _ _),?_⟩
    filter_upwards [h,k] with z hu hv q hq hr
    rcases hq with hu'|hv'
    · exact (hu q hu' hr).mono (le_max_left _ _)
    exact (hv q hv' hr).mono (le_max_right _ _)
  intro q _
  obtain ⟨C,hC,hq⟩ := local_profile hs hF hz hn hε q
  rw [nhds_prod_eq] at hq
  obtain ⟨T,ht,h⟩ := Filter.mem_prod_iff_right.mp hq
  exact ⟨T,mem_nhdsWithin_of_mem_nhds ht,C,hC,h⟩

theorem finite_points (hs : Simultaneous (Cloud E ι)) (hF : AnalyticAt ℝ F 0)
    (hz : F 0 = 0) (hn : ∀ x, 0 ≤ F x) (hε : 0 < ε) :
    ∃ C ≥ (1:ℝ), ∀ᶠ z in 𝓝 (0:E × ℝ), 0 < z.2 →
      ∀ y : ι → E, (∀ i, y i ∈ closedBall z.1 z.2) →
      ∃ b, Center F C z.1 b ∧ ∀ i, Fitted F C ε z.2 z.1 (y i) b := by
  let := FiniteDimensional.proper ℝ (ι → E)
  obtain ⟨C,hC,h⟩ := compact_profile hs hF hz hn hε (isCompact_closedBall (0:ι → E) 1)
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with z hz' hr y hy
  let q := fun i => z.2⁻¹ • (y i-z.1)
  have hq : q ∈ closedBall (0:ι → E) 1 := by
    rw [mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    unfold q
    rw [norm_smul_of_nonneg (inv_nonneg.mpr hr.le),
      inv_mul_le_iff₀ hr,mul_one,← dist_eq_norm]
    exact mem_closedBall.mp (hy i)
  obtain ⟨b,hb,hf⟩ := hz' q hq hr.le
  refine ⟨b,hb,fun i => ?_⟩
  simpa only [q,smul_inv_smul₀ hr.ne',add_sub_cancel] using hf i

end UniqueCFT.Rigidity.Velocity.Ball
end
