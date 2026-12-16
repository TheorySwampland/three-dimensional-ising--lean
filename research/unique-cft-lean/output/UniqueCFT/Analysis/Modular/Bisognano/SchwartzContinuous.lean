module

public import UniqueCFT.Analysis.Modular.Bisognano.SchwartzBase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Joint continuity on compact sets and one extra power of decay give
continuity in the Schwartz topology up to the boundary. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Bisognano.RapidFamily

open Filter Set Metric
open scoped Topology SchwartzMap

variable {m : ℕ} {F : ℂ → Flat m → ℂ} {S : Set ℂ}
    (h : RapidFamily F S)

private theorem on_compact {E V : Type*} [MetricSpace E] [MetricSpace V]
    {g : ℂ × V → E} (hg : Continuous g) (z : ℂ) {A : Set V} (ha : IsCompact A)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ u in 𝓝 z, ∀ x ∈ A, dist (g (u,x)) (g (z,x)) < ε := by
  let s := {q : ℂ × V | dist (g q) (g (z,q.2)) < ε}
  have hs : IsOpen s :=
    isOpen_lt (hg.dist (hg.comp (continuous_const.prodMk continuous_snd))) continuous_const
  have ht : s ∈ 𝓝 z ×ˢ 𝓝ˢ A := by
    apply ha.mem_prod_nhdsSet_of_forall
    intro x _
    rw [← nhds_prod_eq]
    exact hs.mem_nhds (show dist (g (z,x)) (g (z,x)) < ε by simpa using he)
  obtain ⟨a, ha', b, hb, hsub⟩ := mem_prod_iff.mp ht
  filter_upwards [ha'] with u hu
  exact fun x hx => hsub ⟨hu,subset_of_mem_nhdsSet hb hx⟩

theorem test_continuousOn (hc : IsClosed S) : ContinuousOn h.test S := by
  intro z hz
  rw [ContinuousWithinAt, (schwartz_withSeminorms ℂ (Flat m) ℂ).tendsto_nhds]
  rintro ⟨k,n⟩ ε hε
  let D := closedBall z 1 ∩ S
  have hcD : IsCompact D := (isCompact_closedBall z 1).inter_right hc
  obtain ⟨C,hC⟩ := h.bound D hcD inter_subset_right (k+1) n
  have hz' : z ∈ D := ⟨mem_closedBall_self zero_le_one,hz⟩
  have hD : D ∈ 𝓝[S] z := by
    simpa only [D, inter_comm] using inter_mem_nhdsWithin S (closedBall_mem_nhds z zero_lt_one)
  let g : ℂ × Flat m → Jet m n := fun q =>
    (‖q.2‖^k : ℝ) • iteratedFDeriv ℝ n (F q.1) q.2
  have hg : Continuous g := (continuous_snd.norm.pow k).smul (h.joint n)
  let R := (2*C)/(ε/2)
  have hv (u : ℂ) (hu : u ∈ D) (p : Flat m) : ‖p‖ * ‖g (u,p)‖ ≤ C := by
    simp only [g, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ ‖p‖^k)]
    rw [← mul_assoc, ← pow_succ']
    exact hC u hu p
  have hnear := (on_compact hg z (isCompact_closedBall (0 : Flat m) R)
    (half_pos hε)).filter_mono (nhdsWithin_le_nhds (s := S))
  filter_upwards [hD,hnear] with u hu hnear'
  refine lt_of_le_of_lt (SchwartzMap.seminorm_le_bound ℂ k n _ (half_pos hε).le ?_)
    (half_lt_self hε)
  intro p
  rw [← norm_weighted, map_sub, h.weighted_eq hu.2, h.weighted_eq hz, ← dist_eq_norm]
  change dist (g (u,p)) (g (z,p)) ≤ ε/2
  by_cases hp : p ∈ closedBall (0 : Flat m) R
  · exact (hnear' p hp).le
  simp only [mem_closedBall, dist_zero_right, not_le] at hp
  have hd := (div_lt_iff₀ (half_pos hε)).mp hp
  have hh := hv u hu p
  have hi := hv z hz' p
  have hn : 0 ≤ C := (mul_nonneg (norm_nonneg _) (norm_nonneg _)).trans hh
  have hpos : 0 < ‖p‖ := lt_of_le_of_lt (div_nonneg (by linarith) (half_pos hε).le) hp
  refine (dist_le_norm_add_norm _ _).trans (le_of_mul_le_mul_left ?_ hpos)
  rw [mul_add]
  linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem cont (L : 𝓢(Flat m,ℂ) →L[ℂ] E) (hc : IsClosed S) :
    ContinuousOn (fun z => L (h.test z)) S :=
  L.continuous.comp_continuousOn (h.test_continuousOn hc)

end UniqueCFT.Modular.Bisognano.RapidFamily
end
