module

public import UniqueCFT.Analysis.Rigidity.Newton.TrackOrder
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.Linarith

/-! The Lipschitz estimate in the new radial parameter descends to
the original radius with the weight of the shorter of two radii. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Newton

open Set Filter Metric
open scoped Topology Classical

private theorem ordered_power {s t : ℝ} {d : ℕ} (hd : 0 < d)
    (hs : s ∈ Icc (0:ℝ) 1) (ht : s ≤ t) :
    min (t^d) (s^d) * |t-s| ≤ |t^d-s^d| := by
  rw [min_eq_right (pow_le_pow_left₀ hs.1 ht d),abs_of_nonneg (sub_nonneg.mpr ht),
    abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hs.1 ht d))]
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hs.1 hs.2 (Nat.le_succ n))
    (sub_nonneg.mpr ht)).trans
  rw [pow_succ,pow_succ,mul_sub]
  exact sub_le_sub (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs.1 ht n) (hs.1.trans ht)) le_rfl

theorem weighted_power {s t : ℝ} {d : ℕ} (hd : 0 < d) (ht : t ∈ Icc (0:ℝ) 1)
    (hs : s ∈ Icc (0:ℝ) 1) :
    min (t^d) (s^d) * |t-s| ≤ |t^d-s^d| := by
  rcases le_total s t with h|h
  · exact ordered_power hd hs h
  rw [min_comm,abs_sub_comm,abs_sub_comm (t^d)]
  exact ordered_power hd ht h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : E} {d : ℕ}

omit [NormedSpace ℝ E] in
theorem weighted_distance {t s : ℝ} (hd : 0 < d) (ht : t ∈ Icc (0:ℝ) 1)
    (hs : s ∈ Icc (0:ℝ) 1) (y z : E) :
    min (t^d) (s^d) * dist (y,t) (z,s) ≤ dist y z + |t^d-s^d| := by
  have hp := le_min (pow_nonneg ht.1 d) (pow_nonneg hs.1 d)
  have he : min (t^d) (s^d) ≤ 1 := min_le_of_left_le (pow_le_one₀ ht.1 ht.2)
  rw [Prod.dist_eq,Real.dist_eq,mul_max_of_nonneg _ _ hp]
  exact max_le ((mul_le_of_le_one_left dist_nonneg he).trans (le_add_of_nonneg_right (abs_nonneg _)))
    ((weighted_power hd ht hs).trans (le_add_of_nonneg_left dist_nonneg))

theorem common_lip [CompleteSpace E] (B : Finset (Track E))
    (hb : ∀ b ∈ B, AnalyticAt ℝ (ramify d b) (a,0)) :
    ∃ K ≥ (3:ℝ), ∀ᶠ p in 𝓝 ((a,(0:ℝ)),(a,(0:ℝ))),
      ∀ b ∈ B, |ramify d b p.1-ramify d b p.2| ≤ K*dist p.1 p.2 := by
  induction B using Finset.induction_on with
  | empty => exact ⟨3,le_rfl,.of_forall fun _ _ h => (Finset.notMem_empty _ h).elim⟩
  | @insert b B _ ih =>
    obtain ⟨K,hK,h⟩ := ih (fun i hi => hb i (Finset.mem_insert_of_mem hi))
    have ha := hb b (Finset.mem_insert_self _ _)
    obtain ⟨L,S,hS,hl⟩ :=
      (ha.contDiffAt (n := 1)).hasStrictFDerivAt_fderiv one_ne_zero |>.exists_lipschitzOnWith
    have h₁ : Tendsto Prod.fst (𝓝 ((a,(0:ℝ)),(a,(0:ℝ)))) (𝓝 (a,0)) := continuous_fst.tendsto _
    have h₂ : Tendsto Prod.snd (𝓝 ((a,(0:ℝ)),(a,(0:ℝ)))) (𝓝 (a,0)) := continuous_snd.tendsto _
    refine ⟨max K (L:ℝ),hK.trans (le_max_left _ _),?_⟩
    filter_upwards [h,h₁ hS,h₂ hS] with p hp hs ht g hg
    rcases Finset.mem_insert.mp hg with rfl|hg
    · rw [← Real.dist_eq]
      exact (lipschitzOnWith_iff_dist_le_mul.mp hl _ hs _ ht).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)
    exact (hp g hg).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)

end UniqueCFT.Rigidity.Newton
end
