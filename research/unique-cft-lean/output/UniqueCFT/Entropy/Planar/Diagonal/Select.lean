module

public import UniqueCFT.Entropy.Planar.Diagonal.Dense
public import UniqueCFT.Entropy.Planar.Diagonal.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A single sequence of internal matrix factors solving all bounded
transform tests. The prescribed outer sequence is retained at every
index. The chosen matrix factors need not be nested. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra

open Filter Set TopologicalSpace Double
open scoped Topology
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : ℕ → VonNeumannAlgebra H} {X : VonNeumannAlgebra H}

private theorem clipped_test (h : EventualFinite S X)
    (a : ℕ → H →L[ℂ] H) (ha : ∀ i, a i ∈ X) (v : ℕ → H)
    (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ A : VonNeumannAlgebra H, Factor A ∧ A ≤ S n ∧
      ∀ i < k, ∃ b ∈ A, ‖b‖ ≤ 1 ∧ ∀ j < k, Near (clip (a i)) b (v j) ε := by
  classical
  let F := (Finset.range k).image a
  have hF : ∀ x ∈ F, x ∈ X := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact ha i
  let w (i j : ℕ) := ({base (a i) (v j),clip (a i) (v j),
      base (star (a i)) (v j),clip (star (a i)) (v j)} : Finset H)
  let V := (Finset.range k).biUnion fun i => (Finset.range k).biUnion (w i)
  filter_upwards [h F hF V _ (half_pos hε)] with n hn
  obtain ⟨A,hA,hs,ht⟩ := hn
  refine ⟨A,hA,hs,?_⟩
  intro i hi
  obtain ⟨b,hb,hb'⟩ := ht (a i) (Finset.mem_image_of_mem a (Finset.mem_range.mpr hi))
  refine ⟨clip b,clip_mem hb,clip_norm _,?_⟩
  intro j hj
  have hw (x : H) (hx : x ∈ w i j) : Near (a i) b x (ε/2) :=
    hb' _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_range.mpr hi,
      Finset.mem_biUnion.mpr ⟨j,Finset.mem_range.mpr hj,hx⟩⟩)
  have h₁ := hw (base (a i) (v j)) (by simp [w])
  have h₂ := hw (clip (a i) (v j)) (by simp [w])
  have h₃ := hw (base (star (a i)) (v j)) (by simp [w])
  have h₄ := hw (clip (star (a i)) (v j)) (by simp [w])
  constructor
  · rw [dist_comm]
    refine (clip_dist (a i) b (v j)).trans_lt ?_
    rw [dist_comm (b _)]
    linarith only [h₁.1,h₂.2]
  · rw [← clip_star,← clip_star,dist_comm]
    refine (clip_dist (star (a i)) (star b) (v j)).trans_lt ?_
    rw [dist_comm ((star b) _),star_star,star_star]
    linarith only [h₃.2,h₄.1]

private theorem approx_of_dense_tests {x : ℕ → H} (hx : DenseRange x)
    {a : H →L[ℂ] H} {m : ℕ → ℕ} {δ : ℕ → ℝ} (hm : Tendsto m atTop atTop)
    (hd : Tendsto δ atTop (𝓝 0)) (h : ∀ᶠ n in atTop,
      ∃ b ∈ S n, ‖b‖ ≤ 1 ∧ ∀ j < m n, Near a b (x j) (δ n)) :
    Approx S a := by
  classical
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  have he (n : ℕ) : ∃ b ∈ S n, ‖b‖ ≤ 1 ∧ (N ≤ n → ∀ j < m n, Near a b (x j) (δ n)) := by
    by_cases hn : N ≤ n
    · obtain ⟨b,hb,hb',ht⟩ := hN n hn
      exact ⟨b,hb,hb',fun _ => ht⟩
    · exact ⟨0,zero_mem _,by simp,fun h => (hn h).elim⟩
  choose b hb hbound ht using he
  refine ⟨b,1,hb,hbound,?_⟩
  have hh (i : ℕ) (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop, Near a (b n) (x i) ε := by
    filter_upwards [eventually_ge_atTop N,hm.eventually (eventually_gt_atTop i),
      hd.eventually_lt_const hε] with n hn hi hε'
    have h' := ht n hn i hi
    exact ⟨h'.1.trans hε',h'.2.trans hε'⟩
  intro v
  constructor
  · apply strong_of_dense hx zero_le_one hbound _ v
    exact fun i => Metric.tendsto_nhds.mpr fun ε hε =>
      (hh i ε hε).mono fun _ h => (dist_comm _ _).trans_lt h.1
  · have hb' (n : ℕ) : ‖star (b n)‖ ≤ 1 :=
      (ContinuousLinearMap.adjoint.norm_map _).le.trans (hbound n)
    apply strong_of_dense hx zero_le_one hb' _ v
    exact fun i => Metric.tendsto_nhds.mpr fun ε hε =>
      (hh i ε hε).mono fun _ h => (dist_comm _ _).trans_lt h.2

/-- Select a factor in each prescribed algebra, approximating the
bounded transforms of the entire countable generator list. -/
theorem EventualFinite.select [SeparableSpace H] (h : EventualFinite S X)
    (h₀ : ∀ n, ∃ A : VonNeumannAlgebra H, Factor A ∧ A ≤ S n)
    (a : ℕ → H →L[ℂ] H) (ha : ∀ i, a i ∈ X) :
    ∃ A : ℕ → VonNeumannAlgebra H, (∀ n, Factor (A n)) ∧ (∀ n, A n ≤ S n) ∧
      ∀ i, Approx A (clip (a i)) := by
  classical
  let v := denseSeq H
  let δ (k : ℕ) := 1/((k : ℝ)+1)
  let good (n k : ℕ) := ∃ A : VonNeumannAlgebra H, Factor A ∧ A ≤ S n ∧
    ∀ i < k, ∃ b ∈ A, ‖b‖ ≤ 1 ∧ ∀ j < k, Near (clip (a i)) b (v j) (δ k)
  have hg (k : ℕ) : ∀ᶠ n in atTop, good n k :=
    clipped_test h a ha v k (by unfold δ; positivity)
  have hz (n : ℕ) : good n 0 := by
    obtain ⟨A,hA,hS⟩ := h₀ n
    exact ⟨A,hA,hS,fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
  let m (n : ℕ) := Nat.findGreatest (good n) n
  have hm : Tendsto m atTop atTop := by
    apply tendsto_atTop.mpr
    intro k
    filter_upwards [eventually_ge_atTop k,hg k] with n hk hn
    exact Nat.le_findGreatest hk hn
  have he (n : ℕ) : good n (m n) := Nat.findGreatest_spec (Nat.zero_le _) (hz n)
  unfold good at he
  choose A hA hS ht using he
  refine ⟨A,hA,hS,?_⟩
  intro i
  apply approx_of_dense_tests (denseRange_denseSeq H) hm
    (show Tendsto (δ ∘ m) atTop (𝓝 0) from tendsto_one_div_add_atTop_nhds_zero_nat.comp hm)
  exact (hm.eventually (eventually_gt_atTop i)).mono fun n hn => ht n i hn

end UniqueCFT.Entropy.PulseWord.Algebra
end
