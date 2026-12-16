module

public import UniqueCFT.Entropy.WordKaplansky
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A bounded diagonal choice on a separable Hilbert space

A common bound permits testing on a dense sequence of vectors. The
diagonal choice retains the entire original index set. In particular
the two matrix indices may tend independently to infinity.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra

open TopologicalSpace Filter Topology

variable {ι κ : Type*} {l : Filter ι} {k : Filter κ}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {a : H →L[ℂ] H}

theorem strong_of_dense {x : ℕ → H} (hx : DenseRange x)
    {f : ι → H →L[ℂ] H} {K : ℝ} (hk : 0 ≤ K) (hf : ∀ n, ‖f n‖ ≤ K)
    (ht : ∀ i, Tendsto (fun n => f n (x i)) l (𝓝 (a (x i)))) (v : H) :
    Tendsto (fun n => f n v) l (𝓝 (a v)) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  have hp : 0 < K + ‖a‖ + 1 := by positivity
  obtain ⟨i, hi⟩ := hx.exists_dist_lt v (div_pos (half_pos hε) hp)
  have hi' := (lt_div_iff₀ hp).mp hi
  filter_upwards [Metric.tendsto_nhds.mp (ht i) _ (half_pos hε)] with n hn
  have h₁ : dist (f n v) (f n (x i)) ≤ K * dist v (x i) := by
    rw [dist_eq_norm, ← map_sub, dist_eq_norm]
    exact (f n).le_of_opNorm_le (hf n) _
  have h₂ : dist (a v) (a (x i)) ≤ ‖a‖ * dist v (x i) := by
    rw [dist_eq_norm, ← map_sub, dist_eq_norm]
    exact a.le_opNorm _
  refine (dist_triangle4_right _ _ (f n (x i)) (a (x i))).trans_lt ?_
  linarith only [hn, hi', h₁, h₂, dist_nonneg (x := v) (y := x i)]

variable [CompleteSpace H] {S : ι → VonNeumannAlgebra H} {X : VonNeumannAlgebra H}

theorem Matrices.comp (hs : Matrices l S X) {r : κ → ι} (hr : Tendsto r k l) :
    Matrices k (S ∘ r) X where
  factor n := hs.factor _
  subset n := hs.subset _
  recover x hx := by
    obtain ⟨y, K, hy, hb, hv⟩ := hs.recover x hx
    exact ⟨y ∘ r, K, fun n => hy (r n), fun n => hb (r n),
      fun v => ⟨(hv v).1.comp hr, (hv v).2.comp hr⟩⟩

/-- A common bound and eventual finite-vector recovery give a single
strong-star recovery sequence for the operator. -/
theorem recovery_of_uniform [SeparableSpace H] {cut : ι → ℕ} (hc : Tendsto cut l atTop)
    {K : ℝ} (hk : 0 ≤ K) (h : ∀ v : Finset H, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ i in l, ∃ b ∈ S i, ‖b‖ ≤ K ∧ ∀ x ∈ v, Near a b x ε) :
    ∃ f : ι → H →L[ℂ] H, (∀ i, f i ∈ S i) ∧ (∀ i, ‖f i‖ ≤ K) ∧
      ∀ v : H, Tendsto (fun i => f i v) l (𝓝 (a v)) ∧
        Tendsto (fun i => (star (f i)) v) l (𝓝 ((star a) v)) := by
  classical
  let x := denseSeq H
  let δ (m : ℕ) := 1 / ((m : ℝ) + 1)
  let good (i : ι) (m : ℕ) := ∃ b ∈ S i, ‖b‖ ≤ K ∧ ∀ j < m, Near a b (x j) (δ m)
  have hgood (m : ℕ) : ∀ᶠ i in l, good i m := by
    have hδ : 0 < δ m := by unfold δ; positivity
    filter_upwards [h ((Finset.range m).image x) _ hδ] with i hi
    obtain ⟨b,hb,hK,hv⟩ := hi
    exact ⟨b,hb,hK,fun j hj => hv _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hj))⟩
  have h₀ (i : ι) : good i 0 :=
    ⟨0, zero_mem _, norm_zero.le.trans hk, fun _ h => (Nat.not_lt_zero _ h).elim⟩
  let m (i : ι) := Nat.findGreatest (good i) (cut i)
  have hm : Tendsto m l atTop := by
    apply tendsto_atTop.mpr
    intro j
    filter_upwards [hc.eventually (eventually_ge_atTop j), hgood j] with i h₁ h₂
    exact Nat.le_findGreatest h₁ h₂
  have ht (i : ι) : good i (m i) := Nat.findGreatest_spec (Nat.zero_le _) (h₀ i)
  unfold good at ht
  choose f hmem hbound hnear using ht
  have hd : Tendsto (fun i => δ (m i)) l (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hm
  have hnear' (j : ℕ) (ε : ℝ) (hε : 0 < ε) : ∀ᶠ i in l, Near a (f i) (x j) ε := by
    filter_upwards [hm.eventually (eventually_gt_atTop j), hd.eventually_lt_const hε] with i hj hi
    exact ⟨(hnear i j hj).1.trans hi, (hnear i j hj).2.trans hi⟩
  refine ⟨f, hmem, hbound, ?_⟩
  intro v
  constructor
  · apply strong_of_dense (denseRange_denseSeq H) hk hbound _ v
    exact fun j => Metric.tendsto_nhds.mpr fun ε hε =>
      (hnear' j ε hε).mono (fun _ h => (dist_comm _ _).trans_lt h.1)
  · have hs' : ∀ i, ‖star (f i)‖ ≤ K :=
      fun i => (ContinuousLinearMap.adjoint.norm_map _).le.trans (hbound i)
    apply strong_of_dense (denseRange_denseSeq H) hk hs' _ v
    exact fun j => Metric.tendsto_nhds.mpr fun ε hε =>
      (hnear' j ε hε).mono (fun _ h => (dist_comm _ _).trans_lt h.2)

theorem Matrices.of_sequences [SeparableSpace H] [l.IsCountablyGenerated]
    {cut : ι → ℕ} (hc : Tendsto cut l atTop)
    (hf : ∀ i, Factor (S i)) (hs : ∀ i, S i ≤ X)
    (hh : ∀ r : ℕ → ι, Tendsto r atTop l → Generated (S ∘ r) X) :
    Matrices l S X := by
  refine ⟨hf, hs, ?_⟩
  intro a ha
  have hu : ∀ v : Finset H, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ i in l, ∃ b ∈ S i, ‖b‖ ≤ ‖a‖ * 3 ∧ ∀ x ∈ v, Near a b x ε := by
    intro v ε hε
    by_contra h
    obtain ⟨r, hr, hn⟩ := frequently_iff_seq_forall.mp (not_eventually.mp h)
    obtain ⟨n,hn'⟩ := (Generated.uniform (hh r hr) ha v _ hε).exists
    exact hn n hn'
  obtain ⟨f,hf'⟩ := recovery_of_uniform hc (by positivity) hu
  exact ⟨f,_,hf'⟩

end UniqueCFT.Entropy.PulseWord.Algebra
end
