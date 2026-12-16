module

public import UniqueCFT.Entropy.WordAdjoin
public import UniqueCFT.Entropy.WordVector
public import UniqueCFT.Entropy.WordClipEstimate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Uniformly bounded recovery on finite sets of vectors

For a moving algebra, first recover an arbitrary double-commutant
operator without controlling its norm. Applying the graph projection
transform makes the bound uniform. Finite-vector recovery with a fixed
bound is then stable under norm limits.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra

open Filter Topology Double

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : ℕ → VonNeumannAlgebra H} {a b : H →L[ℂ] H} {K L : ℝ}

/-- Strong-star proximity on one vector. -/
def Near (a b : H →L[ℂ] H) (x : H) (ε : ℝ) : Prop :=
  dist (a x) (b x) < ε ∧ dist ((star a) x) ((star b) x) < ε

theorem Near.trans {a b c : H →L[ℂ] H} {x : H} {ε δ : ℝ}
    (h : Near a b x ε) (k : Near b c x δ) : Near a c x (ε + δ) :=
  ⟨(dist_triangle _ _ _).trans_lt (add_lt_add h.1 k.1),
    (dist_triangle _ _ _).trans_lt (add_lt_add h.2 k.2)⟩

theorem Approx.near (h : Approx S a) (v : Finset H) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ y ∈ S n, ∀ x ∈ v, Near a y x ε := by
  obtain ⟨f, _, hf, _, hv⟩ := h
  have hp : ∀ᶠ n in atTop, ∀ x ∈ v, Near a (f n) x ε := by
    apply (eventually_all_finset v).mpr
    intro x _
    filter_upwards [Metric.tendsto_nhds.mp (hv x).1 ε hε,
      Metric.tendsto_nhds.mp (hv x).2 ε hε] with n h₁ h₂
    exact ⟨(dist_comm _ _).trans_lt h₁, (dist_comm _ _).trans_lt h₂⟩
  exact hp.mono fun n hn => ⟨f n, hf n, hn⟩

theorem eventually_near
    (ha : a ∈ ((limits S) : Set (H →L[ℂ] H)).centralizer.centralizer)
    (v : Finset H) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ y ∈ S n, ∀ x ∈ v, Near a y x ε := by
  obtain ⟨z, hz, he⟩ := Amplification.exists_close ha (fun x : v => x.val) (half_pos hε)
  filter_upwards [Approx.near hz v (half_pos hε)] with n hn
  obtain ⟨y, hy, hv⟩ := hn
  refine ⟨y, hy, fun x hx => ?_⟩
  have hxz : Near a z x (ε/2) := he ⟨x, hx⟩
  simpa only [add_halves] using hxz.trans (hv x hx)

/-- Approximation on finite sets with one operator norm bound. -/
def Uniform (S : ℕ → VonNeumannAlgebra H) (K : ℝ) (a : H →L[ℂ] H) : Prop :=
  ∀ v : Finset H, ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n in atTop, ∃ y ∈ S n, ‖y‖ ≤ K ∧ ∀ x ∈ v, Near a y x ε

namespace Uniform

theorem clip_of_mem
    (ha : a ∈ ((limits S) : Set (H →L[ℂ] H)).centralizer.centralizer) :
    Uniform S 1 (clip a) := by
  classical
  intro v ε hε
  let w := (v.image (base a) ∪ v.image (clip a)) ∪
    (v.image (base (star a)) ∪ v.image (clip (star a)))
  filter_upwards [eventually_near ha w (half_pos hε)] with n hn
  obtain ⟨b, hb, hw⟩ := hn
  refine ⟨clip b, clip_mem hb, clip_norm _, ?_⟩
  intro x hx
  have h₁ := hw _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem (base a) hx)))
  have h₂ := hw _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem (clip a) hx)))
  have h₃ := hw _ (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem (base (star a)) hx)))
  have h₄ := hw _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem (clip (star a)) hx)))
  constructor
  · rw [dist_comm]
    refine (clip_dist a b x).trans_lt ?_
    rw [dist_comm (b _)]
    linarith only [h₁.1, h₂.2]
  · rw [← clip_star, ← clip_star, dist_comm]
    refine (clip_dist (star a) (star b) x).trans_lt ?_
    rw [dist_comm ((star b) _), star_star, star_star]
    linarith only [h₃.2, h₄.1]

theorem mono (ha : Uniform S K a) (hkl : K ≤ L) : Uniform S L a := by
  intro v ε hε
  filter_upwards [ha v ε hε] with n hn
  obtain ⟨y, hy, hk, hv⟩ := hn
  exact ⟨y, hy, hk.trans hkl, hv⟩

theorem zero (S : ℕ → VonNeumannAlgebra H) (hk : 0 ≤ K) : Uniform S K 0 := by
  intro v ε hε
  exact Eventually.of_forall fun _ =>
    ⟨0, zero_mem _, (norm_zero).le.trans hk, fun _ _ => by simp [Near, hε]⟩

theorem add (ha : Uniform S K a) (hb : Uniform S L b) : Uniform S (K + L) (a + b) := by
  intro v ε hε
  filter_upwards [ha v _ (half_pos hε), hb v _ (half_pos hε)] with n h₁ h₂
  obtain ⟨z, hz, hk, hv⟩ := h₁
  obtain ⟨w, hw, hl, hu⟩ := h₂
  refine ⟨z+w, add_mem hz hw, (norm_add_le _ _).trans (add_le_add hk hl), ?_⟩
  intro x hx
  have he := hv x hx
  have hf := hu x hx
  simp only [Near, star_add, add_apply]
  exact ⟨(dist_add_add_le _ _ _ _).trans_lt ((add_lt_add he.1 hf.1).trans_eq (add_halves _)),
    (dist_add_add_le _ _ _ _).trans_lt ((add_lt_add he.2 hf.2).trans_eq (add_halves _))⟩

theorem smul_mem_real {A : VonNeumannAlgebra H} (ha : a ∈ A) (r : ℝ) : r • a ∈ A := by
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
  exact A.toStarSubalgebra.smul_mem ha _

theorem smul (ha : Uniform S K a) {r : ℝ} (hr : 0 < r) : Uniform S (r * K) (r • a) := by
  intro v ε hε
  filter_upwards [ha v _ (div_pos hε hr)] with n hn
  obtain ⟨y, hy, hk, hv⟩ := hn
  refine ⟨r • y, smul_mem_real hy r, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    exact mul_le_mul_of_nonneg_left hk hr.le
  · intro x hx
    have e := hv x hx
    simp only [Near, star_smul, star_trivial, smul_apply, dist_smul₀,
      Real.norm_eq_abs, abs_of_pos hr]
    exact ⟨(mul_lt_mul_of_pos_left e.1 hr).trans_eq (mul_div_cancel₀ _ hr.ne'),
      (mul_lt_mul_of_pos_left e.2 hr).trans_eq (mul_div_cancel₀ _ hr.ne')⟩

theorem of_tendsto {f : ℕ → H →L[ℂ] H} (hf : ∀ n, Uniform S K (f n))
    (he : Tendsto f atTop (𝓝 a)) : Uniform S K a := by
  intro v ε hε
  have hp : ∀ᶠ n in atTop, ∀ x ∈ v, Near a (f n) x (ε/2) := by
    apply (eventually_all_finset v).mpr
    intro x _
    have hx := (ContinuousLinearMap.apply ℂ H x).continuous
    have h₁ := (hx.tendsto a).comp he
    have h₂ := (hx.tendsto (star a)).comp
      ((ContinuousLinearMap.adjoint.continuous.tendsto a).comp he)
    filter_upwards [Metric.tendsto_nhds.mp h₁ _ (half_pos hε),
      Metric.tendsto_nhds.mp h₂ _ (half_pos hε)] with n h₁' h₂'
    exact ⟨(dist_comm _ _).trans_lt h₁', (dist_comm _ _).trans_lt h₂'⟩
  obtain ⟨n, hn⟩ := hp.exists
  filter_upwards [hf n v _ (half_pos hε)] with m hm
  obtain ⟨y, hy, hk, hv⟩ := hm
  exact ⟨y, hy, hk, fun x hx => by simpa only [add_halves] using (hn x hx).trans (hv x hx)⟩

end Uniform
end UniqueCFT.Entropy.PulseWord.Algebra
end
