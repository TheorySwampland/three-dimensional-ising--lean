module

public import UniqueCFT.Analysis.Rigidity.Newton.TrackBranch
import Mathlib.Tactic.Positivity

/-! Resolve the value on each prospective target after a common
power substitution. Whenever a track misses the zero set, the
radius is bounded by a fixed power of the value on that track. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Newton

open Set Metric Filter
open scoped Topology Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : E} {A : Set E} {f : (E × ℝ) × ℝ → ℝ} {g : Track E} {d : ℕ}

def along (f : (E × ℝ) × ℝ → ℝ) (b : Track E) (z : E × ℝ) := f (z,b z)

theorem analytic_along {b : Track E} (hd : 0 < d)
    (hb : AnalyticAt ℝ (ramify d b) (a,0))
    (hf : AnalyticAt ℝ f ((a,0),b (a,0))) :
    AnalyticAt ℝ (ramify d (along f b)) (a,0) := by
  have hs : AnalyticAt ℝ (fun z : E × ℝ => (z.1,z.2^d)) (a,0) :=
    analyticAt_fst.prod (analyticAt_snd.pow _)
  exact hf.comp_of_eq (hs.prod hb) (by simp [zero_pow hd.ne'])

theorem settled_lower (hd : 0 < d) (h : Settled (ramify d g) a) :
    ∃ n : ℕ, ∃ C ≥ (1:ℝ), ∀ᶠ z in 𝓝 (a,(0:ℝ)), 0 < z.2 →
      g z = 0 ∨ z.2^n ≤ C*|g z| := by
  have ht := (unramify_continuous d).tendsto' (a,(0:ℝ)) (a,0) (unramify_zero a hd)
  rcases h with h | ⟨n,u,hu,hn,he⟩
  · refine ⟨1,1,le_rfl,?_⟩
    filter_upwards [ht.eventually h] with z hz hp
    exact Or.inl ((ramify_unramify hd g hp.le).symm.trans hz)
  let c := |u (a,0)|/2
  have hc : 0 < c := half_pos (abs_pos.mpr hn)
  have hs : ∀ᶠ z in 𝓝 (a,(0:ℝ)), c < |u z| :=
    hu.continuousAt.abs.eventually (lt_mem_nhds (half_lt_self (abs_pos.mpr hn)))
  have h₁ : (d:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hd)
  refine ⟨n,max 1 c⁻¹,le_max_left _ _,?_⟩
  filter_upwards [ht.eventually he,ht.eventually hs,
    continuous_snd.continuousAt.eventually (gt_mem_nhds (show (a,(0:ℝ)).2 < 1 from one_pos))]
    with z hz hs hr hp
  right
  have hl : z.2 ≤ (unramify d z).2 := Real.self_le_rpow_of_le_one hp.le hr.le h₁
  rw [ramify_unramify hd g hp.le] at hz
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
  rw [hz,abs_mul,abs_pow,abs_of_pos (hp.trans_le hl),← div_eq_inv_mul,le_div_iff₀ hc]
  exact mul_le_mul (pow_le_pow_left₀ hp.le hl n) hs.le hc.le
    (pow_nonneg (hp.trans_le hl).le n)

omit [NormedSpace ℝ E] in
theorem common_lower {ι : Type*} (B : Finset ι) (g : ι → Track E)
    (h : ∀ b ∈ B, ∃ n : ℕ, ∃ C ≥ (1:ℝ), ∀ᶠ z in 𝓝 (a,(0:ℝ)), 0 < z.2 →
      g b z = 0 ∨ z.2^n ≤ C*|g b z|) :
    ∃ n : ℕ, ∃ C ≥ (1:ℝ), ∀ᶠ z in 𝓝 (a,(0:ℝ)), 0 < z.2 →
      ∀ b ∈ B, g b z = 0 ∨ z.2^n ≤ C*|g b z| := by
  induction B using Finset.induction_on with
  | empty => exact ⟨1,1,le_rfl,by simp⟩
  | @insert b B _ ih =>
    obtain ⟨n,C,hC,hn⟩ := h b (Finset.mem_insert_self _ _)
    obtain ⟨m,D,hD,hm⟩ := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    refine ⟨max n m,max C D,hC.trans (le_max_left _ _),?_⟩
    filter_upwards [hn,hm,
      continuous_snd.continuousAt.eventually (gt_mem_nhds (show (a,(0:ℝ)).2 < 1 from one_pos))]
      with z hn hm hr hp i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact (hn hp).imp_right fun he =>
        (pow_le_pow_of_le_one hp.le hr.le (le_max_left _ _)).trans
          (he.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)))
    exact (hm hp i hi).imp_right fun he =>
      (pow_le_pow_of_le_one hp.le hr.le (le_max_right _ _)).trans
        (he.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)))

theorem lower_near (B : Finset (Track E)) (hb : ∀ b ∈ B, Branch b a)
    (hA : a ∈ A) (hd : ∀ᶠ y in 𝓝 a, y ∈ A → Detects A y)
    (hf : ∀ b ∈ B, AnalyticAt ℝ f ((a,0),b (a,0))) :
    ∃ᶠ y in 𝓝 a, y ∈ A ∧ ∃ n : ℕ, ∃ C ≥ (1:ℝ),
      ∀ᶠ z in 𝓝 (y,(0:ℝ)), 0 < z.2 → ∀ b ∈ B,
        f (z,b z) = 0 ∨ z.2^n ≤ C*|f (z,b z)| := by
  obtain ⟨d,hd',hh⟩ := common_power B hb
  have ha : ∀ b ∈ B, AnalyticAt ℝ (ramify d (along f b)) (a,0) :=
    fun b h => analytic_along hd' (hh b h) (hf b h)
  apply (Detects.finite B hA hd ha).mono
  rintro y ⟨hy,hs⟩
  exact ⟨hy,common_lower B (along f) (fun b h => settled_lower hd' (hs b h))⟩

end UniqueCFT.Rigidity.Newton
end
