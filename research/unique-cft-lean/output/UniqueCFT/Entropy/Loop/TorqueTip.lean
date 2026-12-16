module

public import UniqueCFT.Entropy.Half.Count
public import UniqueCFT.Entropy.Half.Bridge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A two-tip estimate with a variable aperture. The number of disks
per level depends on the aperture, but only the number of dyadic
levels depends on the length of the panel. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Panel

open Half MeasureTheory Metric Real Finset

def MeshAt (K : ℝ) (F : Finset ℂ) : Prop :=
  ∀ z : ℂ, ‖z‖ ≤ 512*K → ∃ w ∈ F, ‖z-w‖ ≤ 1

theorem exists_meshAt (K : ℝ) : ∃ F, MeshAt K F := by
  obtain ⟨X,_,hf,hc⟩ := finite_cover_balls_of_compact
    (isCompact_closedBall (0 : ℂ) (512*K)) zero_lt_one
  refine ⟨hf.toFinset, fun z hz => ?_⟩
  obtain ⟨w,hw,hd⟩ := Set.mem_iUnion₂.mp (hc (mem_closedBall.mpr (by rwa [dist_zero_right])))
  exact ⟨w,hf.mem_toFinset.mpr hw, by rw [←dist_eq_norm]; exact hd.le⟩

def TippedAt (K L : ℝ) (p : Site → ℂ) (A B : Finset Site) (T : Finset ℂ) : Prop :=
  ∀ i ∈ A, ∃ t ∈ T, ‖p i - t‖ ≤ K*L ∧ ∀ j ∈ B, ‖p i - t‖ ≤ K*‖p i - p j‖

variable {ω : Circle × ℂ} {A B U : Finset Site} {T F : Finset ℂ}
    {d L e K : ℝ} {p : Site → ℂ}

theorem MeshAt.approximate (h : MeshAt K F) {z t : ℂ} {r : ℝ}
    (hr : 0 < r) (hz : ‖z-t‖ ≤ 512*K*r) :
    ∃ w ∈ F, ‖z-(t+(r:ℂ)*w)‖ ≤ r := by
  have hd : ‖(z-t)/(r:ℂ)‖ ≤ 512*K := by
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
    exact (div_le_iff₀ hr).mpr hz
  obtain ⟨w,hw,hu⟩ := h _ hd
  have he : z - (t + (r:ℂ)*w) = (r:ℂ) * ((z-t)/(r:ℂ)-w) := by
    rw [mul_sub,mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hr.ne')]
    ring
  refine ⟨w,hw,?_⟩
  rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
  exact mul_le_of_le_one_right hr.le hu

theorem TippedAt.cover (h : TippedAt K L p A B T) (hF : MeshAt K F)
    (hk : 1 ≤ K) (hd : 1 ≤ d) (hL : 0 < L)
    {i : Site} (hi : i ∈ A \ records p U A (usable p B T F d L)) :
    ∃ t ∈ T, ‖p i - t‖ < 256 * (K*d) := by
  obtain ⟨ha,hn⟩ := mem_sdiff.mp hi
  obtain ⟨t,ht,hu,hb⟩ := h i ha
  refine ⟨t,ht,?_⟩
  by_contra! he
  have hp : 0 < K := zero_lt_one.trans_le hk
  have h₁ : 256*d ≤ ‖p i - t‖/K := (le_div_iff₀ hp).mpr (by linarith only [he])
  have h₂ : ‖p i - t‖/K ≤ 8*L := (div_le_iff₀ hp).mpr
    (by linarith only [hu,mul_pos hp hL])
  obtain ⟨k,hk',ha,hc⟩ := layer hL hd h₁ h₂
  have hr := (zero_lt_one.trans_le hd).trans_le (scale_ge hd k)
  obtain ⟨w,hw,hx⟩ := hF.approximate hr
    (show ‖p i-t‖ ≤ 512*K*scale d k by linarith only [(div_le_iff₀ hp).mp hc])
  let z : Disk := (t+(scale d k : ℂ)*w,scale d k)
  apply hn
  apply recorded (mem_sdiff.mp hi).1 (z := z) _ hx
  apply mem_filter.mpr
  refine ⟨mem_image.mpr ⟨(t,k,w),mem_product.mpr ⟨ht,mem_product.mpr
    ⟨mem_range.mpr hk',hw⟩⟩,rfl⟩,?_⟩
  intro j hj
  have hq : ‖p i-t‖/K ≤ ‖p i-p j‖ :=
    (div_le_iff₀ hp).mpr ((hb j hj).trans_eq (mul_comm _ _))
  have ht' := dist_triangle_right (p i) (p j) z.1
  simp only [dist_eq_norm] at ht'
  change ‖p i - z.1‖ ≤ z.2 at hx
  change 256 * z.2 ≤ _ at ha
  change 0 < z.2 at hr
  linarith only [ha,hq,ht',hx,hr]

theorem TippedAt.small (h : TippedAt K L (position ω) A B T) (hF : MeshAt K F)
    (hk : 1 ≤ K) (hd : 1 ≤ d) (hL : 0 < L) (U : Finset Site) :
    (A \ records (position ω) U A (usable (position ω) B T F d L)).card ≤
      T.card * (box (512 * (K*d))).card := by
  let E := fun t => A.filter fun i => ‖position ω i-t‖ < 256*(K*d)
  have hh : A \ records (position ω) U A (usable (position ω) B T F d L) ⊆ T.biUnion E := by
    intro i hi
    obtain ⟨t,ht,hu⟩ := h.cover hF hk hd hL hi
    exact mem_biUnion.mpr ⟨t,ht,mem_filter.mpr ⟨(mem_sdiff.mp hi).1,hu⟩⟩
  refine (card_le_card hh).trans (card_biUnion_le.trans ?_)
  simpa only [Finset.sum_const,smul_eq_mul] using
    (Finset.sum_le_sum (s := T) (fun t _ => site_count ω A t (K*d)))

theorem TippedAt.information (h : TippedAt K L (position ω) A B T) (ht : T.card ≤ 2)
    (ν : ProbabilityMeasure (Site → Bool)) (hF : MeshAt K F) (hk : 1 ≤ K)
    (he : 0 ≤ e) (hd : 1 ≤ d) (hL : 0 < L) (hA : A ⊆ U) (hB : B ⊆ U)
    (hab : Disjoint A B) (hb : DiskBudget U (Pinned.profile ν U) (position ω) e d) :
    cmi (finiteEntropy ν U) A ∅ B ≤ tipCost F (K*d) e * (1+log (2+L)) := by
  let J := usable (position ω) B T F d L
  let W := records (position ω) U A J
  have hu := read_cover ν hb (zero_le_one.trans hd) hA hB hab
    (J := J) (usable_large hd) usable_far
  have h₁ : ((A \ W).card : ℝ) ≤ 2 * (box (512 * (K*d))).card := by
    exact_mod_cast (h.small hF hk hd hL U).trans (Nat.mul_le_mul_right _ ht)
  have h₂ : (J.card : ℝ) ≤ 2 * ((levels L : ℝ) * F.card) := by
    exact_mod_cast usable_size.trans (Nat.mul_le_mul_right _ ht)
  have h₃ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (levels_le hL)
    (Nat.cast_nonneg F.card)) two_pos.le
  have h₄ := mul_le_mul_of_nonneg_right (h₂.trans h₃) (show 0 ≤ 3 * e by positivity)
  have h₅ := mul_le_mul_of_nonneg_right h₁ (log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  have h₆ := mul_nonneg (mul_nonneg (Nat.cast_nonneg (box (512 * (K*d))).card)
    (log_nonneg (by norm_num : (1:ℝ) ≤ 2))) (log_nonneg (by linarith : 1 ≤ 2+L))
  unfold tipCost
  change cmi _ _ _ _ ≤ 2 * ((A \ W).card * log 2) + (J.card : ℝ) * (3 * e) at hu
  linarith only [hu,h₄,h₅,h₆]

end UniqueCFT.Entropy.Sweep.Panel
end
