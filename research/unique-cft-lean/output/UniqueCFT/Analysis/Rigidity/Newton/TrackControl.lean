module

public import UniqueCFT.Analysis.Rigidity.Newton.TrackBranch
public import UniqueCFT.Analysis.Rigidity.Newton.TrackDistance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Joint order and weighted difference estimates on a product
neighborhood, expressed in the original physical radius. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Newton

open Set Filter Metric
open scoped Topology Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : E} {d : ℕ} {B : Finset (Track E)} {A : Set E}

def Controlled (B : Finset (Track E)) (a : E) (K : ℝ) :=
  ∀ᶠ p in 𝓝 ((a,(0:ℝ)),(a,(0:ℝ))), 0 < p.1.2 → 0 < p.2.2 →
    ∀ b ∈ B, min p.1.2 p.2.2 * |b p.1-b p.2| ≤ K*(dist p.1.1 p.2.1 + |p.1.2-p.2.2|) ∧
      ∀ c ∈ B, p.2.2 ≤ p.1.2 → b p.1 ≤ c p.1 →
        b p.2 ≤ c p.2 ∧ c p.2-b p.2 ≤ K*(c p.1-b p.1)

theorem Ordered.controlled [CompleteSpace E] (h : Ordered B d a) (hd : 0 < d)
    (hb : ∀ b ∈ B, AnalyticAt ℝ (ramify d b) (a,0)) :
    ∃ K ≥ (3:ℝ), Controlled B a K := by
  obtain ⟨K,hK,hL⟩ := common_lip B hb
  have hk : 0 ≤ K := by linarith only [hK]
  let ψ (p : (E × ℝ) × (E × ℝ)) := (unramify d p.1,unramify d p.2)
  have ht : Tendsto ψ (𝓝 ((a,(0:ℝ)),(a,(0:ℝ)))) (𝓝 ((a,0),(a,0))) := by
    have hc : Continuous ψ := ((unramify_continuous d).comp continuous_fst).prodMk
      ((unramify_continuous d).comp continuous_snd)
    exact hc.tendsto' _ _ (by simp only [ψ,unramify_zero a hd])
  have hl : ∀ᶠ p in 𝓝 ((a,(0:ℝ)),(a,(0:ℝ))), p.1.2 < 1 ∧ p.2.2 < 1 := by
    have h₁ : Continuous fun p : (E × ℝ) × (E × ℝ) => p.1.2 := continuous_fst.snd
    have h₂ : Continuous fun p : (E × ℝ) × (E × ℝ) => p.2.2 := continuous_snd.snd
    exact (h₁.continuousAt.eventually (gt_mem_nhds zero_lt_one)).and
      (h₂.continuousAt.eventually (gt_mem_nhds zero_lt_one))
  refine ⟨K,hK,?_⟩
  filter_upwards [ht.eventually h,ht.eventually hL,ht.eventually hl] with p ho hL hu hx hs b hb
  have hx' : 0 < (ψ p).1.2 := Real.rpow_pos_of_pos hx _
  have hs' : 0 < (ψ p).2.2 := Real.rpow_pos_of_pos hs _
  have he : (ψ p).1.2^d = p.1.2 := Real.rpow_inv_natCast_pow hx.le hd.ne'
  have hf : (ψ p).2.2^d = p.2.2 := Real.rpow_inv_natCast_pow hs.le hd.ne'
  have h₁ (b : Track E) : ramify d b (ψ p).1 = b p.1 := ramify_unramify hd b hx.le
  have h₂ (b : Track E) : ramify d b (ψ p).2 = b p.2 := ramify_unramify hd b hs.le
  constructor
  · have hw := weighted_distance hd ⟨hx'.le,hu.1.le⟩ ⟨hs'.le,hu.2.le⟩ p.1.1 p.2.1
    rw [he,hf] at hw
    have hr := hL b hb
    rw [h₁,h₂] at hr
    refine (mul_le_mul_of_nonneg_left hr (le_min hx.le hs.le)).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hw hk
  intro c hc ht' hbc
  have hm : (ψ p).2.2 ≤ (ψ p).1.2 := Real.rpow_le_rpow hs.le ht' (by positivity)
  have hh := ho hs' hm b hb c hc
  rw [h₁,h₁,h₂,h₂] at hh
  obtain ⟨hl,hr⟩ := hh hbc
  exact ⟨hl,hr.trans (mul_le_mul_of_nonneg_right hK (sub_nonneg.mpr hbc))⟩

theorem controlled_near [CompleteSpace E] (B : Finset (Track E))
    (hb : ∀ b ∈ B, Branch b a) (ha : a ∈ A)
    (hd : ∀ᶠ y in 𝓝 a, y ∈ A → Detects A y) :
    ∃ᶠ y in 𝓝 a, y ∈ A ∧ ∃ K ≥ (3:ℝ), Controlled B y K := by
  obtain ⟨d,hp,hh⟩ := common_power B hb
  have he : ∀ᶠ y in 𝓝 a, ∀ b ∈ B, AnalyticAt ℝ (ramify d b) (y,0) :=
    (eventually_all_finset B).mpr fun b h => at_zero_near (hh b h)
  exact ((ordered_near B hh ha hd).and_eventually he).mono fun _ ⟨⟨hy,ho⟩,hu⟩ =>
    ⟨hy,ho.controlled hp hu⟩

end UniqueCFT.Rigidity.Newton
end
