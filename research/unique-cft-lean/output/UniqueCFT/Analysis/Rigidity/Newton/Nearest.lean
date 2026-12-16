module

public import UniqueCFT.Analysis.Rigidity.Newton.NearestRadial
public import UniqueCFT.Analysis.Rigidity.Newton.NearestPower
public import UniqueCFT.Analysis.Rigidity.Newton.NearestBound

/-! Selection of short paths on a sector. If the closest track
contains a zero, the path follows the angle to this track. Otherwise
its nonzero value controls the radius. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Newton.Pattern

open Set Metric Filter
open scoped Topology Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : E} {A : Set E} {L U : ℝ} {m n : ℕ} {H : ℝ}
    {f : (E × ℝ) × ℝ → ℝ}

theorem of_lower (p : Pattern f a L U m) (hLU : L < U) (hH : 1 ≤ H)
    (hl : ∀ᶠ z in 𝓝 (a,(0:ℝ)), 0 < z.2 → ∀ b ∈ p.angular,
      f (z,b z) = 0 ∨ z.2^n ≤ H*|f (z,b z)|) :
    Nonempty (Targets f a L U) := by
  refine ⟨⟨p.angular,p.angular_left,p.angular_right,p.angular_branch,p.angular_inside hLU,
    ?_,?_⟩⟩
  · obtain ⟨C,hC,δ,hδ,he⟩ := p.estimates
    refine ⟨δ,hδ,fun K hK => ⟨C*K^m,one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hK),?_⟩⟩
    intro y hy r hr u hu z hz s hs w hw h
    exact (he y hy r hr u hu).2 z hz s hs w hw K hK (fun b hb => h b (p.angular_mem hb))
  obtain ⟨C,hC,δ,hδ,he⟩ := p.closest hLU
  obtain ⟨ε,hε,hb⟩ := positive_rectangle hl
  let M := max 1 (U-L)
  have hM : 1 ≤ M := le_max_left _ _
  let N := m+n+1
  have hN : 0 < N := Nat.succ_pos _
  have hHC := one_le_mul_of_one_le_of_one_le hH hC
  have hD := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n := N) hM) hHC
  refine ⟨M^N*(H*C),hD,(N:ℝ)⁻¹,⟨by positivity,inv_le_one_of_one_le₀ (by exact_mod_cast hN)⟩,
    min 1 (min δ ε),lt_min one_pos (lt_min hδ hε),?_⟩
  intro y hy r hr u hu
  have hδ' := (min_le_right (1:ℝ) (min δ ε)).trans (min_le_left δ ε)
  have hε' := (min_le_right (1:ℝ) (min δ ε)).trans (min_le_right δ ε)
  obtain ⟨b,hm,hd,hf,hi⟩ := he y (ball_subset_ball hδ' hy) r
    (Ioc_subset_Ioc_right hδ' hr) u hu
  rcases hb y (ball_subset_ball hε' hy) r (Ioc_subset_Ioc_right hε' hr) hr.1 b hm with
    hz | ht
  · have hu' : |u-b (y,r)| ≤ M := by
      refine (hi _ p.angular_left).trans ?_
      change |u-L| ≤ M
      rw [abs_of_nonneg (sub_nonneg.mpr hu.1)]
      exact (sub_le_sub hu.2 (le_refl L)).trans (le_max_right _ _)
    have hC' : C ≤ H*C := le_mul_of_one_le_left (zero_le_one.trans hC) hH
    refine Or.inr ⟨b,hm,hz,?_,fun c hc => (hi c hc).trans
      (le_mul_of_one_le_left (abs_nonneg _) hD)⟩
    exact power_short hM hHC (abs_nonneg _) (abs_nonneg _) hu' hN (show m ≤ N by unfold N; omega)
      (hd.trans (mul_le_mul_of_nonneg_right hC' (abs_nonneg _)))
  left
  have hu' := (hr.2.trans (min_le_left 1 (min δ ε))).trans hM
  refine power_short hM hHC (abs_nonneg _) hr.1.le hu' hN (show n ≤ N by unfold N; omega) ?_
  rw [mul_assoc H]
  exact ht.trans (mul_le_mul_of_nonneg_left hf (zero_le_one.trans hH))

theorem targets (p : Pattern f a L U m) (hA : a ∈ A)
    (hd : ∀ᶠ y in 𝓝 a, y ∈ A → Detects A y)
    (hf : ∀ u ∈ Icc L U, AnalyticAt ℝ f ((a,0),u)) (hLU : L < U) :
    ∃ᶠ y in 𝓝 a, y ∈ A ∧ Nonempty (Targets f y L U) := by
  have h := lower_near p.angular p.angular_branch hA hd
    (f := f) (fun b hb => hf _ (p.angular_at hLU b hb))
  apply (h.and_eventually p.near).mono
  rintro y ⟨⟨hy,n,H,hH,hl⟩,q,hq⟩
  have he : p.angular = q.angular := by rw [angular,angular,hq]
  rw [he] at hl
  exact ⟨hy,q.of_lower hLU hH hl⟩

end UniqueCFT.Rigidity.Newton.Pattern
end
