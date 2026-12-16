module

public import UniqueCFT.Analysis.Rigidity.Newton.CoverMargin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! If an output angle leaves the interval used for the input,
it is separated from every local track. This supplies the lost
power of the initial distance, with a constant independent of K. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Newton

open Set Metric Filter
open scoped Topology Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : E} {L U l t M : ℝ} {m : ℕ} {f : (E × ℝ) × ℝ → ℝ}

theorem outside {u b d : ℝ} (hb : b ∈ Ioo (l+d) (t-d)) (hu : u ∉ Icc l t) :
    d ≤ |u-b| := by
  by_cases hl : l ≤ u
  · have hh : t < u := lt_of_not_ge (fun h => hu ⟨hl,h⟩)
    exact le_trans (by linarith only [hb.2,hh]) (le_abs_self (u-b))
  exact le_trans (by linarith only [hb.1,hl]) (neg_le_abs (u-b))

def Pattern.Growth (p : Pattern f a l t m) (L U δ C : ℝ) : Prop :=
  ∀ y ∈ ball a δ, ∀ r ∈ Ioc (0:ℝ) δ, ∀ u ∈ Icc l t,
    (∃ b ∈ p.B, |u-b (y,r)|^m ≤ C*|f ((y,r),u)|) ∧
    ∀ z ∈ ball a δ, ∀ s ∈ Ioc (0:ℝ) r, ∀ w ∈ Icc L U,
    ∀ K ≥ (1:ℝ), Follows p.B K y r u z s w → |f ((z,s),w)| ≤ C*K^m*|f ((y,r),u)|

theorem Pattern.growth (p : Pattern f a l t m) (hM : 0 ≤ M)
    (hf : ∀ᶠ q in 𝓝 (a,(0:ℝ)), ∀ w ∈ Icc L U, |f (q,w)| ≤ M) :
    ∀ᶠ δ in 𝓝 (0:ℝ), ∀ᶠ C in atTop, p.Growth L U δ C := by
  obtain ⟨A,hA,ρ,hρ,hp⟩ := p.estimates
  obtain ⟨η,hη,ε,hε,he⟩ := p.margin
  obtain ⟨γ,hγ,hf'⟩ := small_rectangle (a := a) (P := fun q =>
    ∀ w ∈ Icc L U, |f (q,w)| ≤ M) (hf.mono fun _ h _ => h)
  filter_upwards [gt_mem_nhds hρ,gt_mem_nhds hε,gt_mem_nhds hγ] with δ hd hd' hd''
  filter_upwards [eventually_ge_atTop A,eventually_ge_atTop (M/η^m*A)] with C hc hc'
  intro y hy r hr u hu
  obtain ⟨⟨b,hb,ht⟩,hg⟩ := hp y (ball_subset_ball hd.le hy) r
    ⟨hr.1,hr.2.trans hd.le⟩ u hu
  refine ⟨⟨b,hb,ht.trans (mul_le_mul_of_nonneg_right hc (abs_nonneg _))⟩,?_⟩
  intro z hz s hs w hw K hk h
  have hK := zero_le_one.trans hk
  have hcK {X : ℝ} (hx : X ≤ C) :
      X*K^m*|f ((y,r),u)| ≤ C*K^m*|f ((y,r),u)| :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hx (pow_nonneg hK _)) (abs_nonneg _)
  by_cases hh : w ∈ Icc l t
  · exact (hg z (ball_subset_ball hd.le hz) s hs w hh K hk h).trans (hcK hc)
  have hsd := hs.2.trans hr.2
  have hi := he z (ball_subset_ball hd'.le hz) s ⟨hs.1,hsd.trans hd'.le⟩ b hb
  have hv := hf' z (ball_subset_ball hd''.le hz) s ⟨hs.1,hsd.trans hd''.le⟩ w hw
  have hηm := pow_pos hη m
  have ht' := pow_le_pow_left₀ hη.le ((outside hi hh).trans (h b hb)) m
  rw [mul_pow] at ht'
  have hu' := ht'.trans (mul_le_mul_of_nonneg_left ht (pow_nonneg hK _))
  refine hv.trans (le_trans ?_ (hcK hc'))
  calc
    M = M/η^m * η^m := (div_mul_cancel₀ M hηm.ne').symm
    _ ≤ M/η^m * (K^m * (A * |f ((y,r),u)|)) :=
      mul_le_mul_of_nonneg_left hu' (div_nonneg hM hηm.le)
    _ = _ := by ring

end UniqueCFT.Rigidity.Newton
end
