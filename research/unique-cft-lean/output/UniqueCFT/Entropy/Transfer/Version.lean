module

public import UniqueCFT.Entropy.Transfer.Common
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Local common versions from finite readings
-/

@[expose] public section
noncomputable section

namespace UniqueCFT.Entropy.Transfer

open MeasureTheory Filter Mixing
open scoped Topology

variable {Ω Ξ W : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} [IsFiniteMeasure μ] {ν : Measure Ξ} [IsFiniteMeasure ν]
    {A B : ℕ → Type*} [∀ n, Fintype (A n)] [∀ n, Fintype (B n)]
    {T : ∀ n, A n → B n → ℝ} {C : ℝ}
    {D : ∀ n, JointDraw μ (T n)} {R : ∀ n, Draw ν (T n)}
    {m : MeasurableSpace W} {x : Ω → W} {y : Ξ → W}

def Reading.represented (r : Reading R) (D : ∀ n, JointDraw μ (T n))
    (m : MeasurableSpace W) (x : Ω → W) (y : Ξ → W) : Prop :=
  ∃ F : W → ℝ, Measurable[m] F ∧
    (∀ᵐ ω ∂μ, ∀ᶠ n in atTop, r.fixed n ((D n).left ω) ((D n).right ω) = F (x ω)) ∧
    (∀ᵐ ξ ∂ν, ∀ᶠ n in atTop, r.fixed n ((R n).left ξ) ((R n).right ξ) = F (y ξ))

theorem Reading.common_fixed (r : Reading R) (h : r.represented D m x y)
    (h1 : ∀ n, (∑ a, ∑ b, T n a b) = 1) :
    ∃ (u : Lp ℝ 2 μ) (v : Lp ℝ 2 ν), CommonVersion m x y u v ∧
      Tendsto (fun n => (D n).lift (r.fixed n)) atTop (𝓝 u) ∧
      Tendsto (fun n => (R n).lift (r.fixed n)) atTop (𝓝 v) := by
  obtain ⟨F, hF, hd, hr⟩ := h
  let L n := ((D n).packed (h1 n)).observe
    (fun z => (r.first n z.1, r.second n z.2)) id
  obtain ⟨u, hu, he⟩ := Draw.tendsto_fixed_test L (fun z _ => density r.table z.1 z.2)
    (f := F ∘ x) hd
  obtain ⟨v, hv, hf⟩ := Draw.tendsto_fixed_test
    (fun n => (R n).observe (r.first n) (r.second n)) (density r.table) (f := F ∘ y) hr
  exact ⟨u, v, ⟨F, hF, he, hf⟩, hu, hv⟩

theorem common_version_of_readings (D : ∀ n, JointDraw μ (T n)) (R : ∀ n, Draw ν (T n))
    (hp : ∀ n a b, 0 ≤ T n a b) (h1 : ∀ n, (∑ a, ∑ b, T n a b) = 1)
    (hC : 0 ≤ C) (ht : ∀ᶠ n in atTop, CrossRatioBound (T n) C)
    (hr : ∀ δ : ℝ, 0 < δ → ∃ r : Reading R, r.represented D m x y ∧
      ∀ᶠ n in atTop, r.error n ≤ δ)
    {u : Lp ℝ 2 μ} {v : Lp ℝ 2 ν}
    (hu : Tendsto (fun n => (D n).lift (density (T n))) atTop (𝓝 u))
    (hv : Tendsto (fun n => (R n).lift (density (T n))) atTop (𝓝 v)) :
    CommonVersion m x y u v := by
  apply common_version_of_approximation
  intro δ hδ
  let e := δ / 2 / (Real.sqrt C + 1)
  have he : 0 < e := by unfold e; positivity
  have hd : (Real.sqrt C + 1) * e = δ / 2 := mul_div_cancel₀ _ (by positivity)
  obtain ⟨r, h, herror⟩ := hr (e^2) (by positivity)
  obtain ⟨u', v', hf, hu', hv'⟩ := r.common_fixed h h1
  have hdist : ∀ᶠ n in atTop,
      dist ((R n).lift (density (T n))) ((R n).lift (r.fixed n)) ≤ e + e := by
    filter_upwards [herror, (r.fixed_error hp h1 hC ht).eventually_le_const he] with n h₁ h₂
    rw [← r.dist_sq] at h₁
    exact (dist_triangle _ _ _).trans (add_le_add (le_of_sq_le_sq h₁ he.le) h₂)
  refine ⟨u', v', hf, le_of_tendsto (hu.dist hu') ?_, le_of_tendsto (hv.dist hv') ?_⟩
  · filter_upwards [hdist, ht] with n hn hn'
    refine ((D n).dist_le (R n) hC (h1 n) hn' _ _).trans ?_
    exact (mul_le_mul_of_nonneg_left hn (Real.sqrt_nonneg _)).trans (by linarith)
  filter_upwards [hdist] with n hn
  exact hn.trans (by linarith [mul_nonneg (Real.sqrt_nonneg C) he.le])

end UniqueCFT.Entropy.Transfer
end
