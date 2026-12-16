module

public import UniqueCFT.Entropy.Transfer.Dependent
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Strong density convergence under the original joint sampling
-/

@[expose] public section
noncomputable section

namespace UniqueCFT.Entropy.Transfer

open MeasureTheory Mixing Filter
open scoped Topology

variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} [IsFiniteMeasure μ] {ν : Measure Ξ} [IsFiniteMeasure ν]
    {A B : ℕ → Type*} [∀ n, Fintype (A n)] [∀ n, Fintype (B n)]
    {T : ∀ n, A n → B n → ℝ} {C : ℝ}
    {D : ∀ n, JointDraw μ (T n)} {R : ∀ n, Draw ν (T n)}

/-- The same finite labels stabilize on the original joint sample. -/
def Reading.stableOn (r : Reading R) (D : ∀ n, JointDraw μ (T n)) : Prop :=
  ∃ (x : Ω → r.P) (y : Ω → r.Q), ∀ᵐ ω ∂μ, ∀ᶠ n in atTop,
    r.first n ((D n).left ω) = x ω ∧ r.second n ((D n).right ω) = y ω

/-- Use the limiting coarse density even on a mesh with a different
coarse table. Values on disappearing cells can be filled by zero. -/
def Reading.fixed (r : Reading R) (n : ℕ) (a : A n) (b : B n) : ℝ :=
  density r.table (r.first n a) (r.second n b)

omit [IsFiniteMeasure ν] in
theorem Reading.fixed_limit (r : Reading R) (hs : r.stableOn D)
    (h1 : ∀ n, (∑ a, ∑ b, T n a b) = 1) :
    ∃ v : Lp ℝ 2 μ, Tendsto (fun n => (D n).lift (r.fixed n)) atTop (𝓝 v) := by
  obtain ⟨x, y, he⟩ := hs
  let L n := ((D n).packed (h1 n)).observe
    (fun z => (r.first n z.1, r.second n z.2)) id
  obtain ⟨v, hv, _⟩ := Draw.tendsto_fixed_test L (fun z _ => density r.table z.1 z.2)
    (f := fun ω => density r.table (x ω) (y ω)) (by
      filter_upwards [he] with ω hω
      filter_upwards [hω] with n hn
      exact congrArg₂ (density r.table) hn.1 hn.2)
  exact ⟨v, hv⟩

theorem Reading.fixed_error (r : Reading R) (hp : ∀ n a b, 0 ≤ T n a b)
    (h1 : ∀ n, (∑ a, ∑ b, T n a b) = 1) (hC : 0 ≤ C)
    (ht : ∀ᶠ n in atTop, CrossRatioBound (T n) C) :
    Tendsto (fun n => dist (r.approximation n) ((R n).lift (r.fixed n))) atTop (𝓝 0) :=
  Draw.tendsto_density_dist (fun n => (R n).observe (r.first n) (r.second n))
    (fun n => coarse_nonneg _ _ (hp n)) (C := C) (by
      filter_upwards [ht] with n hn
      exact density_abs_le (coarse_nonneg _ _ (hp n))
        ((sum_coarse _ _ _).trans (h1 n)) hC (coarse_odds _ _ hn)) r.converges

/-- No pointwise restriction of an L² kernel to the diagonal is invoked.
The finite diagonal kernels themselves are Cauchy. -/
theorem JointDraw.exists_density_limit (D : ∀ n, JointDraw μ (T n)) (R : ∀ n, Draw ν (T n))
    (hp : ∀ n a b, 0 ≤ T n a b) (h1 : ∀ n, (∑ a, ∑ b, T n a b) = 1)
    (hC : 0 ≤ C) (ht : ∀ᶠ n in atTop, CrossRatioBound (T n) C)
    (hr : ∀ δ : ℝ, 0 < δ → ∃ r : Reading R, r.stableOn D ∧ ∀ᶠ n in atTop, r.error n ≤ δ) :
    ∃ v : Lp ℝ 2 μ, Tendsto (fun n => (D n).lift (density (T n))) atTop (𝓝 v) := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε hε
  let δ := ε / 4 / (Real.sqrt C + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  have hbound : (Real.sqrt C + 1) * δ = ε / 4 := mul_div_cancel₀ _ (by positivity)
  obtain ⟨r, hs, he⟩ := hr (δ ^ 2) (by positivity)
  obtain ⟨v, hv⟩ := r.fixed_limit hs h1
  have hn : ∀ᶠ n in atTop, dist ((D n).lift (density (T n))) v < ε / 2 := by
    filter_upwards [ht, he, (r.fixed_error hp h1 hC ht).eventually_le_const hδ,
      Metric.tendsto_nhds.mp hv δ hδ] with n ho he hd hv
    rw [← r.dist_sq] at he
    have hb := (dist_triangle _ (r.approximation n) _).trans (add_le_add
      (le_of_sq_le_sq he hδ.le) hd)
    have h := ((D n).dist_le (R n) hC (h1 n) ho (density (T n)) (r.fixed n)).trans
      (mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg C))
    refine (dist_triangle _ ((D n).lift (r.fixed n)) v).trans_lt ?_
    linarith only [h, hv, hbound, hδ]
  obtain ⟨N, hN⟩ := eventually_atTop.1 hn
  refine ⟨N, fun m hm n hn => ?_⟩
  rw [← add_halves ε]
  exact (dist_triangle_right _ _ v).trans_lt (add_lt_add (hN m hm) (hN n hn))

end UniqueCFT.Entropy.Transfer
end
