module

public import UniqueCFT.Entropy.Transfer.Continuity
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A strong limit on varying microscopic alphabets

Only the finite observation labels are coupled across resolutions. The
unobserved parts of either spin record may change with the resolution.
-/

@[expose] public section
noncomputable section

namespace UniqueCFT.Entropy.Transfer

open Filter MeasureTheory Mixing
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {A B : ℕ → Type*} [∀ n, Fintype (A n)] [∀ n, Fintype (B n)]
    {T : ∀ n, A n → B n → ℝ} {C : ℝ}

/-- A fixed finite reading of varying endpoint configurations. The two
observations stabilize on the independent-sample coupling, and their table
under the original joint law converges entrywise. -/
structure Reading (D : ∀ n, Draw μ (T n)) where
  P : Type
  Q : Type
  [firstFinite : Fintype P]
  [secondFinite : Fintype Q]
  first : ∀ n, A n → P
  second : ∀ n, B n → Q
  x : Ω → P
  y : Ω → Q
  stabilizes : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop,
    first n ((D n).left ω) = x ω ∧ second n ((D n).right ω) = y ω
  table : P → Q → ℝ
  converges : ∀ i j,
    Tendsto (fun n => coarse (T n) (first n) (second n) i j) atTop (𝓝 (table i j))

attribute [instance] Reading.firstFinite Reading.secondFinite

variable {D : ∀ n, Draw μ (T n)}

def Reading.error (r : Reading D) (n : ℕ) : ℝ := jointError (T n) (r.first n) (r.second n)

def Reading.approximation (r : Reading D) (n : ℕ) : Lp ℝ 2 μ :=
  ((D n).observe (r.first n) (r.second n)).lift
    (density (coarse (T n) (r.first n) (r.second n)))

theorem Reading.dist_sq (r : Reading D) (n : ℕ) :
    dist ((D n).lift (density (T n))) (r.approximation n) ^ 2 = r.error n :=
  (D n).dist_observe_sq _ _

theorem Reading.limit (r : Reading D) (hp : ∀ n a b, 0 ≤ T n a b)
    (h1 : ∀ n, (∑ a, ∑ b, T n a b) = 1) (hC : 0 ≤ C)
    (ht : ∀ᶠ n in atTop, CrossRatioBound (T n) C) :
    ∃ v : Lp ℝ 2 μ, Tendsto r.approximation atTop (𝓝 v) ∧
      v =ᵐ[μ] (fun ω => density r.table (r.x ω) (r.y ω)) := by
  let R n := (D n).observe (r.first n) (r.second n)
  obtain ⟨v, hv, he⟩ := Draw.tendsto_fixed_test R (density r.table)
    (f := fun ω => density r.table (r.x ω) (r.y ω)) (by
      filter_upwards [r.stabilizes] with ω hω
      filter_upwards [hω] with n hn
      exact congrArg₂ (density r.table) hn.1 hn.2)
  have hd := Draw.tendsto_density_dist R
    (fun n => coarse_nonneg _ _ (hp n)) (C := C) (by
      filter_upwards [ht] with n hn
      exact density_abs_le (coarse_nonneg _ _ (hp n))
        ((sum_coarse _ _ _).trans (h1 n)) hC (coarse_odds _ _ hn)) r.converges
  refine ⟨v, ?_, he⟩
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [hd.eventually_lt_const (half_pos hε),
    (Metric.tendsto_nhds.mp hv _ (half_pos hε))] with n h₁ h₂
  exact (dist_triangle _ ((R n).lift (density r.table)) _).trans_lt
    ((add_lt_add h₁ h₂).trans_eq (add_halves ε))

/-- A finite reading for every mean-square tolerance gives a genuine
limit in L². The reading can depend on the tolerance. -/
theorem Draw.exists_density_limit (D : ∀ n, Draw μ (T n)) (hp : ∀ n a b, 0 ≤ T n a b)
    (h1 : ∀ n, (∑ a, ∑ b, T n a b) = 1) (hC : 0 ≤ C)
    (ht : ∀ᶠ n in atTop, CrossRatioBound (T n) C)
    (hr : ∀ δ : ℝ, 0 < δ → ∃ r : Reading D, ∀ᶠ n in atTop, r.error n ≤ δ) :
    ∃ v : Lp ℝ 2 μ, Tendsto (fun n => (D n).lift (density (T n))) atTop (𝓝 v) := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨r, he⟩ := hr ((ε / 5) ^ 2) (by positivity)
  obtain ⟨v, hv, _⟩ := r.limit hp h1 hC ht
  have hn : ∀ᶠ n in atTop, dist ((D n).lift (density (T n))) v < ε / 2 := by
    filter_upwards [he, Metric.tendsto_nhds.mp hv (ε / 5) (by positivity)] with n h₁ h₂
    rw [← r.dist_sq] at h₁
    exact (dist_triangle _ (r.approximation n) _).trans_lt
      ((add_lt_add_of_le_of_lt (le_of_sq_le_sq h₁ (by positivity)) h₂).trans (by linarith))
  obtain ⟨N, hN⟩ := eventually_atTop.1 hn
  refine ⟨N, fun m hm n hn => ?_⟩
  rw [← add_halves ε]
  exact (dist_triangle_right _ _ v).trans_lt (add_lt_add (hN m hm) (hN n hn))

end UniqueCFT.Entropy.Transfer
end
