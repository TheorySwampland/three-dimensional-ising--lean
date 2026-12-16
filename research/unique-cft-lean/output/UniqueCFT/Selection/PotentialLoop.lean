module

public import UniqueCFT.Selection.PotentialEquality
public import UniqueCFT.Selection.PotentialTransport
public import UniqueCFT.Geometry.LoopEndpoint
import Mathlib.Tactic.Linarith

/-! The loop comparison uses a fixed physical aperture before the late-time
index grows. Each endpoint has its own two repair readings and transfer.
Only the difference of the two transfers needs a limit. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection

open Filter UniqueCFT.Geometry
open scoped Topology

variable {X : Type*} [MetricSpace X] {Y : ℝ → X}
  {M : ℕ → ℝ → ℝ} {T L : ℕ → ℕ} {D R : ℕ → ℝ}
  {k : ℕ → ℕ} {t : ℕ → ℝ}

/-- The moving-table value ignores the auxiliary fixed-scale index. -/
def endpointSample (M : ℕ → ℝ → ℝ) (k : ℕ → ℕ) (t : ℕ → ℝ) (ij : ℕ × ℕ) : ℝ :=
  M (k ij.2) (t ij.2)

/-- A dominated replacement of the physical test by a fixed-scale table
suffices to identify the moving-table value. The remainder may depend on
both indices and needs only an iterated limit. -/
theorem ApertureControl.test_error (h : ApertureControl M T L D R)
    (hk : Tendsto k atTop atTop) (ht : QuietSequence M T L k t)
    {P r : ℕ × ℕ → ℝ} {C : ℝ} (hr : Tendsto r iteratedTail (𝓝 0))
    (hcomp : ∀ᶠ ij in iteratedTail, |P ij - endpointSample M k t ij| ≤
      C * |M ij.1 (t ij.2) - endpointSample M k t ij| + r ij) :
    Tendsto (fun ij => P ij - endpointSample M k t ij) iteratedTail (𝓝 0) := by
  have hlim := ((h.iterated_error hk ht).const_mul C).add hr
  rw [mul_zero, add_zero] at hlim
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (by simpa only [Real.norm_eq_abs, endpointSample] using hcomp) hlim

/-- A fixed-scale test can be compared along two endpoint sequences. -/
theorem EndpointDifference.of_fixed_scales (h : ApertureControl M T L D R)
    (hd : ∀ (k : ℕ → ℕ) (t u : ℕ → ℝ) (x : X), StrictMono k →
      QuietSequence M T L k t → QuietSequence M T L k u →
      Tendsto (Y ∘ t) atTop (𝓝 x) → Tendsto (Y ∘ u) atTop (𝓝 x) →
      Tendsto (fun ij => M ij.1 (t ij.2) - M ij.1 (u ij.2)) iteratedTail (𝓝 0)) :
    EndpointDifference Y M T L := by
  intro k t u x hk ht hu hx hy
  have h₁ := h.iterated_error hk.tendsto_atTop ht
  have h₂ := h.iterated_error hk.tendsto_atTop hu
  have h₃ := hd k t u x hk ht hu hx hy
  apply tendsto_snd_iterated.mp
  apply h₃.congr_dist
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ ?_
    (g := fun ij => |M ij.1 (t ij.2) - M (k ij.2) (t ij.2)| +
      |M ij.1 (u ij.2) - M (k ij.2) (u ij.2)|)
  · apply Eventually.of_forall
    intro ij
    rw [Real.dist_eq, show M ij.1 (t ij.2) - M ij.1 (u ij.2) -
      (M (k ij.2) (t ij.2) - M (k ij.2) (u ij.2)) =
      (M ij.1 (t ij.2) - M (k ij.2) (t ij.2)) -
      (M ij.1 (u ij.2) - M (k ij.2) (u ij.2)) by ring]
    exact abs_sub _ _
  · simpa only [add_zero] using h₁.add h₂

/-- Absolute endpoint identification from a fixed-scale limit. -/
theorem EndpointValue.of_fixed_scales (h : ApertureControl M T L D R) {c : X → ℝ}
    (hv : ∀ (k : ℕ → ℕ) (t : ℕ → ℝ) (x : X), StrictMono k →
      QuietSequence M T L k t → Tendsto (Y ∘ t) atTop (𝓝 x) →
      Tendsto (fun ij => M ij.1 (t ij.2)) iteratedTail (𝓝 (c x))) :
    EndpointValue Y M T L c := by
  intro k t x hk ht hx
  apply tendsto_snd_iterated.mp
  apply (hv k t x hk ht hx).congr_dist
  simpa only [Real.dist_eq] using h.iterated_error hk.tendsto_atTop ht

/-- Agreement of the transferred loop expressions for two quiet sequences.
The two traces can be independently constructed. -/
def LoopComparison (Y : ℝ → X) (M : ℕ → ℝ → ℝ) (T L : ℕ → ℕ) : Prop :=
  ∀ (k : ℕ → ℕ) (t u : ℕ → ℝ) (x : X), StrictMono k →
    QuietSequence M T L k t → QuietSequence M T L k u →
    Tendsto (Y ∘ t) atTop (𝓝 x) → Tendsto (Y ∘ u) atTop (𝓝 x) →
    ∃ (p : LoopTrace iteratedTail (endpointSample M k t))
      (q : LoopTrace iteratedTail (endpointSample M k u)),
      Tendsto (fun ij => p.observable ij - q.observable ij) iteratedTail (𝓝 0)

/-- The two independent loop repairs eliminate the unknown absolute pressures. -/
theorem LoopComparison.difference (h : LoopComparison Y M T L) : EndpointDifference Y M T L := by
  intro k t u x hk ht hu hx hy
  obtain ⟨p, q, hpq⟩ := h k t u x hk ht hu hx hy
  exact tendsto_snd_iterated.mp (p.difference q hpq)

/-- Endpoint comparison, even without any absolute endpoint values,
suffices for convergence to one equality state. -/
theorem PotentialControl.tendsto_of_loops {e : ℕ → ℝ} (h : PotentialControl M T L e)
    (hc : CompactTail Y) (hb : ∀ᶠ k in atTop, CofinalBound (sample (M k)))
    (hs : StableOn Y (equalitySet Y M T))
    (hl : LocalRigidity Y (equalitySet Y M T))
    (hloop : LoopComparison Y M T L) :
    ∃ x ∈ equalitySet Y M T, Tendsto Y atTop (𝓝 x) :=
  h.tendsto_of_differences hc hb hs hl hloop.difference

end UniqueCFT.Selection
end
