module

public import UniqueCFT.Entropy.Loop.ForceParallel
public import UniqueCFT.Entropy.Loop.ForceBalance
public import UniqueCFT.Entropy.Loop.ForceTorque

/-! The zero-straight-length two-wing moment reduces the physical
force to the single-step cost. All infinite-volume first moments are
avoided. The upper comparison only uses the largest opening. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder

open Set MeasureTheory Filter Real
open scoped Topology

/-- The contact-centered torque identity at one fixed opening, in the
finite circular windows. -/
def ContactTorque (S : Finset Site → ℝ) (η : ℝ) : Prop :=
  ∀ n R r, 0 < R → 0 < r →
    (R + r) * windowForce S n R η r η =
      outerMoment S n R r η + outerMoment S n r R η

variable {S : Finset Site → ℝ} {M R r η τ C : ℝ} {θ : ℕ → ℝ}

namespace ContactTorque

theorem finite_bound (h : ContactTorque S η) (ha : Translation S η)
    (hs : Submodular S) (hb : SiteBound S M) (hR : 0 < R) (hr : 0 < r) (n : ℕ) :
    windowForce S n R η r η ≤ 2 * Step.moment S n (R + r) / (R + r) := by
  rw [le_div_iff₀ (add_pos hR hr), mul_comm, h n R r hR hr, two_mul]
  have hw {s t : ℝ} (hu : 0 < s) (hv : 0 < t) :
      outerMoment S n s t η ≤ Step.moment S n (s + t) := by
    have hd := depth_range hu hv ha.positive ha.small
    exact (outerMoment_le hs hb n hu hv η).trans
      (Step.moment_order hs hb n hd.1.le (add_pos hu hv).le hd.2)
  exact add_le_add (hw hR hr) ((hw hr hR).trans_eq (by rw [add_comm r R]))

theorem balance (h : ContactTorque S η) (ha : Translation S η)
    (ht : Step.Torque S θ τ) (hs : Submodular S) (hb : SiteBound S M) :
    Balance S η := by
  apply ha.balance hs hb
  intro R r hR hr
  exact ⟨_, _, (ht.tendsto_moment hs hb (add_pos hR hr)).div_const (R + r),
    h.finite_bound ha hs hb hR hr⟩

theorem cost_bound (h : ContactTorque S η) (ha : Translation S η)
    (ht : Step.Torque S θ τ) (hs : Submodular S) (hb : SiteBound S M)
    (hR : 0 < R) (hr : 0 < r) :
    (R + r) * force S R r η ≤ Step.cost S τ (R + r) := by
  have hu := integral_limit (μ := volume.restrict (Ioi (0 : ℝ)))
    (fun n => integrable_windowLeft hb n R η r η)
    (fun n => windowLeft_nonneg hs hb n R η r η)
    (tendsto_windowLeft hs hb R η r η)
    (Eventually.of_forall (h.finite_bound ha hs hb hR hr))
    ((ht.tendsto_moment hs hb (add_pos hR hr)).div_const _)
  rw [mul_comm]
  exact (le_div_iff₀ (add_pos hR hr)).mp hu.2

theorem control (h : ContactTorque S η) (ha : Translation S η)
    (ht : Step.Torque S θ τ) (hs : Submodular S) (hb : SiteBound S M)
    (hc : 0 ≤ C) (hu : ∀ d, 0 < d → Step.cost S τ d ≤ C * (1 + log (2 + d)) ^ 2) :
    ForceControl (force S) η C := by
  apply (h.balance ha ht hs hb).control hs hb hc
  intro R r hR hr
  rw [add_assoc 2 R r]
  exact (h.cost_bound ha ht hs hb hR hr).trans (hu _ (add_pos hR hr))

end ContactTorque
end UniqueCFT.Entropy.Sweep.Shoulder
end
