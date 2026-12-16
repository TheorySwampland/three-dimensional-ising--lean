module

public import UniqueCFT.Observation.Entropy.Conditional
public import UniqueCFT.Observation.Entropy.UpperLimit
import Mathlib.Tactic.Ring

/-! Upper-limit form of the finite difference estimate. A single
microscopic cutoff works for both signs and both density weights. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation

open MeasureTheory Filter Topology

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]

/-- The log increment has a common limiting root mean square bound when
the observations are drawn from either endpoint model. -/
structure LimLogSquareBound (l : Filter ι) (Γ : ∀ i, Measure (Ω i))
    (u v : ∀ i, Ω i → ℝ) (E : ℝ) : Prop where
  left : LimL2Bound l (fun i => densityMeasure (Γ i) (u i))
    (fun i x => Real.log (v i x) - Real.log (u i x)) E
  right : LimL2Bound l (fun i => densityMeasure (Γ i) (v i))
    (fun i x => Real.log (v i x) - Real.log (u i x)) E

variable {l : Filter ι} {Γ : ∀ i, Measure (Ω i)} {u v w F : ∀ i, Ω i → ℝ}
variable {E B N L h δ ε : ℝ}

theorem LimLogSquareBound.mono (h : LimLogSquareBound l Γ u v E) (hle : E ≤ B) :
    LimLogSquareBound l Γ u v B :=
  ⟨h.left.mono hle, h.right.mono hle⟩

theorem LimLogSquareBound.eventually (h : LimLogSquareBound l Γ u v E) (hB : E < B) :
    ∀ᶠ i in l, IsDensity (Γ i) (u i) → IsDensity (Γ i) (v i) →
      LogSquareBound (Γ i) (u i) (v i) B := by
  filter_upwards [h.left B hB, h.right B hB] with i hi hj
  exact fun hu hv => .of_l2Bound hu hv hi hj

/-- The finite difference error at fixed mesoscopic parameters can be
made no larger than the limiting quadratic bound plus arbitrary slack. -/
theorem eventually_likelihood_difference_quotient
    (hu : ∀ᶠ i in l, IsDensity (Γ i) (u i))
    (hv : ∀ᶠ i in l, IsDensity (Γ i) (v i))
    (hw : ∀ᶠ i in l, IsDensity (Γ i) (w i))
    (hv' : LimLogSquareBound l Γ u v E) (hw' : LimLogSquareBound l Γ u w E)
    (hm : ∀ᶠ i in l, AEMeasurable (F i) (Γ i)) (hF : ∀ᶠ i in l, ∀ᵐ x ∂Γ i, |F i x| ≤ 1)
    (hh : 0 < h) (hε : 0 < ε) :
    ∀ᶠ i in l,
      |(expectation (Γ i) (v i) (F i) - expectation (Γ i) (w i) (F i)) / (2 * h) -
        logCovariance (Γ i) (u i) (v i) (w i) (F i) / (2 * h)| ≤ 4 * E ^ 2 / h + ε := by
  have hc : Continuous (fun d : ℝ => 4 * d ^ 2 / h) := by fun_prop
  have ht : ∀ᶠ d in 𝓝[>] E, 4 * d ^ 2 / h < 4 * E ^ 2 / h + ε :=
    hc.continuousWithinAt.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))
  obtain ⟨d, hd, he⟩ := (eventually_mem_nhdsWithin.and ht).exists
  filter_upwards [hu, hv, hw, hv'.eventually hd, hw'.eventually hd, hm, hF]
    with i hui hvi hwi hvj hwj hmi hFi
  exact (likelihood_difference_quotient hui hvi hwi (hvj hui hvi) (hwj hui hwi)
    hmi hFi hh).trans he.le

/-- The first observation-table error term, following the layered
log-likelihood bound (6). -/
theorem eventually_likelihood_difference_holder
    (hu : ∀ᶠ i in l, IsDensity (Γ i) (u i))
    (hv : ∀ᶠ i in l, IsDensity (Γ i) (v i))
    (hw : ∀ᶠ i in l, IsDensity (Γ i) (w i))
    (hv' : LimLogSquareBound l Γ u v (B * N ^ 4 * L * h ^ (1 - δ)))
    (hw' : LimLogSquareBound l Γ u w (B * N ^ 4 * L * h ^ (1 - δ)))
    (hm : ∀ᶠ i in l, AEMeasurable (F i) (Γ i)) (hF : ∀ᶠ i in l, ∀ᵐ x ∂Γ i, |F i x| ≤ 1)
    (hh : 0 < h) (hε : 0 < ε) :
    ∀ᶠ i in l,
      |(expectation (Γ i) (v i) (F i) - expectation (Γ i) (w i) (F i)) / (2 * h) -
        logCovariance (Γ i) (u i) (v i) (w i) (F i) / (2 * h)| ≤
        4 * B ^ 2 * N ^ 8 * L ^ 2 * h ^ (1 - 2 * δ) + ε := by
  have he : 4 * (B * N ^ 4 * L * h ^ (1 - δ)) ^ 2 / h =
      4 * B ^ 2 * N ^ 8 * L ^ 2 * h ^ (1 - 2 * δ) := by
    have hp : (h ^ (1 - δ)) ^ 2 / h = h ^ (1 - 2 * δ) := by
      rw [sq, ← Real.rpow_add hh, show 1 - δ + (1 - δ) = 1 - 2 * δ + 1 by ring,
        Real.rpow_add hh, Real.rpow_one, mul_div_cancel_right₀ _ hh.ne']
    rw [← hp]
    ring
  rw [← he]
  exact eventually_likelihood_difference_quotient hu hv hw hv' hw' hm hF hh hε

end UniqueCFT.Observation
end
