module

public import UniqueCFT.Selection.Loop.Replacement
public import UniqueCFT.Selection.Loop.Comparison

/-! A polynomial budget in the table index suffices for each unweighted
local pressure comparison. The applicability threshold may depend on
the fixed aperture. No uniformity of that threshold is required. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection

open Filter MeasureTheory Real UniqueCFT.Geometry Entropy Entropy.Sweep
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω]

theorem AngularProfile.scale_polynomial (P : AngularProfile) (d : ℕ) (C : ℝ) :
    Tendsto (fun i => P.scale i * (C * (1 + (i : ℝ)^d))) atTop (𝓝 0) := by
  have hq := (exp_pos (-P.v)).le
  have hl := exp_lt_one_iff.mpr (neg_lt_zero.mpr P.speed)
  have h := ((tendsto_pow_atTop_nhds_zero_of_lt_one hq hl).add
    (tendsto_pow_const_mul_const_pow_of_lt_one d hq hl)).const_mul (P.η * C)
  rw [zero_add,mul_zero] at h
  apply h.congr
  intro i
  rw [scale, aperture, ← exp_natCast_mul, mul_neg]
  ring

/-- The scalar charge is already multiplied by the small angular
weight. The comparison function G has no such multiplier. -/
def PolynomialBudget (P : AngularProfile) (μ : ℕ × ℕ → Measure Ω) (c : ℕ × ℕ → Ω → ℝ) : Prop :=
  ∃ (d : ℕ) (C : ℝ) (G : ℕ × ℕ → Ω → ℝ), ∀ᶠ ij in iteratedTail,
    Integrable (G ij) (μ ij) ∧
    (∫ z, |G ij z| ∂μ ij) ≤ C * (1 + (ij.1 : ℝ)^d) ∧
    ∀ᵐ z ∂μ ij, c ij z ≤ P.scale ij.1 * |G ij z|

variable {P : AngularProfile} {μ : ℕ × ℕ → Measure Ω} {c : ℕ × ℕ → Ω → ℝ}

theorem PolynomialBudget.small (h : PolynomialBudget P μ c) :
    VanishingMajorant iteratedTail μ c := by
  obtain ⟨d,C,G,hh⟩ := h
  refine ⟨fun ij z => P.scale ij.1 * |G ij z|, ⟨hh.mono fun _ hi => hi.1.abs.const_mul _, ?_⟩,
    hh.mono fun _ hi => hi.2.2⟩
  have ht : Tendsto (Prod.fst : ℕ × ℕ → ℕ) iteratedTail atTop :=
    tendsto_fst.mono_left curry_le_prod
  unfold TestedError
  simp only [integral_const_mul]
  apply squeeze_zero' _ _ ((P.scale_polynomial d C).comp ht)
  · exact Eventually.of_forall fun ij => mul_nonneg (P.admissible ij.1).1.le
      (integral_nonneg fun _ => abs_nonneg _)
  exact hh.mono fun ij hi => mul_le_mul_of_nonneg_left hi.2.1 (P.admissible ij.1).1.le

namespace AngularProbe

variable {Q : AngularProbe P Ω} {S : Finset Site → ℝ} {M : ℝ}
    {h : LoopData P S M} {t : ℕ → ℝ}

/-- Reduction to the two angular sweep comparisons, the work budget,
and three bounds on actual changes of conditioning region. -/
theorem local_of_budget (hd : ExteriorDecay S)
    (hp : SineControl iteratedTail (Q.law t) (fun ij z => (Q.baseline h t ij z).pos))
    (hn : SineControl iteratedTail (Q.law t) (fun ij z => (Q.baseline h t ij z).neg))
    (hx : SineControl iteratedTail (Q.law t) (fun ij z => (Q.baseline h t ij z).exit))
    (hu : PolynomialBudget P (Q.law t) (Q.upperPrice S t))
    {K : ℝ} (hk : 1 ≤ K)
    (hr : ∀ k ∈ ({K, 2*K} : Set ℝ), ∀ a : RepairAperture P,
      a.angle =ᶠ[atTop] (fun i => k * P.scale i) →
      PolynomialBudget P (Q.law t) (Q.repairPrice h a t)) :
    Q.LocalLimit h t :=
  LocalLimit.of_multiplier (contact_limit hd hp hn hx hu.small) hk
    (fun a he => repair_limit hd (hr K (by simp) a he).small)
    (fun a he => repair_limit hd (hr (2*K) (by simp) a he).small)

end AngularProbe
end UniqueCFT.Selection
end
