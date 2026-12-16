module

public import UniqueCFT.Lattice.Strip.Window.VisibleChain
import Mathlib.Tactic.Linarith

/-! Realizing a conditional likelihood on the limiting field itself.
Clamping outside its almost sure bounds fixes one positive version
on every field configuration without changing convergence in measure. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow

open Entropy Filter MeasureTheory
open scoped Topology
namespace Likelihood

variable {ι Ω Ξ : Type*} [DecidableEq ι] [MeasurableSpace Ω]
    {m : MeasurableSpace Ξ} {μ : Measure Ω} {X : Ω → Ξ}
    {ν : ProbabilityMeasure (ι → Bool)} {σ : ℕ → Ω → (ι → Bool)}
    {S E F : ℕ → Finset ι}

/-- A limiting conditional density with common microscopic and field bounds. -/
structure FieldRatio (ν : ProbabilityMeasure (ι → Bool)) (μ : Measure Ω)
    (m : MeasurableSpace Ξ) (X : Ω → Ξ) (σ : ℕ → Ω → (ι → Bool))
    (S E F : ℕ → Finset ι) where
  C : ℝ
  one : 1 ≤ C
  bound : Bounded ν S F C
  value : Ξ → ℝ
  measurable : Measurable[m] value
  lower : ∀ x, C⁻¹ ≤ value x
  upper : ∀ x, value x ≤ C
  tendsto : TendstoInMeasure μ (fun n ω => ratio ν (S n) (E n) (F n) (σ n ω))
    atTop (value ∘ X)

theorem VisibleRatio.field (h : VisibleRatio ν μ (m.comap X) σ S E F) {C : ℝ}
    (hC : 1 ≤ C) (hb : Bounded ν S F C) : Nonempty (FieldRatio ν μ m X σ S E F) := by
  obtain ⟨g, hg, ht, _⟩ := Visible.factor h
  have hl := limit_bounds ht (hb.mono fun n hn ω => hn (E n) (σ n ω))
  have hc := zero_lt_one.trans_le hC
  have hi : C⁻¹ ≤ C := (inv_le_one_of_one_le₀ hC).trans hC
  let f (z : Ξ) := max C⁻¹ (min C (g z))
  refine ⟨⟨C, hC, hb, f, ?_, fun _ => le_max_left _ _,
    fun _ => max_le hi (min_le_left _ _), ht.congr_right ?_⟩⟩
  · let _ := m
    exact measurable_const.sup (measurable_const.inf hg)
  · filter_upwards [hl] with ω hω
    have ha : C⁻¹ ≤ g (X ω) := (inv_le_iff_one_le_mul₀ hc).mpr
      (by simpa only [Function.comp_apply, mul_comm] using hω.1)
    exact (show f (X ω) = g (X ω) by
      unfold f
      rw [min_eq_right (show g (X ω) ≤ C from hω.2), max_eq_right ha]).symm

namespace FieldRatio

variable (q : FieldRatio ν μ m X σ S E F)

theorem pos (x : Ξ) : 0 < q.value x :=
  (inv_pos.mpr (zero_lt_one.trans_le q.one)).trans_le (q.lower x)

theorem inv_le (x : Ξ) : (q.value x)⁻¹ ≤ q.C :=
  (inv_le_comm₀ (q.pos x) (zero_lt_one.trans_le q.one)).mpr (q.lower x)

def root (x : Ξ) := Real.sqrt ((q.value x)⁻¹)

theorem root_measurable : Measurable[m] q.root := by
  let _ := m
  exact q.measurable.inv.sqrt

theorem root_bound (x : Ξ) : |q.root x| ≤ Real.sqrt q.C := by
  rw [root, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_sqrt (q.inv_le x)

variable [IsFiniteMeasure μ]

theorem inverse_limit (hs : ∀ n, Measurable (σ n)) :
    TendstoInMeasure μ (fun n ω => (ratio ν (S n) (E n) (F n) (σ n ω))⁻¹) atTop
      ((fun x => (q.value x)⁻¹) ∘ X) := by
  exact binary_in_measure (fun u _ => u⁻¹) q.tendsto q.tendsto
    (fun n => ((measurable_ratio ν _ _ _).comp (hs n)).inv.aestronglyMeasurable)
    (.of_forall fun ω _ _ hu _ => hu.inv₀ (q.pos (X ω)).ne')

end FieldRatio
end Likelihood

end UniqueCFT.StripWindow
end
