module

public import UniqueCFT.Selection.PotentialFlux
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Linarith

/-! Read the diagonal derivative from two coordinate differences
anchored at the same point. A countable sequence of steps keeps the
convergence event measurable even for merely measurable families of
absolutely continuous slices. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection

open MeasureTheory Filter Set
open scoped Topology Interval

/-- Along almost every point of an absolutely continuous slice the
stored derivative is the classical derivative. -/
theorem SliceSlope.has_deriv {a b r : ℝ} {f g : ℝ → ℝ}
    (h : SliceSlope f g a b r) (hab : a < b) :
    ∀ᵐ x ∂uniformLabel a b, HasDerivAt f (g x) x := by
  have hd : ∀ᵐ x ∂uniformLabel a b, DifferentiableAt ℝ f x := by
    rw [uniformLabel.ae_iff, ae_restrict_iff' measurableSet_Icc]
    simpa only [uIcc_of_le hab.le] using h.ac.ae_differentiableAt
  filter_upwards [hd, h.derivative] with x hx hx'
  rw [hx']
  exact hx.hasDerivAt

private theorem tendsto_of_lines {ν : Measure ℝ} [SFinite ν]
    {f : ℕ → ℝ × ℝ → ℝ} {g : ℝ × ℝ → ℝ} (hf : ∀ n, Measurable (f n))
    (hg : AEMeasurable g (ν.prod ν))
    (hl : (∀ᵐ x ∂ν, ∀ᵐ y ∂ν, Tendsto (fun n => f n (x, y)) atTop (𝓝 (g (x, y)))) ∨
      (∀ᵐ y ∂ν, ∀ᵐ x ∂ν, Tendsto (fun n => f n (x, y)) atTop (𝓝 (g (x, y))))) :
    ∀ᵐ z ∂ν.prod ν, Tendsto (fun n => f n z) atTop (𝓝 (g z)) := by
  let p (z : ℝ × ℝ) := Tendsto (fun n => f n z) atTop (𝓝 (hg.mk g z))
  have hp : MeasurableSet {z | p z} := measurableSet_tendsto_fun hf hg.measurable_mk
  have hcomm := Measure.ae_ae_comm (μ := ν) (ν := ν) (p := fun x y => p (x, y)) hp
  have heq : ∀ᵐ z ∂ν.prod ν, g z = hg.mk g z := hg.ae_eq_mk
  have hpm : ∀ᵐ z ∂ν.prod ν, p z := by
    apply (Measure.ae_prod_iff_ae_ae hp).mpr
    rcases hl with hx | hy
    · filter_upwards [hx, Measure.ae_ae_of_ae_prod heq] with x hx' heq'
      filter_upwards [hx', heq'] with y hy' heq''
      rw [heq''] at hy'
      exact hy'
    · have heq' := Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae heq)
      apply hcomm.mpr
      filter_upwards [hy, heq'] with y hy' h₁
      filter_upwards [hy', h₁] with x hx' h₂
      change g (x, y) = hg.mk g (x, y) at h₂
      rw [h₂] at hx'
      exact hx'
  filter_upwards [hpm, heq] with z hz he
  rw [he]
  exact hz

variable {A G J : ℝ × ℝ → ℝ} {a b r : ℝ} {h : ℕ → ℝ}

/-- The horizontal forward quotient and vertical backward quotient
converge jointly to the sum of the two partials. -/
theorem SquareSlope.cross_limit (hA : SquareSlope A G J a b r) (hm : Measurable A)
    (hs : Tendsto h atTop (𝓝[>] 0)) :
    ∀ᵐ z ∂labelSquare a b, Tendsto
      (fun n => (h n)⁻¹ * (A (z.1 + h n, z.2) - A (z.1, z.2 - h n)))
      atTop (𝓝 (G z + J z)) := by
  have := uniformLabel.probability hA.width
  let X (n : ℕ) (z : ℝ × ℝ) := (h n)⁻¹ * (A (z.1 + h n, z.2) - A z)
  let Y (n : ℕ) (z : ℝ × ℝ) := (-(h n))⁻¹ * (A (z.1, z.2 + -(h n)) - A z)
  have hx : ∀ᵐ z ∂labelSquare a b, Tendsto (fun n => X n z) atTop (𝓝 (G z)) := by
    refine tendsto_of_lines (f := X) (fun n => by unfold X; fun_prop)
      hA.first.aemeasurable (.inr ?_)
    filter_upwards [hA.horizontal] with y hy
    filter_upwards [hy.has_deriv hA.width] with x hx
    exact hx.tendsto_slope_zero_right.comp hs
  have hneg : Tendsto (fun n => -h n) atTop (𝓝[<] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa only [neg_zero] using (hs.mono_right nhdsWithin_le_nhds).neg
    · filter_upwards [hs.eventually self_mem_nhdsWithin] with n hn
      exact neg_lt_zero.mpr hn
  have hy : ∀ᵐ z ∂labelSquare a b, Tendsto (fun n => Y n z) atTop (𝓝 (J z)) := by
    refine tendsto_of_lines (f := Y) (fun n => by unfold Y; fun_prop)
      hA.second.aemeasurable (.inl ?_)
    filter_upwards [hA.vertical] with x hx'
    filter_upwards [hx'.has_deriv hA.width] with y hy'
    exact hy'.tendsto_slope_zero_left.comp hneg
  filter_upwards [hx, hy] with z hz hz'
  apply (hz.add hz').congr
  intro n
  unfold X Y
  rw [inv_neg, sub_eq_add_neg z.2]
  ring

/-- Both displacements stay in the original square, so their sum can
lose at most twice the slice error. -/
theorem SquareSlope.cross_lower (hA : SquareSlope A G J a b r) {u : ℝ} (hu : 0 < u) :
    ∀ᵐ z ∂labelSquare a b, z ∈ upperSquare a b u →
      -(2 * r) ≤ u⁻¹ * (A (z.1 + u, z.2) - A (z.1, z.2 - u)) := by
  unfold labelSquare
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae hA.horizontal,
    Measure.quasiMeasurePreserving_fst.ae hA.vertical] with z hy hx
  rintro ⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩
  have h₁ := hy.loss hA.width ha (show z.1 + u ≤ b by linarith only [hb])
    (le_add_of_nonneg_right hu.le)
  have h₂ := hx.loss hA.width (show a ≤ z.2 - u by linarith only [hc]) hd
    (sub_le_self _ hu.le)
  apply (le_inv_mul_iff₀ hu).mpr
  linarith only [h₁, h₂]

end UniqueCFT.Selection
end
