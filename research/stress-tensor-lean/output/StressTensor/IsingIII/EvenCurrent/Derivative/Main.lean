module

public import StressTensor.IsingIII.EvenCurrent.Derivative.Coordinate
public import StressTensor.IsingIII.EvenCurrent.Word
public import StressTensor.IsingIII.RadialSpin.Odd.Derivative.Line

/-! One radial insertion at any descendant level. The gap between the
insertion radius and the exterior support allows the center to move in
a neighborhood while the exterior reading stays fixed. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.EvenCurrent

open Filter UniqueCFT.Radial QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open StressTensor.IsingIII.RadialSpin.Odd
open scoped Topology RealInnerProductSpace ContDiff

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}

private theorem exterior_near {x : Point 2} {b s : ℝ} {G : Ambient μ}
    (hs : s < b) (hG : G ∈ localSpace μ (outsideAt x b)) :
    ∀ᶠ z in 𝓝 x, G ∈ localSpace μ (outsideAt z s) := by
  have hc : Continuous (fun z => s + radius (z - x)) := by unfold radius; fun_prop
  have hn : ∀ᶠ z in 𝓝 x, s + radius (z - x) < b :=
    (hc.tendsto x).eventually_lt_const (by simpa [radius_is_norm] using hs)
  exact hn.mono fun _ hz => localSpace_mono μ (outsideAt_subset hz.le) hG

variable {Δ : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ) (hcf : IsConformalField μ Δ)
    {k : ℕ} {K : Config 2 k → ℝ} {y : Config 2 k} {j : Fin k}
    {r b c : ℝ} {G : Ambient μ} {u : Space μ}

/-- The insertion formula persists near the base point at each fixed order.
The leading letter of the word differentiates the reading of its tail. -/
theorem word_read_near (hr : 0 < r) (hb : r < b)
    (hG : G ∈ localSpace μ (outsideAt (y j) b)) (hu : Mode hcf.1 Δ u)
    (hc : ContDiffAt ℝ ∞ K y)
    (he : ∀ᶠ x in 𝓝 (y j), ⟪insertAt hμ hcf.1 Δ u x r, G⟫ = c * K (Function.update y j x))
    (m : ℕ) (v : Rank.Index m) :
    ∀ᶠ x in 𝓝 (y j), ⟪insertAt hμ hcf.1 (Δ + (m : ℝ)) (word hμ hcf.1 Δ u m v) x r, G⟫ =
      c * iteratedFDeriv ℝ m K (Function.update y j x)
        (fun i => Pi.single j (Pi.single (v i) 1)) := by
  induction m with
  | zero =>
    simpa only [word, Nat.cast_zero, add_zero, iteratedFDeriv_zero_apply] using he
  | succ m ih =>
    obtain ⟨s, hrs, hsb⟩ := exists_between hb
    filter_upwards [(ih (Fin.tail v)).eventually_nhds, exterior_near hsb hG,
      coordinate_deriv_near (m := m) j hc c (fun i => axis (v i))] with x hx hGx hKx
    rw [word, Nat.cast_succ, ← add_assoc]
    exact (insert_line_deriv hμ hcf (word_mode hμ hcf hu m (Fin.tail v)) hr hrs hGx
      (axis (v 0))).unique (hKx.congr_of_eventuallyEq hx)

/-- Evaluation of the descendant word at the original insertion center.
Every Fréchet direction changes only the selected magnetic point. -/
theorem word_read (hr : 0 < r) (hb : r < b)
    (hG : G ∈ localSpace μ (outsideAt (y j) b)) (hu : Mode hcf.1 Δ u)
    (hc : ContDiffAt ℝ ∞ K y)
    (he : ∀ᶠ x in 𝓝 (y j), ⟪insertAt hμ hcf.1 Δ u x r, G⟫ = c * K (Function.update y j x))
    (m : ℕ) (v : Rank.Index m) :
    ⟪insertAt hμ hcf.1 (Δ + (m : ℝ)) (word hμ hcf.1 Δ u m v) (y j) r, G⟫ =
      c * iteratedFDeriv ℝ m K y (fun i => Pi.single j (Pi.single (v i) 1)) := by
  simpa only [Function.update_eq_self] using
    (word_read_near hμ hcf hr hb hG hu hc he m v).self_of_nhds

end StressTensor.IsingIII.EvenCurrent
end
