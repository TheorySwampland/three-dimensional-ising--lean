module

public import StressTensor.IsingIII.TTT.Wick.Spin.EdgeBlock
public import StressTensor.IsingIII.TTT.Wick.Spin.Tangent

/-! Differentiate the given zero-order spinor identity at the arrival
endpoint first. Then the entire transformed row can be differentiated at
departure, including the mixed derivatives. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.TTT.Wick.Spin

open Matrix QFTInfra.Foundation Filter
open scoped Topology

variable {φ : Point 2 → Point 2} {D : Point 2 → Frame} {c : ℝ} {x y : Point 2}

private theorem coordinate_right (h : x ≠ y) (i : Index) :
    Slope (fun t => line x (shift y i t) none none) (line x y none (some i)) := by
  have ht : Slope (fun t => line x (shift y i t) none none)
      (weighted (Pi.single i 1) fun j => line x y none (some j)) :=
    slope_right h (shift_zero y i) (shift_deriv y i) none
  rwa [weighted_single] at ht

private theorem coordinate_left (h : x ≠ y) (i : Index) (b : Port) :
    Slope (fun t => line (shift x i t) y none b) (line x y (some i) b) := by
  have ht : Slope (fun t => line (shift x i t) y none b)
      (weighted (Pi.single i 1) fun j => line x y (some j) b) :=
    slope_left h (shift_zero x i) (shift_deriv x i) b
  rwa [weighted_single] at ht

/-- Differentiate at the arrival point while the departure frame stays fixed. -/
theorem arrival_transform (hxy : x ≠ y) (hφ : φ x ≠ φ y) (hp : PathAt φ D y)
    (he : ∀ᶠ w in 𝓝 y, BaseLaw φ D c x w) (b : Port) :
    line (φ x) (φ y) none b =
      (c : ℂ) • ((D x).U * (line x y * (matrix (D y)).transpose) none b) := by
  cases b with
  | none =>
    rw [edge_right_none, ← Matrix.mul_assoc]
    exact he.self_of_nhds
  | some i =>
    obtain ⟨a, ha, hm, hv, hs⟩ := hp i
    have ht : Tendsto a (𝓝 0) (𝓝 y) := by
      simpa only [ha] using hv.continuousAt.tendsto
    have hline : Slope (fun t => line x (a t) none none)
        (weighted (frameVector (D y) i) fun j => line x y none (some j)) :=
      slope_right hxy ha hv none
    have hprod := slope_smul (c : ℂ) (slope_const_mul (D x).U (slope_mul hline hs))
    rw [ha, add_comm] at hprod
    rw [edge_right_some]
    apply slope_unique (coordinate_right hφ i) hprod
    filter_upwards [hm, ht.eventually he] with t hm' he'
    rw [shift, ← hm', ← Matrix.mul_assoc]
    exact he'

/-- The local law for the undifferentiated propagator determines every block,
including mixed first derivatives at the two distinct endpoints. -/
theorem line_transform (hxy : x ≠ y) (hφ : φ x ≠ φ y)
    (hpath : ∀ᶠ z in 𝓝 x, PathAt φ D z) (hp : PathAt φ D y) (hc : ContinuousAt φ x)
    (he : ∀ᶠ z in 𝓝 x, ∀ᶠ w in 𝓝 y, BaseLaw φ D c z w) :
    line (φ x) (φ y) = (c : ℂ) • pull (D x) (D y) (line x y) := by
  have hright : ∀ᶠ z in 𝓝 x, ∀ b : Port,
      line (φ z) (φ y) none b =
        (c : ℂ) • ((D z).U * (line z y * (matrix (D y)).transpose) none b) := by
    filter_upwards [eventually_ne_nhds hxy, hc.eventually_ne hφ, he] with z hz hz' het
    exact arrival_transform hz hz' hp het
  apply Matrix.ext
  intro k b
  rw [Matrix.smul_apply, pull, Matrix.mul_assoc]
  cases k with
  | none =>
    rw [edge_left_none]
    exact hright.self_of_nhds b
  | some i =>
    obtain ⟨a, ha, hm, hv, hs⟩ := hpath.self_of_nhds i
    have ht : Tendsto a (𝓝 0) (𝓝 x) := by
      simpa only [ha] using hv.continuousAt.tendsto
    have hline := slope_right_blocks (A := fun t => line (a t) y) (L := line x y)
      (v := frameVector (D x) i) (fun j => slope_left hxy ha hv j) (matrix (D y)).transpose b
    have hprod := slope_smul (c : ℂ) (slope_mul hs hline)
    rw [ha] at hprod
    rw [edge_left_some]
    apply slope_unique (coordinate_left hφ i b) hprod
    filter_upwards [hm, ht.eventually hright] with t hm' he'
    rw [shift, ← hm']
    exact he' b

end StressTensor.IsingIII.TTT.Wick.Spin
end
