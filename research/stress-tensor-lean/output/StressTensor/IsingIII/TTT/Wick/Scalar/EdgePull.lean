module

public import StressTensor.IsingIII.TTT.Wick.Scalar.EdgeJet
public import StressTensor.IsingIII.TTT.Wick.Scalar.Linear

/-! Pass the scalar propagator transformation through the arrival jet
and then the departure jet. The two endpoint weights and any constant
edge scale are kept separate. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.TTT.Wick.Scalar

open Matrix Filter QFTInfra.Foundation UniqueCFT
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint.Wick
open scoped Topology ContDiff

variable {x y : Point 2}

private theorem action_smooth (hxy : x ≠ y) (D : Frame) (j : Port) :
    ContDiffAt ℝ ∞ (fun u => act D (atPoint (scalarProp u) y) j) x := by
  simp only [act_sum]
  refine ContDiffAt.sum fun a _ => contDiffAt_const.mul ?_
  exact edge_smooth hxy [] (word a)

private theorem action_commute (hxy : x ≠ y) (D : Frame) (j : Port) :
    atPoint (fun u => act D (atPoint (scalarProp u) y) j) x =
      fun i => act D (line x y i) j := by
  funext i
  simp only [act_sum]
  exact atPoint_sum hxy (entry D j) i

private theorem action_smul (D : Frame) (c : ℝ) (f : Data) :
    act D (c • f) = c • act D f := (action D).map_smul c f

/-- A single endpoint jet transforms by D with scalar weight a. -/
def Carries (T : Point 2 → Point 2) (a : Point 2 → ℝ) (D : Frame) (x : Point 2) : Prop :=
  ∀ f g : Point 2 → ℝ, ContDiffAt ℝ ∞ g x →
    (∀ᶠ z in 𝓝 x, f (T z) = a z * g z) → atPoint f (T x) = a x • act D (atPoint g x)

/-- The constant prefactor k passes unchanged through both endpoint actions. -/
theorem line_map (hxy : x ≠ y) {T : Point 2 → Point 2} {a : Point 2 → ℝ}
    {D E : Frame} (hX : Carries T a D x) (hY : Carries T a E y) (k : ℝ)
    (he : ∀ᶠ u in 𝓝 x, ∀ᶠ v in 𝓝 y, scalarProp (T u) (T v) =
      k * a u * a v * scalarProp u v) :
    line (T x) (T y) = (k * a x * a y) • pull D E (line x y) := by
  funext i j
  have hinner : ∀ᶠ u in 𝓝 x, atPoint (scalarProp (T u)) (T y) j =
      a u * (k * a y * act E (atPoint (scalarProp u) y) j) := by
    filter_upwards [he, eventually_ne_nhds hxy] with u heu hu
    have he' : ∀ᶠ v in 𝓝 y, scalarProp (T u) (T v) = a v * (k * a u * scalarProp u v) := by
      filter_upwards [heu] with v hv
      rw [hv]
      ring
    have hm := hY (scalarProp (T u)) (fun v => k * a u * scalarProp u v)
      (contDiffAt_const.mul (scalarProp_smooth hu)) he'
    rw [hm, atPoint_const_mul, action_smul, Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul]
    ring
  have hout := hX (fun z => atPoint (scalarProp z) (T y) j)
    (fun u => k * a y * act E (atPoint (scalarProp u) y) j)
    (contDiffAt_const.mul (action_smooth hxy E j)) hinner
  change atPoint (fun z => atPoint (scalarProp z) (T y) j) (T x) i =
    (k * a x * a y) * pull D E (line x y) i j
  rw [hout, atPoint_const_mul, action_commute hxy, action_smul, Pi.smul_apply, Pi.smul_apply,
    smul_eq_mul, smul_eq_mul, pull]
  ring

end StressTensor.IsingIII.TTT.Wick.Scalar
end
