module

public import StressTensor.IsingIII.RadialSpin.Pseudo.Average
public import StressTensor.IsingIII.RadialSpin.Pseudo.Cut
public import StressTensor.IsingIII.RadialSpin.Pseudo.Spectrum
import StressTensor.Shear.Main

/-! The lowest surviving component of a positive state is positive.
A component below energy three would therefore produce a nonzero ordinary
shear below three. Interior detection extends the exclusion to signed
states, and the third projection preserves the unaveraged cone. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Pseudo

open Filter UniqueCFT.Radial UniqueCFT.Transfer
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped RealInnerProductSpace Topology

variable {ν : CriticalState} {p : NormalizationTest} {a b : ℕ → ℝ} {μ : FieldLaw}
    {Δ d : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ) (hcf : IsConformalField μ Δ)
    {r : Realization ν p b μ} {x y : Space μ}

include hμ in
private theorem positive_limit (hp : Cone.Positive r Δ x.val)
    (ht : Tendsto (fun t : ℝ => Real.exp (d*t) • S hcf.1 t x) atTop (𝓝 y)) :
    Cone.Positive r Δ y.val := by
  refine (positive_closed r Δ).mem_of_tendsto ht ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t h
  have hi := (hp.inward hcf.1 h).project hμ hcf (inward hcf.1 h x.property.1)
  exact hi.smul (Real.exp_pos (d*t)).le

private theorem positive_lower (hx : Wide hμ x) (hp : Cone.Positive r Δ x.val)
    (d : ℝ) (hd : d < 3) : component hcf.1 d x = 0 := by
  by_contra hn
  obtain ⟨e, he, he', ht⟩ := leading_below hμ hcf (x := x) ⟨d, hd, hn⟩
  obtain ⟨y, hy, hm, hn'⟩ := sector_mode hμ (hx.at_level hcf e)
    (component_mode hμ hcf e x) (positive_limit hμ hcf hp ht) he'
  exact hn' (Shear.exclusion hμ hcf e he y hy hm)

/-- Projection onto energy three without averaging the third mirror
or the interchange of the two odd coordinates. -/
theorem projects (r : Realization ν p b μ) : Projects hμ hcf r := by
  intro x hx hp
  exact ⟨hx.third hcf, positive_limit hμ hcf hp
    (scaled_limit hμ hcf (positive_lower hμ hcf hx hp))⟩

/-- The full two-mirror character has no modes below energy three. -/
theorem exclusion (hx : Wide hμ x) (hm : Mode hcf.1 d x) (hd : d < 3) : x = 0 := by
  by_contra hn
  obtain ⟨_, _, ⟨r⟩⟩ := exists_realization hμ
  obtain ⟨y, hy, hp, he⟩ := interior_point hμ r hcf hx hn
  apply he
  rw [← component_self hcf.1 hm, component_inner, positive_lower hμ hcf hy hp d hd,
    inner_zero_right]

theorem Wide.limit {hμ : IsSubsequentialScalingLimit ν p a μ} (hx : Wide hμ x)
    (hcf : IsConformalField μ Δ) :
    Tendsto (fun t : ℝ => Real.exp (3*t) • S hcf.1 t x) atTop (𝓝 (component hcf.1 3 x)) :=
  scaled_limit hμ hcf fun d hd =>
    exclusion hμ hcf (hx.at_level hcf d) (component_mode hμ hcf d x) hd

end StressTensor.IsingIII.RadialSpin.Pseudo
end
