module

public import StressTensor.Color.Iteration
public import StressTensor.Shear.Matrix.Representation
import Mathlib.Tactic.Ring

/-! Magnetic tests between spherical states. The formula is over the
full configuration volume and holds for arbitrary signed compact tests
with disjoint closed supports. -/

@[expose] public section
noncomputable section
namespace StressTensor.Color

open MeasureTheory Filter QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Radial StressTensor.Cone StressTensor.Shear
open StressTensor.Shear.Element (point outer)
open Real (exp exp_pos)
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ r R t : ℝ} {n : ℕ} {f : Fin n → RealTest}
    (hμ : IsSubsequentialScalingLimit ν p a μ) (hcf : IsConformalField μ Δ)
    {x y u : Space μ}

/-- A finite family of separated tests between spheres of radii r and R. -/
theorem separated_integral (hx : Mode hcf.1 3 x) (hy : Mode hcf.1 3 y)
    (hu : Mode hcf.1 Δ u) (hb : Reads (point hμ hcf.1 u))
    (hr : 0 < r) (hR : 0 < R) (hrR : r ≤ R)
    (hc : ∀ i, HasCompactSupport ⇑(f i))
    (hΩ : ∀ i, tsupport ⇑(f i) ⊆ outside r ∩ inside R)
    (hd : ∀ i j, i ≠ j → Disjoint (tsupport ⇑(f i)) (tsupport ⇑(f j))) :
    Integrable (fun z : Config 2 n => (∏ i, f i (z i)) *
      Element.matrix hμ hcf.1 x y u (List.ofFn z)) volume ∧
    (∫ ω, profile hcf.1 x r ω * ((∏ i, ω (f i)) * outer hcf.1 y R ω) ∂μ.toMeasure) =
      ∫ z : Config 2 n, (∏ i, f i (z i)) * Element.matrix hμ hcf.1 x y u (List.ofFn z) := by
  have hpos : ∀ᶠ ρ in 𝓝[>] (0:ℝ), 0 < ρ := self_mem_nhdsWithin
  obtain ⟨ρ, hρ, hs, hh⟩ := (hpos.and
    ((spaced_small hc hd).and (annular_small hc hΩ))).exists
  let W := fun ω => profile hcf.1 x r ω * outer hcf.1 y R ω
  have hw : BoundedReading μ W :=
    (bounded_reading (Element.profile_bounded hμ hcf.1 hx r)).mul
      (bounded_reading (Element.outer_bounded hμ hcf.1 hy R))
  have hl : ExteriorAt μ W f ρ := by
    intro i z hz
    have hi := localSpace_mono μ (inner_far (hh i z hz).1) (profile_inside hcf.1 x hr)
    have ho := localSpace_mono μ (outer_far (hh i z hz).2) (Element.outer_outside hcf.1 y hR)
    exact (mem_lpMeas_iff_aestronglyMeasurable.mp hi).mul
      (mem_lpMeas_iff_aestronglyMeasurable.mp ho)
  have hfun : (fun z : Config 2 n => (∏ i, f i (z i)) *
      Element.matrix hμ hcf.1 x y u (List.ofFn z)) =
      (fun z : Config 2 n => (∏ i, f i (z i)) *
        ∫ ω, W ω * ∏ i, point hμ hcf.1 u (z i) ρ ω ∂μ.toMeasure) := by
    funext z
    by_cases h : (∏ i, f i (z i)) = 0
    · rw [h, zero_mul, zero_mul]
    have hz (i) : z i ∈ tsupport ⇑(f i) :=
      subset_tsupport _ (Finset.prod_ne_zero_iff.mp h i (Finset.mem_univ i))
    rw [Element.representation hμ hcf hx hy hu z r R ρ hr hR hρ hrR
      (fun i => (hh i _ (hz i)).1) (fun i => (hh i _ (hz i)).2)
      (fun i j hij => hs i j hij _ (hz i) _ (hz j))]
    apply congrArg (_ * ·)
    apply integral_congr_ae
    filter_upwards with ω
    simp only [W, mul_assoc, mul_comm]
  rw [hfun]
  refine ⟨fixed_integrable hμ hcf.1 hu hw ρ hc, ?_⟩
  rw [← fixed_equality hμ hcf.1 hu hb hρ hc hs hw hl]
  apply integral_congr_ae
  filter_upwards with ω
  simp only [W, mul_comm, mul_left_comm]

/-- In the unit outer frame the unnormalized sandwich carries the
factor exp(-3t) from the inner stress state. -/
theorem sandwich_integral (hx : Mode hcf.1 3 x) (hy : Mode hcf.1 3 y)
    (hu : Mode hcf.1 Δ u) (hb : Reads (point hμ hcf.1 u)) (ht : 0 ≤ t)
    (hc : ∀ i, HasCompactSupport ⇑(f i))
    (hΩ : ∀ i, tsupport ⇑(f i) ⊆ outside (exp (-t)) ∩ inside 1)
    (hd : ∀ i j, i ≠ j → Disjoint (tsupport ⇑(f i)) (tsupport ⇑(f j))) :
    Integrable (fun z : Config 2 n => (∏ i, f i (z i)) *
      Element.matrix hμ hcf.1 x y u (List.ofFn z)) volume ∧
    sandwich hcf.1 t x y (fun ω => ∏ i, ω (f i)) =
      exp (-3*t) * ∫ z : Config 2 n, (∏ i, f i (z i)) *
        Element.matrix hμ hcf.1 x y u (List.ofFn z) := by
  obtain ⟨hi, he⟩ := separated_integral hμ hcf hx hy hu hb (exp_pos _) one_pos
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)) hc hΩ hd
  refine ⟨hi, ?_⟩
  have he' : exp (-3*t) = exp (-t)^3 := by
    rw [show -3*t = (3 : ℕ) * (-t) by push_cast; ring, Real.exp_natCast_mul]
  have hy' : outer hcf.1 y 1 = y.val := by simp [outer]
  rw [← he, ← integral_const_mul, sandwich, hy', he']
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_smul ((exp (-t)^3)⁻¹) (move hcf.1 t x.val)] with ω hω
  rw [profile, Real.log_exp, neg_neg, hω, Pi.smul_apply, smul_eq_mul, ← mul_assoc (exp (-t)^3),
    mul_inv_cancel_left₀ (pow_ne_zero 3 (exp_pos _).ne')]

end StressTensor.Color
end
