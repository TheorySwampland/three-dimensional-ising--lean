module

public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Probability.Definition
public import StressTensor.IsingIII.Strain.Geometry
import StressTensor.IsingIII.Strain.Integral
import StressTensor.Lower.Magnetic
import StressTensor.Charge.Response

/-! A fixed pair of nonnegative unit-mass magnetic tests detects every
nonzero compact displacement. Its sign and normalized lower bound work
for arbitrarily many distinct centers at one common small separation. -/

@[expose] public section
namespace StressTensor.IsingIII.Strain

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open Shear.Fusion (transport)
open scoped Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ s : ℝ} {v : Fin 3 → RealTest} {p : Point 2}

namespace Region

variable (B : Region Δ v)

/-- Positivity of the magnetic moment and the signed response comparison
hold throughout the same ball of centers. -/
theorem window_response (h : IsMagneticCFTLimit ν z μ R Δ)
    (hp : dist p B.p < B.δ / 2) (hs : 0 < s) (hs' : s < B.δ / 2) :
    let f := transport p hs (window B.ρ B.e)
    let g := transport p hs (window B.ρ (-B.e))
    0 < mixedMoment μ ![f,g] ∧
      B.c * mixedMoment μ ![f,g] ≤ B.d * Probability.response μ Δ v f g := by
  have hf := transport_window_unit p hs B.width B.e
  have hg := transport_window_unit p hs B.width (-B.e)
  have hc := Charge.compact_pair hf.hasCompactSupport hg.hasCompactSupport
  have hd := transport_disjoint p hs (windows_disjoint B.width B.narrow B.unit)
  have hn {f : RealTest} (hm : (∫ x, f x) = 1) : ∃ x, f x ≠ 0 := by
    by_contra! hz
    simp only [hz, integral_zero, zero_ne_one] at hm
  exact ⟨moment_pos h hc hf.nonneg hg.nonneg hd (hn hf.mass) (hn hg.mass),
    response_lower h hc hf.nonneg hg.nonneg hd (fun _ hx _ hy => B.on_windows hp hs hs' hx hy)⟩

/-- Division by the actual magnetic moment leaves a uniform positive
bound for the signed response and hence for its absolute value. -/
theorem normalized_response (h : IsMagneticCFTLimit ν z μ R Δ)
    (hp : dist p B.p < B.δ / 2) (hs : 0 < s) (hs' : s < B.δ / 2) :
    let f := transport p hs (window B.ρ B.e)
    let g := transport p hs (window B.ρ (-B.e))
    let q := Probability.response μ Δ v f g / mixedMoment μ ![f,g]
    B.c ≤ B.d * q ∧ B.c ≤ |q| := by
  obtain ⟨hm,hr⟩ := B.window_response h hp hs hs'
  have ht := (le_div_iff₀ hm).mpr hr
  rw [mul_div_assoc] at ht
  refine ⟨ht, ht.trans ?_⟩
  rcases B.sign with hsign | hsign
  · rw [hsign, one_mul]
    exact le_abs_self _
  · rw [hsign, neg_one_mul]
    exact neg_le_abs _

end Region

/-- The profile, sign and constant are chosen before the number of
centers. For any fixed finite array the common spacing may then shrink. -/
theorem exists_windows (h : IsMagneticCFTLimit ν z μ R Δ) (hv : IsCompactFamily v)
    (hn : v ≠ 0) :
    ∃ (f g : RealTest) (d c : ℝ), 0 < c ∧ (d = 1 ∨ d = -1) ∧ IsCompactFamily ![f,g] ∧
      (∀ x, 0 ≤ f x) ∧ (∀ x, 0 ≤ g x) ∧ (∫ x, f x) = 1 ∧ (∫ x, g x) = 1 ∧
      0 < mixedMoment μ ![f,g] ∧ ∀ m : ℕ, ∃ x : Fin m → Point 2, Function.Injective x ∧
        ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ hs : 0 < s, ∀ i : Fin m,
          c * mixedMoment μ ![transport (x i) hs f, transport (x i) hs g] ≤
            d * Probability.response μ Δ v (transport (x i) hs f) (transport (x i) hs g) := by
  obtain ⟨B⟩ := exists_region (Lower.Magnetic.of_witness h).positive hv hn
  have hf := window_unit B.width B.e
  have hg := window_unit B.width (-B.e)
  have hc := Charge.compact_pair hf.hasCompactSupport hg.hasCompactSupport
  have hm := moment_pos h hc hf.nonneg hg.nonneg (windows_disjoint B.width B.narrow B.unit)
    (window_nonzero B.width B.e) (window_nonzero B.width (-B.e))
  refine ⟨_,_,B.d,B.c,B.positive,B.sign,hc,hf.nonneg,hg.nonneg,hf.mass,hg.mass,hm,?_⟩
  intro m
  obtain ⟨x,hx,hp⟩ := B.centers m
  refine ⟨x,hx,?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (half_pos B.open_radius))]
    with s hs' hs i
  exact (B.window_response h (hp i) hs hs').2

end StressTensor.IsingIII.Strain
