module

public import StressTensor.IsingIII.EvenCurrent.Kelvin.Pair
import Mathlib.Tactic.Linarith

/-! Special conformal transport on the cutoff annulus. In inverse
coordinates the motion reduces to an ordinary translation. The exterior
reading is transported once for all positions and primary components. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.EvenCurrent

open Filter MeasureTheory UniqueCFT UniqueCFT.Radial UniqueCFT.Coupling QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open StressTensor.IsingIII.RadialSpin.Odd
open scoped Topology RealInnerProductSpace
open StressTensor.IsingIII.RadialSpin

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ d s : ℝ} {φ : TemperedField ≃ᵐ TemperedField}
    (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hcf : IsConformalField μ Δ) (hp : MeasurePreserving φ μ.toMeasure μ.toMeasure)
    (h : Kelvin.Reads μ Δ φ) {u v : Space μ} {G : Ambient μ} {x z : Point 2}

private theorem inverse_geometry (b : Point 2) (hx : x ≠ 0) :
    specialMap b x = Kelvin.inv (Kelvin.inv x - b) ∧
    sqLength (Kelvin.inv x - b) = specialDenom b x * sqLength (Kelvin.inv x) ∧
    0 ≤ specialDenom b x := by
  have he : specialDenom b x = sqLength x * sqLength (Kelvin.inv x - b) := by
    rw [← radius_sq (Kelvin.inv x - b), radius_sub, radius_sq, Factor.distance hx,
      specialDenom, specialDenom, dotProduct_comm b x, mul_comm (sqLength b)]
  have hp := sqLength_pos hx
  have hi : sqLength (Kelvin.inv x) = (sqLength x)⁻¹ := by
    rw [← radius_sq, Kelvin.radius_inv hx, inv_pow, radius_sq]
  refine ⟨?_, ?_, ?_⟩
  · conv_rhs => rw [Kelvin.inv, radius_sq]
    rw [specialMap, he, mul_inv, mul_comm, mul_smul, smul_sub, inv_smul_smul₀ hp.ne',
      show (sqLength x)⁻¹ • x = Kelvin.inv x by rw [Kelvin.inv, radius_sq]]
  · rw [he, hi, mul_comm (sqLength x), mul_assoc, mul_inv_cancel₀ hp.ne', mul_one]
  · rw [he, ← radius_sq (Kelvin.inv x - b)]
    exact mul_nonneg hp.le (sq_nonneg _)

private theorem local_shift {F : Ambient μ} {c : Point 2} (hc : radius c ≤ 1/2)
    (hF : F ∈ localSpace μ (inside (1/2))) :
    shiftLp hμ c F ∈ localSpace μ (inside 1) := by
  refine localSpace_mono μ ?_ (shiftLp_local hμ c hF)
  rintro _ ⟨y, hy, rfl⟩
  change radius y < 1/2 at hy
  change radius (y + c) < 1
  exact (radius_add _ _).trans_lt (by linarith only [hc, hy])

private theorem outer_translate {c : Point 2} {F : Ambient μ}
    (hs : 0 < s) (hb : s ≤ 1/1024) (hu : Primary hμ hcf.1 Δ u)
    (hc : radius c ≤ 1/2) (hz : radius z < 10)
    (hv : Mode hcf.1 d v) (hF : F ∈ localSpace μ (inside (1/2))) :
    outerPair hμ hcf.1 Δ u s⁻¹ (Joint.Probe.packet (μ := μ)
      (insertAt hμ hcf.1 d v (z+c) s) (shiftLp hμ c F)) =
    outerPair hμ hcf.1 Δ u s⁻¹ (Joint.Probe.packet (μ := μ)
      (insertAt hμ hcf.1 d v z s) F) := by
  have hU := insert_bounded hμ hcf.1 hv z s
  have hi : insideAt z s ⊆ inside 16 :=
    (insideAt_contained z s).trans fun _ h₀ => lt_of_lt_of_le h₀
      (show s + radius z ≤ 16 by linarith only [hz, hb])
  have ho : inside (1/2) ⊆ inside 16 := fun _ h₀ => lt_of_lt_of_le h₀ (by norm_num : (1/2:ℝ) ≤ 16)
  have hl := Joint.Probe.packet_local (μ := μ) hU
    (localSpace_mono μ hi (insert_inside hμ hcf.1 d v _ hs)) (localSpace_mono μ ho hF)
  have hR : 16 + radius c ≤ s⁻¹ := by
    have he : 1024 ≤ s⁻¹ := by
      rw [← one_div, le_div_iff₀ hs]
      linarith only [hb]
    linarith only [hc, he]
  have he := Primary.outer_shift hμ hcf hu (by norm_num : (0:ℝ) < 16) hR hl
  have hp : shiftLp hμ c (Joint.Probe.packet (μ := μ) (insertAt hμ hcf.1 d v z s) F) =
      Joint.Probe.packet (μ := μ) (shiftLp hμ c (insertAt hμ hcf.1 d v z s)) (shiftLp hμ c F) :=
    (packet_pull (shift_preserving hμ c) hU F).symm
  have ht : shiftLp hμ c (insertAt hμ hcf.1 d v z s) = insertAt hμ hcf.1 d v (z+c) s := by
    rw [insertAt, insertAt, map_smul, place_apply, place_apply, shiftLp_add, add_comm c]
  rwa [hp, ht] at he

/-- The shifted exterior reading works simultaneously for every primary
on the whole annulus. The ordered pair of reflections makes no choice
of a reflection character for the tensor family. -/
theorem special_read (hs : 0 < s) (hb : s ≤ 1/1024) (hu : Primary hμ hcf.1 Δ u)
    (hG : G ∈ localSpace μ (outside 2)) :
    ∀ᶠ b : Point 2 in 𝓝 0, ∃ H ∈ localSpace μ (outside 1),
      ∀ x : Point 2, 1/8 < radius x → radius x < 1/4 →
      ∀ (d : ℝ) (v : Space μ), Primary hμ hcf.1 d v →
        Odd.bind (insertAt hμ hcf.1 d v (specialMap b x) s)
          (insertAt hμ hcf.1 Δ u 0 s) H =
        specialDenom b x ^ d * Odd.bind (insertAt hμ hcf.1 d
          (reflect hμ x (reflect hμ (Kelvin.inv x - b) v)) x s)
          (insertAt hμ hcf.1 Δ u 0 s) G := by
  obtain ⟨φ, he, hp, h⟩ := Kelvin.sample hμ hcf
  have hφ : Kelvin.Reads μ Δ φ := h
  have hF := pull_inward hμ hp hφ hG
  have hG' : G ∈ localSpace μ (outside 1) :=
    localSpace_mono μ (show outside 2 ⊆ outside 1 from
      fun _ h₀ => lt_of_lt_of_le (by norm_num : (1:ℝ) < 2) (le_of_lt h₀)) hG
  have hr : Continuous (radius : Point 2 → ℝ) := by unfold radius; fun_prop
  filter_upwards [(hr.tendsto 0).eventually_le_const (by norm_num [radius] :
    radius (0 : Point 2) < 1/2)] with b hsmall
  have hn : radius (-b) ≤ 1/2 := by
    rwa [show radius (-b) = radius b by simp [radius]]
  let H := pull hp (shiftLp hμ (-b) (pull hp G))
  have hH : H ∈ localSpace μ (outside 1) := pull_outward hμ hp hφ (local_shift hμ hn hF)
  refine ⟨H, hH, ?_⟩
  intro x hx hx' d v hv
  have hx0 : x ≠ 0 := by rintro rfl; norm_num [radius] at hx
  have hx1 := radius_pos_of_ne x hx0
  have hi : 4 < radius (Kelvin.inv x) := by
    rw [Kelvin.radius_inv hx0, ← one_div, lt_div_iff₀ hx1]
    linarith only [hx']
  have hi' : radius (Kelvin.inv x) < 8 := by
    rw [Kelvin.radius_inv hx0, ← one_div, div_lt_iff₀ hx1]
    linarith only [hx]
  let z := Kelvin.inv x - b
  have hz : 3 < radius z := by
    have ht := radius_triangle (Kelvin.inv x) b 0
    rw [sub_zero, sub_zero] at ht
    unfold z
    linarith only [ht, hi, hsmall]
  have hz' : radius z < 10 := by
    rw [show z = Kelvin.inv x + -b from sub_eq_add_neg _ _]
    exact (radius_add _ _).trans_lt (by linarith only [hi', hn])
  let w := reflect hμ z v
  have hw : Primary hμ hcf.1 d w := hv.reflect_primary hμ z
  have hleft := inverted_read hμ hcf hp hφ he hs hb u hH hz hz' hv
  have hright := inverted_read hμ hcf hp hφ he hs hb u hG'
    (lt_trans (by norm_num : (3:ℝ) < 4) hi) (lt_trans hi' (by norm_num : (8:ℝ) < 10))
    (hw.reflect_primary hμ x)
  have hrefl : reflect hμ (Kelvin.inv x) (reflect hμ x w) = w := by
    rw [Kelvin.inv, reflect_normal_smul hμ x (inv_ne_zero (pow_ne_zero 2 hx1.ne')), reflect_twice]
  rw [Kelvin.inv_inv, hrefl] at hright
  have hback : pull hp H = shiftLp hμ (-b) (pull hp G) := pull_twice hp he _
  have hshift := outer_translate hμ hcf hs hb hu hn
    (lt_trans hi' (by norm_num : (8:ℝ) < 10)) hw.mode hF
  rw [← sub_eq_add_neg] at hshift
  obtain ⟨hmap, hsq, hpos⟩ := inverse_geometry b hx0
  rw [hmap, hleft, hback, hright, hshift, show sqLength z = _ from hsq,
    Real.mul_rpow hpos (sqLength_pos (mt Kelvin.inv_eq_zero.mp hx0)).le, mul_assoc]

end StressTensor.IsingIII.EvenCurrent
end
