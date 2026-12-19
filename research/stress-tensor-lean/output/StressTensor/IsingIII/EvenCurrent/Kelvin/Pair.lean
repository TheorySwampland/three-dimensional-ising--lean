module

public import StressTensor.IsingIII.RadialSpin.Odd.Bind.Local
public import StressTensor.IsingIII.RadialSpin.Odd.Bind.Action
public import UniqueCFT.Conformal.Radial.FactorMotion
public import UniqueCFT.Conformal.Radial.ProductRadius
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! In the inverse coordinates every small primary insertion on the
annulus can use one fixed radius. The central insertion then acts as
the outer functional at the reciprocal radius. -/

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

include h in
private theorem outer_read (hs : 0 < s) (u : Space μ) (F : Ambient μ) :
    ⟪pull hp (insertAt hμ hcf.1 Δ u 0 s), F⟫ =
      outerPair hμ hcf.1 Δ u s⁻¹ F := by
  rw [insertAt, place_apply, shiftLp_zero, map_smul, pull_move hμ hcf.1 hp h,
    pull_fixed hμ hp h, real_inner_smul_left, outerPair_apply, place_apply, shiftLp_zero,
    Real.inv_rpow hs.le, Real.log_inv]

include h in
private theorem invert_insert (he : φ.symm = φ) (hv : Primary hμ hcf.1 d v)
    (hs : 0 < s) (hx : x ≠ 0) (hb : sqLength x * s ≤ radius x / 2)
    {F : Ambient μ} (hF : F ∈ localSpace μ (outsideAt (Kelvin.inv x) (2*s))) :
    ⟪pull hp (insertAt hμ hcf.1 d v x (sqLength x * s)), F⟫ =
      ⟪((sqLength x)^d)⁻¹ • insertAt hμ hcf.1 d (reflect hμ x v) (Kelvin.inv x) s, F⟫ := by
  have hx' := sqLength_pos hx
  have ht := Primary.invert_at hμ hcf hp h he hv hx (mul_pos hx' hs) hb
    (x := F) (by rwa [inv_mul_cancel_left₀ hx'.ne'])
  rw [inv_mul_cancel_left₀ hx'.ne'] at ht
  rw [insertAt, insertAt, map_smul, real_inner_smul_left, ht, smul_smul, real_inner_smul_left,
    Real.mul_rpow hx'.le hs.le, mul_inv]

include h in
private theorem pull_center_far (hs : 0 < s) (hb : s ≤ 1/1024) (u : Space μ) :
    pull hp (insertAt hμ hcf.1 Δ u 0 s) ∈ localSpace μ (outside 16) := by
  have hu := insert_inside hμ hcf.1 Δ u 0 hs
  rw [insideAt_zero] at hu
  refine (h.local_record hμ hp (U := inside s) (V := outside 16) ?_).local_lp hp hu
  intro y hy hn
  change 16 < radius (Kelvin.inv y)
  change radius y < s at hy
  rw [Kelvin.radius_inv hn, ← one_div, lt_div_iff₀ (radius_pos_of_ne _ hn)]
  linarith only [hy, hb]

include hμ h in
private theorem pull_inside (hG : G ∈ localSpace μ (outside 1)) :
    pull hp G ∈ localSpace μ (inside 1) := by
  refine (h.local_record hμ hp (U := outside 1) (V := inside 1) ?_).local_lp hp hG
  intro y hy hn
  change radius (Kelvin.inv y) < 1
  rw [Kelvin.radius_inv hn]
  exact inv_lt_one_of_one_lt₀ hy

include h in
/-- With the observer outside the unit sphere, inversion places its
reading and the reflected primary inside the same bounded region. -/
theorem inverted_read (he : φ.symm = φ) (hs : 0 < s) (hb : s ≤ 1/1024)
    (u : Space μ) (hG : G ∈ localSpace μ (outside 1))
    (hz : 3 < radius z) (hz' : radius z < 10) (hv : Primary hμ hcf.1 d v) :
    Odd.bind (insertAt hμ hcf.1 d v (Kelvin.inv z) s) (insertAt hμ hcf.1 Δ u 0 s) G =
      sqLength z ^ d * outerPair hμ hcf.1 Δ u s⁻¹
        (Joint.Probe.packet (μ := μ) (insertAt hμ hcf.1 d (reflect hμ z v) z s) (pull hp G)) := by
  have hn : z ≠ 0 := by
    rintro rfl
    norm_num [radius] at hz
  have hpz := radius_pos_of_ne z hn
  have hx : Kelvin.inv z ≠ 0 := mt Kelvin.inv_eq_zero.mp hn
  have hl : 1/10 < radius (Kelvin.inv z) := by
    rw [Kelvin.radius_inv hn, ← one_div]
    exact one_div_lt_one_div_of_lt hpz hz'
  have hu : radius (Kelvin.inv z) < 1/3 := by
    rw [Kelvin.radius_inv hn, ← one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) hz
  have hq := sqLength_pos hx
  have hle : sqLength (Kelvin.inv z) * s ≤ s := by
    apply mul_le_of_le_one_left hs.le
    rw [← radius_sq]
    nlinarith only [hl, hu]
  have hr : sqLength (Kelvin.inv z) * s ≤ radius (Kelvin.inv z) / 2 := by
    linarith only [hl, hb, hle]
  have hF := insert_inside hμ hcf.1 Δ u 0 hs
  have hf : insideAt 0 s ⊆ outsideAt (Kelvin.inv z) s :=
    separated_ball (by rw [sub_zero]; linarith only [hl, hb])
  have hg : outside 1 ⊆ outsideAt (Kelvin.inv z) s := by
    rw [← outsideAt_zero]
    exact outsideAt_subset (by rw [sub_zero]; linarith only [hu, hb])
  have hf' : outside 16 ⊆ outsideAt z (2*s) := by
    rw [← outsideAt_zero]
    exact outsideAt_subset (by rw [sub_zero]; linarith only [hb, hz'])
  have hg' : inside 1 ⊆ outsideAt z (2*s) := by
    rw [← insideAt_zero]
    exact separated_ball (by rw [sub_zero]; linarith only [hb, hz])
  have hV := insert_bounded hμ hcf.1 (hv.reflect_primary hμ z).mode z s
  have heq (F : Ambient μ) (hF' : F ∈ localSpace μ (outsideAt z (2*s))) :=
    invert_insert hμ hcf hp h he hv hs hx hr (F := F) (by rwa [Kelvin.inv_inv])
  have hq' : sqLength (Kelvin.inv z) = (sqLength z)⁻¹ := by
    rw [← radius_sq, Kelvin.radius_inv hn, inv_pow, radius_sq]
  have ht : reflect hμ (Kelvin.inv z) v = reflect hμ z v :=
    reflect_normal_smul hμ z (inv_ne_zero (pow_ne_zero 2 hpz.ne')) _
  simp only [Kelvin.inv_inv, ht, hq', Real.inv_rpow (sqLength_pos hn).le, inv_inv] at heq
  rw [← bind_insert_pair hμ hcf hv.mode (mul_pos hq hs) hle
    (localSpace_mono μ hf hF) (localSpace_mono μ hg hG),
    ← bind_pull hp (insert_bounded hμ hcf.1 hv.mode _ _), hq',
    bind_eq_of_local ((insert_bounded hμ hcf.1 hv.mode _ _).pull hp)
      (hV.smul (sqLength z ^ d)) heq (localSpace_mono μ hf' (pull_center_far hμ hcf hp h hs hb u))
      (localSpace_mono μ hg' (pull_inside hμ hp h hG)),
    bind_smul_left hV, bind_middle_inner hV, outer_read hμ hcf hp h hs]

end StressTensor.IsingIII.EvenCurrent
end
