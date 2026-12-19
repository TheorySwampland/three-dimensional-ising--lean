module

public import StressTensor.IsingIII.RadialSpin.Odd.Charge.Radius
public import StressTensor.IsingIII.RadialSpin.Odd.Balance.Main
public import StressTensor.IsingIII.RadialSpin.Odd.Transfer.Main
import UniqueCFT.Conformal.Radial.ProductRadius
import Mathlib.Tactic.Linarith

/-! Conservation in the region between two centered cutoffs. In the
difference test the central point is absent from the whole support,
which allows simultaneous contraction by any positive factor at most one. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Odd

open Filter MeasureTheory UniqueCFT.Radial QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ d R s : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hcf : IsConformalField μ Δ) {J : Field μ} {χ : RealTest}
    {G : Ambient μ} {u : Space μ}

theorem Cutoff.between (hχ : Cutoff χ) (hR : 0 < R) (hR' : R ≤ 1)
    {x : Point 2} (hx : x ∈ tsupport ⇑(rescale χ 0 R hχ.compact hR - χ)) :
    R/8 < radius x ∧ radius x < 1/4 := by
  constructor
  · by_contra! hle
    apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) hx
    have he := hχ.rescale_one 0 hR (x := x) (by rwa [sub_zero])
    filter_upwards [he, hχ.one x (by linarith only [hle, hR'])] with z h₁ h₂
    rw [sub_apply, h₁, h₂, sub_self, Pi.zero_apply]
  by_contra! hge
  apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) hx
  have he := hχ.rescale_zero 0 hR (x := x) (by rw [sub_zero]; linarith only [hge, hR'])
  filter_upwards [he, hχ.zero x hge] with z h₁ h₂
  rw [sub_apply, h₁, h₂, sub_self, Pi.zero_apply]

private theorem between_local (hχ : Cutoff χ) (hR : 0 < R) (hR' : R ≤ 1)
    (hs : 0 < s) (hb : s ≤ 1/1024) (hG : G ∈ localSpace μ (outside 1)) (u : Space μ)
    (x : Point 2) (hx : x ∈ tsupport ⇑(rescale χ 0 R hχ.compact hR - χ)) :
    insertAt hμ hcf.1 Δ u 0 (R*s) ∈ localSpace μ (outsideAt x (2*(R*s))) ∧
      G ∈ localSpace μ (outsideAt x (2*(R*s))) := by
  obtain ⟨hl, hh⟩ := hχ.between hR hR' hx
  have ht := mul_le_mul_of_nonneg_left hb hR.le
  constructor
  · refine localSpace_mono μ (separated_ball ?_) (insert_inside hμ hcf.1 Δ u 0 (mul_pos hR hs))
    rw [sub_zero]
    linarith only [hl, ht, hR]
  have hg : outside 1 ⊆ outsideAt x (2*(R*s)) := by
    rw [← outsideAt_zero]
    apply outsideAt_subset
    rw [sub_zero]
    linarith only [hh, ht, hR']
  exact localSpace_mono μ hg hG

/-- The constant test has charge degree d + Δ - 2. -/
theorem moment_contraction (hJ : Conserved hμ hcf.1 d J) (hχ : Cutoff χ)
    (hu : Mode hcf.1 Δ u) (hs : 0 < s) (hb : s ≤ 1/1024)
    (hR : 0 < R) (hR' : R ≤ 1) (hG : G ∈ localSpace μ (outside 1)) (j : Fin 3) :
    moment hμ hcf.1 d J s χ (insertAt hμ hcf.1 Δ u 0 s)
      (unplace hμ hcf.1 0 R G) (fun _ => 1) j =
    R^(d+Δ-2) * moment hμ hcf.1 d J s χ (insertAt hμ hcf.1 Δ u 0 s) G (fun _ => 1) j := by
  have hl := between_local hμ hcf hχ hR hR' hs hb hG u
  have hc := rescale_compact 0 hχ.compact hR
  have ht := mul_pos hR hs
  have hz := moment_zero hμ hcf hJ ht (χ := rescale χ 0 R hχ.compact hR - χ)
    (hc.sub hχ.compact) (insert_bounded hμ hcf.1 hu 0 (R*s))
    (fun x hx => (hl x hx).1) (fun x hx => (hl x hx).2) j
  rw [moment_sub hμ hcf.1 hJ.mode _ hc hχ.compact _ _ continuous_const] at hz
  rw [moment_rescale_one hμ hcf.1 hJ.mode hχ.compact hR hs hs, sub_eq_zero.mp hz,
    moment_center_pair hμ hcf hJ.mode hχ hu ht (mul_le_of_le_one_left hs.le hR') hb hG]

/-- The antisymmetric linear test has charge degree d + Δ - 3. -/
theorem rotation_contraction (hJ : Conserved hμ hcf.1 d J) (hχ : Cutoff χ)
    (hu : Mode hcf.1 Δ u) (hs : 0 < s) (hb : s ≤ 1/1024)
    (hR : 0 < R) (hR' : R ≤ 1) (hG : G ∈ localSpace μ (outside 1)) (i j : Fin 3) :
    Odd.rotation hμ hcf.1 d J s χ (insertAt hμ hcf.1 Δ u 0 s)
      (unplace hμ hcf.1 0 R G) i j =
    R^(d+Δ-3) * Odd.rotation hμ hcf.1 d J s χ (insertAt hμ hcf.1 Δ u 0 s) G i j := by
  have hl := between_local hμ hcf hχ hR hR' hs hb hG u
  have hc := rescale_compact 0 hχ.compact hR
  have ht := mul_pos hR hs
  have hz := rotation_zero hμ hcf hJ ht (χ := rescale χ 0 R hχ.compact hR - χ)
    (hc.sub hχ.compact) (insert_bounded hμ hcf.1 hu 0 (R*s))
    (fun x hx => (hl x hx).1) (fun x hx => (hl x hx).2) i j
  rw [rotation_sub hμ hcf.1 hJ.mode _ hc hχ.compact] at hz
  rw [rotation_rescale_zero hμ hcf.1 hJ.mode hχ.compact hR hs hs, sub_eq_zero.mp hz,
    rotation_center_pair hμ hcf hJ.mode hχ hu ht (mul_le_of_le_one_left hs.le hR') hb hG]

end StressTensor.IsingIII.RadialSpin.Odd
end
