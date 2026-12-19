module

public import StressTensor.IsingIII.RadialSpin.Odd.Charge.Level
public import StressTensor.IsingIII.RadialSpin.Odd.Cutoff.Main
import StressTensor.IsingIII.RadialSpin.Odd.Functional.Combination
import UniqueCFT.Conformal.Radial.ProductRadius
import Mathlib.Tactic.Linarith

/-! A single radial record for the constant charge. The difference of
two cutoffs avoids both the central insertion and every exterior test.
Neither insertion is required to have a prescribed spin parity. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Odd.Rank

open Filter UniqueCFT.Radial QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ d s : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hcf : IsConformalField μ Δ) {J : Odd.Field μ} {χ ψ : RealTest}
    {G : Ambient μ} {u : Space μ}

theorem cutoff_difference (hχ : Cutoff χ) (hψ : Cutoff ψ) {x : Point 2}
    (hx : x ∈ tsupport ⇑(χ - ψ)) : 1/8 < radius x ∧ radius x < 1/4 := by
  constructor
  · by_contra! h
    apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) hx
    filter_upwards [hχ.one x h, hψ.one x h] with y h₁ h₂
    rw [sub_apply, h₁, h₂, sub_self, Pi.zero_apply]
  by_contra! h
  apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) hx
  filter_upwards [hχ.zero x h, hψ.zero x h] with y h₁ h₂
  rw [sub_apply, h₁, h₂, sub_self, Pi.zero_apply]

theorem cutoff_separation (hχ : Cutoff χ) (hψ : Cutoff ψ)
    (hs : 0 < s) (hb : s ≤ 1/1024) (hG : G ∈ localSpace μ (outside 1)) (u : Space μ)
    (x : Point 2) (hx : x ∈ tsupport ⇑(χ - ψ)) :
    insertAt hμ hcf.1 Δ u 0 s ∈ localSpace μ (outsideAt x (2*s)) ∧
      G ∈ localSpace μ (outsideAt x (2*s)) := by
  obtain ⟨hl, hh⟩ := cutoff_difference hχ hψ hx
  constructor
  · refine localSpace_mono μ (separated_ball ?_) (insert_inside hμ hcf.1 Δ u 0 hs)
    rw [sub_zero]
    linarith only [hl, hb]
  have hg : outside 1 ⊆ outsideAt x (2*s) := by
    rw [← outsideAt_zero]
    apply outsideAt_subset
    rw [sub_zero]
    linarith only [hh, hb]
  exact localSpace_mono μ hg hG

theorem constant_cutoff (hJ : Conserved hμ hcf.1 d J) (hu : Mode hcf.1 Δ u)
    (hχ : Cutoff χ) (hψ : Cutoff ψ) (hs : 0 < s) (hb : s ≤ 1/1024)
    (hG : G ∈ localSpace μ (outside 1)) (j : Fin 3) :
    moment hμ hcf.1 d J s χ (insertAt hμ hcf.1 Δ u 0 s) G (fun _ => 1) j =
      moment hμ hcf.1 d J s ψ (insertAt hμ hcf.1 Δ u 0 s) G (fun _ => 1) j := by
  have hl := cutoff_separation hμ hcf hχ hψ hs hb hG u
  rw [← sub_eq_zero, ← moment_sub hμ hcf.1 hJ.mode s hχ.compact hψ.compact _ _ continuous_const]
  exact moment_zero hμ hcf hJ hs (hχ.compact.sub hψ.compact)
    (insert_bounded hμ hcf.1 hu 0 s) (fun x hx => (hl x hx).1) (fun x hx => (hl x hx).2) j

/-- One vector of degree d + Δ - 2 records all allowed cutoffs and radii. -/
theorem constant_record (hJ : Conserved hμ hcf.1 d J) (hu : Mode hcf.1 Δ u) (j : Fin 3) :
    ∃ x : Space μ, (∀ {χ : RealTest}, Cutoff χ → ∀ {s : ℝ}, 0 < s → s ≤ 1/1024 →
      Records x (fun G => moment hμ hcf.1 d J s χ
        (insertAt hμ hcf.1 Δ u 0 s) G (fun _ => 1) j)) ∧ Mode hcf.1 (d+Δ-2) x := by
  obtain ⟨ψ, hψ⟩ := exists_cutoff
  have hr : (0 : ℝ) < 1/1024 := by norm_num
  have hF := insert_small hμ hcf.1 Δ u hr (b := 1) (by norm_num)
  let A := momentMap hμ hcf.1 hJ.mode (1/1024) hψ.compact (continuous_const (y := (1:ℝ))) j
    (insertAt hμ hcf.1 Δ u 0 (1/1024))
  obtain ⟨x, hx⟩ := records_of_local hμ hcf A
    (moment_inside_right hμ hcf.1 hJ.mode hr le_rfl hψ (fun _ => 1) j hF)
  refine ⟨x, ?_, hx.mode hμ hcf (fun _ hG => ?_)⟩
  · intro χ hχ s hs hb G hG
    exact (hx G hG).trans ((moment_center_pair hμ hcf hJ.mode hχ hu hs hb le_rfl hG
      (fun _ => 1) j).trans (constant_cutoff hμ hcf hJ hu hχ hψ hr le_rfl hG j)).symm
  exact moment_contraction hμ hcf hJ hψ hu hr le_rfl (Real.exp_pos _)
    (Real.exp_le_one_iff.mpr (by norm_num)) hG j

end StressTensor.IsingIII.RadialSpin.Odd.Rank
end
