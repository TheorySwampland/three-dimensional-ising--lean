module

public import StressTensor.IsingIII.RadialSpin.Odd.Charge.State
public import StressTensor.IsingIII.RadialSpin.Odd.Charge.Contraction
public import StressTensor.IsingIII.RadialSpin.Odd.Charge.Parity
import StressTensor.IsingIII.RadialSpin.Odd.Functional.Combination
import Mathlib.Tactic.Linarith

/-! The constant and rotation charges on a magnetic insertion are
actual sphere vectors. Their energies differ by one. The argument
also works with fixed further current indices. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Odd

open UniqueCFT.Radial
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ d s : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hcf : IsConformalField μ Δ) {J : Field μ} {χ : RealTest} {u : Space μ}

theorem constant_state (hJ : Conserved hμ hcf.1 d J)
    (ho : ∀ i j, spin hμ (J i j) = -J i j) (hu : Mode hcf.1 Δ u) (hn : spin hμ u = -u)
    (hχ : Cutoff χ) (hs : 0 < s) (hb : s ≤ 1/1024) (j : Fin 3) :
    ∃ x : Space μ, Records x (fun G =>
      moment hμ hcf.1 d J s χ (insertAt hμ hcf.1 Δ u 0 s) G (fun _ => 1) j) ∧
      UniqueCFT.Radial.Even hμ x ∧ Mode hcf.1 (d+Δ-2) x := by
  have hF := insert_small hμ hcf.1 Δ u hs (show s ≤ 1 by linarith only [hb])
  let A := momentMap hμ hcf.1 hJ.mode s hχ.compact (continuous_const (y := (1:ℝ))) j
    (insertAt hμ hcf.1 Δ u 0 s)
  obtain ⟨x, hx⟩ := records_of_local hμ hcf A
    (moment_inside_right hμ hcf.1 hJ.mode hs hb hχ (fun _ => 1) j hF)
  refine ⟨x, hx, hx.even hμ (fun G => moment_spin hμ hcf.1 hJ.mode ho hn s s χ G _ j),
    hx.mode hμ hcf (fun _ hG => ?_)⟩
  exact moment_contraction hμ hcf hJ hχ hu hs hb (Real.exp_pos _)
    (Real.exp_le_one_iff.mpr (by norm_num)) hG j

theorem rotation_state (hJ : Conserved hμ hcf.1 d J)
    (ho : ∀ i j, spin hμ (J i j) = -J i j) (hu : Mode hcf.1 Δ u) (hn : spin hμ u = -u)
    (hχ : Cutoff χ) (hs : 0 < s) (hb : s ≤ 1/1024) (i j : Fin 3) :
    ∃ x : Space μ, Records x (fun G =>
      Odd.rotation hμ hcf.1 d J s χ (insertAt hμ hcf.1 Δ u 0 s) G i j) ∧
      UniqueCFT.Radial.Even hμ x ∧ Mode hcf.1 (d+Δ-3) x := by
  have hF := insert_small hμ hcf.1 Δ u hs (show s ≤ 1 by linarith only [hb])
  let A := rotationMap hμ hcf.1 hJ.mode s hχ.compact i j (insertAt hμ hcf.1 Δ u 0 s)
  obtain ⟨x, hx⟩ := records_of_local hμ hcf A
    (rotation_inside_right hμ hcf.1 hJ.mode hs hb hχ i j hF)
  refine ⟨x, hx, hx.even hμ (fun G => rotation_spin hμ hcf.1 hJ.mode ho hn s s χ G i j),
    hx.mode hμ hcf (fun _ hG => ?_)⟩
  exact rotation_contraction hμ hcf hJ hχ hu hs hb (Real.exp_pos _)
    (Real.exp_le_one_iff.mpr (by norm_num)) hG i j

end StressTensor.IsingIII.RadialSpin.Odd
end
