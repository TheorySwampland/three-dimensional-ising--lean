module

public import StressTensor.IsingIII.RadialSpin.Odd.Rank.Record.Constant
import StressTensor.IsingIII.RadialSpin.Odd.Functional.Combination

/-! A common exterior record of the rotation charge. The linear
coordinate weight lowers the degree by one more than the constant test. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Odd.Rank

open UniqueCFT.Radial
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ d s : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hcf : IsConformalField μ Δ) {J : Odd.Field μ} {χ ψ : RealTest}
    {G : Ambient μ} {u : Space μ}

theorem rotation_cutoff (hJ : Conserved hμ hcf.1 d J) (hu : Mode hcf.1 Δ u)
    (hχ : Cutoff χ) (hψ : Cutoff ψ) (hs : 0 < s) (hb : s ≤ 1/1024)
    (hG : G ∈ localSpace μ (outside 1)) (i j : Fin 3) :
    Odd.rotation hμ hcf.1 d J s χ (insertAt hμ hcf.1 Δ u 0 s) G i j =
      Odd.rotation hμ hcf.1 d J s ψ (insertAt hμ hcf.1 Δ u 0 s) G i j := by
  have hl := cutoff_separation hμ hcf hχ hψ hs hb hG u
  rw [← sub_eq_zero, ← rotation_sub hμ hcf.1 hJ.mode s hχ.compact hψ.compact]
  exact rotation_zero hμ hcf hJ hs (hχ.compact.sub hψ.compact)
    (insert_bounded hμ hcf.1 hu 0 s) (fun x hx => (hl x hx).1) (fun x hx => (hl x hx).2) i j

/-- One vector of degree d + Δ - 3 records all allowed cutoffs and radii. -/
theorem rotation_record (hJ : Conserved hμ hcf.1 d J) (hu : Mode hcf.1 Δ u) (i j : Fin 3) :
    ∃ x : Space μ, (∀ {χ : RealTest}, Cutoff χ → ∀ {s : ℝ}, 0 < s → s ≤ 1/1024 →
      Records x (fun G => Odd.rotation hμ hcf.1 d J s χ
        (insertAt hμ hcf.1 Δ u 0 s) G i j)) ∧ Mode hcf.1 (d+Δ-3) x := by
  obtain ⟨ψ, hψ⟩ := exists_cutoff
  have hr : (0 : ℝ) < 1/1024 := by norm_num
  have hF := insert_small hμ hcf.1 Δ u hr (b := 1) (by norm_num)
  let A := rotationMap hμ hcf.1 hJ.mode (1/1024) hψ.compact i j
    (insertAt hμ hcf.1 Δ u 0 (1/1024))
  obtain ⟨x, hx⟩ := records_of_local hμ hcf A
    (rotation_inside_right hμ hcf.1 hJ.mode hr le_rfl hψ i j hF)
  refine ⟨x, ?_, hx.mode hμ hcf (fun _ hG => ?_)⟩
  · intro χ hχ s hs hb G hG
    exact (hx G hG).trans ((rotation_center_pair hμ hcf hJ.mode hχ hu hs hb le_rfl hG i j).trans
      (rotation_cutoff hμ hcf hJ hu hχ hψ hr le_rfl hG i j)).symm
  exact rotation_contraction hμ hcf hJ hψ hu hr le_rfl (Real.exp_pos _)
    (Real.exp_le_one_iff.mpr (by norm_num)) hG i j

end StressTensor.IsingIII.RadialSpin.Odd.Rank
end
