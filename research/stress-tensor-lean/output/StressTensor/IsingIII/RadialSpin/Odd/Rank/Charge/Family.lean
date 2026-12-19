module

public import StressTensor.IsingIII.RadialSpin.Odd.Rank.Charge.Parity
public import StressTensor.IsingIII.RadialSpin.Odd.Rank.Weight
public import StressTensor.IsingIII.RadialSpin.Odd.Rank.Record.Main
import StressTensor.IsingIII.RadialSpin.Odd.Rank.Trace.Main

/-! Assemble the charge vectors of all slices into a single tensor.
The same vectors work for every allowed cutoff and radius. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Odd.Rank

open UniqueCFT.Radial
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ d : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hs : IsScaleCovariant μ Δ) (hcf : IsConformalField μ Δ)
    {n : ℕ} {J : Index (n+2) → Space μ} {u : Space μ}

theorem skew_linearFlux (d : ℝ) (J : Index (n+2) → Space μ) (s : ℝ) (χ : RealTest)
    (u : Space μ) (G : Ambient μ) (v : Index (n+2)) :
    skew (linearFlux hμ hs d J s χ u G) v =
      Odd.rotation hμ hs d (slice J (Fin.tail (Fin.tail v))) s χ
        (insertAt hμ hs Δ u 0 s) G (v 0) (v 1) := by
  have h (i j : Fin 3) (w : Index n) :
      skew (linearFlux hμ hs d J s χ u G) (Fin.cons i (Fin.cons j w)) =
      Odd.rotation hμ hs d (slice J w) s χ (insertAt hμ hs Δ u 0 s) G i j := by
    rw [skew_cons]
    simp only [slice, linearFlux, Fin.tail_cons, Fin.cons_zero, Fin.cons_one, Odd.rotation]
  have he := h (v 0) (Fin.tail v 0) (Fin.tail (Fin.tail v))
  rw [Fin.cons_self_tail, Fin.cons_self_tail] at he
  simpa [Fin.tail] using he

theorem constant_family (hJ : ∀ w, Conserved hμ hcf.1 d (slice J w))
    (hu : Mode hcf.1 Δ u) (hn : spin hμ u = -u) :
    ∃ Q : Index (n+1) → Space μ,
      (∀ {χ : RealTest}, Cutoff χ → ∀ {s : ℝ}, 0 < s → s ≤ 1/1024 → ∀ v,
        Records (Q v) (fun G => constantFlux hμ hcf.1 d J s χ u G v)) ∧
      (∀ v, Mode hcf.1 (d+Δ-2) (Q v)) ∧
      ((∀ v, UniqueCFT.Radial.Even hμ (J v)) → ∀ v, spin hμ (Q v) = -Q v) ∧
      ((∀ v, spin hμ (J v) = -J v) → ∀ v, UniqueCFT.Radial.Even hμ (Q v)) := by
  choose Q hQ hm using fun v : Index (n+1) =>
    constant_record hμ hcf (hJ (Fin.tail v)) hu (v 0)
  obtain ⟨χ, hχ⟩ := exists_cutoff
  have hr : (0:ℝ) < 1/1024 := by norm_num
  refine ⟨Q, fun hψ r hs' hb v => hQ v hψ hs' hb, hm, ?_, ?_⟩
  · intro he v
    apply (hQ v hχ hr le_rfl).spin_neg hμ
    exact fun G => moment_spin_neg hμ hcf.1 (hJ (Fin.tail v)).mode (fun _ _ => he _) hn _ _ _ G _ _
  intro ho v
  apply (hQ v hχ hr le_rfl).even hμ
  exact fun G => moment_spin hμ hcf.1 (hJ (Fin.tail v)).mode (fun _ _ => ho _) hn _ _ _ G _ _

theorem rotation_family (hJ : ∀ w, Conserved hμ hcf.1 d (slice J w))
    (hu : Mode hcf.1 Δ u) (hn : spin hμ u = -u) :
    ∃ B : Index (n+2) → Space μ,
      (∀ {χ : RealTest}, Cutoff χ → ∀ {s : ℝ}, 0 < s → s ≤ 1/1024 → ∀ v,
        Records (B v) (fun G => skew (linearFlux hμ hcf.1 d J s χ u G) v)) ∧
      (∀ v, Mode hcf.1 (d+Δ-3) (B v)) ∧
      ((∀ v, UniqueCFT.Radial.Even hμ (J v)) → ∀ v, spin hμ (B v) = -B v) ∧
      ((∀ v, spin hμ (J v) = -J v) → ∀ v, UniqueCFT.Radial.Even hμ (B v)) := by
  choose B hB hm using fun v : Index (n+2) =>
    rotation_record hμ hcf (hJ (Fin.tail (Fin.tail v))) hu (v 0) (v 1)
  obtain ⟨χ, hχ⟩ := exists_cutoff
  have hr : (0:ℝ) < 1/1024 := by norm_num
  refine ⟨B, ?_, hm, ?_, ?_⟩
  · intro ψ hψ s hs' hb v G hG
    dsimp only
    rw [skew_linearFlux]
    exact hB v hψ hs' hb G hG
  · intro he v
    apply (hB v hχ hr le_rfl).spin_neg hμ
    exact fun G => rotation_spin_neg hμ hcf.1 (hJ _).mode (fun _ _ => he _) hn _ _ _ G _ _
  intro ho v
  apply (hB v hχ hr le_rfl).even hμ
  exact fun G => rotation_spin hμ hcf.1 (hJ _).mode (fun _ _ => ho _) hn _ _ _ G _ _

end StressTensor.IsingIII.RadialSpin.Odd.Rank
end
