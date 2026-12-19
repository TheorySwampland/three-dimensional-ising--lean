module

public import StressTensor.IsingIII.RadialSpin.Pseudo.Detection

/-! On positive sphere states the two averages defining the ordinary
shear sector cannot kill a nonzero state. Each average preserves the
radial eigenvalue. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Pseudo

open UniqueCFT.Radial UniqueCFT.Transfer QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {a b : ℕ → ℝ} {μ : FieldLaw}
    {Δ d : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ)
    {r : Realization ν p b μ} {hs : IsScaleCovariant μ Δ} {x : Space μ}

private def mean (v : Point 2) (x : Space μ) : Space μ :=
  (1/2 : ℝ) • (x + reflect hμ v x)

private theorem mean_mode (hm : Mode hs d x) (v : Point 2) :
    Mode hs d (mean hμ v x) := by
  intro t ht
  rw [mean, map_smul, map_add, hm t ht, hm.reflect_mode hμ v t ht, ← smul_add, smul_comm]

private theorem mean_positive (hs : IsScaleCovariant μ Δ)
    (hp : Cone.Positive r Δ x.val) (hn : x ≠ 0) {v : Point 2} {e : Equiv.Perm (Fin 4)}
    (hv : Cone.Turn v e) :
    Cone.Positive r Δ (mean hμ v x).val ∧ mean hμ v x ≠ 0 := by
  have ht : Cone.Positive r Δ (reflect hμ v x).val := hp.turn hμ hs hv
  have hc : (0 : ℝ) < 1/2 := by norm_num
  refine ⟨(hp.add ht).smul hc.le, smul_ne_zero hc.ne' ?_⟩
  intro he
  rw [← neg_eq_iff_add_eq_zero.mpr he] at ht
  exact hn (positive_pointed hμ r hp ht)

/-- Every positive nonzero mode with the two odd mirrors survives in the
ordinary shear sector at exactly the same energy. -/
theorem sector_mode (hx : Wide hμ x) (hm : Mode hs d x)
    (hp : Cone.Positive r Δ x.val) (hn : x ≠ 0) :
    ∃ y : Space μ, Shear.Sector hμ y ∧ Mode hs d y ∧ y ≠ 0 := by
  obtain ⟨ht, ht'⟩ := mean_positive hμ hs hp hn Cone.Turn.third
  obtain ⟨_, hs'⟩ := mean_positive hμ hs ht ht' Cone.Turn.swap
  let y := mean hμ (axis 1 - axis 0) (mean hμ (axis 2) x)
  have hy : Shear.LocalSector hμ y.val := hx.character.complete
  exact ⟨y, ⟨Subtype.ext hy.even, Subtype.ext hy.first, Subtype.ext hy.second,
    Subtype.ext hy.third, Subtype.ext hy.swap⟩, mean_mode hμ (mean_mode hμ hm _) _, hs'⟩

end StressTensor.IsingIII.RadialSpin.Pseudo
end
