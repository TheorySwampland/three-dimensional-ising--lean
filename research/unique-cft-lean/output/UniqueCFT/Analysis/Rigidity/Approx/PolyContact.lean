module

public import UniqueCFT.Analysis.Rigidity.Approx.PolySpecialize
public import UniqueCFT.Analysis.Rigidity.Approx.Same

/-! Agreement of the finitely many lower-dimensional coefficients
preserves all terms through the same total degree after adjoining
the distinguished coordinate. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Approx.Universal

open MvPowerSeries

variable {σ κ δ : Type} [Finite σ] [Finite δ] {n D N : ℕ}
    {z u : CoeffVar δ n D → MvPowerSeries σ ℂ}

theorem same_extend {b c : κ → MvPowerSeries σ ℂ}
    (hs : ∀ i, Same N (b i) (c i)) :
    ∀ i, Same N (extend b i) (extend c i) := by
  rintro (_|i)
  · exact Same.refl _ _
  rw [extend,extend,rename_eq_subst,rename_eq_subst]
  exact (hs i).subst_right (fun _ => constantCoeff_X _)

theorem same_divisor (hu : ∀ i, constantCoeff (u i) = 0)
    (hz : ∀ i, constantCoeff (z i) = 0) (hs : ∀ i, Same N (u i) (z i)) :
    Same N (fromPoly (divisor u)) (fromPoly (divisor z)) := by
  rw [← divisor_subst hu,← divisor_subst hz]
  exact Same.subst _ (extend_centered hu) (extend_centered hz) (same_extend hs)

theorem same_part (c : δ → Fin D → ℂ) (hu : ∀ i, constantCoeff (u i) = 0)
    (hz : ∀ i, constantCoeff (z i) = 0) (hs : ∀ i, Same N (u i) (z i)) (k : δ) :
    Same N (fromPoly (part c u k)) (fromPoly (part c z k)) := by
  rw [← part_subst c hu,← part_subst c hz]
  exact Same.subst _ (extend_centered hu) (extend_centered hz) (same_extend hs)

end UniqueCFT.Rigidity.Approx.Universal
end
