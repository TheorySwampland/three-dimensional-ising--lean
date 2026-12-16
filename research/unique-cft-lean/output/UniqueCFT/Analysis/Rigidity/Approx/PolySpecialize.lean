module

public import UniqueCFT.Analysis.Rigidity.Approx.PolyConv
public import UniqueCFT.Analysis.Rigidity.Approx.PolyMap

/-! Specialization of coefficient parameters commutes with the
distinguished divisor and with every equation of the original system,
including an optional power of the distinguished coordinate. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Approx.Universal

open MvPowerSeries

variable {σ τ δ : Type} {n D : ℕ}
    {P : δ → Polynomial (MvPowerSeries τ ℂ)}
    {z : CoeffVar δ n D → MvPowerSeries σ ℂ}

abbrev free (δ : Type) (n D : ℕ) : CoeffVar δ n D → MvPowerSeries (CoeffVar δ n D) ℂ :=
  X

theorem free_centered (i : CoeffVar δ n D) : constantCoeff (free δ n D i) = 0 :=
  constantCoeff_X _

theorem free_conv (i : CoeffVar δ n D) : Conv (free δ n D i) := Conv.X _

variable [Finite σ] [Finite δ]

omit [Finite σ] in
theorem divisor_map (hz : ∀ i, constantCoeff (z i) = 0) :
    (divisor (free δ n D)).map (coeffMap hz) = divisor z := by
  rw [divisor,divisor,principal_map]
  simp only [coeffMap_apply,free,subst_X (hasSubst_of_constantCoeff_zero hz)]

omit [Finite σ] in
theorem part_map (c : δ → Fin D → ℂ) (hz : ∀ i, constantCoeff (z i) = 0) (k : δ) :
    (part c (free δ n D) k).map (coeffMap hz) = part c z k := by
  rw [part,part,row_map]
  simp only [map_add,coeffMap_apply,free,subst_X (hasSubst_of_constantCoeff_zero hz),subst_C]

theorem divisor_subst (hz : ∀ i, constantCoeff (z i) = 0) :
    subst (extend z) (fromPoly (divisor (free δ n D))) = fromPoly (divisor z) := by
  rw [extended_fromPoly hz,divisor_map hz]

theorem part_subst (c : δ → Fin D → ℂ) (hz : ∀ i, constantCoeff (z i) = 0) (k : δ) :
    subst (extend z) (fromPoly (part c (free δ n D) k)) = fromPoly (part c z k) := by
  rw [extended_fromPoly hz,part_map c hz]

theorem test_subst (hP : ∀ k, constantCoeff (fromPoly (P k)) = 0)
    (hz : ∀ i, constantCoeff (z i) = 0) (t : ℕ) (g : MvPowerSeries δ ℂ) :
    subst (extend z) (test (origin D P) (free δ n D) t g) = test (origin D P) z t g := by
  have hh := hasSubst_of_constantCoeff_zero (extend_centered hz)
  have hc := hasSubst_of_constantCoeff_zero (part_centered hP (z := free δ n D) free_centered)
  rw [test,test,subst_mul hh,subst_pow hh,subst_X hh,subst_comp_subst_apply hc hh]
  simp only [part_subst _ hz,extend]

end UniqueCFT.Rigidity.Approx.Universal
end
