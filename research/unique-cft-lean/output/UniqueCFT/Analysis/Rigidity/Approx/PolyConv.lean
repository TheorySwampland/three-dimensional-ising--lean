module

public import UniqueCFT.Analysis.Rigidity.Approx.PolyParam
public import UniqueCFT.Analysis.Rigidity.Approx.FromPoly
public import UniqueCFT.Analysis.Rigidity.Approx.Subst

/-! The finite polynomial parameters and all their convergent
specializations give convergent series in the extra variable. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Approx.Universal

open MvPowerSeries

variable {σ τ δ : Type} {n D : ℕ}
    {P : δ → Polynomial (MvPowerSeries τ ℂ)}

theorem conv_row {u : Fin n → MvPowerSeries σ ℂ} (hu : ∀ j, Conv (u j))
    (i : ℕ) : Conv ((row u).coeff i) := by
  rw [row_coeff]
  split
  · exact hu _
  exact Conv.zero

variable [Finite σ] {z : CoeffVar δ n D → MvPowerSeries σ ℂ}

theorem conv_divisor (hz : ∀ i, Conv (z i)) : Conv (fromPoly (divisor z)) := by
  apply Conv.fromPoly
  intro i
  rw [divisor,principal,Polynomial.coeff_add,Polynomial.coeff_X_pow]
  refine Conv.add ?_ (conv_row (fun j => hz (.inl j)) i)
  split
  · exact Conv.one
  exact Conv.zero

theorem conv_part (c : δ → Fin D → ℂ) (hz : ∀ i, Conv (z i)) (k : δ) :
    Conv (fromPoly (part c z k)) :=
  Conv.fromPoly fun j => conv_row (fun t => (hz (.inr (k,t))).add (Conv.C (c k t))) j

def test (c : δ → Fin D → ℂ) (z : CoeffVar δ n D → MvPowerSeries σ ℂ)
    (t : ℕ) (g : MvPowerSeries δ ℂ) : MvPowerSeries (Option σ) ℂ :=
  X none ^ t * subst (fun k => fromPoly (part c z k)) g

variable [Finite δ]

theorem conv_test (hP : ∀ k, constantCoeff (fromPoly (P k)) = 0)
    (hz : ∀ i, constantCoeff (z i) = 0) (hc : ∀ i, Conv (z i))
    (t : ℕ) {g : MvPowerSeries δ ℂ} (hg : Conv g) :
    Conv (test (origin D P) z t g) :=
  ((Conv.X none).pow t).mul
    (hg.subst (conv_part (origin D P) hc) (part_centered hP hz))

end UniqueCFT.Rigidity.Approx.Universal
end
