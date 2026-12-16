module

public import UniqueCFT.Analysis.Rigidity.Arc.Polynomial
public import UniqueCFT.Analysis.Rigidity.Arc.Matrix

/-! The finite polynomial approximation property needed to descend
the pairing from formal series. Only the constant values of the
pairing need to be retained at the origin. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Arc

open MvPolynomial MvPowerSeries

variable {R σ : Type} [CommRing R] {u : R →+* MvPowerSeries σ ℂ}

/-- Approximation of finite polynomial systems through degree zero. -/
def PreservesConstants (u : R →+* MvPowerSeries σ ℂ) : Prop :=
  ∀ {I J : Type} [Finite I] [Finite J] (P : J → MvPolynomial I R)
    (x : I → MvPowerSeries σ ℂ), (∀ j, eval₂Hom u x (P j) = 0) →
    ∃ y : I → R, (∀ i, MvPowerSeries.constantCoeff (u (y i)) =
      MvPowerSeries.constantCoeff (x i)) ∧ ∀ j, eval y (P j) = 0

variable [Fintype σ]

/-- Descent uses the same system for all matrix entries, including the
coefficients of the homogeneous dependence relations. -/
theorem PreservesConstants.descend (hu : PreservesConstants u)
    (f : σ → R) (D : σ → σ → R) (g : σ → σ → MvPowerSeries σ ℂ)
    (hd : ∀ i j, Dependent (u ∘ f)
      ((∑ l, g i l * u (D l j)) - ∑ l, g j l * u (D l i))) :
    ∃ b : σ → σ → R,
      (∀ i j, MvPowerSeries.constantCoeff (u (b i j)) = MvPowerSeries.constantCoeff (g i j)) ∧
      ∀ i j, Dependent f ((∑ l, b i l * D l j) - ∑ l, b j l * D l i) := by
  obtain ⟨n,x,rfl,he⟩ := System.encode u f D g hd
  obtain ⟨y,hc,hy⟩ := hu (System.polynomial f D n) x he
  exact ⟨System.pairing y,fun i j => hc (.inl (i,j)),
    System.decode (RingHom.id R) f D y hy⟩

theorem approximate_pairing (hu : PreservesConstants u) (f : σ → R)
    (D : σ → σ → R) (a : σ → σ → ℂ)
    (h : ∀ N : ℕ, ∃ g : σ → σ → MvPowerSeries σ ℂ,
      (∀ i j, MvPowerSeries.constantCoeff (g i j) = a i j) ∧
      ∀ n ≤ N, ∀ φ : MvPowerSeries σ ℂ →ₐ[ℂ] Jet ℂ n,
        IsLocalHom φ → (∀ i, φ (u (f i)) = 0) →
        ∀ i j, φ ((∑ l, g i l * u (D l j)) - ∑ l, g j l * u (D l i)) = 0) :
    ∃ b : σ → σ → R,
      (∀ i j, MvPowerSeries.constantCoeff (u (b i j)) = a i j) ∧
      ∀ i j, Dependent f ((∑ l, b i l * D l j) - ∑ l, b j l * D l i) := by
  obtain ⟨g,hg,hd⟩ := formal_dependent (u ∘ f) (fun i j => u (D i j)) a h
  obtain ⟨b,hb,he⟩ := hu.descend f D g hd
  exact ⟨b,fun i j => (hb i j).trans (hg i j),he⟩

end UniqueCFT.Rigidity.Arc
end
