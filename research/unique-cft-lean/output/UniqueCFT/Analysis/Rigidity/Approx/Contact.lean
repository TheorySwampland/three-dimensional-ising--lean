module

public import UniqueCFT.Analysis.Rigidity.Approx.Gauss
public import Mathlib.RingTheory.MvPowerSeries.Substitution

/-! Approximation of a formal map to prescribed order. The source
coordinates may be included among the target coordinates, so there
are no parameters outside the finite system. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Approx

open MvPowerSeries

def Same {τ : Type} (N : ℕ) (f g : MvPowerSeries τ ℂ) : Prop :=
  ∀ d : τ →₀ ℕ, d.degree < N → coeff d f = coeff d g

def Approximation (τ : Type) : Prop :=
  ∀ {σ ι : Type} [Finite σ] [Finite ι] (F : ι → MvPowerSeries σ ℂ)
    (Z : σ → MvPowerSeries τ ℂ), (∀ i, Conv (F i)) →
    (∀ i, constantCoeff (Z i) = 0) → (∀ i, subst Z (F i) = 0) → ∀ N : ℕ,
    ∃ Z' : σ → MvPowerSeries τ ℂ, (∀ i, Conv (Z' i)) ∧
      (∀ i, constantCoeff (Z' i) = 0) ∧ (∀ i, subst Z' (F i) = 0) ∧
      ∀ i, Same N (Z' i) (Z i)

variable {τ : Type} {N M : ℕ} {f g h : MvPowerSeries τ ℂ}

theorem Same.refl (N : ℕ) (f : MvPowerSeries τ ℂ) : Same N f f := fun _ _ => rfl

theorem Same.symm (e : Same N f g) : Same N g f := fun d hd => (e d hd).symm

theorem Same.trans (e : Same N f g) (e' : Same N g h) : Same N f h :=
  fun d hd => (e d hd).trans (e' d hd)

theorem Same.mono (e : Same N f g) (m : M ≤ N) : Same M f g :=
  fun d hd => e d (hd.trans_le m)

theorem Same.constant (e : Same N f g) (hN : 0 < N) : constantCoeff f = constantCoeff g :=
  e 0 (by simpa using hN)

theorem Same.ne (e : Same N f g) {d : τ →₀ ℕ} (hd : d.degree < N)
    (hg : coeff d g ≠ 0) : f ≠ 0 := by
  intro he
  exact hg ((e d hd).symm.trans (by rw [he,map_zero]))

end UniqueCFT.Rigidity.Approx
end
