module

public import UniqueCFT.Entropy.Phase.Product
import Mathlib.Tactic.Ring

/-!
# Compression of finite relative spectra

Both products use the same second factor B. Each relative phase has
an additional unitary from B. A difference eliminates that unitary.
The weighted logarithmic sum is the negative mutual information.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra.Spectrum

variable {H ι κ τ α β : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {A B P : VonNeumannAlgebra H} {Ω : H}
    [Fintype ι] [Fintype κ] [Fintype τ] [Fintype α] [Fintype β]

/-- Spectral data used by the scalar Fourier estimate. -/
structure Resolution (A B : VonNeumannAlgebra H) (Ω : H)
    (S : Spectrum B κ) (U : ℝ → H) (ι : Type*) [Fintype ι] where
  a : ι → ℝ
  v : ι → H
  sum : ∑ i, v i = Ω
  mass : ∑ i, ‖v i‖^2 = 1
  log_sum : ∑ i, a i * ‖v i‖^2 = -mutualInfo Ω A B
  orbit : ∀ s, (∑ i, wave s (Real.exp (a i)) • v i) = S.phase Ω s (U s)
  resolvent : ∀ t : ℝ, 0 < t → ∃ x, StationaryOperator A B Ω t x ∧
    (∑ i, (t / (t + Real.exp (a i))) • v i) = t • (x Ω) ∧
    (∑ i, t / (t + Real.exp (a i)) * ‖v i‖^2) = t * (expect Ω x).re

def ratio (R : Spectrum A ι) (T : Spectrum (join A B) τ) (Ω : H) (s : ℝ) : H :=
  (R.phase Ω s * T.phase Ω (-s)) Ω

variable {R : Spectrum A ι} {S : Spectrum B κ} {T : Spectrum (join A B) τ}

def resolution (hΩ : ‖Ω‖ = 1) (ha : Factor A) (hab : Apart A B)
    (hr : R.Diagonal Ω) (hs : S.Diagonal Ω) (ht : T.Diagonal Ω) :
    Resolution A B Ω S (R.ratio T Ω) (τ × ι × κ) where
  a := T.logDiff Ω (R.marginalLog S Ω)
  v := T.vector (R.product S ha hab) Ω
  sum := T.sum_vector _ _
  mass := ht.mass _ hΩ
  log_sum := by
    rw [ht.log_sum, R.marginal_sum S Ω ha hab, R.mutual_eq S ha hab hΩ hr hs ht]
    unfold entropy
    ring
  orbit := R.phase_vector S T Ω ha hab
  resolvent t ht' :=
    ⟨_, stationary_operator ha hab hr hs ht ht',
      ht.resolvent_vector _ (R.marginal_exp S Ω ha hab) ht',
      ht.resolvent_scalar _ (R.marginal_exp S Ω ha hab) ht'⟩

namespace Resolution

variable {U V : ℝ → H} (X : Resolution A B Ω S U α) (Y : Resolution P B Ω S V β)

theorem gap (hp : P ≤ A) (t : ℝ) (ht : 0 < t) :
    ‖(∑ i, (t / (t + Real.exp (X.a i))) • X.v i) -
      ∑ j, (t / (t + Real.exp (Y.a j))) • Y.v j‖^2 ≤
    (∑ i, t / (t + Real.exp (X.a i)) * ‖X.v i‖^2) -
      ∑ j, t / (t + Real.exp (Y.a j)) * ‖Y.v j‖^2 := by
  obtain ⟨x, hx, h₁, h₂⟩ := X.resolvent t ht
  obtain ⟨y, hy, k₁, k₂⟩ := Y.resolvent t ht
  rw [h₁, h₂, k₁, k₂]
  exact hx.gap hy hp ht

theorem distance (s : ℝ) :
    dist (∑ i, wave s (Real.exp (X.a i)) • X.v i)
      (∑ j, wave s (Real.exp (Y.a j)) • Y.v j) = dist (U s) (V s) := by
  rw [X.orbit, Y.orbit, (S.phase_isometry Ω s).dist_eq]

theorem information :
    (∑ j, Y.a j * ‖Y.v j‖^2) - (∑ i, X.a i * ‖X.v i‖^2) =
      mutualInfo Ω A B - mutualInfo Ω P B := by
  rw [X.log_sum, Y.log_sum]
  ring

end Resolution
end UniqueCFT.Entropy.PulseWord.Algebra.Spectrum
end
