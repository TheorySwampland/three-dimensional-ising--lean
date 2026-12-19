module

public import StressTensor.IsingIII.RealTime.Average.Kernel
public import StressTensor.IsingIII.RealTime.Schur.Wedge

/-! A scalar identity on a short time interval suffices for the
commutation step in the closed-graph criterion. The size of the interval
may depend on the smooth input vector. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Average

open Filter MeasureTheory UniqueCFT.GNS.Spectrum UniqueCFT.Diamond.Domain
open scoped InnerProductSpace Topology ContDiff Convolution ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (U : OneParameterUnitaryGroup E) (B : E →L[ℂ] E)
    {f : ℝ → ℝ} {x y : E}

variable {A : ℕ → ℕ → E →L[ℂ] E} {K : ℕ → ℝ}

/-- The same approximate identity works with either time convention. -/
theorem regularize_positive (n : ℕ) (x : E) :
    regularize U B n x = ∫ t, kernel n t • U.U t (B (U.U (-t) x)) := by
  rw [regularize, op_apply]
  conv_rhs => rw [← integral_neg_eq_self]
  simp only [neg_neg, kernel_even]

theorem smoothLimit_kernel (h : ∀ x, SmoothVector U x →
    ∀ᶠ n in atTop, Schur.reconstruct A (regularize U B n x) =
      regularize U B n (Schur.reconstruct A x)) :
    Schur.SmoothLimit U A B :=
  ⟨ℕ, atTop, regularize U B, inferInstance, fun x _ => strong U B x,
    fun x hx => (h x hx).mono fun n hn => ⟨regularize_smooth U B hx n, hn⟩⟩

theorem smoothLimit (h : ∀ x, SmoothVector U x → ∃ δ : ℝ, 0 < δ ∧
    ∀ (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f),
      (∀ t ∈ tsupport f, |t| < δ) →
      Schur.reconstruct A (op U B hf.continuous hc x) =
        op U B hf.continuous hc (Schur.reconstruct A x)) :
    Schur.SmoothLimit U A B := by
  apply smoothLimit_kernel
  intro x hx
  obtain ⟨δ, hδ, hcomm⟩ := h x hx
  exact (kernel_shrinks hδ).mono fun n hn =>
    hcomm _ (kernel_smooth n) (kernel_compact n) hn

theorem smoothLimit_pairing (hU : PositiveSpectrum U)
    (h : ∀ x, SmoothVector U x → ∃ δ : ℝ, 0 < δ ∧
      ∀ (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f),
        (∀ t ∈ tsupport f, |t| < δ) → ∀ y, SmoothVector U y →
        ⟪y, Schur.reconstruct A (op U B hf.continuous hc x)⟫_ℂ =
          ⟪y, op U B hf.continuous hc (Schur.reconstruct A x)⟫_ℂ) :
    Schur.SmoothLimit U A B := by
  apply smoothLimit
  intro x hx
  obtain ⟨δ, hδ, htest⟩ := h x hx
  exact ⟨δ, hδ, fun f hf hc hs =>
    (Schur.dense_smoothDomain hU).eq_of_inner_right ℂ (htest f hf hc hs)⟩

/-- Neither unaveraged product needs an unbounded operator applied
after the bounded insertion. Both sides involve only its matrix elements. -/
theorem smoothLimit_distribution (hU : PositiveSpectrum U) (hA : Schur.Controlled U A K)
    (hs : ∀ i l x y, ⟪x, A i l y⟫_ℂ = ⟪A l i x, y⟫_ℂ)
    (h : ∀ x, SmoothVector U x → ∃ δ : ℝ, 0 < δ ∧
      ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
        (∀ t ∈ tsupport f, |t| < δ) → ∀ y, SmoothVector U y →
        (∫ t, (f t : ℂ) * ⟪U.U t (Schur.reconstruct A y), B (U.U t x)⟫_ℂ) =
          ∫ t, (f t : ℂ) * ⟪U.U t y, B (U.U t (Schur.reconstruct A x))⟫_ℂ) :
    Schur.SmoothLimit U A B := by
  apply smoothLimit_pairing U B hU
  intro x hx
  obtain ⟨δ, hδ, htest⟩ := h x hx
  refine ⟨δ, hδ, fun f hf hc ht y hy => ?_⟩
  rw [hA.symmetric hU hs hy (smooth U B hf hc hx), matrix, matrix]
  exact htest f hf hc ht y hy

end StressTensor.IsingIII.RealTime.Average
end
