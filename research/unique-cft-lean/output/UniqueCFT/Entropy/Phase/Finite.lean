module

public import UniqueCFT.Entropy.Phase.Compression
public import UniqueCFT.Entropy.Cocycle.Weight

/-!
# The finite conditional information inequality for modular cocycles

The state may have a kernel. All four densities are diagonal spectra
of actual nested matrix algebras, and the unitary phases act on the
original Hilbert space.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra.Spectrum

open MeasureTheory
open scoped ENNReal

variable {H ι κ τ α β : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {A B P : VonNeumannAlgebra H} {Ω : H}
    [Fintype ι] [Fintype κ] [Fintype τ] [Fintype α] [Fintype β]

theorem Resolution.weighted {S : Spectrum B κ} {U V : ℝ → H}
    (X : Resolution A B Ω S U α) (Y : Resolution P B Ω S V β) (hp : P ≤ A) :
    (∫⁻ s, Cocycle.weight s * ENNReal.ofReal (dist (U s) (V s))^2) ≤
      ENNReal.ofReal (mutualInfo Ω A B - mutualInfo Ω P B) := by
  simpa only [X.distance Y, X.information Y] using
    Cocycle.weighted_integral X.a Y.a X.v Y.v (X.sum.trans Y.sum.symm)
      (X.mass.trans Y.mass.symm) (X.gap Y hp)

variable {R : Spectrum A ι} {T : Spectrum (join A B) τ}
    {L : Spectrum P α} {Q : Spectrum (join P B) β}

theorem ratio_continuous (R : Spectrum A ι) (T : Spectrum (join A B) τ) (Ω : H) :
    Continuous (R.ratio T Ω) :=
  ((R.phase_continuous Ω).mul ((T.phase_continuous Ω).comp continuous_id.neg)).clm_apply
    continuous_const

theorem defect_measurable (R : Spectrum A ι) (T : Spectrum (join A B) τ)
    (L : Spectrum P α) (Q : Spectrum (join P B) β) (Ω : H) :
    Measurable (fun s => Cocycle.weight s *
      ENNReal.ofReal (dist (R.ratio T Ω s) (L.ratio Q Ω s))^2) :=
  Cocycle.weight_measurable.mul
    (((R.ratio_continuous T Ω).dist (L.ratio_continuous Q Ω)).measurable.ennreal_ofReal.pow_const _)

/-- A finite pair of nested first factors with the same second factor.
No choice of spectrum for that common factor appears in the conclusion. -/
theorem weighted (hΩ : ‖Ω‖ = 1) (hp : P ≤ A) (ha : Factor A) (hb : Factor B)
    (hf : Factor P) (hab : Apart A B) (hr : R.Diagonal Ω) (ht : T.Diagonal Ω)
    (hl : L.Diagonal Ω) (hq : Q.Diagonal Ω) :
    (∫⁻ s, Cocycle.weight s *
      ENNReal.ofReal (dist (R.ratio T Ω s) (L.ratio Q Ω s))^2) ≤
      ENNReal.ofReal (mutualInfo Ω A B - mutualInfo Ω P B) := by
  have : Nontrivial H := ⟨Ω, 0, by intro h; simp [h] at hΩ⟩
  obtain ⟨n, S, hs⟩ := hb.exists_diagonal Ω
  exact (resolution hΩ ha hab hr hs ht).weighted
    (resolution hΩ hf (hab.mono hp le_rfl) hl hs hq) hp

end UniqueCFT.Entropy.PulseWord.Algebra.Spectrum
end
