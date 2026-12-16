module

public import UniqueCFT.Geometry.Pulse.LineBox
public import UniqueCFT.Entropy.Pressure.Window

/-!
# A rectangle and its separated exterior

A finite matrix detector on the rectangle may be tested against the
entire open exterior of a uniformly enlarged rectangle. An estimate
against bounded interior windows suffices by compact approximation.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse.Short

open Geometry.Pulse Geometry.Wedge PulseWord.Algebra Filter Set

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {N : Net H} {C : ℝ}

def ExteriorBound (Ω : H) (M : Set ℂ → VonNeumannAlgebra H) (C : ℝ) : Prop :=
  ∀ x y ℓ t d : ℝ, 0 < ℓ → 0 < t → 0 < d → ∀ {F}, Factor F → F ≤ M (lineBox x y ℓ t) →
    mutualInfo Ω F (M (closure (lineBox (x-d) (y-d) (ℓ+2*d) (t+2*d)))ᶜ) ≤
      C * (1 + max ℓ t / d)

theorem mutual_le_of_bounded [TopologicalSpace.SeparableSpace H]
    (hΩ : ‖Ω‖ = 1) (hl : Sweep.PlanarLocal (planeNet N))
    {U V : Set ℂ} (ho : IsOpen V) (hd : Disjoint U V)
    {F : VonNeumannAlgebra H} (hf : Factor F) (hx : F ≤ planeNet N U)
    (h : ∀ W : Set ℂ, IsOpen W → Bornology.IsBounded W → W ⊆ V →
      mutualInfo Ω F (planeNet N W) ≤ C) :
    mutualInfo Ω F (planeNet N V) ≤ C := by
  obtain ⟨d⟩ := compactTests_develop hl ho
  have ha := (hl.locality hd).mono hx le_rfl
  rw [planeNet_open N ho] at ha ⊢
  apply le_of_tendsto ((d.matrices.inner Ω).mutual_tendsto hΩ hf ha)
  refine Eventually.of_forall fun n => ?_
  obtain ⟨K,hK,hsub,hS⟩ := d.support n
  obtain ⟨W,hW,hc,hi,hj⟩ := interior_development ho hK hsub
  have hs := subset_closure.trans hi
  have hm := h W hW (hc.isBounded.subset subset_closure) hs
  rw [planeNet_open N hW] at hm
  exact (hf.mutual_mono hΩ (hS.trans (N.mono hj))
    (ha.mono le_rfl (N.mono (develop_mono hs)))).trans hm

end UniqueCFT.Entropy.Pulse.Short
end
