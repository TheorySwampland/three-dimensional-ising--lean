module

public import UniqueCFT.Entropy.Pulse.Short.Box
public import UniqueCFT.Entropy.Notch.Seam
public import UniqueCFT.Entropy.Kosaki.Finiteness
import Mathlib.Tactic.Linarith

/-!
# Finite information across a planar buffer

A uniform bound for all finite matrix detectors implies genuine
integrability on the full inside algebra. Thickened duality on two
nested windows then handles a commutant at the outer end.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse.Short

open Geometry.Pulse Geometry.Wedge PulseWord.Algebra Filter Set MeasureTheory Kosaki

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {M : Set ℂ → VonNeumannAlgebra H} {C x y ℓ t d : ℝ}

theorem finite_of_matrices {A B : VonNeumannAlgebra H}
    (hΩ : ‖Ω‖ = 1) (ha : Approximable A) (hd : Apart A B)
    (hc : ∀ {F}, Factor F → F ≤ A → mutualInfo Ω F B ≤ C) :
    FiniteInfo Ω B A := by
  obtain ⟨S,hs⟩ := ha
  have hh (n : ℕ) := hd.mono (hs.subset n) le_rfl
  have ht : TestSequence (fun n => resolvent Ω B (S n)) := {
    integrable n := FiniteInfo.swap (Ω := Ω) (A := S n) (B := B)
      ((hs.factor n).integrable hΩ (hh n)) hΩ (hh n)
    lower _ _ h := resolvent_lower hΩ _ _ h
    upper _ _ h := resolvent_upper hΩ _ _ h }
  refine ht.integrableOn_limit (C := C)
    ((integrand_continuous hΩ B A).aestronglyMeasurable measurableSet_Ioi)
    (fun _ h => resolvent_lower hΩ _ _ h)
    (fun _ h => ((hs.inner Ω).resolvent_tendsto hΩ B h).liminf_eq.symm.le)
    (Eventually.of_forall fun n => ?_)
  change mutualInfo Ω B (S n) ≤ C
  rw [mutual_swap hΩ (hh n).symm]
  exact hc (hs.factor n) (hs.subset n)

theorem lineBox_closed_inside (x y ℓ t : ℝ) (hd : 0 < d) :
    closure (lineBox x y ℓ t) ⊆ lineBox (x-d) (y-d) (ℓ+2*d) (t+2*d) := by
  have he : closure (lineBox x y ℓ t) ⊆
      {z : ℂ | x ≤ z.re ∧ z.re ≤ x+ℓ ∧ y ≤ z.im ∧ z.im ≤ y+t} := by
    apply closure_minimal
    · rintro z ⟨h₁,h₂,h₃,h₄⟩
      exact ⟨h₁.le,h₂.le,h₃.le,h₄.le⟩
    simp only [ofPred_and]
    repeat' first | apply IsClosed.inter | exact isClosed_le (by fun_prop) (by fun_prop)
  intro z hz
  obtain ⟨h₁,h₂,h₃,h₄⟩ := he hz
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem lineBox_nonempty (x y : ℝ) (hℓ : 0 < ℓ) (ht : 0 < t) :
    (lineBox x y ℓ t).Nonempty :=
  ⟨⟨x+ℓ/2,y+t/2⟩,show x < x+ℓ/2 by linarith,show x+ℓ/2 < x+ℓ by linarith,
    show y < y+t/2 by linarith,show y+t/2 < y+t by linarith⟩

theorem ExteriorBound.finite (h : ExteriorBound Ω M C) (hΩ : ‖Ω‖ = 1)
    (hl : Sweep.PlanarLocal M) (x y : ℝ) (hℓ : 0 < ℓ) (ht : 0 < t) (hd : 0 < d) :
    FiniteInfo Ω (M (closure (lineBox (x-d) (y-d) (ℓ+2*d) (t+2*d)))ᶜ) (M (lineBox x y ℓ t)) :=
  finite_of_matrices hΩ (hl.matrix _ (isOpen_lineBox _ _ _ _) (isBounded_lineBox _ _ _ _))
    (hl.locality (lineBox_disjoint _ _ _ _ hd)) (h x y ℓ t d hℓ ht hd)

theorem ExteriorBound.buffered (h : ExteriorBound Ω M C) (hΩ : ‖Ω‖ = 1)
    (hl : Sweep.PlanarLocal M) (hb : Notch.Outer M)
    (x y : ℝ) (hℓ : 0 < ℓ) (ht : 0 < t) (hd : 0 < d) :
    FiniteInfo Ω (M (lineBox (x-d-d-d) (y-d-d-d)
      (ℓ+2*d+2*d+2*d) (t+2*d+2*d+2*d))).commutant
      (M (closure (lineBox x y ℓ t))ᶜ).commutant := by
  have hx := hb (isBounded_lineBox x y ℓ t) (isOpen_lineBox _ _ _ _)
    (lineBox_nonempty _ _ (by linarith) (by linarith)) (lineBox_closed_inside x y ℓ t hd)
  have hy := hb (isBounded_lineBox (x-d-d) (y-d-d) (ℓ+2*d+2*d) (t+2*d+2*d))
    (isOpen_lineBox _ _ _ _) (lineBox_nonempty _ _ (by linarith) (by linarith))
    (lineBox_closed_inside _ _ _ _ hd)
  have hu := anti hy
  rw [VonNeumannAlgebra.commutant_commutant] at hu
  exact (h.finite hΩ hl (x-d) (y-d) (ℓ := ℓ+2*d) (t := t+2*d)
    (by linarith) (by linarith) hd).mono hΩ hu hx

end UniqueCFT.Entropy.Pulse.Short
end
