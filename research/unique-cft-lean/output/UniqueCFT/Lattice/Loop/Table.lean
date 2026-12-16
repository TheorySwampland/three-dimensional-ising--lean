module

public import UniqueCFT.Lattice.Loop.Coarse
public import UniqueCFT.Selection.Loop.Table

/-! The cofinal estimate for moving Ising tables from one loop band.
The disk and strip terms, both separated information bounds and the
change of radius variables have all been discharged on the lattice. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.MovingControl

open MeasureTheory Filter Set Loop UniqueCFT.Geometry QFTModel.Ising3D
open Entropy Entropy.Sweep

variable {P : AngularProfile} {T : ℕ → ℕ} {A r B D : ℝ}
    {i : ℕ} {χ : ℝ × ℝ → ℝ} {V : ℝ → ℝ}
    {q : ℝ → ℝ → (ℝ × ℝ) → SingleWing ℂ} {a c E L : ℝ} {I : ℝ → ℝ → ℝ → ℝ}

/-- Fixed-angle selection criterion at the critical lattice state.
The comparison only needs one anchored band, with no extra estimates
on the lower loop contact, time tail or pressure at vanishing angles. -/
theorem cofinal_of_table (h : MovingControl P T A r) (ν : CriticalState)
    (hP : P.U = loopProfile (planeEntropy ν) I)
    (hc : LabelTest χ P.a P.b B) (hn : ∀ᵐ z ∂labelSquare P.a P.b, 0 ≤ χ z)
    (hz : CoarseBudget P i D V (loopWork P.α (labelLaw P.a P.b χ) q))
    (hw : RadiusWindow P a c E L) (hi : P.scale i ≤ Real.pi / 2)
    (hβ : ∀ᵐ β ∂volume.restrict (Icc (P.scale i / 4) (P.scale i)),
      Loop.Table P χ (q β) (planeEntropy ν) I β a c E L) :
    ∀ᶠ k in atTop, CofinalBound (sample (P.table k)) := by
  obtain ⟨C, d, _, _, hd⟩ := planeDiskExterior ν
  exact h.cofinal_of_anchors ν hc hn hz (hw.fixed hc) hi
    (hβ.mono fun _ h' => h'.anchored hP hc hw (planeStripEntropy ν) hd
      (regionEntropy_exteriorMonotone (planeLaw ν)))

end UniqueCFT.Selection.MovingControl
end
