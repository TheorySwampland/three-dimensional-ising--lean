module

public import UniqueCFT.Entropy.Loop.Force
public import UniqueCFT.Entropy.Loop.TorqueInside

/-! The lower increment uses just the inward conditioning set.
A balance for both orderings suffices to recover the symmetric law. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder

open Set MeasureTheory TwoSided

def innerLeft (S : Finset Site → ℝ) (R β r γ y : ℝ) : ℝ :=
  inside S (left R β) (-point R β y) - inside S (joint R β r γ) (-point R β y)

def innerRight (S : Finset Site → ℝ) (R β r γ y : ℝ) : ℝ :=
  inside S (joint R β r γ) (point r γ y) - inside S (right r γ) (point r γ y)

def InnerBalance (S : Finset Site → ℝ) : Prop :=
  ∀ R r, 0 < R → 0 < r → ∀ β ∈ Ioc 0 (1/2:ℝ), ∀ γ ∈ Ioc 0 (1/2:ℝ),
    IntegrableOn (innerLeft S R β r γ) (Ioi 0) ∧
    IntegrableOn (innerRight S R β r γ) (Ioi 0) ∧
    (∫ y in Ioi (0:ℝ), innerLeft S R β r γ y) =
      ∫ y in Ioi (0:ℝ), innerRight S R β r γ y

end UniqueCFT.Entropy.Sweep.Shoulder
end
