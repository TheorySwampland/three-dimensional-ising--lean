module

public import UniqueCFT.Conformal.Pressure.Budget.Window
public import UniqueCFT.Conformal.Pressure.Budget.Normalize

/-! The comparison still needed after the geometric localization. It
is independent of the chosen isolated radius and of the numerical price. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure.Budget

open Geometry.Wedge Geometry.Pulse Geometry.Pulse.Short PulseWord.Algebra
open UniqueCFT.Modular.Inclusion MeasureTheory Set

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {K : Kinematics G} {a L ρ s x C : ℝ} {i : Rails a L}

def Comparison (G : Ground H) (a : ℝ) : Prop :=
  ∀ {L ρ s x : ℝ} {i : Rails a L} (p : Platform i 128 ρ s x)
      (f : Profile), Direction f → HasCompactSupport f →
    (∀ y, f y ≠ 0 → |y| ≤ W ρ / 256) → (∀ y, f y ≤ W ρ / 1024) →
    p.F '' (i.lower ∪ tails a L) ⊆ region (p.h+f) →
    Nonempty (MovingUpper G.vacuum G.net (p.F '' (i.lower ∪ tails a L))
      (oppositeCut G.net p.h) (oppositeCut G.net (p.h+f))
      (oppositeCut G.net 0) (oppositeCut G.net f) (G.net.alg (rest (W ρ))))

theorem Comparison.compares (h : Comparison G a) (q : Plate G ρ C)
    (ht : q.d.test = G.net.alg (rest (W ρ)))
    (hr : q.radius = W ρ/256) (hh : q.d.height = W ρ/1024)
    (p : Platform i 128 ρ s x) : q.compares p := by
  intro f hf hc hu hv he
  rw [hr] at hu
  rw [hh] at hv
  refine ⟨(G.locality.opposite_le _).trans (anti (G.net.mono he)),1,rfl,?_⟩
  rw [ht,conjugate_one,conjugate_one,conjugate_one]
  exact h p f hf hc hu hv he

end UniqueCFT.Entropy.Pressure.Budget
end
