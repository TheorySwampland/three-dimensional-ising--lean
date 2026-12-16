module

public import UniqueCFT.Conformal.Pressure.Square
public import UniqueCFT.Lattice.PressureWindow

/-!
# From a critical lattice realization to the pressure of separated wedges

The constant in the square estimate is fixed by the critical state. It
works at every positive separation. The resulting common pressure density
controls finite profile changes even when the two half-plane readings
are not themselves finite.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure

open Geometry.Wedge Geometry.Pulse UniqueCFT.Modular.Inclusion PulseWord.Algebra
open MeasureTheory Planar QFTModel.Ising3D
open Coupling (globalGerm)
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {G : Ground H} {K : Kinematics G}
    {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    (D₀ : CutData K.system) (r : UniqueCFT.Transfer.Realization ν p a μ)
    (D : Records μ) (e : Space globalGerm μ.toMeasure ≃ₗᵢ[ℂ] H)
    (he : e (Planar.vacuum globalGerm μ.toMeasure) = G.vacuum)
    (hN : ∀ z : ℂ, ∀ t : ℝ, 0 < t →
      G.net.alg (develop (Metric.ball z t)) = represent e (D.net (Metric.ball z t)))

/-- The same density gives both the right slope and the finite upper
bound, with arbitrary larger backgrounds and smaller testing algebras. -/
structure GapLaw (G : Ground H) (w A : ℝ) : Prop where
  density : ∃ γ : ℝ, 0 ≤ γ ∧ γ ≤ A ∧ ∀ f : Profile, Direction f → HasCompactSupport f →
    total G.vacuum G.net.cut (G.net.alg (gap w w)) 0 f = ENNReal.ofReal (γ * ∫ x, f x)
  bound : ∀ {X : VonNeumannAlgebra H} {g f : Profile}, X ≤ G.net.alg (gap w w) →
    Direction g → Direction f → HasCompactSupport f →
    chargeAt G.vacuum (G.net.cut (g+f)) (G.net.cut g) X ≤
      ENNReal.ofReal (A * ∫ x, f x)

include D₀ r D e he hN

theorem gap_law_of_rectangle {C d : ℝ} (hc : 0 < C) (hd : 0 < d)
    (h : PlaneRectangleDomination C d) (w : ℝ) (hw : 0 < w) :
    GapLaw G w (4*C/w^2) := by
  have hΩ : ‖G.vacuum‖ = 1 := he ▸ ((e.norm_map _).trans (norm_vacuum _ _))
  have hl := D.plane_local (ν := ν) r.limit e hN
  have hu : SquareUpper G.vacuum (Pulse.planeNet G.net) C := StripWindow.square_upper r D e he hN h hd
  obtain ⟨a⟩ := rows D₀ hΩ hl hu hw
  have v := family_at_zero D₀ hΩ (gap_apart G.locality hw.le hw.le)
  have ht : SequenceTransfer G.vacuum := sequenceTransfer hΩ
  have hA : 0 ≤ 4*C/w^2 := by positivity
  exact ⟨a.density hΩ v ht hA, fun hx hg hf hs => a.charge_le hΩ v ht hA hx hg hf hs⟩

theorem gap_law : ∃ A : ℝ, 0 < A ∧ ∀ w : ℝ, 0 < w → GapLaw G w (A/w^2) := by
  obtain ⟨C,d,hc,hd,h⟩ := exists_planeRectangleDomination ν
  exact ⟨4*C, by positivity, gap_law_of_rectangle D₀ r D e he hN hc hd h⟩

end UniqueCFT.Entropy.Pressure
end
