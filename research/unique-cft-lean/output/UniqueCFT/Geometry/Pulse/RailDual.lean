module

public import UniqueCFT.Geometry.Pulse.RailPair
public import UniqueCFT.Geometry.Wedge.Profile

/-!
The upper and lower inward regions are the two exact wedge commutants.
Transport to the second null plane uses covariance on open sets.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry

open Wedge Set

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem Wedge.Translation.Covariant.shifted_dual
    {T : Translation H} {N : Set Point → VonNeumannAlgebra H} (hc : T.Covariant N)
    {A B : Set Point} (hd : (N A).commutant = N B) (v : Point) :
    (N (shifted v A)).commutant = N (shifted v B) := by
  apply le_antisymm
  · intro x hx
    apply (hc v B x).mpr
    rw [← hd]
    have h := hc.pull hx (-v)
    simpa [shifted] using h
  · intro x hx
    have h := (hc v B x).mp hx
    rw [← hd] at h
    simpa only [T.act_inv] using hc.pull h v

namespace Pulse.Rails

variable {a L : ℝ} {S : System H} (s : Rails a L) (D : CutData S)

include D

theorem upper_dual : (S.net.alg s.upper).commutant = S.net.alg (region s.g) := by
  have h : (S.net.alg (region s.g)).commutant = S.net.alg s.upper :=
    D.dual s.g_cont s.subquadratic_g
  rw [← h, VonNeumannAlgebra.commutant_commutant]

theorem lower_dual : (S.net.alg s.lower).commutant = S.net.alg s.lowerInterior := by
  have h : (S.net.alg (region s.k)).commutant = S.net.alg (opposite s.k) :=
    D.dual s.k_cont s.subquadratic_k
  have e (A : Set Point) : shifted (-a,0,0) A = shiftRail a ⁻¹' A := by
    ext p
    change (p.1 + -a,p.2.1 + 0,p.2.2 + 0) ∈ A ↔ (p.1-a,p.2.1,p.2.2) ∈ A
    simp [sub_eq_add_neg]
  simpa only [e, lower, lowerInterior] using D.covariant.shifted_dual h (-a,0,0)

end Pulse.Rails
end UniqueCFT.Geometry
end
