module

public import UniqueCFT.Lattice.Collision.Crowded

/-!
# All collision channels on the finite Ising lattice

Combining the shell estimates and the integer choices leaves only
the even-grid geometry, the unobserved buffer, and a lower bound on
the grid resolution. No prediction or mixing hypothesis is required
from the caller.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Lattice.Collision

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open Observation.Collision

variable {X B : Type*} [PseudoMetricSpace X] [NormedAddCommGroup B] [InnerProductSpace ℝ B]
    {D : Finset Site} {a : ↥D → B} {r : X → Site} {v : X → ℝ} {g : Geometry}
    {N n : ℕ} {P L R ε H : ℝ} {e : Site} {ν : CriticalState}

/-- The four local bounds for every observed finite Ising domain at
the given resolution and cutoff. -/
theorem Mesh.channels (f : Transfer ν) (q : Calibration ν g.s.γ L)
    (h : Mesh a r v g f.b N R P L) (he : latticeRadius e ≤ 2) :
    (signals ν D R r e).Channels g (Overlap.exteriorPrior a) v (f.costConstant q) N := by
  refine ⟨(f.costConstant_pos q).le, ?_, ?_, ?_, ?_⟩
  · intro x hx w hw
    obtain ⟨t, hf, ht, ht₀⟩ := h.single_box hx hw
    exact f.single_signal q hf he ht ht₀
  · intro x y hv i hi hd
    obtain ⟨o, t, k, hp, ht, hk⟩ := h.inner_box hi
    exact f.reference_signal q hp (h.reference_box hv hi hd hp hk) he (h.small_depth ht)
  · intro x y hx d u hu hd _ ha
    obtain ⟨o, t, k, hp, ht, hk⟩ := h.inner_box hd
    obtain ⟨s, hf, hsep, hs⟩ := h.outer_pair_box hx hu hd ha hp hk
    exact f.pair_signal q hf he hp hsep (h.small_depth ht) hs (compare_small h.ratios ht hk)
  · intro y hx d w u hu hd hw hc hj hfar
    by_cases hi : g.isolated y 0 1
    · exact h.isolated f q he hx hi hu hd hw hfar
    · exact h.crowded f q he hx hi hu hd hw hc hj hfar

/-- The formulation consumed by the transport estimate, with the
central physical difference already identified. -/
theorem Mesh.conditional [MeasurableSpace X] [MeasurableSpace B]
    (f : Transfer ν) (q : Calibration ν g.s.γ L)
    (h : Mesh a r v g f.b N R P L) (he : latticeRadius e ≤ 2) (hv : Velocity v H) :
    ((signals ν D R r e).terms (Overlap.exteriorPrior a) v n).Conditional g ε
      (Overlap.exteriorPrior a) (signals ν D R r e).ξ H (f.costConstant q) N :=
  (h.channels f q he).conditional hv ε

end UniqueCFT.Lattice.Collision
end
