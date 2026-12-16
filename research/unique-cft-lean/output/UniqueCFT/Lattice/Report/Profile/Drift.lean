module

public import UniqueCFT.Lattice.Report.Profile.Read
public import UniqueCFT.Lattice.Report.Arc.Far.Invisible
public import UniqueCFT.Lattice.Report.Arc.Separation.Pair
import Mathlib.Tactic.Abel

/-! The actual product error on the original lattice splits into
the posterior covariance and one invisible correction at each input
mark. Continuity of the readout is only used in scalar coordinates. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Profile

open QFTModel.Ising3D Arc Null Radial Arc.Separation Resampling
open scoped TensorProduct Classical

variable {B H Y : Type} [CommRing B] [Algebra ℝ B] [FiniteDimensional ℝ B] [Fintype Y]
    [AddCommGroup H] [Module ℝ H] {b : Null.Base B} {w : Weight} {a : Y}
    {q : B ⊗[ℝ] Space Y} {L : Local B Y →ₗ[B] Mark B H}
    {n : ℕ} {T : Reading b n Y}

theorem invisible_right (hL : let _ := localTopology Y; ScalarRead L)
    (hz : ∀ F ∈ extended b w a q, L F = 0) (hq : RegularEnergy w a q)
    (l : Mark B H →ₗ[ℝ] ℝ) (J : Local B Y) {V : Local B Y}
    (hV : V ∈ extended b w a q) : spatial.Bound (sample L l J V) := by
  refine ⟨0,fun m => ?_⟩
  obtain ⟨d,p,h⟩ := Arc.Far.remainder hL hz hq l m
  obtain ⟨C,hC,he⟩ := h J V (Arc.Far.finite_extended hV d p)
  exact ⟨C,hC,fun z => by rw [pow_zero,mul_one]; exact he z⟩

theorem invisible_left (hL : let _ := localTopology Y; ScalarRead L)
    (hz : ∀ F ∈ extended b w a q, L F = 0) (hq : RegularEnergy w a q)
    (l : Mark B H →ₗ[ℝ] ℝ) {J : Local B Y} (hJ : J ∈ extended b w a q)
    (V : Local B Y) : spatial.Bound (sample L l J V) := by
  refine ⟨0,fun m => ?_⟩
  obtain ⟨d,p,h⟩ := Arc.Far.remainder_left hL hz hq l m
  obtain ⟨C,hC,he⟩ := h V J (Arc.Far.finite_extended hJ d p)
  exact ⟨C,hC,fun z => by rw [pow_zero,mul_one]; exact he z⟩

theorem collision (h : Posterior.Solved w a q T) (hq : RegularEnergy w a q) (ho : Odd n)
    (hL : let _ := localTopology Y; ScalarRead L) (l : Mark B H →ₗ[ℝ] ℝ)
    (J V : Local B Y) :
    let R := Posterior.reverse w a q T
    spatial.Bound (fun z => l (L (R (prod B Y J (shiftA B Y (n • z) V)) -
      prod B Y (R J) (shiftA B Y z (R V))))) := by
  have hn : 0 < n := ho.pos
  have ht := pair_at h hq ho spatial_near spatial_short (v := fun z => n • z)
    (spatial_short.scale n) (fun z => by rw [Seam.radius_mul]; exact Nat.le_mul_of_pos_left _ hn)
    J V
  simpa only [Posterior.limitPair,←h.shift hq ho] using read ht hL l

theorem shift_bound (h : Posterior.Solved w a q T) (hq : RegularEnergy w a q) (ho : Odd n)
    (hL : let _ := localTopology Y; ScalarRead L)
    (hz : ∀ F ∈ extended b w a q, L F = 0) (l : Mark B H →ₗ[ℝ] ℝ)
    {J V J' V' : Local B Y}
    (hJ : Posterior.reverse w a q T J - J' ∈ extended b w a q)
    (hV : Posterior.reverse w a q T V - V' ∈ extended b w a q) :
    spatial.Bound (fun z => l (L (Posterior.reverse w a q T
      (prod B Y J (shiftA B Y (n • z) V)) - prod B Y J' (shiftA B Y z V')))) := by
  have hu := collision h hq ho hL l J V
  have hv := invisible_left hL hz hq l hJ (Posterior.reverse w a q T V)
  have hw := invisible_right hL hz hq l J' hV
  refine ((hu.add hv).add hw).congr fun z => ?_
  simp only [sample,pairAt,map_sub,LinearMap.sub_apply]
  abel

end UniqueCFT.Report.Profile
end
