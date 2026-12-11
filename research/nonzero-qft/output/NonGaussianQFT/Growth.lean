module

public import NonGaussianQFT.Lattice
import NonGaussianQFT.Annulus.Tail
import NonGaussianQFT.Cutoff.Estimate
import NonGaussianQFT.Scale.Low

/-! A critical susceptibility exponent strictly above the volume threshold
for the square. A hypothetical sequence of low records imposes incompatible
bounds on the costs of correcting translated tents. -/

@[expose] public section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open Annulus

/-- For every critical free state there is a positive exponent `δ` for
which the square of the susceptibility divided by `R^(3+δ)` is unbounded. -/
theorem CriticalState.hasSupervolumeSusceptibility (ν : CriticalState) :
    HasSupervolumeSusceptibility ν := by
  by_contra h
  obtain ⟨m, hm, δ, hδ, hfar⟩ := Lattice.exists_tent_obstruction ν
  obtain ⟨C₀, h₀, hrecord⟩ := exists_low_record ν h m hm
  obtain ⟨d, hd, he, α, C, ρ, hα, hC, hρ, hρ', htail⟩ := exists_prefix_tail ν h
  obtain ⟨L, N₀, hL, hN₀, hcorrect⟩ :=
    htail.exists_correction hd hα hC hρ hρ' h₀ hδ
  obtain ⟨t, N, ht, ht', hN, houter, hpast⟩ := hrecord d hd L hL N₀
  exact hfar _ (rad_pos (by omega : 0 < d) ht N 0)
    (rad_zero_even he (hN₀.trans_le hN)) houter (hcorrect t N ht ht' hN hpast)

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
