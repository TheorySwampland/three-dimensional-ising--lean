module

public import UniqueCFT.Model.Uniqueness
public import UniqueCFT.Lattice.Report.DualOrbit

/-! A second route from the actual block process to the normalized
field. A single pair of calibrated orbits suffices. Only evaluations on
finite changes of their common exterior are used. -/

@[expose] public section
namespace UniqueCFT

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

theorem unique_cft_iff_unique_full_limit (ν : CriticalState) :
    HasUniqueCFTLimit ν ↔ UniqueFullLimit ν := by
  obtain ⟨p⟩ := (inferInstance : Nonempty NormalizationTest)
  exact (unique_cft_iff_unique_variance ν p).trans
    (unique_variance_limit_iff_unique_full_limit ν p)

theorem Report.DualOrbit.unique_cft {ν : CriticalState} (O : Report.DualOrbit ν)
    (h : O.Settles) : HasUniqueCFTLimit ν :=
  (unique_cft_iff_unique_full_limit ν).mpr (O.full h)

theorem unique_cft_of_late_settling (ν : CriticalState) (N : ℕ)
    (h : ∀ O : Report.DualOrbit ν, N ≤ O.s → N ≤ O.n → N ≤ O.m → O.Settles) :
    HasUniqueCFTLimit ν := by
  obtain ⟨O,hs,hn,hm⟩ := Report.exists_dualOrbit ν N
  exact O.unique_cft (h O hs hn hm)

end UniqueCFT
