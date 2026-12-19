module

public import UniqueCFT.Field.Ordered.TailMomentum
import UniqueCFT.Field.Spectrum.Cone

/-! Split the full spectral region at any position, including the two
endpoints. The reversed left tail is the complementary full tail by
zero total momentum, with the empty tail interpreted as zero. -/

@[expose] public section
namespace StressTensor.IsingIII.OPE.Buffered.Tube

open OSReconstruction QFTInfra.Foundation QFTInfra.Foundation.Minkowski
open UniqueCFT.GNS

variable {n m : ℕ} {p : Fin ((n + m) * (2 + 1)) → ℝ}

private theorem left_tail (hp : p ∈ section43WightmanSpectralRegion 2 (n + m))
    (i : Fin n) (μ : Fin (2 + 1)) :
    tailMomentum (flatPoint (section43NegRevFlat 2 n (section43SplitLeftFlat 2 n m p))) i μ =
      ∑ j : Fin (n + m), if n ≤ j.val + i.val then p (finProdFinEquiv (j,μ)) else 0 := by
  rw [tailMomentum_flat, section43RawCumulativeTailMomentumCLE_apply]
  simp only [section43NegRevFlat, Equiv.symm_apply_apply, section43SplitLeftFlat_apply]
  simpa only [Fin.le_iff_val_le_val] using
    section43_negRev_left_tail_sum_eq_full_tail_of_totalMomentum
      (d := 2) (n := n) (r := m) p hp.2 i μ

/-- The adjoint left frequencies and the right frequencies each lie
in the dual of their own forward tube. -/
theorem split_spectrum (hp : p ∈ section43WightmanSpectralRegion 2 (n + m)) :
    section43NegRevFlat 2 n (section43SplitLeftFlat 2 n m p) ∈ DualConeFlat (ForwardConeFlat 2 n) ∧
    section43SplitRightFlat 2 n m p ∈ DualConeFlat (ForwardConeFlat 2 m) := by
  constructor
  · apply dual_of_tailMomentum
    intro i
    by_cases hi : n - i.val < n + m
    · let j : Fin (n + m) := ⟨n - i.val,hi⟩
      have he : tailMomentum (flatPoint (section43NegRevFlat 2 n
          (section43SplitLeftFlat 2 n m p))) i = tailMomentum (flatPoint p) j := by
        funext μ
        rw [left_tail hp, tailMomentum_flat, section43RawCumulativeTailMomentumCLE_apply]
        simp only [j, Nat.sub_le_iff_le_add]
      rw [he]
      exact tailMomentum_dual hp.1 j
    have he : tailMomentum (flatPoint (section43NegRevFlat 2 n
        (section43SplitLeftFlat 2 n m p))) i = 0 := by
      funext μ
      rw [left_tail hp, Pi.zero_apply]
      refine Finset.sum_eq_zero fun j _ => ite_eq_right ?_
      exact fun hn => hi ((Nat.sub_le_iff_le_add.mpr hn).trans_lt j.isLt)
    rw [he]
    simp [closedFutureCone, Spectrum.square_eq]
  apply dual_of_tailMomentum
  intro i
  rw [tailMomentum_right]
  exact tailMomentum_dual hp.1 _

end StressTensor.IsingIII.OPE.Buffered.Tube
