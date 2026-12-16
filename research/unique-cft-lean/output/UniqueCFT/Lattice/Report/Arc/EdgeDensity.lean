module

public import UniqueCFT.Lattice.Report.Arc.TestBand
public import UniqueCFT.Lattice.Report.Arc.Exchange
public import UniqueCFT.Lattice.Report.Arc.TransportDensity
import Mathlib.Tactic.Abel

/-! The local first-difference and second-difference contributions to
the marked commutator vanish. Opposite offsets in a report cell are
paired before applying any estimate. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc

open QFTModel.Ising3D Null Filter Rigidity.Profile
open scoped TensorProduct Topology

variable {B H Y : Type} [CommRing B] [Algebra ℝ B] [AddCommGroup H] [Module ℝ H]
    {n : ℕ} (hn : 2 ≤ n) (L : Local B Y →ₗ[B] Mark B H)
    (l : Mark B H →ₗ[ℝ] ℝ) (J : Local B Y)

def sample (Z : Local B Y) (z : Site) := l (pairAt L J Z z)

theorem sample_sub (X Y' : Local B Y) (z : Site) :
    sample L l J (X-Y') z = sample L l J X z - sample L l J Y' z := by
  simp only [sample,pairAt,map_sub]

theorem sample_shift (X : Local B Y) (s z : Site) :
    sample L l J (shiftA B Y s X) z = sample L l J X (z+s) := by
  simp only [sample,pairAt,shift_shift]

theorem density_term (i : Fin 3) (Z U : Local B Y)
    (hz : BandDecay n 2 (sample L l J Z)) (hu : BandDecay n 1 (sample L l J U)) :
    Tendsto (fun j => weigh (taper hn j 0)
      (sample L l J (delta i Z + (delta i U - (U - shiftA B Y (-axis i) U)))))
      atTop (𝓝 0) := by
  have ht := (test_first hn (-realPoint (axis i)) hz).add (test_second hn (realPoint (axis i)) hu)
  rw [add_zero] at ht
  refine ht.congr fun j => ?_
  have he (z : Site) :
      sample L l J (delta i Z + (delta i U - (U - shiftA B Y (-axis i) U))) z =
      (sample L l J Z (z+axis i) - sample L l J Z z) +
      ((sample L l J U (z+axis i) - sample L l J U z) -
        (sample L l J U z - sample L l J U (z+(-axis i)))) := by
    simp only [sample,pairAt,delta,map_add,map_sub,shift_shift]
  rw [funext he,weigh_add,weigh_sub,weigh_sub,weigh_sub,weigh_sub,
    weigh_shift,weigh_shift,weigh_shift,real_neg,neg_neg]
  abel

theorem density_limit (W : Local B Y) (Z U : Fin 3 → Local B Y)
    (he : W = ∑ i, (delta i (Z i) + (delta i (U i) - (U i - shiftA B Y (-axis i) (U i)))))
    (hz : ∀ i, BandDecay n 2 (sample L l J (Z i)))
    (hu : ∀ i, BandDecay n 1 (sample L l J (U i))) :
    Tendsto (fun j => l (weigh (taper hn j 0) (pairAt L J W))) atTop (𝓝 0) := by
  have ht := tendsto_finsetSum Finset.univ (fun i _ => density_term hn L l J i _ _ (hz i) (hu i))
  rw [Finset.sum_const_zero] at ht
  refine ht.congr fun j => ?_
  rw [he,weigh_map]
  unfold sample pairAt
  simp only [map_sum,weigh_sum]

theorem cell_limit (ho : Odd n) (R : Module.End B (Local B Y)) (V : Local B Y)
    (hf : ∀ s ∈ Seam.cell n 0,
      BandDecay n 2 (sample L l J (R (shiftA B Y s V) - R (shiftA B Y (-s) V))) ∧
      BandDecay n 1 (sample L l J (R (shiftA B Y s V)))) :
    Tendsto (fun j => l (∑ s ∈ Seam.cell n 0,
      (weigh (taper hn j 0) (pairAt L J (R (shiftA B Y s V))) -
        weigh (cellWeight (show 0 < n by omega) (taper hn (j+1) 0) s)
          (pairAt L J (R (shiftA B Y s V)))))) atTop (𝓝 0) := by
  let F (s : Site) := sample L l J (R (shiftA B Y s V))
  have ht := test_cell hn F (fun s hs => ⟨by
    rw [← show sample L l J (R (shiftA B Y s V) - R (shiftA B Y (-s) V)) =
      (fun z => F s z - F (-s) z) from funext (sample_sub _ _ _ _ _)]
    exact (hf s hs).1, (hf _ (cell_neg ho hs)).2⟩) (cell_neg_sum ho)
  refine ht.congr fun j => ?_
  simp only [map_sum,map_sub,weigh_map]
  rfl

end UniqueCFT.Report.Arc
end
