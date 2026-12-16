module

public import UniqueCFT.Entropy.Curve.Reading
public import UniqueCFT.Entropy.Pinned.Profile

/-! In a common lattice frame, S P is the entropy averaged over the
values of the spins read on P.  The quantum increment and the gain
from a further classical record use the same prior in every term. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Curve

open MeasureTheory Set

variable (S : Finset Site → Finset Site → ℝ) (N : ℝ)

def pinSample (P B U V : Set ℂ) (ω : Circle × ℂ) :=
  sample (S (sites ω (magnify N P))) N B U V ω

def pinReading (P B U V : Set ℂ) :=
  ∫ ω, pinSample S N P B U V ω ∂law

def readSample (P A T : Set ℂ) (ω : Circle × ℂ) :=
  S (sites ω (magnify N P)) (sites ω (magnify N A)) -
    S (sites ω (magnify N (P ∪ T))) (sites ω (magnify N A))

def readReading (P A T : Set ℂ) :=
  ∫ ω, readSample S N P A T ω ∂law

theorem pinSample_empty (B U V : Set ℂ) (ω : Circle × ℂ) :
    pinSample S N ∅ B U V ω = sample (S ∅) N B U V ω := by
  have he : sites ω (magnify N ∅) = ∅ := by
    rw [magnify,image_empty]
    ext i
    simp only [mem_sites Bornology.isBounded_empty,notMem_empty,Finset.notMem_empty]
  rw [pinSample,he]

theorem pinReading_empty {N : ℝ} {B U V : Set ℂ} (hN : 0 < N)
    (hb : Window B) (hu : Window U) (hv : Window V) :
    pinReading S N ∅ B U V = reading (S ∅) N B U V := by
  simp only [pinReading,pinSample_empty]
  exact (sample_eq _ hN hb hu hv).2

end UniqueCFT.Entropy.Sweep.Curve
end
