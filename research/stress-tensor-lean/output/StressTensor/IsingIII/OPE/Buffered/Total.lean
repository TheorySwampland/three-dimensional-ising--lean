module

public import UniqueCFT.Conformal.Spectrum.Transfer
import UniqueCFT.Conformal.Diamond.ConeProbe

/-! Strict imaginary-time cuts for ordered Euclidean products. A common
positive translation acts by the physical heat operator, whose range
is dense in the entire reconstructed Hilbert space. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.OPE.Buffered

open QFTInfra.Foundation
open QFTInfra.WightmanAxiom
open UniqueCFT UniqueCFT.GNS.Spectrum
open UniqueCFT.Diamond.Future (heater heater_apply heater_dense)

variable {E : Wick.Euclidean 2} {R : WightmanFamily 2}

/-- Heat evolution through a fixed nonnegative time preserves totality
of any generating family, including the zero-time case. -/
theorem heated_total {ι : Type*} {v : ι → GNS.space R} (hv : Wick.Total v)
    {t : ℝ} (ht : 0 ≤ t) : Wick.Total (fun i => (timeHeat R).T t (v i)) := by
  rcases ht.eq_or_lt with hz | hp
  · subst t
    simpa only [(timeHeat R).zero] using hv
  have he : Finsupp.linearCombination ℂ (fun i => (timeHeat R).T t (v i)) =
      (heater R t).toLinearMap.comp (Finsupp.linearCombination ℂ v) := by
    ext i
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, Finsupp.linearCombination_single,
      one_smul]
    exact (heater_apply R t (v i)).symm
  rw [Wick.total_iff, he]
  exact (heater_dense R hp).comp (Wick.total_iff.mp hv) (heater R t).continuous

/-- Every support in the translated word lies strictly beyond the cut. -/
theorem shiftWord_support {n : ℕ} {t : ℝ} (ht : 0 ≤ t) (u : OrderedTest n)
    (i : Fin n) (x : Point 2) (hx : x ∈ tsupport ⇑((Wick.shiftWord ht u).f i)) : t < x 0 := by
  have hp := u.positive i _ ((Wick.shift_support (u.f i) (timeShiftVec 2 t) x).mp hx)
  rw [Pi.sub_apply, Wick.timeVec_zero] at hp
  exact sub_pos.mp hp

def shiftedWords (P : Wick.Pair E R) {t : ℝ} (ht : 0 ≤ t) (u : Wick.Pair.wordIndex) :
    GNS.space R :=
  P.word (Wick.shiftWord ht u.2)

theorem shiftedWords_heat (P : Wick.Pair E R) {t : ℝ} (ht : 0 ≤ t) (u : Wick.Pair.wordIndex) :
    shiftedWords P ht u = (timeHeat R).T t (P.words u) :=
  P.word_heat ht u.2

/-- Strictly ordered Euclidean products on the far side of one common
cut already span a dense subspace of the reconstructed GNS space. -/
theorem shiftedWords_total (P : Wick.Pair E R) {t : ℝ} (ht : 0 ≤ t) :
    Wick.Total (shiftedWords P ht) := by
  rw [funext (shiftedWords_heat P ht)]
  exact heated_total P.total_words ht

end StressTensor.IsingIII.OPE.Buffered
end
