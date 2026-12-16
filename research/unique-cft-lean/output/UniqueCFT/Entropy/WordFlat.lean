module

public import UniqueCFT.Entropy.WordNet
public import UniqueCFT.Entropy.TubeExcess
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The straight table obtained from the planar contact information. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Path

variable {S : Finset Sweep.Site → ℝ} {r h : ℝ} {d : Path → Path → ℝ} {I : Path → ℝ}

/-- Identify the flat excess using the planar entropy and the strip rate.
Only the straight cuts and the zero correction need to be matched. -/
theorem FlatRule.of_contact (hs : Submodular S) (ht : TranslationInvariant S)
    (hp : ∀ t, 0 ≤ S t) (hh : 0 < h)
    (hi : ∀ m, I (flats m) = 0)
    (hc : ∀ m : ℕ, d [.flat] (flats m) = Sweep.contact S r (4*h) (4*m*h)) :
    FlatRule d I h (Sweep.excess S r) where
  cap := hi
  cut m := by
    rw [hc, Sweep.contact_eq_defect ht r (by positivity) (by positivity)]
    rw [show 4*h + 4*m*h = 4*(m+1 : ℝ)*h by ring]
  nonneg m := Sweep.excess_nonneg hs ht hp r (by positivity)

/-- The half-infinite arm may equivalently be supplied as the limit of
finite planar contacts. -/
theorem FlatRule.of_contact_limit (hs : Submodular S) (ht : TranslationInvariant S)
    (hp : ∀ t, 0 ≤ S t) (hh : 0 < h)
    (hi : ∀ m, I (flats m) = 0)
    (hc : ∀ m : ℕ, d [.flat] (flats m) = Sweep.contact S r (4*h) (4*m*h))
    {F : ℝ → ℝ} (hf : ∀ u, 0 ≤ u → Filter.Tendsto (Sweep.contact S r u)
      Filter.atTop (nhds (F u))) : FlatRule d I h F := by
  have he : ∀ u, 0 ≤ u → F u = Sweep.excess S r u := fun u hu =>
    tendsto_nhds_unique (hf u hu) (Sweep.tendsto_contact hs ht hp r hu)
  have hr := FlatRule.of_contact hs ht hp hh hi hc
  refine ⟨hi, ?_, ?_⟩
  · intro m
    rw [he _ (by positivity), he _ (by positivity), he _ (by positivity)]
    exact hr.cut m
  · intro m
    rw [he _ (by positivity)]
    exact hr.nonneg m

end UniqueCFT.Entropy.PulseWord.Path
end
