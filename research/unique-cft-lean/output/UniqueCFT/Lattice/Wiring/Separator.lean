module

public import UniqueCFT.Lattice.Wiring.Pair
public import IsingI.WireBound.Geometry
import IsingI.Harnack.Cut
import IsingI.Harnack.Separator
import IsingI.Barrier.Response

/-!
# A separator for arbitrary field profiles

Inside and outside profiles can have unrelated supports and strengths.
The comparison uses the ordinary graph on the separator, without wiring
either profile when estimating the lower bound.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Wiring

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid DSS
open IsingI WireBound

private def inside (T : Finset Site) (o : Site) (s : ℕ) : Set (↥T ⊕ Bool) :=
  {x | Sum.elim (fun i : ↥T => latticeRadius (i.val - o) < s) (fun a => a = false) x}

private def sphere (T : Finset Site) (o : Site) (s : ℕ) : Set (↥T ⊕ Bool) :=
  {x | Sum.elim (fun i : ↥T => latticeRadius (i.val - o) = s) (fun _ : Bool => False) x}

/-- A small response to the inner field absorbs the correction from the
two-wire graph. Only an upper bound on the outer response is required. -/
theorem wirePair_le_of_sphere {T : Finset Site} {o : Site} {s : ℕ}
    {h k : ↥T → ℝ} (hh : 0 ≤ h) (hk : 0 ≤ k)
    (hin : ∀ i : ↥T, s < latticeRadius (i.val - o) → h i = 0)
    (hout : ∀ i : ↥T, latticeRadius (i.val - o) < s → k i = 0)
    {u M : ℝ} (hu : 0 < u) (hM : 0 ≤ M)
    (hl : ∀ i j : Site, latticeRadius (i - o) = s → latticeRadius (j - o) = s →
      16 * u ^ 2 ≤ G T i j)
    (ha : ∀ i : ↥T, latticeRadius (i.val - o) = s →
      mean (Harnack.coupling (graph T)) h i ≤ u)
    (hb : ∀ i : ↥T, latticeRadius (i.val - o) = s →
      mean (Harnack.coupling (graph T)) k i ≤ M) :
    u * wirePair (Harnack.coupling (graph T)) h k ≤ M := by
  have hJ := Harnack.coupling_nonneg (graph T)
  have hresp : Harnack.Response (↥T ⊕ Bool) := fun hJ hu hv hs => Barrier.response hJ hu hv hs
  rw [wirePair_eq_join]
  obtain ⟨hg, hg'⟩ := pair_range hJ hh hk
  refine absorb_double hu hg' hM ?_
  refine Harnack.split_bound hresp (join_nonneg hJ hh hk)
    (F := sphere T o s) (a := .inr false) (b := .inr true) not_false not_false
    ⟨inside T o s, rfl, (by decide : true ≠ false), ?_⟩
    (by positivity) (by positivity) (by positivity) ?_ ?_ ?_
  · rintro (i | a) (j | b) hi hj _ hjf
    · exact Harnack.cut o s i j hi (lt_of_le_of_ne (not_lt.mp hj) (fun e => hjf e.symm))
    · cases b
      · exact (hj rfl).elim
      · exact ⟨hout i hi, rfl⟩
    · change a = false at hi
      subst a
      exact ⟨rfl, hin j (lt_of_le_of_ne (not_lt.mp hj) (fun e => hjf e.symm))⟩
    · exact ⟨rfl, rfl⟩
  · rintro (i | a) hi (j | b) hj
    · have h := hl i.val j.val hi hj
      rw [← Harnack.grid_correlation T i j] at h
      exact h.trans (ordinary_le_join hJ hh hk i j)
    all_goals contradiction
  · rintro (i | a) hi
    · exact (two_upper hJ hh hk i).1.trans (add_le_add (ha i hi)
        (mul_le_mul_of_nonneg_left (hb i hi) hg))
    · exact False.elim hi
  · rintro (i | a) hi
    · exact (two_upper hJ hh hk i).2.trans (add_le_add (hb i hi)
        (mul_le_mul_of_nonneg_left (ha i hi) hg))
    · exact False.elim hi

end UniqueCFT.Wiring
end
