module

public import IsingI.WireBound.Join
import IsingI.Ordinary.Monotone
import IsingI.Barrier.GKS

/-! Magnetization and the correlation of two box wires are increasing
under domain inclusion. The boxes may extend beyond the smaller domain. -/

@[expose] public section
noncomputable section
namespace IsingI.WireBound

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open IsingI.BoxHit (gridInclusion gridCoupling_le)

/-- A nonnegative field is preserved at every embedded site.
The magnetization is extended by zero at absent sites. -/
theorem mag_mono {S T : Finset Site} (hs : S ⊆ T) (o : Site) (r : ℕ) (t : ℝ)
    (ht : 0 ≤ t) (i : Site) : mag t S o r i ≤ mag t T o r i := by
  by_cases hi : i ∈ S
  · rw [mag_of_mem _ _ _ hi, mag_of_mem _ _ _ (hs hi)]
    exact Barrier.mean_le_of_embedding (gridInclusion hs)
      (Harnack.coupling_nonneg _) (Harnack.coupling_nonneg _)
      (boxField_nonneg ht _ _ _) (boxField_nonneg ht _ _ _)
      (gridCoupling_le hs) (fun _ => le_rfl) ⟨i, hi⟩
  · simpa only [mag, dite_eq_right hi] using mag_nonneg ht T o r i

/-- The two auxiliary vertices are fixed by the embedding. Their
correlation increases when the domain and box fields are enlarged. -/
theorem wire_mono {S T : Finset Site} (hs : S ⊆ T) (o p : Site) (r : ℕ)
    (t : ℝ) (ht : 0 ≤ t) : wire t S o p r ≤ wire t T o p r := by
  rw [wire_eq, wire_eq]
  let e := (gridInclusion hs).sumMap (Function.Embedding.refl Bool)
  refine Barrier.correlation_le_of_embedding e
    (join_nonneg (Harnack.coupling_nonneg (graph S))
      (boxField_nonneg ht S o r) (boxField_nonneg ht S p r))
    (join_nonneg (Harnack.coupling_nonneg (graph T))
      (boxField_nonneg ht T o r) (boxField_nonneg ht T p r))
    ?_ (.inr false) (.inr true)
  rintro (i | a) (j | (_ | _))
  · exact gridCoupling_le hs i j
  all_goals exact le_rfl

end IsingI.WireBound
end
