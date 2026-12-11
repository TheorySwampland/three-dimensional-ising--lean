module

public import NonGaussianQFT.Current.Trial
import NonGaussianQFT.Current.Cluster
import NonGaussianQFT.Current.Expansion

/-! The cost of restricting the vacuum current to a smaller domain.
Conditioning on the joint component leaves a common nonnegative weight and
one partition function for each exterior. This permits a quadratic comparison
without dividing by a two-source partition function. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent.Graph

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (g : Graph V E)

/-- Mass of the event that the joint component at `c` stays in `R`.
The sourced and vacuum currents may have different domains. -/
def confinedMass (D D' R : Finset V) (c d : V) : ℝ :=
  ∑ n, ∑ m, g.mass D (pair c d) n * g.mass D' 0 m *
    (if g.root c n m ⊆ R then (1 : ℝ) else 0)

private theorem confinedMass_eq_sum {D D' R : Finset V} (h : R ⊆ D) (h' : R ⊆ D')
    (c d : V) :
    g.confinedMass D D' R c d =
      ∑ I ∈ R.powerset with c ∈ I ∧ d ∈ I,
        g.doubleBlock I c (pair c d) 0 * g.Z (D \ I) 0 * g.Z (D' \ I) 0 := by
  let L := R.powerset.filter fun I => c ∈ I ∧ d ∈ I
  calc
    _ = ∑ I ∈ L, ∑ n, ∑ m, g.mass D (pair c d) n * g.mass D' 0 m *
        (if g.root c n m = I then (1 : ℝ) else 0) := by
      symm
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← Finset.mul_sum]
      by_cases hn : g.mass D (pair c d) n = 0
      · simp only [hn, zero_mul]
      have hd : d ∈ g.root c n m := g.mem_cluster.mpr
        ((g.linked_of_source (g.source_eq_of_mass_ne_zero hn)).mono Finset.subset_union_left)
      have hc : c ∈ g.root c n m := g.mem_cluster_self _ _
      simp only [Finset.sum_ite_eq, L, Finset.mem_filter, Finset.mem_powerset, hc, hd, and_true]
    _ = _ := by
      refine Finset.sum_congr rfl fun I hI => ?_
      obtain ⟨hI, hc, hd⟩ := Finset.mem_filter.mp hI
      have hR := Finset.mem_powerset.mp hI
      simpa only [add_zero, root] using! g.doubleBlock_factor hc (hR.trans h) (hR.trans h')
        (supportedIn_pair hc hd) (supportedIn_zero _) (supportedIn_zero _) (supportedIn_zero _)

private theorem confinedMass_le (R : Finset V) (c d : V) :
    g.confinedMass R R R c d ≤ g.Z R (pair c d) * g.Z R 0 := by
  unfold confinedMass Z
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun n _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun m _ => mul_le_of_le_one_right
    (mul_nonneg (g.mass_nonneg _ _ _) (g.mass_nonneg _ _ _)) (by split <;> norm_num)

private theorem confinedMass_quadratic {D R : Finset V} (h : R ⊆ D) (c d : V) :
    2 * g.Z D 0 * g.Z R 0 * g.confinedMass D R R c d ≤
      g.Z R 0 ^ 2 * g.confinedMass D D R c d + g.Z D 0 ^ 2 * g.confinedMass R R R c d := by
  rw [g.confinedMass_eq_sum h (Finset.Subset.refl _), g.confinedMass_eq_sum h h,
    g.confinedMass_eq_sum (Finset.Subset.refl _) (Finset.Subset.refl _),
    Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun I _ => ?_
  have hprod := mul_nonneg (g.doubleBlock_nonneg I c (pair c d) 0)
    (sq_nonneg (g.Z R 0 * g.Z (D \ I) 0 - g.Z D 0 * g.Z (R \ I) 0))
  linear_combination hprod

/-- The mixed-domain mass is bounded by the full-domain mass and the
unrestricted two-source partition sum. The inequality also holds when one
or both sources are outside the smaller domain. -/
theorem confinedMass_mixed_le {D R : Finset V} (h : R ⊆ D) (c d : V) :
    2 * g.Z D 0 * g.confinedMass D R R c d ≤
      g.Z R 0 * (g.confinedMass D D R c d + g.Z D 0 * g.Z D (pair c d)) := by
  have hc := (div_le_div_iff₀ (g.Z_pos R) (g.Z_pos D)).mp (g.corr_mono h c d)
  have h₁ := mul_le_mul_of_nonneg_left (g.confinedMass_le R c d) (sq_nonneg (g.Z D 0))
  have h₂ := mul_le_mul_of_nonneg_right hc (mul_nonneg (g.Z_pos D).le (g.Z_pos R).le)
  apply le_of_mul_le_mul_left _ (g.Z_pos R)
  linear_combination g.confinedMass_quadratic h c d + h₁ + h₂

end ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent.Graph
end
