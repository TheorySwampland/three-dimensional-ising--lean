module

public import NonGaussianQFT.Current.Avoid

/-!
# Normalized observables of the complete source component

The two vacuum partition sums normalize the entire sector. A missing
endpoint gives zero mass, and a visit to a vertex outside the domain is
impossible. Thus all source identities are valid for arbitrary labels.
-/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent.Graph

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (g : Graph V E) {D W : Finset V} {x y w z : V} {F G : Finset V → ℝ}

/-- A comparison need only hold on sets inside the domain containing
both source labels. -/
theorem sourced_mono_on (hFG : ∀ K ⊆ D, x ∈ K → y ∈ K → F K ≤ G K) :
    g.sourced D x y F ≤ g.sourced D x y G := by
  unfold sourced
  split
  · rename_i hxy
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
    refine Finset.sum_le_sum fun n _ => Finset.sum_le_sum fun m _ => ?_
    by_cases hn : g.mass D (pair x y) n = 0
    · simp [hn]
    by_cases hm : g.mass D 0 m = 0
    · simp [hm]
    have hu := Finset.union_subset (g.occupied_subset_of_mass_ne_zero hn)
      (g.occupied_subset_of_mass_ne_zero hm)
    have hlink := g.linked_of_source (g.source_eq_of_mass_ne_zero hn)
    exact mul_le_mul_of_nonneg_left
      (hFG _ (g.cluster_subset hu hxy.1) (g.mem_cluster_self _ _)
        (g.mem_cluster.mpr (hlink.mono Finset.subset_union_left)))
      (mul_nonneg (g.mass_nonneg _ _ _) (g.mass_nonneg _ _ _))
  · exact le_rfl

theorem sourced_mono (hFG : ∀ K, F K ≤ G K) :
    g.sourced D x y F ≤ g.sourced D x y G :=
  g.sourced_mono_on fun K _ _ _ => hFG K

theorem sourced_congr_on (hFG : ∀ K ⊆ D, x ∈ K → y ∈ K → F K = G K) :
    g.sourced D x y F = g.sourced D x y G :=
  le_antisymm (g.sourced_mono_on fun K h hx hy => (hFG K h hx hy).le)
    (g.sourced_mono_on fun K h hx hy => (hFG K h hx hy).ge)

@[simp] theorem sourced_zero (D : Finset V) (x y : V) :
    g.sourced D x y (fun _ => 0) = 0 := by simp [sourced, two]

theorem sourced_nonneg (hF : ∀ K, 0 ≤ F K) : 0 ≤ g.sourced D x y F := by
  rw [← g.sourced_zero D x y]
  exact g.sourced_mono hF

theorem sourced_one (D : Finset V) (x y : V) :
    g.sourced D x y (fun _ => 1) = g.corrIn D x y := by
  unfold sourced corrIn
  split
  · rw [g.two_const_one, corr]
    have hz := g.Z_pos D
    field_simp
  · rfl

/-- Exact one-site mass, with normalization unchanged at coincident labels. -/
theorem sourced_visit (D : Finset V) (x y z : V) :
    g.sourced D x y (fun K => if z ∈ K then 1 else 0) = g.corrIn D x z * g.corrIn D z y := by
  by_cases hz : z ∈ D
  · by_cases hx : x ∈ D <;> by_cases hy : y ∈ D <;>
      simp [sourced, corrIn, hx, hy, hz, g.one_visit, corr, div_mul_div_comm, sq]
  · have he : g.sourced D x y (fun K => if z ∈ K then 1 else 0) = g.sourced D x y (fun _ => 0) :=
      g.sourced_congr_on fun _ hK _ _ => ite_eq_right (fun h => hz (hK h))
    simp [he, corrIn, hz]

/-- The two-site mass is bounded by the contributions of the two orders
in which the marked sites may be visited. -/
theorem sourced_visitTwo_le (D : Finset V) (x y z w : V) :
    g.sourced D x y (fun K => if z ∈ K ∧ w ∈ K then 1 else 0) ≤
      g.corrIn D x z * g.corrIn D z w * g.corrIn D w y +
      g.corrIn D x w * g.corrIn D w z * g.corrIn D z y := by
  by_cases hall : x ∈ D ∧ y ∈ D ∧ z ∈ D ∧ w ∈ D
  · obtain ⟨hx, hy, hz, hw⟩ := hall
    simp only [sourced, corrIn, hx, hy, hz, hw, and_self, ite_true]
    exact (div_le_iff₀ (sq_pos_of_pos (g.Z_pos D))).mpr
      ((g.visitTwo_le hx hy hz hw).trans_eq (mul_comm _ _))
  · have he : g.sourced D x y (fun K => if z ∈ K ∧ w ∈ K then 1 else 0) =
        g.sourced D x y (fun _ => 0) := by
      refine g.sourced_congr_on fun K hk hx hy => ite_eq_right ?_
      rintro ⟨hz, hw⟩
      exact hall ⟨hk hx, hk hy, hk hz, hk hw⟩
    rw [he, g.sourced_zero]
    exact add_nonneg
      (mul_nonneg (mul_nonneg (g.corrIn_nonneg _ _ _) (g.corrIn_nonneg _ _ _))
        (g.corrIn_nonneg _ _ _))
      (mul_nonneg (mul_nonneg (g.corrIn_nonneg _ _ _) (g.corrIn_nonneg _ _ _))
        (g.corrIn_nonneg _ _ _))

/-- Under two sourceless currents the connection probability is the
square of the spin correlation. -/
theorem vacuum_visit (hw : w ∈ D) (hz : z ∈ D) :
    g.two D 0 0 (fun n m => if z ∈ g.root w n m then 1 else 0) / g.Z D 0 ^ 2 =
      g.corrIn D w z ^ 2 := by
  simpa only [sourced, pair_self, corrIn, hw, hz, and_self, ite_true, corr, pair_comm z w, sq]
    using g.sourced_visit D w w z

/-- The explicit vacancy weights give the law of the deleted set for
two vacuum currents. -/
theorem vacancy_eq_two (hw : W ⊆ D) (F : Finset V → ℝ) :
    (∑ U ∈ D.powerset with W ⊆ U, g.vacancy D W U * F U) =
      g.two D 0 0 (fun n m => F (g.reached (occupied n ∪ occupied m) W)) / g.Z D 0 ^ 2 := by
  have hconst (T : Finset V) (c : ℝ) : g.two T 0 0 (fun _ _ => c) = g.Z T 0 ^ 2 * c := by
    rw [sq, ← g.two_const_one]
    simp only [two, Finset.sum_mul, mul_one]
  rw [g.two_vacuum_reached hw (fun S _ _ => F S), Finset.sum_div]
  refine Finset.sum_congr rfl fun U _ => ?_
  rw [hconst, vacancy, div_pow]
  ring

/-- The single-mark deletion set contains the second site with probability
equal to the square of the spin correlation. -/
theorem vacancy_visit (hw : w ∈ D) (hz : z ∈ D) :
    (∑ U ∈ D.powerset with {w} ⊆ U, g.vacancy D {w} U * (if z ∈ U then 1 else 0)) =
      g.corrIn D w z ^ 2 := by
  rw [g.vacancy_eq_two (Finset.singleton_subset_iff.mpr hw) (fun U => if z ∈ U then 1 else 0)]
  simpa only [reached_singleton, root] using! g.vacuum_visit hw hz

end ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent.Graph
end
