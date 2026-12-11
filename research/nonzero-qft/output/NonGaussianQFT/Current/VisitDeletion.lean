module

public import NonGaussianQFT.Current.Cluster
public import NonGaussianQFT.Current.Expansion
public import NonGaussianQFT.Current.PairingVisit

/-!
# Deleting a complete component of two sourceless currents

When a disclosed component avoids the prescribed sources, both currents
inside it are sourceless. On its complement the two source sectors retain
their original partition sums. This gives a change of measure using only
the strictly positive sourceless partition sum in the denominator.
-/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent.Graph

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (g : Graph V E)

/-- Correlation on the surviving graph, set to zero if either labelled
vertex was deleted. This convention matters for equal labels. -/
def corrIn (T : Finset V) (a b : V) : ℝ :=
  if a ∈ T ∧ b ∈ T then g.corr T a b else 0

theorem corrIn_nonneg (T : Finset V) (a b : V) : 0 ≤ g.corrIn T a b := by
  unfold corrIn
  split
  · exact g.corr_nonneg _ _ _
  · exact le_rfl

theorem corrIn_le_corr {T D : Finset V} (h : T ⊆ D) (a b : V) :
    g.corrIn T a b ≤ g.corr D a b := by
  unfold corrIn
  split
  · exact g.corr_mono h a b
  · exact g.corr_nonneg _ _ _

/-- Unnormalized expectation of an observable of the surviving vertex set
after deleting the component of `y` in a pair of sourceless currents. -/
def vacuumDelete (D : Finset V) (y : V) (F : Finset V → ℝ) : ℝ :=
  ∑ S ∈ D.powerset with y ∈ S, g.doubleBlock S y 0 0 * g.Z (D \ S) 0 ^ 2 * F (D \ S)

variable {D : Finset V} {a b x y : V}

/-- Partition the two-current sum by the exact joint component of a vertex. -/
theorem two_root_sum (hy : y ∈ D) (p q : Source V) (F : Finset V → ℝ) :
    g.two D p q (fun n m => F (g.root y n m)) =
      ∑ S ∈ D.powerset with y ∈ S,
        g.two D p q (fun n m => if g.root y n m = S then 1 else 0) * F S := by
  let C := D.powerset.filter fun S => y ∈ S
  simp only [two, Finset.sum_mul]
  rw [Finset.sum_comm (s := C)]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Finset.sum_comm (s := C)]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases hn : g.mass D p n = 0
  · simp [hn]
  by_cases hm : g.mass D q m = 0
  · simp [hm]
  have hr : g.root y n m ∈ C := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, g.mem_cluster_self _ y⟩
    exact g.cluster_subset (Finset.union_subset (g.occupied_subset_of_mass_ne_zero hn)
      (g.occupied_subset_of_mass_ne_zero hm)) hy
  simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, ite_eq_left hr]

/-- On an event where the surviving vertices support both sources,
replace the original currents by a vacuum pair and weight the surviving
graph by its two partition ratios. -/
theorem two_eq_vacuumDelete {p q : Source V} (hy : y ∈ D) (F : Finset V → ℝ)
    (hs : ∀ T ⊆ D, F T ≠ 0 → SupportedIn p T ∧ SupportedIn q T) :
    g.two D p q (fun n m => F (D \ g.root y n m)) =
      g.vacuumDelete D y (fun T => F T * (g.Z T p / g.Z T 0) * (g.Z T q / g.Z T 0)) := by
  rw [g.two_root_sum hy p q (fun S => F (D \ S)), vacuumDelete]
  refine Finset.sum_congr rfl fun S hS => ?_
  obtain ⟨hsub, hyS⟩ := Finset.mem_filter.mp hS
  have hSD := Finset.mem_powerset.mp hsub
  by_cases hz : F (D \ S) = 0
  · simp [hz]
  obtain ⟨hp, hq⟩ := hs _ Finset.sdiff_subset hz
  have hfactor : g.two D p q (fun n m => if g.root y n m = S then 1 else 0) =
      g.doubleBlock S y 0 0 * g.Z (D \ S) p * g.Z (D \ S) q := by
    simpa only [two, root, zero_add] using!
      g.doubleBlock_factor hyS hSD hSD (supportedIn_zero S) hp (supportedIn_zero S) hq
  rw [hfactor]
  have hz0 := g.Z_pos (D \ S)
  field_simp

/-- The sum over disclosed components realizes deletion in the vacuum pair. -/
theorem vacuumDelete_eq_two (hy : y ∈ D) (F : Finset V → ℝ) :
    g.vacuumDelete D y F = g.two D 0 0 (fun n m => F (D \ g.root y n m)) := by
  have hdiv (T : Finset V) : g.Z T 0 / g.Z T 0 = 1 := div_self (g.Z_pos T).ne'
  rw [g.two_eq_vacuumDelete hy F (fun T _ _ => ⟨supportedIn_zero T, supportedIn_zero T⟩)]
  simp only [hdiv, mul_one]

theorem vacuumDelete_one (hy : y ∈ D) :
    g.vacuumDelete D y (fun _ => 1) = g.Z D 0 ^ 2 := by
  rw [g.vacuumDelete_eq_two hy, two_const_one, sq]

/-- After switching at `x`, the two pairs of source labels belong to
one component. Avoiding `y` is equivalent to all three labels surviving
deletion of its component, even if some of the labels coincide. -/
theorem vacuumDelete_eq_avoid (ha : a ∈ D) (hb : b ∈ D) (hx : x ∈ D) (hy : y ∈ D) :
    g.vacuumDelete D y (fun T => g.corrIn T a x * g.corrIn T x b) =
      g.two D (pair a x) (pair x b) (fun n m => if y ∈ g.root a n m then 0 else 1) := by
  let F (T : Finset V) : ℝ := if a ∈ T ∧ x ∈ T ∧ b ∈ T then 1 else 0
  have hs (T : Finset V) (_ : T ⊆ D) (h : F T ≠ 0) :
      SupportedIn (pair a x) T ∧ SupportedIn (pair x b) T := by
    obtain ⟨haT, hxT, hbT⟩ : a ∈ T ∧ x ∈ T ∧ b ∈ T := by simpa [F] using h
    exact ⟨supportedIn_pair haT hxT, supportedIn_pair hxT hbT⟩
  have he (T : Finset V) : g.corrIn T a x * g.corrIn T x b =
      F T * (g.Z T (pair a x) / g.Z T 0) * (g.Z T (pair x b) / g.Z T 0) := by
    by_cases haT : a ∈ T <;> by_cases hxT : x ∈ T <;> by_cases hbT : b ∈ T <;>
      simp [corrIn, corr, F, haT, hxT, hbT]
  simp_rw [he]
  rw [← g.two_eq_vacuumDelete hy F hs]
  unfold two
  refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => ?_
  by_cases hn : g.mass D (pair a x) n = 0
  · simp [hn]
  by_cases hm : g.mass D (pair x b) m = 0
  · simp [hm]
  let U := occupied n ∪ occupied m
  have hax : g.Linked U a x := (g.linked_of_source (g.source_eq_of_mass_ne_zero hn)).mono
    Finset.subset_union_left
  have hxb : g.Linked U x b := (g.linked_of_source (g.source_eq_of_mass_ne_zero hm)).mono
    Finset.subset_union_right
  have hmem {v : V} (h : g.Linked U a v) : v ∈ g.root y n m ↔ y ∈ g.root a n m := by
    rw [root, root, mem_cluster, mem_cluster]
    exact ⟨fun hv => h.trans hv.symm, fun hy' => hy'.symm.trans h⟩
  by_cases h : y ∈ g.root a n m <;>
    simp [F, ha, hx, hb, hmem (Linked.refl g U a), hmem hax, hmem (hax.trans hxb), h]

end ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent.Graph
end
