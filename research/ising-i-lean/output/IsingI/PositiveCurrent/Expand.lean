module

public import IsingI.PositiveCurrent.Identity
public import IsingI.PositiveCurrent.Independent
public import NonGaussianQFT.Current.Cluster

/-! Expansion of a marked replica by the connected component of its mark. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent.Graph

open Classical

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (g : Graph V E)

/-- Cutting the occupied edges at a prescribed root component is a bijection.
No edge across the cut is occupied, and the exterior edges are arbitrary. -/
private theorem sum_component_edges {D S : Finset V} {x : V} (hS : S ⊆ D) (hx : x ∈ S)
    (F : Finset E → ℝ) :
    (∑ U ∈ (g.edges D).powerset with g.cluster U x = S, F U) =
      ∑ A ∈ g.connEdges S, ∑ B ∈ (g.edges (D \ S)).powerset, F (A ∪ B) := by
  have split {U : Finset E} (hU : U ⊆ g.edges D) :
      g.cluster U x = S ↔ U ⊆ g.edges S ∪ g.edges (D \ S) ∧
        g.cluster (U ∩ g.edges S) x = S := by
    simpa only [Finset.union_empty] using
      g.cluster_union_eq_iff_split (W := ∅) hx hU
  have glue {U : Finset E} (hU : U ⊆ g.edges D) (hc : g.cluster U x = S) :
      U ∩ g.edges S ∪ U ∩ g.edges (D \ S) = U := by
    rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr ((split hU).mp hc).1]
  have cut {A B : Finset E} (hA : A ⊆ g.edges S) (hB : B ⊆ g.edges (D \ S)) :
      (A ∪ B) ∩ g.edges S = A ∧ (A ∪ B) ∩ g.edges (D \ S) = B := by
    have hd := g.edges_disjoint (S := S) (T := D \ S) Finset.disjoint_sdiff
    rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hA,
      Finset.disjoint_iff_inter_eq_empty.mp (hd.symm.mono_left hB), Finset.union_empty,
      Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hB,
      Finset.disjoint_iff_inter_eq_empty.mp (hd.mono_left hA), Finset.empty_union]
    exact ⟨rfl, rfl⟩
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun U => (U ∩ g.edges S, U ∩ g.edges (D \ S)))
    (fun p => p.1 ∪ p.2) ?_ ?_ ?_ ?_ ?_
  · intro U hU
    obtain ⟨hu, hc⟩ := Finset.mem_filter.mp hU
    have h := ((split (Finset.mem_powerset.mp hu)).mp hc).2
    refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr Finset.inter_subset_right, ?_⟩,
      Finset.mem_powerset.mpr Finset.inter_subset_right⟩
    intro y hy
    exact (g.cluster_eq_of_mem (h.symm ▸ hy : y ∈ g.cluster (U ∩ g.edges S) x)).trans h
  · rintro ⟨A, B⟩ hp
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hp
    obtain ⟨ha, hc⟩ := Finset.mem_filter.mp ha
    have hA := Finset.mem_powerset.mp ha
    have hB := Finset.mem_powerset.mp hb
    have hU := Finset.union_subset (hA.trans (g.edges_mono hS))
      (hB.trans (g.edges_mono Finset.sdiff_subset))
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hU,
      (split hU).mpr ⟨Finset.union_subset_union hA hB, ?_⟩⟩
    rw [(cut hA hB).1]
    exact hc x hx
  · intro U hU
    obtain ⟨hu, hc⟩ := Finset.mem_filter.mp hU
    exact glue (Finset.mem_powerset.mp hu) hc
  · rintro ⟨A, B⟩ hp
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hp
    obtain ⟨h₁, h₂⟩ := cut (Finset.mem_powerset.mp (Finset.mem_filter.mp ha).1)
      (Finset.mem_powerset.mp hb)
    exact Prod.ext h₁ h₂
  · intro U hU
    obtain ⟨hu, hc⟩ := Finset.mem_filter.mp hU
    exact congrArg F (glue (Finset.mem_powerset.mp hu) hc).symm

/-- Group an occupied edge set with one marked vertex by the component of
that vertex. The sum over marks inside the chosen component stays explicit. -/
private theorem sum_root_component (D : Finset V) (F : Finset E → V → ℝ) :
    (∑ U ∈ (g.edges D).powerset, ∑ x ∈ D, F U x) =
      ∑ S ∈ D.powerset, ∑ A ∈ g.connEdges S, ∑ B ∈ (g.edges (D \ S)).powerset,
        ∑ x ∈ S, F (A ∪ B) x := by
  rw [Finset.sum_comm]
  calc
    _ = ∑ x ∈ D, ∑ S ∈ D.powerset,
        ∑ U ∈ (g.edges D).powerset with g.cluster U x = S, F U x := by
      refine Finset.sum_congr rfl fun x hx => ?_
      exact (Finset.sum_fiberwise_of_maps_to (g := fun U => g.cluster U x)
        (fun U hU => Finset.mem_powerset.mpr
          (g.cluster_subset (Finset.mem_powerset.mp hU) hx)) (fun U => F U x)).symm
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun S hs => ?_
      have hS := Finset.mem_powerset.mp hs
      calc
        _ = ∑ x ∈ S, ∑ U ∈ (g.edges D).powerset with g.cluster U x = S, F U x := by
          refine (Finset.sum_subset hS ?_).symm
          intro x _ hx
          refine Finset.sum_eq_zero fun U hU => ?_
          exact (hx ((Finset.mem_filter.mp hU).2 ▸ g.mem_cluster_self U x)).elim
        _ = ∑ x ∈ S, ∑ A ∈ g.connEdges S, ∑ B ∈ (g.edges (D \ S)).powerset,
            F (A ∪ B) x := by
          exact Finset.sum_congr rfl fun x hx => g.sum_component_edges hS hx (fun U => F U x)
        _ = _ := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- The occupied-edge contribution including the field on its domain. -/
private def occupiedField (D : Finset V) (U : Finset E) (f : V → ℝ) (h : ℝ)
    (σ : V → Bool) : ℝ :=
  (∏ e ∈ U, g.edgeActivity e σ) * Real.exp (2*h * fieldY D f σ)

omit [Fintype V] [DecidableEq E] in
private theorem fieldWeight_sum (D : Finset V) (f : V → ℝ) (h : ℝ) (σ : V → Bool) :
    g.fieldWeight D f 2 (2*h) σ =
      ∑ U ∈ (g.edges D).powerset, g.occupiedField D U f h σ := by
  rw [fieldWeight, Real.exp_add, Real.exp_sum]
  simp only [occupiedField, ← Finset.sum_mul, ← Finset.prod_add_one, edgeActivity,
    sub_add_cancel]

private theorem spinAvg_sum {ι : Type} (s : Finset ι) (F : ι → (V → Bool) → ℝ) :
    spinAvg (fun σ => ∑ i ∈ s, F i σ) = ∑ i ∈ s, spinAvg (F i) := by
  simp only [spinAvg, div_eq_mul_inv]
  rw [Finset.sum_comm, Finset.sum_mul]

omit [DecidableEq E] in
private theorem repMoment_expand (D : Finset V) (f : V → ℝ) (h : ℝ) (n : ℕ) :
    g.repMoment f h n D = ∑ U ∈ (g.edges D).powerset,
      spinAvg fun σ => g.occupiedField D U f h σ * fieldY D f σ ^ n := by
  simp only [repMoment, fieldWeight_sum, Finset.sum_mul]
  exact spinAvg_sum _ (fun U σ => g.occupiedField D U f h σ * fieldY D f σ ^ n)

private theorem avg_mark (D : Finset V) (f : V → ℝ) (W : (V → Bool) → ℝ) :
    spinAvg (fun σ => W σ * fieldY D f σ) =
      ∑ x ∈ D, spinAvg fun σ => W σ * (f x * DSS.sgn (σ x)) := by
  simp only [fieldY, Finset.mul_sum]
  exact spinAvg_sum _ (fun x σ => W σ * (f x * DSS.sgn (σ x)))

omit [Fintype V] [DecidableEq V] in
private theorem fieldY_local {D : Finset V} (f : V → ℝ) {σ τ : V → Bool}
    (h : ∀ v ∈ D, σ v = τ v) : fieldY D f σ = fieldY D f τ := by
  exact Finset.sum_congr rfl fun v hv => by rw [h v hv]

omit [Fintype V] [DecidableEq E] in
private theorem occupiedField_local {D : Finset V} {U : Finset E} (hU : U ⊆ g.edges D)
    (f : V → ℝ) (h : ℝ) (σ τ : V → Bool) (heq : ∀ v ∈ D, σ v = τ v) :
    g.occupiedField D U f h σ = g.occupiedField D U f h τ := by
  rw [occupiedField, occupiedField, fieldY_local f heq]
  refine congrArg (· * _) (Finset.prod_congr rfl ?_)
  intro e he
  obtain ⟨hl, hr⟩ := g.mem_edges.mp (hU he)
  simp only [edgeActivity, heq _ hl, heq _ hr]

omit [Fintype V] in
private theorem occupiedField_split {D S : Finset V} {A B : Finset E}
    (hS : S ⊆ D) (hA : A ⊆ g.edges S) (hB : B ⊆ g.edges (D \ S))
    (f : V → ℝ) (h : ℝ) (σ : V → Bool) :
    g.occupiedField D (A ∪ B) f h σ =
      g.occupiedField S A f h σ * g.occupiedField (D \ S) B f h σ := by
  have hy : fieldY D f σ = fieldY S f σ + fieldY (D \ S) f σ := by
    unfold fieldY
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hS]
  have hd := (g.edges_disjoint (S := S) (T := D \ S) Finset.disjoint_sdiff).mono hA hB
  simp only [occupiedField, Finset.prod_union hd, hy, mul_add, Real.exp_add]
  ac_rfl

private theorem avg_component_split {D S : Finset V} {A B : Finset E}
    (hS : S ⊆ D) (hA : A ⊆ g.edges S) (hB : B ⊆ g.edges (D \ S))
    (f : V → ℝ) (h : ℝ) :
    spinAvg (fun σ => g.occupiedField D (A ∪ B) f h σ * fieldY S f σ) =
      spinAvg (fun σ => g.occupiedField S A f h σ * fieldY S f σ) *
        spinAvg (g.occupiedField (D \ S) B f h) := by
  rw [← spinAvg_mul_of_disjoint (S := S) (T := D \ S) Finset.disjoint_sdiff
    (fun σ τ heq => congrArg₂ (· * ·) (g.occupiedField_local hA f h σ τ heq)
      (fieldY_local f heq)) (g.occupiedField_local hB f h)]
  refine congrArg spinAvg (funext fun σ => ?_)
  rw [g.occupiedField_split hS hA hB]
  ac_rfl

/-- Marking a single copy of the field singles out one connected component.
Summing its marked weight against the unrestricted exterior is subset
convolution, with the same doubled field on both domains. -/
theorem repMoment_first (f : V → ℝ) (h : ℝ) :
    g.repMoment f h 1 = conv (g.connMoment f h 1) (g.repMoment f h 0) := by
  funext D
  rw [g.repMoment_expand]
  simp only [pow_one]
  calc
    _ = ∑ S ∈ D.powerset, ∑ A ∈ g.connEdges S, ∑ B ∈ (g.edges (D \ S)).powerset,
        spinAvg (fun σ => g.occupiedField D (A ∪ B) f h σ * fieldY S f σ) := by
      simp_rw [avg_mark]
      exact g.sum_root_component D (fun U x =>
        spinAvg fun σ => g.occupiedField D U f h σ * (f x * DSS.sgn (σ x)))
    _ = _ := by
      unfold conv
      refine Finset.sum_congr rfl fun S hS => ?_
      rw [connMoment, g.repMoment_expand, Finset.sum_mul_sum]
      simp only [pow_zero, pow_one, mul_one]
      refine Finset.sum_congr rfl fun A hA => Finset.sum_congr rfl fun B hB => ?_
      exact g.avg_component_split (Finset.mem_powerset.mp hS)
        (Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1) (Finset.mem_powerset.mp hB) f h

end ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent.Graph
end
