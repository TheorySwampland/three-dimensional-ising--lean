module

public import NonGaussianQFT.Current.VisitDeletion

/-!
# Two-site visit estimate

Switch at the first site, then disclose the vacuum component of the
second. The two-visit mass is the loss of a product of correlations on
the surviving graph. Each individual loss is an exact one-visit mass.
-/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent.Graph

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (g : Graph V E) {D : Finset V} {a b x y : V}

/-- Exact product loss upon disclosure of a vacuum component. -/
theorem vacuumDelete_corr_mul_corr (ha : a ∈ D) (hb : b ∈ D) (hx : x ∈ D) (hy : y ∈ D) :
    g.vacuumDelete D y (fun T => g.corrIn T a x * g.corrIn T x b) =
      g.Z D 0 ^ 2 * (g.corr D a x * g.corr D x b) - g.visitTwo D a b x y := by
  have hprod : g.Z D 0 ^ 2 * (g.corr D a x * g.corr D x b) =
      g.Z D (pair a x) * g.Z D (pair x b) := by
    have hz := g.Z_pos D
    unfold corr
    field_simp
  rw [g.vacuumDelete_eq_avoid ha hb hx hy, hprod, ← g.one_visit D a b x]
  have hswitch := g.two_visit D a b x (fun U => if y ∈ g.cluster U a then 0 else 1)
  unfold root
  rw [← hswitch]
  simp only [visitTwo, two, root, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => ?_
  by_cases h₁ : x ∈ g.cluster (occupied n ∪ occupied m) a <;>
    by_cases h₂ : y ∈ g.cluster (occupied n ∪ occupied m) a <;> simp [h₁, h₂]

/-- The loss of the two-point function on deleting a vacuum component
is exactly the product of the two correlations through the deleted site. -/
theorem vacuumDelete_corr (ha : a ∈ D) (hb : b ∈ D) (hy : y ∈ D) :
    g.vacuumDelete D y (fun T => g.corrIn T a b) =
      g.Z D 0 ^ 2 * (g.corr D a b - g.corr D a y * g.corr D y b) := by
  have hcorr (T : Finset V) : g.corr T a a = 1 := by
    rw [corr, pair_self, div_self (g.Z_pos T).ne']
  have hdup (T : Finset V) : g.corrIn T a a * g.corrIn T a b = g.corrIn T a b := by
    by_cases haT : a ∈ T <;> simp [corrIn, haT, hcorr]
  have hvisit : g.visitTwo D a b a y = g.Z D 0 ^ 2 * (g.corr D a y * g.corr D y b) := by
    have hv : g.visitTwo D a b a y = g.Z D (pair a y) * g.Z D (pair y b) := by
      simpa only [visitTwo, root, mem_cluster_self, true_and] using! g.one_visit D a b y
    rw [hv]
    have hz := g.Z_pos D
    unfold corr
    field_simp
  simpa only [hdup, hcorr, one_mul, hvisit, mul_sub] using
    g.vacuumDelete_corr_mul_corr ha hb ha hy

/-- Each factor decreases under deletion. Expanding the nonnegative
product of the two decreases bounds the loss of their product. -/
private theorem vacuumDelete_product_lower (D : Finset V) (a b x y : V) :
    g.corr D a x * g.vacuumDelete D y (fun T => g.corrIn T x b) +
      g.vacuumDelete D y (fun T => g.corrIn T a x) * g.corr D x b -
      g.vacuumDelete D y (fun _ => 1) * (g.corr D a x * g.corr D x b) ≤
    g.vacuumDelete D y (fun T => g.corrIn T a x * g.corrIn T x b) := by
  unfold vacuumDelete
  simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun S _ => ?_
  have hl := g.corrIn_le_corr (Finset.sdiff_subset (s := D) (t := S)) a x
  have hr := g.corrIn_le_corr (Finset.sdiff_subset (s := D) (t := S)) x b
  have h := mul_nonneg (mul_nonneg (g.doubleBlock_nonneg S y 0 0) (sq_nonneg (g.Z (D \ S) 0)))
    (mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr))
  linarith only [h]

/-- The two-site visit mass is at most the sum over the two orders of
the visits. The estimate includes repeated labels and zero-mass sectors. -/
theorem visitTwo_le (ha : a ∈ D) (hb : b ∈ D) (hx : x ∈ D) (hy : y ∈ D) :
    g.visitTwo D a b x y ≤ g.Z D 0 ^ 2 *
      (g.corr D a x * g.corr D x y * g.corr D y b +
       g.corr D a y * g.corr D y x * g.corr D x b) := by
  have h := g.vacuumDelete_product_lower D a b x y
  rw [g.vacuumDelete_one hy, g.vacuumDelete_corr hx hb hy, g.vacuumDelete_corr ha hx hy,
    g.vacuumDelete_corr_mul_corr ha hb hx hy] at h
  linarith only [h]

end ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent.Graph
end
