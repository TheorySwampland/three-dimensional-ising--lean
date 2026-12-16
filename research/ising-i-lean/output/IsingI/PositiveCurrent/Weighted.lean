module

public import IsingI.PositiveCurrent.Basic
import NonGaussianQFT.Current.Fourth

/-! A weighted anti-bubble bound on each remaining domain. Multiplying the
inverse-square visit weight by the prescribed site weight gives one such
factor in the hit estimate and two in the visit second moment. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent.Graph

open Classical

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (g : Graph V E)

/-- Sum the four source labels while keeping the visit vertex fixed.
The three possible pairings become equal after relabeling. -/
private theorem hit_at_vertex (D S : Finset V) (f : V → ℝ) (hf : ∀ i ∈ S, 0 ≤ f i) (x : V) :
    2 * g.potential D S f x ^ 2 ≤ 3 * (g.visitWeight D S f x *
      quartetSum S f (fun i j k l => g.hitAt D i j k l x)) := by
  let u (i : V) := g.Z D (pair i x)
  let F (i j k l : V) := g.hitAt D i j k l x
  have h := quartetSum_mono S f (fun i j k l => u i * u j * u k * u l * 2)
    (fun i j k l => F i j k l + F i k j l + F i l j k) hf (fun i _ j _ k _ l _ => by
      dsimp only [u, F]
      rw [mul_comm _ (2 : ℝ), pair_comm j x, pair_comm k x, pair_comm l x]
      exact g.le_hitAt D i j k l x)
  rw [quartetSum_mul, quartetSum_prod, quartetSum_add, quartetSum_add,
    quartetSum_swap S f F, quartetSum_cycle S f F] at h
  have he : g.visitWeight D S f x * (g.potential D S f x ^ 4 * 2) =
      2 * g.potential D S f x ^ 2 := by
    unfold visitWeight
    by_cases hz : g.potential D S f x = 0
    · simp [hz]
    field_simp
  rw [← he]
  apply (mul_le_mul_of_nonneg_left h (g.visitWeight_nonneg D S f x)).trans_eq
  dsimp only [F]
  ring

/-- Summing the two possible visit orders leaves one potential at each
vertex and exactly one two-point kernel between them. -/
private theorem visit_pair_bound (D S : Finset V) (hS : S ⊆ D) (f : V → ℝ)
    (hf : ∀ i ∈ S, 0 ≤ f i) {x y : V} (hx : x ∈ S) (hy : y ∈ S) :
    0 ≤ bilinearSum S f (fun i j => g.visitTwo D i j x y) ∧
    bilinearSum S f (fun i j => g.visitTwo D i j x y) ≤
      2 * g.corr D x y * g.potential D S f x * g.potential D S f y := by
  constructor
  · refine Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun j hj =>
      mul_nonneg (mul_nonneg (hf _ hi) (hf _ hj)) ?_
    unfold visitTwo two
    refine Finset.sum_nonneg fun n _ => Finset.sum_nonneg fun m _ =>
      mul_nonneg (mul_nonneg (g.mass_nonneg _ _ _) (g.mass_nonneg _ _ _)) ?_
    dsimp only
    split <;> norm_num
  let u (i v : V) := f i * g.Z D (pair i v)
  have hsymm (i j : V) : g.corr D i j = g.corr D j i := by
    unfold corr
    rw [pair_comm i j]
  calc
    _ ≤ ∑ i ∈ S, ∑ j ∈ S, g.corr D x y * (u i x * u j y + u i y * u j x) := by
      refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj =>
        (mul_le_mul_of_nonneg_left (g.visitTwo_le (hS hi) (hS hj) (hS hx) (hS hy))
          (mul_nonneg (hf _ hi) (hf _ hj))).trans_eq ?_
      dsimp only [u]
      rw [hsymm y x, hsymm y j, hsymm x j, g.Z_pair_eq D i x, g.Z_pair_eq D i y,
        g.Z_pair_eq D j x, g.Z_pair_eq D j y]
      ring
    _ = _ := by
      simp only [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul]
      change g.corr D x y * (g.potential D S f x * g.potential D S f y +
        g.potential D S f y * g.potential D S f x) = _
      ring

/-- Cancellation in the second moment also works at vertices of zero
potential, whose visit weight is zero. -/
private theorem visit_pair_cancel (D S : Finset V) (hS : S ⊆ D) (f : V → ℝ)
    (hf : ∀ i ∈ S, 0 ≤ f i) {x y : V} (hx : x ∈ S) (hy : y ∈ S) :
    g.visitWeight D S f x * g.visitWeight D S f y *
      bilinearSum S f (fun i j => g.visitTwo D i j x y) ^ 2 ≤ 4 * g.corr D x y ^ 2 := by
  obtain ⟨hn, hu⟩ := g.visit_pair_bound D S hS f hf hx hy
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn hu 2)
    (mul_nonneg (g.visitWeight_nonneg D S f x) (g.visitWeight_nonneg D S f y))).trans
  unfold visitWeight
  by_cases hx0 : g.potential D S f x = 0
  · simp only [hx0, mul_zero, zero_mul, zero_pow (by decide : 2 ≠ 0)]
    positivity
  by_cases hy0 : g.potential D S f y = 0
  · simp only [hy0, mul_zero, zero_pow (by decide : 2 ≠ 0)]
    positivity
  apply le_of_eq
  field_simp
  ring

/-- Weighted version of the finite-graph potential estimate. The vertex
weights are independent of the source test, which may have zeros. -/
theorem potential_sq_sum_bound_weighted (D S : Finset V) (hS : S ⊆ D) (f a : V → ℝ)
    (hf : ∀ i ∈ S, 0 ≤ f i) (ha : ∀ i ∈ S, 0 ≤ a i) :
    (∑ x ∈ S, a x * g.potential D S f x ^ 2)^2 ≤
      9 * (∑ x ∈ S, ∑ y ∈ S, a x * a y * g.corr D x y ^ 2) *
        (3 * bilinearSum S f (g.corr D)^2 - g.fourthMoment D S f) * g.Z D 0 ^ 4 := by
  let w (x : V) := a x * g.visitWeight D S f x
  have hw : ∀ i ∈ S, 0 ≤ w i :=
    fun i hi => mul_nonneg (ha i hi) (g.visitWeight_nonneg _ _ _ _)
  have hhit : 2 * (∑ x ∈ S, a x * g.potential D S f x ^ 2) ≤
      3 * g.weightedHit D S f w := by
    unfold weightedHit
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun x hx => ?_
    rw [mul_left_comm (2 : ℝ)]
    exact (mul_le_mul_of_nonneg_left (g.hit_at_vertex D S f hf x) (ha x hx)).trans_eq
      (by unfold w; ring)
  have hvisit : g.visitMoment D S f w ≤
      4 * ∑ x ∈ S, ∑ y ∈ S, a x * a y * g.corr D x y ^ 2 := by
    unfold visitMoment
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x hx => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y hy => ?_
    unfold w
    rw [mul_mul_mul_comm (a x) _ (a y), mul_assoc, mul_left_comm (4 : ℝ)]
    exact mul_le_mul_of_nonneg_left (g.visit_pair_cancel D S hS f hf hx hy)
      (mul_nonneg (ha x hx) (ha y hy))
  have hnonneg : 0 ≤ g.visitMoment D S f w :=
    Finset.sum_nonneg fun x hx => Finset.sum_nonneg fun y hy =>
      mul_nonneg (mul_nonneg (hw x hx) (hw y hy)) (sq_nonneg _)
  have htot := g.totalHit_le_of_joinedMass D S f hf (fun _ hi _ hj _ hk _ hl =>
    g.hitMass_le (hS hi) (hS hj) (hS hk) (hS hl))
  have hcs := (g.weightedHit_sq_le D S f w hf).trans
    (mul_le_mul htot hvisit hnonneg ((g.totalHit_nonneg D S f hf).trans htot))
  have h₀ : 0 ≤ 2 * (∑ x ∈ S, a x * g.potential D S f x ^ 2) :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun x hx => mul_nonneg (ha x hx) (sq_nonneg _))
  have hsq := pow_le_pow_left₀ h₀ hhit 2
  linarith only [hsq, hcs]

private theorem domain_row (f : V → ℝ) (D : Finset V) {i : V} (hi : i ∈ D) :
    (∑ j, f j * g.domainCorr i j D) * g.Z D 0 = g.potential D D f i := by
  rw [Finset.sum_mul]
  calc
    _ = ∑ j ∈ D, f j * g.domainCorr i j D * g.Z D 0 :=
      (Finset.sum_subset (Finset.subset_univ D) (fun j _ hj => by
        simp [domainCorr, hj])).symm
    _ = _ := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [pair_comm j i, g.Z_pair_eq D i j, mul_assoc]
      simp only [domainCorr, hi, hj, and_self, ↓reduceIte]

private theorem domain_row_sq_sum (f a : V → ℝ) (D : Finset V) :
    (∑ i, a i * (∑ j, f j * g.domainCorr i j D)^2) * g.Z D 0 ^ 2 =
      ∑ i ∈ D, a i * g.potential D D f i ^ 2 := by
  rw [Finset.sum_mul]
  calc
    _ = ∑ i ∈ D, a i * (∑ j, f j * g.domainCorr i j D)^2 * g.Z D 0 ^ 2 :=
      (Finset.sum_subset (Finset.subset_univ D) (fun i _ hi => by
        simp [domainCorr, hi])).symm
    _ = _ := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [mul_assoc, ← mul_pow, g.domain_row f D hi]

private theorem domain_bubble (a : V → ℝ) (D : Finset V) :
    (∑ i, ∑ j, a i * a j * g.domainCorr i j D ^ 2) =
      ∑ i ∈ D, ∑ j ∈ D, a i * a j * g.corr D i j ^ 2 := by
  calc
    _ = ∑ i ∈ D, ∑ j, a i * a j * g.domainCorr i j D ^ 2 :=
      (Finset.sum_subset (Finset.subset_univ D) (fun i _ hi => by
        simp [domainCorr, hi])).symm
    _ = _ := by
      refine Finset.sum_congr rfl fun i hi => ?_
      calc
        _ = ∑ j ∈ D, a i * a j * g.domainCorr i j D ^ 2 :=
          (Finset.sum_subset (Finset.subset_univ D) (fun j _ hj => by
            simp [domainCorr, hj])).symm
        _ = _ := Finset.sum_congr rfl fun j hj => by simp [domainCorr, hi, hj]

/-- Anti-bubble inequality on a residual graph, with all rows and
columns outside the residual domain extended by zero. -/
theorem domainAntiBubble (f a : V → ℝ) (hf : ∀ i, 0 ≤ f i) (ha : ∀ i, 0 ≤ a i)
    (D : Finset V) :
    (∑ i, a i * (∑ j, f j * g.domainCorr i j D)^2)^2 ≤
      9 * g.domainDeficit f D * (∑ i, ∑ j, a i * a j * g.domainCorr i j D ^ 2) := by
  apply le_of_mul_le_mul_right _ (pow_pos (g.Z_pos D) 4)
  have h := g.potential_sq_sum_bound_weighted D D (Finset.Subset.refl D) f a
    (fun i _ => hf i) (fun i _ => ha i)
  rw [← g.domain_row_sq_sum f a D, mul_pow, ← pow_mul] at h
  rw [g.domain_bubble, domainDeficit, mul_right_comm (9 : ℝ)]
  exact h

/-- The fourth deficit dominates a nonnegative current intersection
weight even when there are no sources left on the domain. -/
theorem domainDeficit_nonneg (f : V → ℝ) (hf : ∀ i, 0 ≤ f i) (D : Finset V) :
    0 ≤ g.domainDeficit f D := by
  have h := g.totalHit_le_of_joinedMass D D f (fun i _ => hf i)
    (fun _ hi _ hj _ hk _ hl => g.hitMass_le hi hj hk hl)
  exact nonneg_of_mul_nonneg_left ((g.totalHit_nonneg D D f (fun i _ => hf i)).trans h)
    (pow_pos (g.Z_pos D) 4)

end ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent.Graph
end
