module

public import NonGaussianQFT.Current.Survival

/-!
# Visits under deterministic marks

The domain remaining after one disclosure is random. For the next
disclosure, the increase of the loss of a product is bounded by the loss
of its first factor times the old second factor. This order of conditioning
keeps the long correlation inside the first average.
-/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent.Graph

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (g : Graph V E)

/-- A component observable weighted by avoidance of a deterministic set.
Marks outside the domain are harmless. -/
def keptSource (D W : Finset V) (x b : V) (F : Finset V → ℝ) : ℝ :=
  g.sourced D x b (fun K => if Disjoint K W then F K else 0)

/-- Average an observable of the surviving domain. -/
private def disclose (D W : Finset V) (F : Finset V → ℝ) : ℝ :=
  ∑ U ∈ D.powerset with W ∩ D ⊆ U, g.vacancy D (W ∩ D) U * F (D \ U)

private theorem disclose_mono {D W : Finset V} {F H : Finset V → ℝ}
    (h : ∀ T ⊆ D, F T ≤ H T) : g.disclose D W F ≤ g.disclose D W H :=
  Finset.sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (h _ Finset.sdiff_subset)
    (g.vacancy_nonneg _ _ _)

private theorem disclose_const (D W : Finset V) (c : ℝ) : g.disclose D W (fun _ => c) = c := by
  rw [disclose, ← Finset.sum_mul, g.sum_vacancy Finset.inter_subset_right, one_mul]

private theorem disclose_add (D W : Finset V) (F H : Finset V → ℝ) :
    g.disclose D W (fun T => F T + H T) = g.disclose D W F + g.disclose D W H := by
  simp only [disclose, mul_add, Finset.sum_add_distrib]

private theorem disclose_sub (D W : Finset V) (F H : Finset V → ℝ) :
    g.disclose D W (fun T => F T - H T) = g.disclose D W F - g.disclose D W H := by
  simp only [disclose, mul_sub, Finset.sum_sub_distrib]

private theorem disclose_const_mul (D W : Finset V) (c : ℝ) (F : Finset V → ℝ) :
    g.disclose D W (fun T => c * F T) = c * g.disclose D W F := by
  simp only [disclose, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

private theorem disclose_mul_const (D W : Finset V) (F : Finset V → ℝ) (c : ℝ) :
    g.disclose D W (fun T => F T * c) = g.disclose D W F * c := by
  simp only [disclose, Finset.sum_mul, mul_assoc]

private theorem keptSource_eq (D W : Finset V) (x b : V) (F : Finset V → ℝ) :
    g.keptSource D W x b F = g.disclose D W (fun T => g.sourced T x b F) := by
  unfold keptSource disclose
  rw [← g.sourced_avoid Finset.inter_subset_right]
  refine g.sourced_congr_on fun K hK _ _ => if_congr ?_ rfl rfl
  rw [Finset.disjoint_left, Finset.disjoint_left]
  exact ⟨fun h _ hk hw => h hk (Finset.mem_inter.mp hw).1,
    fun h _ hk hw => h hk (Finset.mem_inter.mpr ⟨hw, hK hk⟩)⟩

private theorem keptSource_union (D W W' : Finset V) (x b : V) (F : Finset V → ℝ) :
    g.keptSource D (W ∪ W') x b F =
      g.disclose D W (fun T => g.keptSource T W' x b F) := by
  simpa only [keptSource, Finset.disjoint_union_right, ite_and] using
    g.keptSource_eq D W x b (fun K => if Disjoint K W' then F K else 0)

private theorem kept_one (D W : Finset V) (x b : V) :
    g.keptSource D W x b (fun _ => 1) = g.disclose D W (fun T => g.corrIn T x b) := by
  simp only [keptSource_eq, sourced_one]

private theorem kept_visit (D W : Finset V) (x b y : V) :
    g.keptSource D W x b (fun K => if y ∈ K then 1 else 0) =
      g.disclose D W (fun T => g.corrIn T x y * g.corrIn T y b) := by
  simp only [keptSource_eq, sourced_visit]

theorem corrIn_mono {T D : Finset V} (ht : T ⊆ D) (a b : V) :
    g.corrIn T a b ≤ g.corrIn D a b := by
  by_cases hab : a ∈ D ∧ b ∈ D
  · conv_rhs => rw [corrIn, ite_eq_left hab]
    exact g.corrIn_le_corr ht a b
  · have h : ¬(a ∈ T ∧ b ∈ T) := fun h => hab ⟨ht h.1, ht h.2⟩
    simp only [corrIn, ite_eq_right h, ite_eq_right hab, le_refl]

private theorem sourced_sum_visit (D W : Finset V) (x y : V) :
    g.sourced D x y (fun K => ∑ w ∈ W, if w ∈ K then 1 else 0) =
      ∑ w ∈ W, g.corrIn D x w * g.corrIn D w y := by
  simp_rw [← g.sourced_visit]
  by_cases hxy : x ∈ D ∧ y ∈ D
  · simp only [sourced, ite_eq_left hxy, two, ← Finset.sum_div, Finset.mul_sum]
    rw [Finset.sum_comm (s := W)]
    congr 1
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.sum_comm (s := W)]
  · simp only [sourced, ite_eq_right hxy, Finset.sum_const_zero]

variable {D : Finset V} {C : V → V → ℝ}

/-- A union bound for the loss of a correlation after deleting the
components of the marks. -/
private theorem kept_drop_le (hc : ∀ a b, g.corrIn D a b ≤ C a b) (W : Finset V) (x y : V) :
    g.corrIn D x y - g.keptSource D W x y (fun _ => 1) ≤
      ∑ w ∈ W, C x w * C w y := by
  calc
    _ = g.sourced D x y (fun K => 1 - (if Disjoint K W then 1 else 0)) := by
      rw [← g.sourced_one, keptSource]
      unfold sourced
      split <;> simp only [two, mul_sub, Finset.sum_sub_distrib, sub_div, sub_zero]
    _ ≤ g.sourced D x y (fun K => ∑ w ∈ W, if w ∈ K then 1 else 0) := by
      apply g.sourced_mono
      intro K
      have hn (w : V) (_ : w ∈ W) : (0 : ℝ) ≤ if w ∈ K then 1 else 0 := by
        split <;> norm_num
      by_cases h : Disjoint K W
      · rw [ite_eq_left h, sub_self]
        exact Finset.sum_nonneg hn
      · obtain ⟨w, hK, hw⟩ := Finset.not_disjoint_iff.mp h
        exact le_trans (by simp [h, hK]) (Finset.single_le_sum hn hw)
    _ ≤ _ := by
      rw [g.sourced_sum_visit]
      exact Finset.sum_le_sum fun w _ => mul_le_mul (hc x w) (hc w y)
        (g.corrIn_nonneg _ _ _) ((g.corrIn_nonneg _ _ _).trans (hc x w))

/-- Bound the short factor by any majorant, retaining the marked
two-point function at the long end. -/
theorem keptSource_first_le (hc : ∀ a b, g.corrIn D a b ≤ C a b) (W : Finset V) (x b y : V) :
    g.keptSource D W x b (fun K => if y ∈ K then 1 else 0) ≤
      C x y * g.keptSource D W y b (fun _ => 1) := by
  rw [g.kept_visit, g.kept_one, ← g.disclose_const_mul]
  exact g.disclose_mono fun T hT =>
    mul_le_mul_of_nonneg_right ((g.corrIn_mono hT x y).trans (hc x y)) (g.corrIn_nonneg _ _ _)

/-- Retain the marked long end in each of the two orders of visits. -/
theorem keptSource_second_le (hc : ∀ a b, g.corrIn D a b ≤ C a b) (W : Finset V)
    (x b y z : V) :
    g.keptSource D W x b (fun K => if y ∈ K ∧ z ∈ K then 1 else 0) ≤
      C x y * C y z * g.keptSource D W z b (fun _ => 1) +
      C x z * C z y * g.keptSource D W y b (fun _ => 1) := by
  rw [g.keptSource_eq, g.kept_one, g.kept_one, ← g.disclose_const_mul,
    ← g.disclose_const_mul, ← g.disclose_add]
  refine g.disclose_mono fun T hT => (g.sourced_visitTwo_le T x b y z).trans ?_
  have h (a c : V) := (g.corrIn_mono hT a c).trans (hc a c)
  have hprod (a c : V) : g.corrIn T x a * g.corrIn T a c * g.corrIn T c b ≤
      C x a * C a c * g.corrIn T c b :=
    mul_le_mul_of_nonneg_right (mul_le_mul (h x a) (h a c) (g.corrIn_nonneg _ _ _)
      ((g.corrIn_nonneg _ _ _).trans (h x a))) (g.corrIn_nonneg _ _ _)
  exact add_le_add (hprod y z) (hprod z y)

/-- Hold the original long correlation fixed while bounding the
increment of the loss from a new disclosure. -/
private theorem loss_step (hc : ∀ a b, g.corrIn D a b ≤ C a b) (W : Finset V) (x b y : V) :
    C x y * g.keptSource D W y b (fun _ => 1) -
      g.keptSource D W x b (fun K => if y ∈ K then 1 else 0) ≤
    C x y * g.corrIn D y b - g.corrIn D x y * g.corrIn D y b +
      g.corrIn D y b * (∑ w ∈ W, C x w * C w y) := by
  calc
    _ = g.disclose D W (fun T => (C x y - g.corrIn T x y) * g.corrIn T y b) := by
      simp only [kept_one, kept_visit, sub_mul, disclose_sub, disclose_const_mul]
    _ ≤ g.disclose D W (fun T => (C x y - g.corrIn T x y) * g.corrIn D y b) :=
      g.disclose_mono fun T hT => mul_le_mul_of_nonneg_left (g.corrIn_mono hT y b)
        (sub_nonneg.mpr ((g.corrIn_mono hT x y).trans (hc x y)))
    _ = (C x y - g.keptSource D W x y (fun _ => 1)) * g.corrIn D y b := by
      rw [g.disclose_mul_const, g.disclose_sub, g.disclose_const, g.kept_one]
    _ ≤ _ := by
      linarith only [mul_le_mul_of_nonneg_left (g.kept_drop_le hc W x y) (g.corrIn_nonneg D y b)]

/-- Two disclosures. The error uses the long correlation after the
first disclosure and the deterministic charge of the extra marks. -/
theorem keptSource_loss_le (hc : ∀ a b, g.corrIn D a b ≤ C a b) (W W' : Finset V) (x b y : V) :
    C x y * g.keptSource D (W ∪ W') y b (fun _ => 1) -
      g.keptSource D (W ∪ W') x b (fun K => if y ∈ K then 1 else 0) ≤
    C x y * g.keptSource D W y b (fun _ => 1) -
      g.keptSource D W x b (fun K => if y ∈ K then 1 else 0) +
      g.keptSource D W y b (fun _ => 1) * (∑ w ∈ W', C x w * C w y) := by
  rw [g.keptSource_union, g.keptSource_union, g.kept_one, g.kept_visit,
    ← g.disclose_const_mul, ← g.disclose_const_mul, ← g.disclose_mul_const,
    ← g.disclose_sub, ← g.disclose_sub, ← g.disclose_add]
  exact g.disclose_mono fun T hT => g.loss_step
    (fun a c => (g.corrIn_mono hT a c).trans (hc a c)) W' x b y

end ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent.Graph
end
