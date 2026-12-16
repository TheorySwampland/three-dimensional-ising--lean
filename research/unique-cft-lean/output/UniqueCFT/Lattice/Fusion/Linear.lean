module

public import NonGaussianQFT.Current.SurvivalVisit

/-! Linear integration and weighted occupation of a complete source component. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Fusion

open ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (g : Graph V E) (D : Finset V) (a b : V)

/-- A positive functional of total mass equal to the pair correlation. -/
def leg : (Finset V → ℝ) →ₗ[ℝ] ℝ where
  toFun := g.sourced D a b
  map_add' F G := by
    simp only [Graph.sourced, Graph.two, Pi.add_apply, mul_add, Finset.sum_add_distrib,
      add_div]
    split <;> simp
  map_smul' c F := by
    simp only [Graph.sourced, Graph.two, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split
    · simp only [mul_div_assoc', Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
      ring
    · exact (mul_zero _).symm

theorem leg_mono : Monotone (leg g D a b) :=
  fun _ _ h => g.sourced_mono h

@[simp] theorem leg_one : leg g D a b 1 = g.corrIn D a b := g.sourced_one D a b

theorem leg_nonneg {f : Finset V → ℝ} (h : ∀ K, 0 ≤ f K) : 0 ≤ leg g D a b f :=
  g.sourced_nonneg h

def visits {ι : Type*} (I : Finset ι) (z : ι → V) (w : ι → ℝ) (K : Finset V) : ℝ :=
  ∑ i ∈ I, w i * if z i ∈ K then 1 else 0

omit [Fintype V] in
theorem visits_nonneg {ι : Type*} {I : Finset ι} (z : ι → V) {w : ι → ℝ}
    (hw : ∀ i ∈ I, 0 ≤ w i) (K : Finset V) :
    0 ≤ visits I z w K := by
  refine Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) ?_
  split <;> norm_num

theorem leg_visits {ι : Type*} (I : Finset ι) (z : ι → V) (w : ι → ℝ) :
    leg g D a b (visits I z w) =
      ∑ i ∈ I, w i * (g.corrIn D a (z i) * g.corrIn D (z i) b) := by
  have he : visits I z w =
      ∑ i ∈ I, w i • (fun K : Finset V => if z i ∈ K then (1 : ℝ) else 0) := by
    ext K
    simp [visits]
  rw [he, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul]
  exact congrArg (w i * ·) (g.sourced_visit _ _ _ _)

end UniqueCFT.Fusion

end
