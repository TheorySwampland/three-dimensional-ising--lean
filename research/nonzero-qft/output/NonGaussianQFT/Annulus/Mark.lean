module

public import NonGaussianQFT.Grid.Compare
public import NonGaussianQFT.Energy.Tent

/-! Finite random marks, represented by convex combinations of deterministic
sets. Independent union corresponds to multiplication of avoidance weights. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.Annulus


open Classical

/-- A finite experiment choosing a set of lattice sites. -/
inductive Mark where
  | fixed (W : Finset Site)
  | mix (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (left right : Mark)

namespace Mark

/-- Expected value of an observable of the marks. -/
def avg : Mark → (Finset Site → ℝ) →ₗ[ℝ] ℝ
  | fixed W => LinearMap.proj W
  | mix p _ _ a b => p • avg a + (1 - p) • avg b

@[simp] theorem avg_fixed (W : Finset Site) (F : Finset Site → ℝ) :
    (fixed W).avg F = F W := rfl

@[simp] theorem avg_mix {p : ℝ} {hp : 0 ≤ p} {hp' : p ≤ 1} (a b : Mark) (F : Finset Site → ℝ) :
    (mix p hp hp' a b).avg F = p * a.avg F + (1 - p) * b.avg F := rfl

def support : Mark → Finset Site
  | fixed W => W
  | mix _ _ _ a b => a.support ∪ b.support

/-- Probability that the marked set avoids `K`. -/
def keep (a : Mark) (K : Finset Site) : ℝ :=
  a.avg (fun W => if Disjoint K W then 1 else 0)

/-- Expected sum of the cost over the marked sites. -/
def charge (a : Mark) (f : Site → ℝ) : ℝ := a.avg (fun W => ∑ x ∈ W, f x)

def map (g : Finset Site → Finset Site) : Mark → Mark
  | fixed W => fixed (g W)
  | mix p hp hp' a b => mix p hp hp' (a.map g) (b.map g)

def union : Mark → Mark → Mark
  | fixed W, b => b.map (fun U => W ∪ U)
  | mix p hp hp' a b, c => mix p hp hp' (a.union c) (b.union c)

variable (a b : Mark)

theorem avg_const (t : ℝ) : a.avg (fun _ => t) = t := by
  induction a with
  | fixed W => rfl
  | mix p hp hp' a b ha hb => rw [avg_mix, ha, hb]; ring

theorem avg_add (F G : Finset Site → ℝ) :
    a.avg (fun W => F W + G W) = a.avg F + a.avg G := map_add a.avg F G

theorem avg_const_mul (t : ℝ) (F : Finset Site → ℝ) :
    a.avg (fun W => t * F W) = t * a.avg F := map_smul a.avg t F

theorem avg_sum {ι : Type} (S : Finset ι) (F : ι → Finset Site → ℝ) :
    a.avg (fun W => ∑ i ∈ S, F i W) = ∑ i ∈ S, a.avg (F i) := by
  rw [← map_sum]
  congr 1
  ext
  simp

theorem avg_mono {F G : Finset Site → ℝ} (h : ∀ W ⊆ a.support, F W ≤ G W) :
    a.avg F ≤ a.avg G := by
  induction a with
  | fixed W => exact h W (Finset.Subset.refl _)
  | mix p hp hp' a b ha hb =>
    rw [avg_mix, avg_mix]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (ha fun W hW => h W (hW.trans Finset.subset_union_left)) hp)
      (mul_le_mul_of_nonneg_left (hb fun W hW => h W (hW.trans Finset.subset_union_right))
        (sub_nonneg.mpr hp'))

theorem avg_map (g : Finset Site → Finset Site) (F : Finset Site → ℝ) :
    (a.map g).avg F = a.avg (fun W => F (g W)) := by
  induction a <;> simp [map, *]

theorem avg_union (F : Finset Site → ℝ) :
    (a.union b).avg F = a.avg (fun W => b.avg (fun U => F (W ∪ U))) := by
  induction a <;> simp [union, avg_map, *]

theorem support_union : (a.union b).support = a.support ∪ b.support := by
  induction a with
  | fixed W =>
    induction b <;> simp [union, support, map] at *
    grind
  | mix p hp hp' a a' ha ha' =>
    simp only [union, support, ha, ha']
    grind

theorem keep_nonneg (K : Finset Site) : 0 ≤ a.keep K := by
  rw [← a.avg_const 0]
  exact a.avg_mono fun _ _ => by split <;> norm_num

theorem keep_le_one (K : Finset Site) : a.keep K ≤ 1 := by
  rw [← a.avg_const 1]
  exact a.avg_mono fun _ _ => by split <;> norm_num

theorem keep_union (K : Finset Site) : (a.union b).keep K = a.keep K * b.keep K := by
  unfold keep
  rw [avg_union, ← mul_comm, ← avg_const_mul]
  congr 1
  ext W
  by_cases h : Disjoint K W
  · simp [h]
  · simp [h, avg_const]

theorem charge_union_le {f : Site → ℝ} (hf : ∀ x, 0 ≤ f x) :
    (a.union b).charge f ≤ a.charge f + b.charge f := by
  unfold charge
  rw [avg_union]
  refine le_trans (b := a.avg (fun W => (∑ x ∈ W, f x) + b.charge f)) ?_ ?_
  · refine a.avg_mono fun W _ => ?_
    refine le_trans (b := b.avg (fun U => (∑ x ∈ W, f x) + ∑ x ∈ U, f x)) ?_ ?_
    · refine b.avg_mono fun U _ => ?_
      rw [← Finset.sum_union_inter]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun x _ => hf x)
    · exact le_of_eq ((b.avg_add _ _).trans (by rw [b.avg_const]; rfl))
  · exact le_of_eq ((a.avg_add _ _).trans (by rw [a.avg_const]; rfl))

end Mark
end ConstructiveQFT.Model.Ising3D.ScalingLimit.Annulus
end
