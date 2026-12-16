module

public import UniqueCFT.Lattice.Mirror.Doubled
public import NonGaussianQFT.Current.Mark

/-! Disclose the components of one vacuum current that touch the mirror.
All identities are for finite sums of nonnegative weights. No conditional
law at a record of probability zero is needed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mirror

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open RandomCurrent RandomCurrent.Graph

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

variable (g : Graph V E) {P A D : Finset V}

/-- The mass of a current for which every site outside the distinguished
set is connected to that set. -/
def markedMass (P A : Finset V) : ℝ :=
  ∑ n, g.mass (A ∪ P) 0 n * (if g.reached (occupied n) P = A ∪ P then 1 else 0)

/-- The reached sites outside the mirror, under the unnormalized current. -/
def planeAvg (P D : Finset V) (F : Finset V → ℝ) : ℝ :=
  ∑ n, g.mass (D ∪ P) 0 n * F (g.reached (occupied n) P \ P)

theorem markedMass_nonneg (P A : Finset V) : 0 ≤ markedMass g P A :=
  Finset.sum_nonneg fun n _ => mul_nonneg (g.mass_nonneg _ _ _) (by split <;> norm_num)

theorem planeAvg_one (P D : Finset V) : planeAvg g P D (fun _ => 1) = partition g (D ∪ P) := by
  simp [planeAvg, partition, Z]

private theorem reached_mass (hd : Disjoint D P) (ha : A ⊆ D) :
    (∑ n, g.mass (D ∪ P) 0 n * (if g.reached (occupied n) P = A ∪ P then 1 else 0)) =
      markedMass g P A * partition g (D \ A) := by
  have hs : A ∪ P ⊆ D ∪ P := Finset.union_subset_union ha (Finset.Subset.refl _)
  have hdiff : (D ∪ P) \ (A ∪ P) = D \ A := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_union]
    have hn : x ∈ D → x ∉ P := fun hx => Finset.disjoint_left.mp hd hx
    tauto
  have hsplit := g.sum_mass_split_mul Finset.disjoint_sdiff (supportedIn_zero (A ∪ P))
    (supportedIn_zero ((D ∪ P) \ (A ∪ P)))
    (fun n => if g.reached (occupied n) P = A ∪ P then 1 else 0) (fun _ => 1)
  rw [Finset.union_sdiff_of_subset hs, zero_add] at hsplit
  rw [← hdiff]
  simp only [mul_one] at hsplit
  refine Eq.trans ?_ hsplit
  refine Finset.sum_congr rfl fun n _ => ?_
  by_cases hn : g.mass (D ∪ P) 0 n = 0
  · simp [hn]
  simp only [g.reached_eq_iff_split Finset.subset_union_right (g.occupied_subset_of_mass_ne_zero hn),
    occupied_cut, ite_and]

/-- At a prescribed reached set the remaining current is the vacuum
current of its complement. The marked mass is independent of the ambient domain. -/
theorem planeAvg_eq (hd : Disjoint D P) (F : Finset V → ℝ) :
    planeAvg g P D F =
      conv (fun A => markedMass g P A * F A) (partition g) D := by
  let w (n : State E) (A : Finset V) :=
    g.mass (D ∪ P) 0 n * (if g.reached (occupied n) P = A ∪ P then 1 else 0)
  calc
    _ = ∑ n, ∑ A ∈ D.powerset, w n A * F A := by
      refine Finset.sum_congr rfl fun n _ => ?_
      by_cases hn : g.mass (D ∪ P) 0 n = 0
      · simp [hn, w]
      let R := g.reached (occupied n) P
      have hR : R ⊆ D ∪ P :=
        g.reached_subset (g.occupied_subset_of_mass_ne_zero hn) Finset.subset_union_right
      have hP : P ⊆ R := g.subset_reached _ _
      have hr : R \ P ∈ D.powerset := by
        refine Finset.mem_powerset.mpr fun x hx => ?_
        obtain ⟨hx, hnp⟩ := Finset.mem_sdiff.mp hx
        exact (Finset.mem_union.mp (hR hx)).resolve_right hnp
      rw [Finset.sum_eq_single_of_mem _ hr]
      · have he : g.reached (occupied n) P = R \ P ∪ P := by
          rw [Finset.union_comm, Finset.union_sdiff_of_subset hP]
        simp only [w, ite_eq_left he, mul_one]
        rfl
      · intro A ha hne
        have hne' : g.reached (occupied n) P ≠ A ∪ P := by
          intro he
          apply hne
          change A = g.reached (occupied n) P \ P
          rw [he]
          have hdis := Disjoint.mono_left (Finset.mem_powerset.mp ha) hd
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_union]
          have hn : x ∈ A → x ∉ P := fun hx => Finset.disjoint_left.mp hdis hx
          tauto
        simp [w, hne']
    _ = _ := by
      rw [Finset.sum_comm, conv]
      refine Finset.sum_congr rfl fun A ha => ?_
      rw [← Finset.sum_mul, show (∑ n, w n A) = _ from
        reached_mass g hd (Finset.mem_powerset.mp ha)]
      ring

/-- After the exposure, any observable in the disagreement sector
is integrated against an ordinary two-replica convolution on the remainder. -/
theorem planeAvg_conv (hd : Disjoint D P) (F H : Finset V → ℝ) :
    conv (fun S => planeAvg g P S F) H D =
      conv (fun A => markedMass g P A * F A) (conv (partition g) H) D := by
  rw [← conv_assoc]
  refine Finset.sum_congr rfl fun S hS => ?_
  dsimp only
  rw [planeAvg_eq g (Disjoint.mono_left (Finset.mem_powerset.mp hS) hd)]

theorem partition_conv (hd : Disjoint D P) (H : Finset V → ℝ) :
    conv (fun S => partition g (S ∪ P)) H D =
      conv (markedMass g P) (conv (partition g) H) D := by
  simpa only [planeAvg_one, mul_one] using planeAvg_conv g hd (fun _ => 1) H

end UniqueCFT.Mirror
end
