module

public import UniqueCFT.Lattice.PlaneEnergy

/-!
# Full support and uniform finite energy on the critical plane

A finite spin flip compares any two patterns in a fixed region while
preserving an arbitrary disjoint record. The cost depends only on the
region, so the inequality survives the thermodynamic limit.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Entropy MeasureTheory Filter
open QFTModel.Ising3D (Site BoxConfig box criticalBeta)
open scoped Classical

variable {n : ℕ} {s t : Finset PlaneSite}

/-- A uniform multiplicative cost for changing every spin in a patch. -/
def planeChangeCost (s : Finset PlaneSite) : ℝ :=
  Real.exp (criticalBeta * ((incidentOrigins (s.image planeEmbed)).card * 6))

private def changeSet (x y : Pattern s) : Finset Site :=
  (s.attach.filter (fun i => x i ≠ y i)).image (fun i => planeEmbed i.val)

private theorem mem_changeSet (x y : Pattern s) (i : ↥s) :
    planeEmbed i.val ∈ changeSet x y ↔ x i ≠ y i := by
  constructor
  · intro hi
    obtain ⟨j, hj, he⟩ := Finset.mem_image.mp hi
    have hji : j = i := Subtype.ext (planeEmbed_injective he)
    exact hji ▸ (Finset.mem_filter.mp hj).2
  · exact fun h => Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
      ⟨Finset.mem_attach _ _, h⟩)

private theorem changeSet_subset (x y : Pattern s) :
    changeSet x y ⊆ s.image planeEmbed := by
  intro i hi
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
  exact Finset.mem_image_of_mem _ j.prop

private def boxSwap (n : ℕ) (A : Finset Site) : Equiv.Perm (BoxConfig n) :=
  let f : BoxConfig n → BoxConfig n := fun σ i => if i.val ∈ A then !σ i else σ i
  Function.Involutive.toPerm f (by
    intro σ
    funext i
    by_cases hi : i.val ∈ A <;> simp [f, hi])

private theorem boxSwap_mem (hs : s ⊆ planeBox n) (x y : Pattern s) (σ : BoxConfig n)
    (hx : planeBoxRead σ ∈ cylinder x) :
    planeBoxRead (boxSwap n (changeSet x y) σ) ∈ cylinder y := by
  change readPattern s _ = y
  funext i
  have hi : planeBoxRead σ i.val = x i := congrFun hx i
  rw [planeBoxRead_of_mem σ (hs i.prop)] at hi
  rw [readPattern, planeBoxRead_of_mem _ (hs i.prop)]
  change (if planeEmbed i.val ∈ changeSet x y then !σ _ else σ _) = y i
  simp only [hi, mem_changeSet]
  cases x i <;> cases y i <;> decide

private theorem boxSwap_other (ht : t ⊆ planeBox n) (hd : Disjoint s t)
    (x y : Pattern s) (σ : BoxConfig n) (z : Pattern t) (hz : planeBoxRead σ ∈ cylinder z) :
    planeBoxRead (boxSwap n (changeSet x y) σ) ∈ cylinder z := by
  change readPattern t _ = z
  funext i
  have hi : planeBoxRead σ i.val = z i := congrFun hz i
  have hn : planeEmbed i.val ∉ changeSet x y := by
    intro h
    obtain ⟨j, hj, he⟩ := Finset.mem_image.mp (changeSet_subset x y h)
    exact Finset.disjoint_right.mp hd i.prop (planeEmbed_injective he ▸ hj)
  rw [planeBoxRead_of_mem σ (ht i.prop)] at hi
  rw [readPattern, planeBoxRead_of_mem _ (ht i.prop)]
  change (if planeEmbed i.val ∈ changeSet x y then !σ _ else σ _) = z i
  rw [ite_eq_right hn, hi]

theorem planeBoxLaw_compare (hs : s ⊆ planeBox n) (ht : t ⊆ planeBox n)
    (hd : Disjoint s t) (x y : Pattern s) (z : Pattern t) :
    (planeBoxLaw n).toMeasure.real (cylinder x ∩ cylinder z) ≤
      planeChangeCost s * (planeBoxLaw n).toMeasure.real (cylinder y ∩ cylinder z) := by
  rw [planeBoxLaw_eventWeight _ ((measurableSet_cylinder x).inter (measurableSet_cylinder z)),
    planeBoxLaw_eventWeight _ ((measurableSet_cylinder y).inter (measurableSet_cylinder z)),
    ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (freeBoxPartition_pos n).le
  let e := boxSwap n (changeSet x y)
  unfold planeBoxEventWeight
  conv_rhs => rw [← Equiv.sum_comp e, Finset.mul_sum]
  refine Finset.sum_le_sum fun σ _ => ?_
  by_cases h : planeBoxRead σ ∈ cylinder x ∩ cylinder z
  · have h' : planeBoxRead (e σ) ∈ cylinder y ∩ cylinder z :=
      ⟨boxSwap_mem hs x y σ h.1, boxSwap_other ht hd x y σ z h.2⟩
    rw [ite_eq_left h, ite_eq_left h']
    apply freeBoxWeight_le_of_eq_outside
    intro i hi
    have hn : i.val ∉ changeSet x y := fun h => hi (changeSet_subset x y h)
    exact (ite_eq_right hn).symm
  · rw [ite_eq_right h]
    apply mul_nonneg (Real.exp_pos _).le
    split
    · exact (freeBoxWeight_pos _).le
    · exact le_rfl

variable (ν : QFTModel.Ising3D.CriticalState)

theorem planeLaw_compare (hd : Disjoint s t) (x y : Pattern s) (z : Pattern t) :
    (planeLaw ν).toMeasure.real (cylinder x ∩ cylinder z) ≤
      planeChangeCost s * (planeLaw ν).toMeasure.real (cylinder y ∩ cylinder z) := by
  have hc := planeBoxLaw_converges ν
  apply le_of_tendsto_of_tendsto (hc.inter_cylinder hd x z)
    ((hc.inter_cylinder hd y z).const_mul (planeChangeCost s))
  filter_upwards [tendsto_planeBox.eventually (eventually_ge_atTop s),
    tendsto_planeBox.eventually (eventually_ge_atTop t)] with n hs ht
  exact planeBoxLaw_compare hs ht hd x y z

/-- The estimate is uniform in the size and location of the observed
record. No positive lower bound on its own probability is needed. -/
theorem planeLaw_finiteEnergy (hd : Disjoint s t) (x : Pattern s) (z : Pattern t) :
    weight (planeLaw ν) z ≤ (Fintype.card (Pattern s) * planeChangeCost s) *
      (planeLaw ν).toMeasure.real (cylinder x ∩ cylinder z) := by
  rw [weight, ← sum_inter_cylinder (planeLaw ν) s (measurableSet_cylinder z)]
  have he := Finset.sum_le_card_nsmul Finset.univ
    (fun y : Pattern s => (planeLaw ν).toMeasure.real (cylinder z ∩ cylinder y))
    (planeChangeCost s * (planeLaw ν).toMeasure.real (cylinder x ∩ cylinder z))
    (fun y _ => by rw [Set.inter_comm]; exact planeLaw_compare ν hd y x z)
  rw [Finset.card_univ, nsmul_eq_mul, ← mul_assoc] at he
  exact he

theorem planeLaw_weight_pos (x : Pattern s) : 0 < weight (planeLaw ν) x := by
  have h := planeLaw_finiteEnergy ν (Finset.disjoint_empty_right s) x (fun _ => false)
  rw [weight_empty, cylinder_empty, Set.inter_univ] at h
  apply lt_of_le_of_ne (weight_nonneg _ _)
  intro he
  rw [weight] at he
  rw [← he, mul_zero] at h
  exact zero_lt_one.not_ge h

end UniqueCFT
end
