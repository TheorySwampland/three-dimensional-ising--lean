module

public import NonGaussianQFT.Annulus.MassGeometry
public import NonGaussianQFT.Grid.Source

/-! Moving the anchor of a shell changes its normalized tent count only
through visits in the fourfold box. Both the old and the new tent are
supported there for displacements of at most one shell radius. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.Annulus

open Grid ConstructiveQFT.Model.Ising3D.ScalingLimit.Lattice

private theorem sites_sub_subset {z : Site} {r : ℕ} (hz : latticeRadius z ≤ r) (x : Site) :
    sites (x - z) r ⊆ translate x (box (4 * r)) := by
  intro w hw
  have hw' := (radius_sites hw).2
  rw [mem_translate, mem_box_iff_latticeRadius_le]
  refine Finset.sup_le fun i hi => ?_
  have h₁ : (w i - (x i - z i)).natAbs ≤ 3 * r :=
    (Finset.le_sup (f := fun j => ((w - (x - z)) j).natAbs) hi).trans hw'
  have h₂ : (z i).natAbs ≤ r := (Finset.le_sup (f := fun j => (z j).natAbs) hi).trans hz
  rw [Pi.sub_apply]
  omega

private theorem count_on_window (ν : CriticalState) {x : Site} {r : ℕ} {S : Finset Site}
    (hs : sites x r ⊆ S) (K : Finset Site) :
    count ν x r K = ∑ w ∈ S, weight ν x r w * visits w K := by
  simp only [count, visits, mul_ite, mul_one, mul_zero, Finset.sum_ite_mem]
  symm
  refine Finset.sum_subset Finset.inter_subset_right fun w hw h => ?_
  exact weight_zero_of_notMem fun ha => h (Finset.mem_inter.mpr ⟨hs ha, hw⟩)

/-- The normalized Lipschitz cost per visited site. -/
def shiftCost (ν : CriticalState) (z : Site) (r : ℕ) : ℝ :=
  3 * ((latticeRadius z : ℝ) / r) / boxSusceptibility ν r

theorem shiftCost_nonneg (ν : CriticalState) (z : Site) (r : ℕ) : 0 ≤ shiftCost ν z r :=
  div_nonneg (by positivity) (ν.boxSusceptibility_pos r).le

theorem abs_count_sub_le_visits (ν : CriticalState) (x z : Site) (r : ℕ) (hr : 0 < r)
    (hz : latticeRadius z ≤ r) (K : Finset Site) :
    |count ν (x - z) r K - count ν x r K| ≤ shiftCost ν z r *
      ∑ w ∈ translate x (box (4 * r)), visits w K := by
  have hs : sites x r ⊆ translate x (box (4 * r)) := by
    intro w hw
    rw [mem_translate, mem_box_iff_latticeRadius_le]
    exact (radius_sites hw).2.trans (by omega)
  rw [count_on_window ν (sites_sub_subset hz x), count_on_window ν hs,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w _ => ?_)
  have hv : 0 ≤ visits w K := by unfold visits; split <;> norm_num
  rw [← sub_mul, abs_mul, abs_of_nonneg hv]
  apply mul_le_mul_of_nonneg_right _ hv
  rw [weight, weight, ← sub_div, abs_div, abs_of_pos (ν.boxSusceptibility_pos _), shiftCost]
  apply div_le_div_of_nonneg_right _ (ν.boxSusceptibility_pos _).le
  have he : w - center (x - z) r - (w - center x r) = z := by unfold center; abel
  simpa only [he, mul_div_assoc] using abs_tent_sub_le hr (w - center (x - z) r) (w - center x r)

/-- A pointwise comparison of two observables of the marks passes to their averages. -/
theorem Mark.abs_avg_sub_le (m : Mark) {F G H : Finset Site → ℝ}
    (h : ∀ W ⊆ m.support, |F W - G W| ≤ H W) :
    |m.avg F - m.avg G| ≤ m.avg H := by
  rw [abs_sub_le_iff, ← map_sub, ← map_sub]
  exact ⟨m.avg_mono fun W hW => (abs_sub_le_iff.mp (h W hW)).1,
    m.avg_mono fun W hW => (abs_sub_le_iff.mp (h W hW)).2⟩

/-- The same comparison for local observables of the source component. -/
theorem abs_sourceLimit_sub_le (ν : CriticalState) (h : ¬ HasSupervolumeSusceptibility ν)
    (x b : Site) {F G H : Obs} (hF : LocalObs F) (hG : LocalObs G) (hH : LocalObs H)
    (hcomp : ∀ K, |F K - G K| ≤ H K) :
    |sourceLimit x b F - sourceLimit x b G| ≤ sourceLimit x b H := by
  rw [abs_sub_le_iff, ← sourceLimit_sub ν h x b hF hG, ← sourceLimit_sub ν h x b hG hF]
  exact ⟨sourceLimit_mono ν h x b (hF.sub hG) hH fun K => (abs_sub_le_iff.mp (hcomp K)).1,
    sourceLimit_mono ν h x b (hG.sub hF) hH fun K => (abs_sub_le_iff.mp (hcomp K)).2⟩

end ConstructiveQFT.Model.Ising3D.ScalingLimit.Annulus
end
