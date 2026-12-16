module

public import UniqueCFT.Lattice.Isolated.Tail
public import UniqueCFT.Lattice.PlaneMixedBound

/-! A uniform bound for the full exterior information. At a fixed mesh
one can cut off the exterior by a box depending on the frame. The cost
of this truncation is arbitrarily small, so the bound for ordinary pairs
holds unchanged for the unbounded exterior. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Isolated

open Entropy Entropy.Sweep ContactTransfer Filter MeasureTheory Metric Set QFTModel.Ising3D
open ConstructiveQFT.Model.Ising3D.ScalingLimit (mem_box_iff_latticeRadius_le)

variable (ν : CriticalState) {X U : Set ℂ} {N : ℕ → ℝ}

theorem full_le {P K : Finset PlaneSite} (hi : P ⊆ K) {C : ℝ}
    (hc : ∀ Q : Finset PlaneSite, Disjoint Q K → cmi (planeEntropy ν) P ∅ Q ≤ C) :
    planeEntropy ν P + planeEntropy ν K - planeEntropy ν (K \ P) ≤ C := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨d,hd⟩ := exterior_ratio ν hε
  obtain ⟨r,hK,hr⟩ := ((tendsto_planeBox.eventually (eventually_ge_atTop K)).and
    (eventually_gt_atTop 0)).exists
  obtain ⟨R,hR,hr'⟩ := ((tendsto_planeBox.eventually (eventually_ge_atTop K)).and
    (eventually_ge_atTop (d*r))).exists
  have hz : planeEmbed 0 = 0 := by funext i; fin_cases i <;> rfl
  refine (truncate_exterior ν hi hR).trans (add_le_add
    (hc _ disjoint_sdiff_self_left) (hd 0 r hr hR ?_ ?_))
  · intro i h
    rw [hz,sub_zero]
    exact mem_box_iff_latticeRadius_le.mp (mem_planeBox.mp (hK h))
  intro i h
  rw [hz,sub_zero]
  exact lt_of_not_ge fun h' => h (mem_planeBox.mpr (mem_box_iff_latticeRadius_le.mpr
    (h'.trans hr')))

def full (ν : CriticalState) (X U : Set ℂ) (ω : Circle × ℂ) : ℝ :=
  planeEntropy ν (sites ω X) + planeEntropy ν (sites ω U) -
    planeEntropy ν (sites ω U \ sites ω X)

theorem full_mean (hx : Window X) (hu : Window U) :
    Integrable (full ν X U) law ∧
    (∫ ω, full ν X U ω ∂law) = exteriorCost (planeEntropy ν) X U := by
  have h₁ := integrable_sites (planeEntropy ν) hx
  have h₂ := integrable_sites (planeEntropy ν) hu
  have h₃ := integrable_sites (planeEntropy ν) (hu.sdiff hx)
  unfold full exteriorCost Sweep.average
  rw [← integral_add h₁ h₂]
  constructor
  · simpa only [sites_sdiff hu.bounded hx.bounded,Pi.sub_def,Pi.add_def] using
      (h₁.add h₂).sub h₃
  simpa only [sites_sdiff hu.bounded hx.bounded,Pi.add_apply] using integral_sub (h₁.add h₂) h₃

theorem full_uniform (hN : Tendsto N atTop atTop)
    (hx : Window X) (hu : IsOpen U) (hu' : Bornology.IsBounded U) (hi : closure X ⊆ U) :
    ∃ C : ℝ, ∀ᶠ n in atTop, ∀ ω,
      full ν (magnify (N n) X) (magnify (N n) U) ω ≤ C := by
  obtain ⟨δ,hδ,he⟩ := hx.bounded.isCompact_closure.exists_thickening_subset_open hu hi
  obtain ⟨η,C,hη,_,hc⟩ := exists_planeSeparatedBound ν (diam X) hδ
  refine ⟨Real.log C,?_⟩
  filter_upwards [hN.eventually (eventually_gt_atTop 0),
    hN.inv_tendsto_atTop.eventually_lt_const hη] with n hn ha
  intro ω
  have hb := ((show Window U from ⟨hu.measurableSet,hu'⟩).magnify hn).bounded
  have hx' (i) (h : i ∈ sites ω (magnify (N n) X)) : (N n)⁻¹ • position ω i ∈ X :=
    (mem_magnify_iff hn).mp ((mem_sites (hx.magnify hn).bounded).mp h)
  refine full_le ν (sites_mono hb (image_mono (subset_closure.trans hi)) ω) ?_
  intro Q hQ
  have hs : PlaneSeparated (diam X) δ (N n)⁻¹ ω (sites ω (magnify (N n) X)) Q := by
    refine ⟨fun i h j h' => dist_le_diam_of_mem hx.bounded (hx' i h) (hx' j h'),?_⟩
    intro i h j h'
    exact le_of_not_gt fun ht => Finset.disjoint_left.mp hQ h' ((mem_sites hb).mpr
      ((mem_magnify_iff hn).mpr (he (mem_thickening_iff.mpr ⟨_,subset_closure (hx' i h),ht⟩))))
  exact Mutual.cmi_regionEntropy_le_log _ (hs.disjoint hδ)
    (hc.joint (inv_pos.mpr hn) ha.le hs (hs.disjoint hδ))

end UniqueCFT.Isolated
end
