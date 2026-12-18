module

public import StressTensor.Bump.Exchange
public import StressTensor.Sampling
import Mathlib.Topology.MetricSpace.Thickening

/-! One common support neighborhood for all the derivative estimates
and all small translated windows. Even when a magnetic test is zero,
the separated-test condition has its original quantifiers. -/

@[expose] public section
noncomputable section
namespace StressTensor.Mollifier

open Filter MeasureTheory QFTInfra.Foundation Metric
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology Pointwise

variable {m : ℕ} {H : Point 2 → Tensor} {f : Fin m → RealTest}
    {L : (Point 2 → Tensor) → ℝ}

/-- The magnetic supports may overlap one another. -/
theorem exterior_neighborhood (hc : HasCompactSupport H)
    (hs : ∀ x ∈ tsupport H, ∀ i, ∀ y ∈ tsupport ⇑(f i), x ≠ y) :
    ∃ δ > (0 : ℝ), ∀ x ∈ tsupport H + closedBall 0 δ, ∀ i, ∀ y ∈ tsupport ⇑(f i),
      δ < ‖y-x‖ := by
  let S := ⋃ i, tsupport ⇑(f i)
  have hS : IsClosed S := isClosed_iUnion_of_finite fun _ => isClosed_tsupport _
  have hd : Disjoint (tsupport H) S := by
    refine Set.disjoint_left.mpr fun x hx hy => ?_
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hy
    exact hs x hx i x hi rfl
  obtain ⟨δ,hδ,h⟩ := hd.exists_cthickenings hc.isCompact hS
  refine ⟨δ,hδ,fun x hx i y hy => ?_⟩
  obtain ⟨z,hz,v,hv,rfl⟩ := Set.mem_add.mp hx
  have hm : z+v ∈ cthickening δ (tsupport H) := by
    apply mem_cthickening_of_dist_le _ _ _ _ hz
    simpa only [dist_eq_norm,add_sub_cancel_left,sub_zero] using mem_closedBall.mp hv
  refine lt_of_not_ge fun hh => Set.disjoint_left.mp h hm ?_
  apply mem_cthickening_of_dist_le _ _ _ _ (Set.mem_iUnion.mpr ⟨i,hy⟩)
  rwa [dist_comm,dist_eq_norm]

/-- The condition in AgreesAtSeparation persists throughout a fixed
compact enlargement of the tensor support. -/
theorem separation_neighborhood (hc : HasCompactSupport H)
    (hs : ∀ x ∈ tsupport H, ∀ y : Config 2 m,
      (∀ i, y i ∈ tsupport ⇑(f i)) → IsSeparated ![x] y) :
    ∃ δ > (0 : ℝ), ∀ x ∈ tsupport H + closedBall 0 δ, ∀ y : Config 2 m,
      (∀ i, y i ∈ tsupport ⇑(f i)) → IsSeparated ![x] y := by
  by_cases h : ∃ y : Config 2 m, ∀ i, y i ∈ tsupport ⇑(f i)
  · obtain ⟨u,hu⟩ := h
    have hd (x : Point 2) (hx : x ∈ tsupport H) (i : Fin m) (y : Point 2)
        (hy : y ∈ tsupport ⇑(f i)) : x ≠ y := by
      have hv : ∀ j, Function.update u i y j ∈ tsupport ⇑(f j) := by
        intro j
        by_cases hji : j = i
        · subst j
          simpa using hy
        simpa [Function.update_of_ne hji] using hu j
      simpa using (separated_iff.mp (hs x hx _ hv)).2.2 0 i
    obtain ⟨δ,hδ,hg⟩ := exterior_neighborhood hc hd
    refine ⟨δ,hδ,fun x hx y hy => ?_⟩
    obtain ⟨z,hz,v,_,rfl⟩ := Set.mem_add.mp hx
    refine separated_iff.mpr ⟨Function.injective_of_subsingleton _,
      (separated_iff.mp (hs z hz y hy)).2.1,?_⟩
    intro i j
    have hp := hδ.trans (hg _ hx j _ (hy j))
    fin_cases i
    exact (sub_ne_zero.mp (norm_pos_iff.mp hp)).symm
  exact ⟨1,one_pos,fun _ _ y hy => (h ⟨y,hy⟩).elim⟩

/-- When regularity is known only away from the magnetic legs, a
single compact enlargement suffices for the entire positive-radius limit. -/
theorem recover_exterior (hH : IsTensorTest H)
    (hs : ∀ x ∈ tsupport H, ∀ i, ∀ y ∈ tsupport ⇑(f i), x ≠ y)
    (hl : Linear L)
    (ho : ∀ K : Set (Point 2), IsCompact K → ∀ δ : ℝ, 0 < δ →
      (∀ x ∈ K, ∀ i, ∀ y ∈ tsupport ⇑(f i), δ < ‖y-x‖) → ∃ N, Order L K N) :
    (∀ᶠ r in 𝓝[>] (0 : ℝ), Integrable (fun t => L (window (Bump.φ r) H t)) volume) ∧
    Tendsto (fun r => ∫ t, L (window (Bump.φ r) H t)) (𝓝[>] 0) (𝓝 (L H)) := by
  obtain ⟨δ,hδ,hg⟩ := exterior_neighborhood hH.1 hs
  have hK := hH.1.isCompact.add (isCompact_closedBall (0 : Point 2) δ)
  obtain ⟨_,h⟩ := ho _ hK δ hδ hg
  exact ⟨(Bump.eventually_exchange h hl hK hH hδ Set.Subset.rfl).mono fun _ ht => ht.1,
    Bump.tendsto_exchange h hl hK hH hδ Set.Subset.rfl⟩

end StressTensor.Mollifier
end
