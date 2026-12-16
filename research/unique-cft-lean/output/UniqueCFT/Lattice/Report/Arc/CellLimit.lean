module

public import UniqueCFT.Lattice.Report.Arc.SeriesWeight
public import UniqueCFT.Lattice.Report.Seam.Safety

/-! Sum over all offsets in a centered cell, with one additional
series for the differentiated observed letter. Each offset may use
its own family of cutoffs. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc

open QFTModel.Ising3D Null Radial
open scoped TensorProduct Classical

variable {A B : Type} [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B]
    {Y : Type} [Nonempty Y] {p n : ℕ}

open Filter
open scoped Topology

theorem series_cell_limit (X : Local B Y) (F : Site → Site → Local B Y) (G : Site → Local B Y)
    (χ : ℕ → Site →₀ ℝ) (ζ : ℕ → Site → Site →₀ ℝ) (l : B →ₗ[ℝ] ℝ) (p : ℕ)
    (hχ : TendsOne χ) (hζ : ∀ s ∈ Seam.cell n 0, TendsOne (fun j => ζ j s))
    (hf : ∀ s ∈ Seam.cell n 0, Summable (fun z => gauge p (coefficient l (F s z))))
    (hg : Summable (fun z => gauge p (coefficient l (G z))))
    (he : ∀ x, l (eval x X) =
      (∑ s ∈ Seam.cell n 0, ∑' z, l (eval x (F s z))) + ∑' z, l (eval x (G z))) :
    Tendsto (fun j => gauge p (coefficient l (X -
      ((∑ s ∈ Seam.cell n 0, weigh (ζ j s) (F s)) + weigh (χ j) G)))) atTop (𝓝 0) := by
  let H : Option ↥(Seam.cell n 0) → Site → ↥(localized Y) := fun i z => match i with
    | none => coefficient l (G z)
    | some s => coefficient l (F s.val z)
  let C : Option ↥(Seam.cell n 0) → ℕ → Site →₀ ℝ := fun i j => match i with
    | none => χ j
    | some s => ζ j s.val
  have hs (i) : Summable (fun z => gauge p (H i z)) := by
    cases i with
    | none => exact hg
    | some s => exact hf s.val s.property
  have hc (i) : TendsOne (C i) := by
    cases i with
    | none => exact hχ
    | some s => exact hζ s.val s.property
  have hu (x : Site → Y) : (coefficient l X).val x = ∑ i, pointSum (H i) x := by
    rw [←eval_coefficient,he,Fintype.sum_option,add_comm,←Finset.sum_coe_sort]
    simp only [pointSum,H,eval_coefficient]
  refine (series_weight_limit (coefficient l X) H C hs hc hu).congr fun j => ?_
  rw [map_sub (coefficient l),map_add (coefficient l),map_sum (coefficient l),
    Fintype.sum_option,add_comm (weigh _ _)]
  simp only [H,C,weigh_map]
  rw [←Finset.sum_coe_sort (Seam.cell n 0)]

end UniqueCFT.Report.Arc
end
