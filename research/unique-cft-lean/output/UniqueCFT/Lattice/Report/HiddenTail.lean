module

public import UniqueCFT.Lattice.Report.HiddenDistance

/-! Geometric screening for the complete hidden marginal. Arbitrary
shared holes may occur at every distance, including adjacent cells. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Hidden

open QFTModel.Ising3D MeasureTheory Mixing Seam
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius_eq_zero)
open scoped Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {D n : ℕ} {V : Allowed P D} (H : Hidden V)
    {J K : Finset Site} {i : Site} {b c : Site → P.menu.A} {u v : H.Mask}

theorem tail (hJ : i ∈ J) (hK : i ∈ K) (hu : u i = none) (hv : v i = none)
    (hj : around i n ⊆ J) (hk : around i n ⊆ K) (h : H.Common (around i n) b c u v) :
    (∑ z, |(H.kernel b u hJ hu).mass z - (H.kernel c v hK hv).mass z|) ≤
      Reach.budget 0 (box n) (box n) := by
  let R := around i n
  have hr : i ∈ R := mem_around.mpr (by
    rw [sub_self,latticeRadius_eq_zero.mpr rfl]
    exact Nat.zero_le _)
  apply H.kernel_gap hJ hK hu hv (h i hr).1
  intro f lf hf
  have he := H.located hj b u
  have he' := H.split_common h hk
  have hp : 0 < ∫ σ, H.evidence (J \ R) b u σ * H.evidence R b u σ ∂ν.val.toMeasure := by
    rw [he]
    exact H.mass_pos _ _ _
  have hq : 0 < ∫ σ, H.evidence (K \ R) c v σ * H.evidence R b u σ ∂ν.val.toMeasure := by
    rw [he']
    exact H.mass_pos _ _ _
  have := V.pos
  rw [← he, ← he']
  exact Reach.center (K := fun j => H.weight j (b j) (u j)) (by positivity)
    (inv_mul_cancel₀ (by positivity)) P.positive (P.width.trans (P.buffer.trans P.inside))
    (by have := Reach.rate_pos; positivity) V.applies.2.1 (fun _ _ => H.weight_factor _ _ _)
    (Instrument.outside_union J K R D)
    ((H.evidence_local _ _ _).mono Finset.subset_union_left)
    ((H.evidence_local _ _ _).mono Finset.subset_union_right)
    (H.evidence_nonneg _ _ _) (H.evidence_nonneg _ _ _) hp hq lf hf

end UniqueCFT.Report.Hidden
end
