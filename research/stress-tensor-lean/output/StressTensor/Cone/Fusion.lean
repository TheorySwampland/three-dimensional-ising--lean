module

public import StressTensor.Cone.Contact
public import StressTensor.Cone.PairLimit
public import StressTensor.Shear.Matrix.Collision
import Mathlib.Tactic.Linarith

/-! The identity pairing follows from the rescaled collision of two
nonidentity pairings in the actual magnetic matrix element. -/

@[expose] public section
noncomputable section
namespace StressTensor.Cone

open Filter UniqueCFT.Radial StressTensor.Shear StressTensor.Separation
open QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ) (hcf : IsConformalField μ Δ)
    {x₀ y₀ m : Space μ}

theorem collision_branch (hx : Mode hcf.1 3 x₀) (hy : Mode hcf.1 3 y₀)
    (hm : Mode hcf.1 Δ m) (hi : ∀ v, reflect hμ v m = m)
    (l : List (Point 2)) {z v : Point 2} (hz : z ≠ 0) (hz' : z ∉ l) (hv : radius v = 1) :
    Tendsto (fun r : ℝ => r ^ (2*Δ) * Element.matrix hμ hcf.1 x₀ y₀ m ((z+r • v)::z::l))
      (𝓝[>] 0) (𝓝 (‖m‖^2 * Element.matrix hμ hcf.1 x₀ y₀ m l)) := by
  obtain ⟨b,hb,H,hH,he⟩ := Element.collision hμ hcf hx hy hm l hz hz'
  have h := vacuum_branch hμ hcf hm hi hv hb H
  rw [hH] at h
  refine h.congr' ?_
  have hp : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  have hc : ∀ᶠ r : ℝ in 𝓝 0, r < b/4 := gt_mem_nhds (by linarith)
  filter_upwards [hp,hc.filter_mono nhdsWithin_le_nhds] with r hr h'
  exact (he v (hv.trans_gt one_pos) (by rw [hv]; norm_num) r hr (by linarith)).symm

theorem matrix_branches (hΔ : 0 < Δ) (hx : Mode hcf.1 3 x₀) (hy : Mode hcf.1 3 y₀)
    (hm : Mode hcf.1 Δ m) (hi : ∀ v, reflect hμ v m = m) :
    BranchLimit Δ (‖m‖^2) (Element.matrix hμ hcf.1 x₀ y₀ m) := by
  intro l hn hl z w v hz hz' hw hw' hv
  by_cases h : z = w
  · subst w
    simp only [ite_true]
    exact collision_branch hμ hcf hx hy hm hi l hz hz' hv
  simp only [h,ite_false]
  exact regular_branch hμ hcf hΔ hx hy hm
    (by rw [List.mem_cons,not_or]; exact ⟨hw.symm,hn⟩)
    (List.nodup_cons.mpr ⟨hw',hl⟩) hz (by rw [List.mem_cons,not_or]; exact ⟨h,hz'⟩) v

theorem fusion (hΔ : 0 < Δ) (hx : Mode hcf.1 3 x₀) (hy : Mode hcf.1 3 y₀)
    (hm : Mode hcf.1 Δ m) (hi : ∀ v, reflect hμ v m = m)
    {l : List (Point 2)} (hn : 0 ∉ l) (hl : l.Nodup)
    {D : Set (Point 2)} (hw : Separation.Window D) (ha : ∀ u ∈ D, ∀ p ∈ l, Apart u p) :
    ∀ x ∈ D, ∀ y ∈ D, x ≠ y → ∀ z ∈ remove D x y,
      Tendsto (fun r : ℝ => r ^ (2*Δ) *
        contact (fun v => Element.matrix hμ hcf.1 x₀ y₀ m (l ++ v)) x z y r)
        (𝓝[>] 0) (𝓝 (‖m‖^2 * C (fun v => Element.matrix hμ hcf.1 x₀ y₀ m (l ++ v)) 0 x y [])) :=
  fusion_of_branch (Element.symmetric _ _ _ _ _) (matrix_branches hμ hcf hΔ hx hy hm hi)
    hn hl hw ha

end StressTensor.Cone
end
