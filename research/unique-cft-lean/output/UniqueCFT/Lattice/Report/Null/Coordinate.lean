module

public import UniqueCFT.Lattice.Report.Null.Marker
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! The real radial coordinates and the inverse on the complementary
levels give both inverse identities modulo the invisible subspace.
The linear projection used here serves only to record witnesses in
that subspace. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null.Mode

variable {S : Type} [AddCommGroup S] [Module ℝ S]

def of_submodule {H : Type} [AddCommGroup H] [Module ℝ H]
    (N : Submodule ℝ S) (v : ℝ) (r G : S →ₗ[ℝ] S) (m : S →ₗ[ℝ] H) (U : H →ₗ[ℝ] S)
    (hN : ∀ x ∈ N, m x = 0) (hG : ∀ x ∈ N, G x ∈ N)
    (hr : ∀ x, m (r x) = v • m x) (hu : ∀ y, m (U y) = y) (hg : ∀ x, m (G x) = 0)
    (hm : ∀ y, r (U y) - v • U y ∈ N)
    (hl : ∀ x, G (r x - v • x) - (x - U (m x)) ∈ N)
    (ht : ∀ x, r (G x) - v • G x - (x - U (m x)) ∈ N) : Mode ℝ S N H where
  value := v
  r := r
  m := m
  U := U
  G := G
  incl := N.subtype
  proj := N.subtype.leftInverse
  retract := LinearMap.leftInverse_apply_of_inj N.ker_subtype
  kill x := hN x x.property
  preserve x := by rw [Submodule.range_subtype]; exact hG x x.property
  eigen := hr
  section_eq := hu
  reduced := hg
  mark y := by rw [Submodule.range_subtype]; exact hm y
  left x := by rw [Submodule.range_subtype]; exact hl x
  right x := by rw [Submodule.range_subtype]; exact ht x

def of_coordinates (N : Submodule ℝ S) (d : ℝ)
    {H : ℝ → Type} [∀ e, AddCommGroup (H e)] [∀ e, Module ℝ (H e)]
    (Φ : ∀ e : ℝ, S →ₗ[ℝ] H e) (r G : S →ₗ[ℝ] S) (U : H d →ₗ[ℝ] S)
    (v : ℝ → ℝ) (hv : Function.Injective v)
    (hN : ∀ x, x ∈ N ↔ ∀ e, Φ e x = 0)
    (hr : ∀ e x, Φ e (r x) = v e • Φ e x)
    (hg : ∀ e x, Φ e (G x) = (v e - v d)⁻¹ • Φ e x)
    (hu : ∀ y, Φ d (U y) = y)
    (hz : ∀ e, e ≠ d → ∀ y, Φ e (U y) = 0) : Mode ℝ S N (H d) := by
  refine of_submodule N (v d) r G (Φ d) U
    (fun x hx => (hN x).mp hx d) ?_ (hr d) hu ?_ ?_ ?_ ?_
  · intro x hx
    refine (hN _).mpr fun e => ?_
    rw [hg,(hN x).mp hx,smul_zero]
  · intro x
    rw [hg,sub_self,inv_zero,zero_smul]
  · intro y
    refine (hN _).mpr fun e => ?_
    rw [map_sub,hr,map_smul]
    rcases eq_or_ne e d with rfl | he
    · exact sub_self _
    rw [hz e he,smul_zero,smul_zero,sub_self]
  · intro x
    refine (hN _).mpr fun e => ?_
    rw [map_sub,hg,map_sub,hr,map_smul,map_sub,← sub_smul]
    rcases eq_or_ne e d with rfl | he
    · rw [sub_self,zero_smul,smul_zero,hu,sub_self,sub_self]
    rw [inv_smul_smul₀ (sub_ne_zero.mpr (hv.ne he)),hz e he,sub_zero,sub_self]
  · intro x
    refine (hN _).mpr fun e => ?_
    rw [map_sub,map_sub,hr,map_smul,hg,map_sub,← sub_smul]
    rcases eq_or_ne e d with rfl | he
    · rw [sub_self,zero_smul,hu,sub_self,sub_self]
    rw [smul_inv_smul₀ (sub_ne_zero.mpr (hv.ne he)),hz e he,sub_zero,sub_self]

end UniqueCFT.Report.Null.Mode
end
