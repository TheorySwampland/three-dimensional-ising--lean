module

public import UniqueCFT.Lattice.Report.Arc.InteriorLevel
public import UniqueCFT.Analysis.Rigidity.Profile.Separation
import Mathlib.Tactic.Positivity

/-! The common collision radius on shifted meshes. The mesh times
the cutoff radius grows by a fixed power of the mesh count, and any
earlier lattice configuration occurs on all the shifted grids. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Far

open Rigidity.Profile Filter
open scoped Topology

variable {τ : Type*} {b d : ℕ}

theorem outer_site (hb : 2 ≤ b) (i j m : ℕ) (z : Grid (τ × Fin 3)) :
    ∀ᶠ k : ℕ in atTop, site b (k+i+j) (cell b (k+i+j) (site b m z)) = site b m z := by
  filter_upwards [eventually_ge_atTop m] with k hk
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le (show m ≤ k+i+j by omega)
  rw [ht,cell_refine hb,site_refine hb]

theorem outer_radius_eq (hb : 2 ≤ b) (k d i j : ℕ) :
    (b:ℝ)^(k/(d+1)+i)/(b:ℝ)^(k+i+j) = ((b:ℝ)⁻¹)^(k-k/(d+1)+j) := by
  have h₀ := base_pos hb
  have hv : k/(d+1) ≤ k := Nat.div_le_self _ _
  rw [inv_pow,div_eq_iff (pow_ne_zero _ h₀.ne'),eq_comm,←div_eq_inv_mul,div_eq_iff (pow_ne_zero _ h₀.ne'),
    ←pow_add]
  exact congrArg ((b:ℝ)^·) (by omega)

theorem outer_radius [Fintype τ] [DecidableEq τ] [Nontrivial τ]
    (hb : 2 ≤ b) (hd : 0 < d) (i j : ℕ) (r : ℝ)
    {x : Config τ} (hx : x ∈ (separation τ).region) :
    ∀ᶠ k : ℕ in atTop,
      let H := (b:ℝ)^(k+i+j)
      let ε := ((b:ℝ)⁻¹)^(k-k/(d+1)+j)
      0 < ε ∧ H ≤ (H*ε)^(4*(d+1)) ∧ ‖x‖+r*ε ≤ H ∧ (r+1)*ε ≤ (separation τ).val x := by
  have h₀ := base_pos hb
  have ht : Tendsto (fun k : ℕ => k-k/(d+1)+j) atTop atTop := by
    refine tendsto_atTop.mpr fun m => ?_
    filter_upwards [eventually_ge_atTop (2*m)] with k hk
    have hu : k/(d+1)*2 ≤ k :=
      (Nat.mul_le_mul_left _ (show 2 ≤ d+1 by omega)).trans (Nat.div_mul_le_self _ _)
    omega
  have he : Tendsto (fun k : ℕ => ((b:ℝ)⁻¹)^(k-k/(d+1)+j)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr h₀.le)
      (inv_lt_one_of_one_lt₀ (base_one hb))).comp ht
  have hh : Tendsto (fun k : ℕ => (b:ℝ)^(k+i+j)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (base_one hb)).comp
      (tendsto_atTop_mono (fun k => by dsimp; omega) tendsto_id)
  have h₁ : ∀ᶠ k : ℕ in atTop, r*((b:ℝ)⁻¹)^(k-k/(d+1)+j) < 1 :=
    (he.const_mul r).eventually (gt_mem_nhds (by simp))
  have h₂ : ∀ᶠ k : ℕ in atTop, (r+1)*((b:ℝ)⁻¹)^(k-k/(d+1)+j) < (separation τ).val x :=
    (he.const_mul (r+1)).eventually (gt_mem_nhds (by rw [mul_zero]; exact hx))
  filter_upwards [h₁,h₂,hh.eventually (eventually_ge_atTop (‖x‖+1)),level_comparison d i j]
    with k hk hu hv hl
  refine ⟨by positivity,?_,(add_le_add_right hk.le _).trans hv,hu.le⟩
  have hv' : k/(d+1) ≤ k := Nat.div_le_self _ _
  have ha : (b:ℝ)^(k+i+j) * ((b:ℝ)⁻¹)^(k-k/(d+1)+j) = (b:ℝ)^(k/(d+1)+i) := by
    rw [inv_pow,←div_eq_mul_inv,div_eq_iff (pow_ne_zero _ h₀.ne'),←pow_add]
    exact congrArg ((b:ℝ)^·) (by omega)
  rw [ha,←pow_mul]
  exact pow_le_pow_right₀ (base_one hb).le hl.2

end UniqueCFT.Report.Arc.Far
end
