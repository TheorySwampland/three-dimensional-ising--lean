module

public import UniqueCFT.Lattice.Report.Arc.Far.SampleExterior
public import UniqueCFT.Analysis.Rigidity.Profile.GridSum
public import UniqueCFT.Analysis.Rigidity.Profile.Truncate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! An absolute pointwise remainder on the exterior support gives
any prescribed inverse power after the unnormalized sum. The order
of the pointwise bound pays for the full growing lattice box. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Far

open QFTModel.Ising3D Separation
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open Rigidity.Profile (Config Cutoff site placeGrid base_pos base_one grid_sum)
open Rigidity.Quadrature (active_card active)

structure Entry (J : Type*) (b A : ℕ) where
  n : ℕ
  point : Sample J 1 (A+1)
  mesh : point.H = (b:ℝ)^n

namespace Entry

variable {J : Type*} {b A d p Q n : ℕ} {χ ζ : Position → ℝ} {r s ε S C : ℝ}

def y (i : Entry J b A) : Rigidity.Profile.Grid (J × Fin 3) :=
  fun k => i.point.v k.1 k.2

def order (A d p Q : ℕ) := d*(Q + ((A+1)*3+p))

private theorem scale_bound {H R D : ℝ} (hH : 0 < H)
    (hd : H ≤ R^d) (hD : 0 ≤ D) (hh : R^(order A d p Q) * D ≤ C*H^Q) :
    D ≤ C / H^((A+1)*3+p) := by
  have hv := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hH.le hd
    (Q + ((A+1)*3+p))) hD
  rw [←pow_mul,←order,pow_add] at hv
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (pow_pos hH Q)
  rw [mul_comm _ (H^Q)] at hh
  rw [mul_comm D,←mul_assoc]
  exact hv.trans hh

variable [Fintype J] [DecidableEq J] [Nontrivial J]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem summed (hχ : Cutoff χ r) (hζ : Cutoff ζ s) (hb : 2 ≤ b)
    (A d p Q : ℕ) (hd : 0 < d)
    (F G : ℕ → Rigidity.Profile.Grid (J × Fin 3) → Site → V)
    (hc : 0 ≤ C) (hh : ∀ i : Entry J b A, i.point.R^(order A d p Q) *
      ‖F i.n i.y i.point.u - G i.n i.y i.point.u‖ ≤ C*i.point.H^Q) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ n (y : Rigidity.Profile.Grid (J × Fin 3)) (ε S : ℝ),
      let x := site b n y
      let H := (b:ℝ)^n
      0 < ε → ε ≤ S → H ≤ (H*ε)^d → s*S ≤ H^A →
      ‖x‖ + r*ε ≤ S → (r+1)*ε ≤ (Rigidity.Profile.separation J).val x →
      ‖(∑' u : Site, Rigidity.Profile.truncate χ ζ x ε S (site b n u) • F n y u) -
        ∑' u : Site, Rigidity.Profile.truncate χ ζ x ε S (site b n u) • G n y u‖ ≤ D / H^p := by
  obtain ⟨B,hB⟩ := hχ.truncate_bound hζ J
  refine ⟨729 * |B 0| * C,by positivity,?_⟩
  intro n y ε S x H he hs h₁ h₂ hx hv
  let f := Rigidity.Profile.truncate χ ζ x ε S
  have hH : 0 < H := pow_pos (base_pos hb) _
  have hH' : 1 ≤ H := one_le_pow₀ (base_one hb).le
  have hR : 1 ≤ H^A := one_le_pow₀ hH'
  have hS := he.trans_le hs
  have hu : ∀ z, f z ≠ 0 → ‖z‖ ≤ H^A := fun _ hz =>
    (hζ.truncate_outer hS hz).trans h₂
  have hcard : ((active (b^n) (H^A)).card:ℝ) ≤ (9*H*H^A)^3 := by
    simpa only [Nat.cast_pow,H] using active_card (pow_pos (by omega : 0 < b) n) hR
  have hpoint (u : Site) : ‖f (site b n u) • F n y u - f (site b n u) • G n y u‖ ≤
      |B 0| * (C / H^((A+1)*3+p)) := by
    rw [←smul_sub]
    by_cases hz : f (site b n u) = 0
    · rw [hz,zero_smul,norm_zero]
      positivity
    let i : Entry J b A :=
      ⟨n,Sample.of_truncate hχ hζ hb hd he hs h₁ h₂ hx hv hz,rfl⟩
    have ht : (H*ε)^(order A d p Q) * ‖F n y u - G n y u‖ ≤ C*H^Q := hh i
    have hF : ‖f (site b n u)‖ ≤ B 0 := by
      simpa only [iteratedDeriv_zero,zero_smul,add_zero,pow_zero,div_one] using
        hB 0 0 x (site b n u) ε S he hs
    rw [norm_smul]
    exact mul_le_mul (hF.trans (le_abs_self _))
      (scale_bound hH h₁ (norm_nonneg _) ht) (norm_nonneg _) (abs_nonneg _)
  rw [grid_sum hb hu n,grid_sum hb hu n,←Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun u _ => hpoint u)).trans ?_)
  rw [Finset.sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hcard (by positivity :
    0 ≤ |B 0| * (C / H^((A+1)*3+p)))).trans_eq ?_
  rw [pow_add,pow_mul,pow_succ]
  field_simp
  ring

omit [DecidableEq J] [Nontrivial J] in
theorem sum_levels {E : Type*} {x : Config J} (hζ : Cutoff ζ s) (hb : 2 ≤ b) (hS : 0 < S)
    (D : Finset E) (F : E → Site → V) :
    (∑' u : Site, Rigidity.Profile.truncate χ ζ x ε S (site b n u) • ∑ e ∈ D, F e u) =
      ∑ e ∈ D, ∑' u : Site, Rigidity.Profile.truncate χ ζ x ε S (site b n u) • F e u := by
  have hu : ∀ z, Rigidity.Profile.truncate χ ζ x ε S z ≠ 0 → ‖z‖ ≤ s*S :=
    fun _ hz => hζ.truncate_outer hS hz
  rw [grid_sum hb hu n]
  simp_rw [grid_sum hb hu n,Finset.smul_sum]
  exact Finset.sum_comm

end Entry
end UniqueCFT.Report.Arc.Far
end
