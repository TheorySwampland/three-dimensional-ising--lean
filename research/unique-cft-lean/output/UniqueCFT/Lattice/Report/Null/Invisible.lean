module

public import UniqueCFT.Lattice.Report.Null.Law
import NonzeroQFT.AtlasUpperCubeGeometry
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A reading is invisible at large distances when the conditional
expectation given a box exterior vanishes faster than every power of
the radius, uniformly in the assigned exterior letters. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open QFTModel.Ising3D
open ConstructiveQFT.Model.Ising3D.ScalingLimit (mem_box_iff_latticeRadius_le)
open scoped Classical

variable {A : Type} [Fintype A] [TopologicalSpace A]
    {Q : Site → (Site → A) → Law A} {a : A} {f : (Site → A) → ℝ}

def invisible (Q : Site → (Site → A) → Law A) (a : A) :
    Submodule ℝ ((Site → A) → ℝ) where
  carrier := {f | Continuous f ∧ ∀ d : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ k : ℕ, ∀ x, (1+(k:ℝ))^d * |resample Q a (box k) f x| ≤ C}
  zero_mem' := by
    refine ⟨continuous_const,fun d => ⟨0,le_rfl,fun k x => ?_⟩⟩
    simp
  add_mem' := by
    rintro f g ⟨hf,h₁⟩ ⟨hg,h₂⟩
    refine ⟨hf.add hg,fun d => ?_⟩
    obtain ⟨C,hC,hc⟩ := h₁ d
    obtain ⟨D,hD,hd⟩ := h₂ d
    refine ⟨C+D,add_nonneg hC hD,fun k x => ?_⟩
    rw [map_add,Pi.add_apply]
    refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)).trans ?_
    rw [mul_add]
    exact add_le_add (hc k x) (hd k x)
  smul_mem' := by
    rintro c f ⟨hf,h⟩
    refine ⟨continuous_const.smul hf,fun d => ?_⟩
    obtain ⟨C,hC,hc⟩ := h d
    refine ⟨|c| * C,mul_nonneg (abs_nonneg _) hC,fun k x => ?_⟩
    rw [map_smul,Pi.smul_apply,smul_eq_mul,abs_mul,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hc k x) (abs_nonneg _)

theorem invisible_iff : f ∈ invisible Q a ↔
    Continuous f ∧ ∀ d : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ k : ℕ, ∀ x, (1+(k:ℝ))^d * |resample Q a (box k) f x| ≤ C := Iff.rfl

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {s : ℕ} (W : Allowed P s) (a : P.menu.A)
    [TopologicalSpace P.menu.A] [DiscreteTopology P.menu.A]
    {f : (Site → P.menu.A) → ℝ}

theorem subtract (m : ℕ) (hf : Continuous f) :
    f - resample W.conditional a (box m) f ∈ invisible W.conditional a := by
  have hg := hf.sub (project_continuous W a (box m) hf)
  obtain ⟨C,hC⟩ := bounded hg
  refine ⟨hg,fun d => ⟨(1+(m:ℝ))^d * |C|,by positivity,fun k x => ?_⟩⟩
  rcases le_total k m with h|h
  · refine mul_le_mul (pow_le_pow_left₀ (by positivity) ?_ d)
      ((resample_le hC).trans (le_abs_self _)) (abs_nonneg _) (by positivity)
    exact add_le_add_right (Nat.cast_le.mpr h) _
  have hs : box m ⊆ box k := fun _ hi =>
    mem_box_iff_latticeRadius_le.mpr ((mem_box_iff_latticeRadius_le.mp hi).trans h)
  rw [map_sub,tower W a hs hf,sub_self,Pi.zero_apply,abs_zero,mul_zero]
  positivity

end UniqueCFT.Report.Null
end
