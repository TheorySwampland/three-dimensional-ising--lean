module

public import UniqueCFT.Lattice.Signed.Barrier
public import UniqueCFT.Lattice.Signed.CombinationLinear
import UniqueCFT.Lattice.Sharp.Support
import UniqueCFT.Lattice.Observation.CellSupport

/-!
# Support of the two magnetic expansions

A finite combination has the same lattice support bound as the
physical test list. The outer expansion remains outside the middle
separator even after rounding down its radius.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.SignedPivot

open Mixing QFTModel.Ising3D
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)

variable (ν : CriticalState) (p : NormalizationTest) {n k : ℕ} {l r : ℝ}
  {f : Fin k → RealTest}

private theorem local_sum (hn : 0 < n) (hf : ∀ i, WindowTest l r (f i))
    (c : Fin k → ℝ) (U : Finset Site)
    (hu : ∀ x : Site, l * n < (latticeRadius x : ℝ) → (latticeRadius x : ℝ) < r * n → x ∈ U) :
    SpinLocal U (sinhSum ν p n f c) := by
  intro σ τ hs
  apply Finset.sum_congr rfl
  intro i _
  have hn' : 0 < (n:ℝ) := by positivity
  have ha := inv_pos.mpr hn'
  obtain ⟨T,ht,hl⟩ := Coupling.exists_spin_local ν p ha (hf i).1
  have hU : T ⊆ U := by
    intro x hx
    have hz := (hf i).2.2 (ht x hx)
    have he : ‖latticePoint (n:ℝ)⁻¹ x‖ = (n:ℝ)⁻¹ * (latticeRadius x:ℝ) := by
      have h₀ : latticePoint (n:ℝ)⁻¹ 0 = 0 := by ext; simp [latticePoint]
      simpa only [h₀,dist_zero_right,sub_zero] using Observation.site_distance ha x 0
    change l < ‖latticePoint (n:ℝ)⁻¹ x‖ ∧ ‖latticePoint (n:ℝ)⁻¹ x‖ < r at hz
    rw [he,lt_inv_mul_iff₀ hn',inv_mul_lt_iff₀ hn'] at hz
    exact hu _ ((mul_comm _ _).trans_lt hz.1) (hz.2.trans_eq (mul_comm _ _))
  exact congrArg (c i * ·) (congrArg Real.sinh (hl σ τ (fun x hx => hs x (hU hx))))

theorem near_sum (hn : 0 < n) (hf : ∀ i, WindowTest 2 3 (f i)) (c : Fin k → ℝ) :
    SpinLocal (outer n) (sinhSum ν p n f c) := by
  apply local_sum ν p hn hf
  intro x hl hu
  apply mem_outer.mpr
  exact ⟨by exact_mod_cast hu.le,by exact_mod_cast hl⟩

theorem far_sum (hn : 0 < n) (hf : ∀ i, WindowTest (1/2) 1 (f i)) (c : Fin k → ℝ) :
    SpinLocal (far n) (sinhSum ν p n f c) := by
  apply local_sum ν p hn hf
  intro x hl hu
  apply mem_far.mpr
  rw [one_mul] at hu
  have h₁ : latticeRadius x < n := by exact_mod_cast hu
  have h₂ : n < 2 * latticeRadius x := by
    exact_mod_cast (show (n:ℝ) < 2 * latticeRadius x by linarith only [hl])
  omega

end UniqueCFT.SignedPivot
end
