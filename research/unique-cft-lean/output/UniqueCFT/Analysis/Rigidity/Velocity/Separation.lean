module

public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Separate a compact convex set of constraint values from the
nonpositive orthant. The separating functional has nonnegative
coordinates and is strictly positive on every admissible value. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity

open Set
open scoped Classical

variable {ι : Type} [Fintype ι] {A : Set (ι → ℝ)}

theorem positive_separator (ha : Convex ℝ A) (hk : IsCompact A)
    (he : ∀ a ∈ A, ¬a ≤ 0) :
    ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ ∀ a ∈ A, 0 < ∑ i, w i * a i := by
  have hd : Disjoint (Iic (0 : ι → ℝ)) A := disjoint_left.mpr fun _ hx hy => he _ hy hx
  obtain ⟨L,u,v,hu,hv,hl⟩ :=
    geometric_hahn_banach_closed_compact (convex_Iic _) isClosed_Iic ha hk hd
  have hp : 0 < u := by simpa only [map_zero] using hu 0 self_mem_Iic
  let e := fun i : ι => (Pi.single i 1 : ι → ℝ)
  refine ⟨fun i => L (e i),?_,?_⟩
  · intro i
    by_contra! hi
    have hneg : u/L (e i) ≤ 0 := div_nonpos_of_nonneg_of_nonpos hp.le hi.le
    have hn : (u/L (e i)) • e i ∈ Iic (0 : ι → ℝ) := by
      intro k
      change u/L (e i) * e i k ≤ 0
      by_cases hh : k = i
      · simpa [e,hh] using hneg
      simp [e,hh]
    have hh := hu _ hn
    rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hi.ne] at hh
    exact hh.false
  intro a ha
  have hh : ∑ i, a i • e i = a := by
    funext i
    simp [Finset.sum_apply,e,Pi.single_apply]
  have h := (hp.trans hv).trans (hl a ha)
  rw [← hh,map_sum] at h
  simpa only [map_smul,smul_eq_mul,mul_comm] using h

end UniqueCFT.Rigidity.Velocity
end
