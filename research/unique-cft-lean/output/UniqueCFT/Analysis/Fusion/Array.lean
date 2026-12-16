module

public import UniqueCFT.Analysis.Fusion.Paired
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Finite averages and the later-index reading under a linear map.
The zero-cardinality average is defined to be zero. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Fusion

variable {ι κ Ω : Type*} {m : ℕ}

def avg (s : Finset ι) (f : ι → ℝ) : ℝ := (s.card : ℝ)⁻¹ * ∑ i ∈ s, f i

def avg₂ (s : Finset ι) (t : Finset κ) (f : ι → κ → ℝ) : ℝ :=
  avg s fun i => avg t fun j => f i j

def wide (X : Fin m → ℝ) : ℝ := ((m : ℝ)^2)⁻¹ * ∑ i, ∑ j, X (max i j)

variable {s : Finset ι} {f g : ι → ℝ} {c ε : ℝ}

theorem avg_mono (h : ∀ i ∈ s, f i ≤ g i) : avg s f ≤ avg s g :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum h) (by positivity)

theorem avg_const (hs : s.Nonempty) (c : ℝ) : avg s (fun _ => c) = c := by
  have hp : 0 < (s.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hs
  rw [avg, Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hp.ne']

theorem avg_le (hs : s.Nonempty) (h : ∀ i ∈ s, f i ≤ c) : avg s f ≤ c :=
  (avg_mono (g := fun _ => c) h).trans_eq (avg_const hs c)

theorem le_avg (hs : s.Nonempty) (h : ∀ i ∈ s, c ≤ f i) : c ≤ avg s f :=
  (avg_const hs c).symm.trans_le (avg_mono (f := fun _ => c) h)

theorem abs_avg_sub_le (hs : s.Nonempty) (h : ∀ i ∈ s, |f i - g i| ≤ ε) :
    |avg s f - avg s g| ≤ ε := by
  refine le_trans (b := avg s (fun i => |f i - g i|)) ?_ (avg_le hs h)
  rw [avg, avg, avg, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg
    (by positivity : 0 ≤ (s.card : ℝ)⁻¹)]
  exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)

theorem wide_avg (_hm : 0 < m) (X : Fin m → ℝ) :
    wide X = avg Finset.univ fun i => avg Finset.univ fun j => X (max i j) := by
  simp only [wide, avg, Finset.card_univ, Fintype.card_fin, ← Finset.mul_sum, ← inv_pow]
  ring

theorem map_paired (L : (Ω → ℝ) →ₗ[ℝ] ℝ) (X : Fin m → Ω → ℝ) :
    L (paired X) = wide (fun i => L (X i)) := by
  simp only [paired, wide, map_smul, map_sum, smul_eq_mul]

end UniqueCFT.Fusion
end
