module

public import UniqueCFT.Analysis.Rigidity.Chain.Decrease
import Mathlib.Tactic.Linarith

/-! A nonempty chain of short edges has positive residual at every
vertex. A common small positive time therefore keeps all vertices
inside the domain of admissible paths. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Chain.Tariff

open Set Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {v : E → ℝ} {ω : Form E} {β ε K : ℝ} {U : E → E}
    {n : ℕ} {p : ℕ → E}

omit [NormedSpace ℝ E] in
theorem positive_path (hn : 0 < n) (hs : ∀ i < n, short v 1 (p i) (p (i+1))) :
    ∀ i ≤ n, 0 < v (p i) := by
  intro i hi
  cases i with
  | zero => exact (hs 0 hn).1
  | succ i => exact (hs i hi).2.1

theorem Decrease.path_stays (h : Decrease S β ε v ω U K)
    (hn : 0 < n) (hp : ∀ i ≤ n, p i ∈ S) (hs : ∀ i < n, short v 1 (p i) (p (i+1))) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i ≤ n, p i - t • U (p i) ∈ S :=
  (eventually_all_finite (finite_Iic n)).mpr fun i hi =>
    h.stays _ (hp i hi) (positive_path hn hs i hi)

theorem endpoint_loss {a b c d x y L : ℝ} (ha : |a-x+y| ≤ L)
    (hb : b ≤ -L) (hc : c < -|x|) (hd : d < -|y|) :
    b+c+d < -|a| := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp ha
  rcases le_total 0 a with h|h
  · rw [abs_of_nonneg h]
    linarith only [h₂,hb,hc,hd,le_abs_self x,neg_le_abs y]
  rw [abs_of_nonpos h]
  linarith only [h₁,hb,hc,hd,neg_le_abs x,le_abs_self y]

end UniqueCFT.Rigidity.Chain.Tariff
end
