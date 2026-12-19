module

public import StressTensor.IsingIII.Covariance.Template.Mixing.Exterior

/-! At arbitrary directions each mirror-odd endpoint supplies an extra
inverse distance in the strict covariance estimate. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Covariance.Template.Mixing

open Filter MeasureTheory UniqueCFT.Mixing
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open IsingI.Harnack (radius_triangle radius_symm)
open scoped Topology
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid (translate mem_translate)
open UniqueCFT.Transfer (separates_shell shell mem_shell)

/-- Strict two-ended mixing at fixed finite supports. The estimate is
uniform over all displacements outside the doubled cube, without a
condition on their direction or the means of either reading. -/
theorem small (ν : CriticalState) {F G : SpinConfiguration → ℝ} {S T : Finset Site}
    {j k : ℕ} (lf : SpinLocal S F) (lg : SpinLocal T G)
    (ef : ∀ σ, F (fun x => !(σ x)) = F σ) (eg : ∀ σ, G (fun x => !(σ x)) = G σ)
    (hj : j = 0 ∨ (j = 1 ∧ ∃ i, ∀ σ, F (σ ∘ siteReflection 0 i) = -F σ))
    (hk : k = 0 ∨ (k = 1 ∧ ∃ i, ∀ σ, G (σ ∘ siteReflection 0 i) = -G σ))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ x : Site, 2 * n ≤ latticeRadius x →
      (n : ℝ) ^ (2 + j + k) * |spinCov ν F (shiftReading x G)| ≤ ε := by
  obtain ⟨a, ha, hF⟩ := exterior ν lf ef hj
  obtain ⟨b, hb, hG⟩ := exterior ν lg eg hk
  have hl := ha.mul hb
  rw [mul_zero] at hl
  filter_upwards [hF, hG, hl.eventually_le_const hε, eventually_gt_atTop (S.sup latticeRadius),
    eventually_gt_atTop (T.sup latticeRadius)] with n hf hg h hS hT
  intro x hx
  have hs (y) (hy : y ∈ S) : latticeRadius (y - 0) < n := by
    rw [sub_zero]
    exact (Finset.le_sup hy).trans_lt hS
  have hdist (y : Site) : 2 * n ≤ latticeRadius (y - x) + latticeRadius (y - 0) := by
    have he := radius_triangle x y 0
    rw [sub_zero, radius_symm x y] at he
    exact hx.trans he
  have ht (y) (hy : y ∈ translate x T) : n ≤ latticeRadius (y - 0) := by
    have h₁ := (Finset.le_sup (f := latticeRadius) (mem_translate.mp hy)).trans_lt hT
    have h₂ := hdist y
    omega
  have hW (y) (hy : y ∈ shell 0 n) : n ≤ latticeRadius (y - x) := by
    have h₁ := mem_shell.mp hy
    have h₂ := hdist y
    omega
  have h₁ := hf.2 0 (shell 0 n) (fun _ hy => (mem_shell.mp hy).ge)
  rw [show shiftReading 0 F = F from funext fun σ => by simp [shiftReading]] at h₁
  have hu := two_sided (separates_shell ν hs ht) lf (lg.shift x) hf.1 hg.1 h₁
    (hg.2 x _ hW)
  refine (mul_le_mul_of_nonneg_left hu (pow_nonneg (Nat.cast_nonneg n) (2 + j + k))).trans ?_
  rw [show 2 + j + k = (1 + j) + (1 + k) by omega, pow_add, mul_mul_mul_comm]
  exact h

end StressTensor.IsingIII.Covariance.Template.Mixing
end
