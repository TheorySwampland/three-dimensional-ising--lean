module

public import UniqueCFT.Analysis.Rigidity.Newton.NormalPair
public import UniqueCFT.Analysis.Rigidity.AxisKernel
public import UniqueCFT.Analysis.Rigidity.NearCenter

/-! Reducing an ambient dimension estimate to a kernel estimate.
Every elimination lowers the ambient dimension and keeps the
non-isolated observations and the bound on the kernel dimension. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.AnalyticSupport

open Filter Set Newton
open scoped Topology

universe u

theorem near_kernel_of_rank {k : ℕ}
    (contract : ∀ {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W]
      [FiniteDimensional ℝ W] {B : Set W} {g : W → W},
      B.Nonempty → (∀ x ∈ B, AnalyticAt ℝ g x) → (∀ x ∈ B, g x = 0) →
      Module.finrank ℝ W ≤ k → (∀ x ∈ B, ∃ᶠ y in 𝓝 x, y ∈ B ∧ y ≠ x) →
      ∃ x ∈ B, LocalContraction (fun z => ‖g (x+z)‖))
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → E} {A : Set E} {p : E} (hp : p ∈ A)
    (hf : ∀ x ∈ A, AnalyticAt ℝ f x) (hz : ∀ x ∈ A, f x = 0)
    (hd : Module.finrank ℝ (fderiv ℝ f p).ker ≤ k)
    (hne : ∀ x ∈ A, ∃ᶠ y in 𝓝 x, y ∈ A ∧ y ≠ x) :
    ∃ x ∈ A, LocalContraction (fun z => ‖f (x+z)‖) := by
  generalize hdim : Module.finrank ℝ E = n
  induction n using Nat.strong_induction_on generalizing E with
  | ind n ih =>
    by_cases h : fderiv ℝ f p = 0
    · rw [h,show (0 : E →L[ℝ] E).ker = ⊤ by ext; simp,finrank_top] at hd
      exact contract ⟨p,hp⟩ hf hz hd hne
    obtain ⟨a⟩ := Axis.exists_axis h
    have ht := (hf p hp).differentiableAt.hasFDerivAt
    obtain ⟨R⟩ := a.reduce (hf p hp) (hz p hp) ht
    obtain ⟨B,hB,ha,hz',hne',hback⟩ := R.subset (hf p hp) hp hz hne
    have hs : Module.finrank ℝ a.Slice < n := by have := a.dimension; omega
    obtain ⟨x,hx,hc⟩ := ih _ hs hB ha hz' ((R.kernel_le ht).trans hd) hne' rfl
    exact hback x hx hc

theorem near_kernel_three_of_engine
    (e : ∀ (W : Type u) [NormedAddCommGroup W] [NormedSpace ℝ W]
        [FiniteDimensional ℝ W], Engine W)
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → E} {A : Set E} {p : E} (hp : p ∈ A)
    (hf : ∀ x ∈ A, AnalyticAt ℝ f x) (hz : ∀ x ∈ A, f x = 0)
    (hd : Module.finrank ℝ (fderiv ℝ f p).ker ≤ 3)
    (hne : ∀ x ∈ A, ∃ᶠ y in 𝓝 x, y ∈ A ∧ y ≠ x) :
    ∃ x ∈ A, LocalContraction (fun z => ‖f (x+z)‖) := by
  refine near_kernel_of_rank ?_ hp hf hz hd hne
  intro W _ _ _ B g
  exact rank_three_of_engine (fun V => e V)

end UniqueCFT.Rigidity.AnalyticSupport
end
