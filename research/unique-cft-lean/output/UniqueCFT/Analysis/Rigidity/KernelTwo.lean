module

public import UniqueCFT.Analysis.Rigidity.AxisKernel
public import UniqueCFT.Analysis.Rigidity.SupportRank
public import UniqueCFT.Analysis.Rigidity.NearCenter

/-! The finite-dimensional alternative can be applied after eliminating
as many regular coordinates as necessary. The bound of two is on the
kernel at a single point of the observed set, with no restriction on
the dimension of the ambient space. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.AnalyticSupport

open Filter Set
open scoped Topology

universe u

theorem near_kernel_two {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → E} {A : Set E} {p : E}
    (hp : p ∈ A) (hf : ∀ x ∈ A, AnalyticAt ℝ f x)
    (hz : ∀ x ∈ A, f x = 0)
    (hd : Module.finrank ℝ (fderiv ℝ f p).ker ≤ 2)
    (hne : ∀ x ∈ A, ∃ᶠ y in 𝓝 x, y ∈ A ∧ y ≠ x) :
    ∃ x ∈ A, LocalContraction (fun z => ‖f (x+z)‖) := by
  generalize hdim : Module.finrank ℝ E = n
  induction n using Nat.strong_induction_on generalizing E with
  | ind n ih =>
    by_cases h : fderiv ℝ f p = 0
    · rw [h,show (0 : E →L[ℝ] E).ker = ⊤ by ext; simp,finrank_top] at hd
      exact rank_two ⟨p,hp⟩ hf hz hd hne
    obtain ⟨a⟩ := Axis.exists_axis h
    have ht := (hf p hp).differentiableAt.hasFDerivAt
    obtain ⟨R⟩ := a.reduce (hf p hp) (hz p hp) ht
    obtain ⟨B,hB,ha,hz',hne',hback⟩ := R.subset (hf p hp) hp hz hne
    have hs : Module.finrank ℝ a.Slice < n := by have := a.dimension; omega
    obtain ⟨x,hx,hc⟩ := ih _ hs hB ha hz' ((R.kernel_le ht).trans hd) hne' rfl
    exact hback x hx hc

end UniqueCFT.Rigidity.AnalyticSupport
end
