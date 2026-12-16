module

public import UniqueCFT.Analysis.Rigidity.Newton.Kernel
public import UniqueCFT.Analysis.Rigidity.Newton.Resolved
public import UniqueCFT.Analysis.Rigidity.Newton.SectorContraction

/-! An observed zero with a controlled contraction when at most
three first-order coordinates remain. A least analytic support may
have arbitrary dimension as long as its codimension is at most two. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity

open Filter Set
open scoped Topology

theorem Newton.engine (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : Newton.Engine E := by
  refine ⟨?_,fun a hv hz ht hr => Newton.localContraction a hv hz ht hr⟩
  intro A a f ha hd hf hl hu
  exact Newton.resolved ha hd (show (-1:ℝ) < 1 by norm_num) hf hl hu

namespace AnalyticSupport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {A : Set E} {p : AnalyticSupport A} {f : E → E}

theorem Least.low_codimension_two (hp : p.Least) (hf : AnalyticAt ℝ f p.point)
    (hz : ∀ᶠ x in 𝓝 p.point, x ∈ A → f x = 0)
    (hd : Module.finrank ℝ E ≤ Module.finrank ℝ p.plane + 2) :
    ∃ᶠ x in 𝓝 p.point, x ∈ A ∧ LocalContraction (fun z => ‖f (x+z)‖) :=
  hp.low_pair (Newton.engine p.plane) hf hz hd

theorem rank_three (hA : A.Nonempty) (hf : ∀ x ∈ A, AnalyticAt ℝ f x)
    (hz : ∀ x ∈ A, f x = 0) (hd : Module.finrank ℝ E ≤ 3)
    (hne : ∀ x ∈ A, ∃ᶠ y in 𝓝 x, y ∈ A ∧ y ≠ x) :
    ∃ x ∈ A, LocalContraction (fun z => ‖f (x+z)‖) :=
  rank_three_of_engine (fun V => Newton.engine V) hA hf hz hd hne

theorem near_kernel_three {q : E} (hp : q ∈ A)
    (hf : ∀ x ∈ A, AnalyticAt ℝ f x) (hz : ∀ x ∈ A, f x = 0)
    (hd : Module.finrank ℝ (fderiv ℝ f q).ker ≤ 3)
    (hne : ∀ x ∈ A, ∃ᶠ y in 𝓝 x, y ∈ A ∧ y ≠ x) :
    ∃ x ∈ A, LocalContraction (fun z => ‖f (x+z)‖) :=
  near_kernel_three_of_engine Newton.engine hp hf hz hd hne

end AnalyticSupport
end UniqueCFT.Rigidity
end
