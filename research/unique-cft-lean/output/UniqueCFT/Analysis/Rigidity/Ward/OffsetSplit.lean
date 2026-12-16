module

public import UniqueCFT.Analysis.Rigidity.Ward.GridIdentification

/-! One eventual growth parameter for the finite family of slots.
The exterior estimate uses the opposite order of the offsets. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Ward

open Profile (Config)
open Filter
open scoped Topology

variable {ι E F W : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem Split.of_eventually (χ : Position → ℝ) (r : ℝ) (p Q : E →L[ℝ] F) (J : ℝ → F →L[ℝ] F)
    (G : Kernel ι F W) (K : Kernel (Option ι) F W) (w : F)
    (x : Config ι) (v : ι → E) (l : W →ₗ[ℝ] ℝ) (a : ℝ)
    (inner : ℕ → ι → Offset ℝ) (outer : ℕ → Offset ℝ)
    (hi : ∀ s, ∀ᶠ d : ℕ in atTop, Discard (fun k i j => inner d s k i j - l (G x
      (insert p (Q + (J (logRadius r (gapLevel d k+j))).comp p) v s))))
    (ho : ∀ d : ℕ, 0 < d → Discard (fun k j i =>
      outer d k i j - l (regulated χ (r^(gapLevel d k+j)) K w x (p ∘ v))))
    (ht : ∀ d i j, Tendsto (fun k => outer d k i j + ∑ s, inner d s k i j) atTop (𝓝 a)) :
    Split χ r p Q J G K w x v l a := by
  obtain ⟨d,hd,hi'⟩ := ((eventually_gt_atTop (0:ℕ)).and (eventually_all.mpr hi)).exists
  exact ⟨d,inner d,outer d,hd,hi',ho d hd,ht d⟩

end UniqueCFT.Rigidity.Ward
end
