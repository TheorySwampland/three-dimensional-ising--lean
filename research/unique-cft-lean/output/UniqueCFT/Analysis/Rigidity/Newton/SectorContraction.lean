module

public import UniqueCFT.Analysis.Rigidity.Newton.SectorChart
public import UniqueCFT.Analysis.Rigidity.Newton.SectorCone

/-! The four closed sectors yield a controlled cone and short passage
in a neighborhood of the chosen point on the central face. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Newton

open Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : E × (ℝ × ℝ) → ℝ}

theorem localContraction (a : E) (hv : ∀ x, 0 ≤ v x)
    (hz : ∀ᶠ y in 𝓝 a, v (y,0) = 0)
    (ht : ∀ i : Sector, Targets (i.slice v) a (-1) 1)
    (hr : ∀ i, ∃ r K, Regular (ht i).B a r K) :
    LocalContraction (fun x : E × (ℝ × ℝ) => v (a+x.1,x.2)) := by
  have hd (i : Sector) : Nonempty (Sector.Data i v a) := by
    obtain ⟨_,_,h⟩ := hr i
    exact Sector.data hv hz (ht i) h
  exact Sector.contraction (v := Sector.centered a v)
    (fun i => (Classical.choice (hd i)).flow) (fun _ => hv _)

end UniqueCFT.Rigidity.Newton
end
