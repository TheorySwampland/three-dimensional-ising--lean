module

public import UniqueCFT.Lattice.Mixing.Symmetry
public import UniqueCFT.Lattice.Mirror.Cover.Surface

/-!
# Boundary projection in lattice cubes

The arguments use the exact nearest-neighbor cut in the finite graph.
No condition on the shape or size of the ambient finite set is needed.
-/

@[expose] public section
noncomputable section

namespace UniqueCFT.Mixing

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open IsingI.Harnack

variable (D : Finset Site) (o : Site) (r R : ℕ)

theorem average_project_inside (F H : (↥D → Bool) → ℝ)
    (hf : SpinLocal (inside D o r) F) (hh : SpinLocal (outside D o r) H) :
    DSS.average (coupling (graph D)) 0
      (fun σ => project (coupling (graph D)) (surface D o r) F σ * H σ) =
    DSS.average (coupling (graph D)) 0 (fun σ => F σ * H σ) := by
  apply average_project_mul _ _ _ _ _ (surface_subset_inside D o r) (cut_inside D o r) hf
  intro σ τ he
  apply hh σ τ
  intro v hv
  apply he
  rcases (mem_outside.mp hv).eq_or_lt with heq | hlt
  · exact Or.inr (mem_surface.mpr heq.symm)
  · exact Or.inl (mt mem_inside.mp hlt.not_ge)

theorem average_project_outside (F H : (↥D → Bool) → ℝ)
    (hf : SpinLocal (inside D o r) F) (hh : SpinLocal (outside D o r) H) :
    DSS.average (coupling (graph D)) 0
      (fun σ => F σ * project (coupling (graph D)) (surface D o r) H σ) =
    DSS.average (coupling (graph D)) 0 (fun σ => F σ * H σ) := by
  simp_rw [mul_comm (F _)]
  apply average_project_mul _ _ _ _ _ (surface_subset_outside D o r) (cut_outside D o r) hh
  intro σ τ he
  apply hf σ τ
  intro v hv
  apply he
  rcases (mem_inside.mp hv).eq_or_lt with heq | hlt
  · exact Or.inr (mem_surface.mpr heq)
  · exact Or.inl (mt mem_outside.mp hlt.not_ge)

theorem average_project_pair (hr : r ≤ R) (F H : (↥D → Bool) → ℝ)
    (hf : SpinLocal (inside D o r) F) (hh : SpinLocal (outside D o R) H) :
    DSS.average (coupling (graph D)) 0
      (fun σ => project (coupling (graph D)) (surface D o r) F σ *
        project (coupling (graph D)) (surface D o R) H σ) =
    DSS.average (coupling (graph D)) 0 (fun σ => F σ * H σ) := by
  rw [average_project_outside D o R _
      H ((project_local _ _ _).mono ((surface_subset_inside D o r).trans
        (inside_mono D o r hr))) hh]
  exact average_project_inside D o r F H hf (hh.mono (outside_anti D o r hr))

end UniqueCFT.Mixing

end
