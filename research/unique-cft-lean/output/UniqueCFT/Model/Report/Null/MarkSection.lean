module

public import UniqueCFT.Model.Report.Null.MarkLimit
public import UniqueCFT.Model.Report.Null.Section

/-! The zeroth-order two-point profile of the actual radial section.
The two level-three marks are translated before multiplying them on
the same table, then read at the lower corners of the two mesh cells. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial.Mark

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory MeasureTheory Filter
open Report Report.Lift
open Rigidity.Profile (cell field)
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {m : ℕ → ℝ} {P : Protocol ν p}
    {i : P.menu.I} {μ : FieldLaw} {R Δ : ℝ} {n : ℕ} {hn : 0 < n}
    [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A]
    {K : Kernel P.menu.A} (hμ : IsSubsequentialScalingLimit ν p m μ)
    (hcf : IsConformalField μ Δ) (h : Fixed P i μ n hn Δ K) (hL : Local K R)
    {u v : level hcf.1 3} {x : Points} {b : ℕ}

def sectionPair (u v : level hcf.1 3) : Grid → ℝ :=
  tableKernel (table μ hL) (Null.radialSection hμ hcf hL h.realized 3 u).val
    (Null.radialSection hμ hcf hL h.realized 3 v).val

theorem sectionPair_eq (u v : level hcf.1 3) :
    sectionPair hμ hcf h hL u v = reported μ hL u.val v.val := by
  have he (w : level hcf.1 3) : (Null.radialSection hμ hcf hL h.realized 3 w).val =
      Projection.posterior μ K w.val.val :=
    funext (Null.radialSection_apply hμ hcf hL h.realized 3 w)
  rw [sectionPair,he,he]
  rfl

theorem section_limit (hu : Even hμ u.val) (hcu : CubicInvariant hμ u.val)
    (hv : Even hμ v.val) (hcv : CubicInvariant hμ v.val)
    (hb : 2 ≤ b) (hx : point x 1 ≠ point x 0) :
    Tendsto (fun j => scaled b (sectionPair hμ hcf h hL u v) j (cell b j x))
      atTop (𝓝 (⟪u,v⟫ / (gap x)^6)) := by
  rw [sectionPair_eq]
  exact reported_limit hμ hcf h hL
    (hcu.primary ((mem_level_iff hμ hcf).mp u.property) le_rfl hu)
    ((mem_level_iff hμ hcf).mp v.property) hv hcv hb hx

theorem section_kernel (hu : Even hμ u.val) (hcu : CubicInvariant hμ u.val)
    (hv : Even hμ v.val) (hcv : CubicInvariant hμ v.val)
    (hb : 2 ≤ b) (hx : point x 1 ≠ point x 0) :
    field b (scaled b (sectionPair hμ hcf h hL u v)) [] x = ⟪u,v⟫ / (gap x)^6 :=
  Rigidity.Profile.field_eq_of_tendsto (section_limit hμ hcf h hL hu hcu hv hcv hb hx)

end UniqueCFT.Radial.Mark
end
