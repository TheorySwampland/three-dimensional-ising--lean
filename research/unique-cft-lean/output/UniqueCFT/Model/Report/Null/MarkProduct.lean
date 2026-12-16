module

public import UniqueCFT.Model.Report.Null.MarkDefect
public import UniqueCFT.Conformal.Radial.ProductScale
public import UniqueCFT.Conformal.Radial.ProductContinuous

/-! The physical kernel of finitely many scalar marks at level three
is the simultaneous primary correlation. The rounded lattice centers
are compared in the common physical frame before taking the limit. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial.Mark

open Coupling MeasureTheory Filter QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory Report Report.Lift Report.Projection
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {m : ℕ → ℝ} {P : Protocol ν p}
    {i : P.menu.I} {μ : FieldLaw} {R Δ A B : ℝ} {n : ℕ} {hn : 0 < n}
    [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A]
    {K : Kernel P.menu.A}
    (hμ : IsSubsequentialScalingLimit ν p m μ) (hcf : IsConformalField μ Δ)
    (h : Fixed P i μ n hn Δ K) (hL : Local K R)
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    {z : Rigidity.Profile.Grid (ι × Fin 3)} {x : Rigidity.Profile.Config ι} {b : ℕ}

open Rigidity.Profile (cell site placeGrid realPoint base_pos)

theorem primary_mesh (hb : 2 ≤ b) (hx : x ∈ (Rigidity.Profile.separation ι).region)
    (u : ι → scalarLevel hμ hcf) :
    Tendsto (fun j => ((b:ℝ)^j)^(3*Fintype.card ι) *
      primaryValue hμ hcf (realPoint (cell b j x)) u) atTop (𝓝 (primaryValue hμ hcf x u)) := by
  have hl := product_site_limit hb x
  refine ((primaryValue_continuous hμ hcf u hx).tendsto.comp hl).congr' ?_
  filter_upwards [hl.eventually ((Rigidity.Profile.separation ι).region_open.eventually_mem hx)]
    with j hj
  have hp := pow_pos (base_pos hb) j
  simp only [Function.comp_apply]
  rw [Rigidity.Profile.realPoint_site hb j,primaryValue_scale hμ hcf _ u hp hj,
    pow_mul,inv_pow,mul_inv_cancel_left₀ (pow_pos (pow_pos hp 3) _).ne']

theorem product_limit (hb : 2 ≤ b) (hx : x ∈ (Rigidity.Profile.separation ι).region)
    (u : ι → scalarLevel hμ hcf) :
    Tendsto (fun j => ((b:ℝ)^j)^(3*Fintype.card ι) *
      sectionProduct hμ hcf h hL u (cell b j x)) atTop (𝓝 (primaryValue hμ hcf x u)) := by
  have ht := (primary_mesh hμ hcf hb hx u).sub
    (product_defect_zero hμ hcf h hL hb hx u (3*Fintype.card ι))
  rw [sub_zero] at ht
  exact ht.congr fun j => by rw [mul_sub,sub_sub_cancel]

theorem product_kernel (hb : 2 ≤ b) (hx : x ∈ (Rigidity.Profile.separation ι).region)
    (u : ι → scalarLevel hμ hcf) :
    Rigidity.Profile.field b
      (fun j w => ((b:ℝ)^j)^(3*Fintype.card ι) * sectionProduct hμ hcf h hL u w)
      [] x = primaryValue hμ hcf x u :=
  Rigidity.Profile.field_eq_of_tendsto (product_limit hμ hcf h hL hb hx u)

end UniqueCFT.Radial.Mark
end
