module

public import UniqueCFT.Model.Report.Null.JetTransfer
public import UniqueCFT.Model.Report.Null.JetFamily
public import UniqueCFT.Model.Report.Spatial.Ring

/-! On the invariant plane the marking identity needs only the residue
and the fixed-point equation. Its level family is chosen for precisely
that equation and the same scalar algebra. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open MeasureTheory QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Lift Spatial
open _root_.UniqueCFT.Report.Radial (Step Weight Space BlockMap JetChart)
open scoped Classical TensorProduct

set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ} {μ : FieldLaw}
    {P : Protocol ν p} {n : ℕ} {w : Weight} {a : P.menu.A} {D : Step P n w a}
    {K : Kernel P.menu.A} {R Δ : ℝ} {good : ℕ → Prop}
    [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A]
    [TopologicalSpace P.menu.A] [DiscreteTopology P.menu.A]
    (hμ : IsSubsequentialScalingLimit ν p mesh μ) (hcf : IsConformalField μ Δ)
    (h : Fixed P D.slot μ n D.positive Δ K)
    (hs : Sound D μ Δ good) (hk : Eligible P D.slot μ K)
    (hf : Lift.step D μ Δ K =ᵐ[μ.toMeasure] K)
    (hL : Local K R) (hr : R < 1/2) (hn : 1 < n)
    {A : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A] {b : Base A}
    (G : MenuAction Cube.action P.menu) (ho : Odd n)
    {B : BlockMap P n w a D.slot D.parameter} {q₀ : Space P.menu.A}
    (M : JetChart D B q₀) (z : A ⊗[ℝ] ↥(M.plane G))
    (h₀ : q₀ = encoded P μ K w a)
    (hx : coefficient b.residue.toLinearMap ((M.plane G).subtype.baseChange A z) = M.x)
    (hstat : Arc.taylorValue b ((M.plane G).subtype.baseChange A z) M.R =
      (M.plane G).subtype.baseChange A z)

include ho h₀ hx hstat

theorem plane_family :
    let q := (M.plane G).subtype.baseChange A z
    Nonempty (LevelFamily hμ hcf h hs hk hf hL hr hn b (M.embedArc q)
      (Arc.report b D (M.embedArc q))) := by
  obtain ⟨hi,he,_⟩ := M.admissible_ring G z
  exact jet_family hμ hcf h hs hk hf hL hr hn M b _ h₀ hx he ho hi hstat

variable {hμ hcf h hs hk hf hL hr hn}

theorem LevelFamily.plane_transfer
    (F : LevelFamily hμ hcf h hs hk hf hL hr hn b
      (M.embedArc ((M.plane G).subtype.baseChange A z))
      (Arc.report b D (M.embedArc ((M.plane G).subtype.baseChange A z))))
    (y : A ⊗[ℝ] ↥(M.plane G)) :
    let q := (M.plane G).subtype.baseChange A z
    let v := (M.plane G).subtype.baseChange A y
    let V := levelProject hμ hcf A 3
    let L := M.markChart (V.comp (F.marker 3).L)
    let C := V.comp ((F.marker 3).C.comp (levelInclude hμ hcf A 3))
    L (Arc.taylorMap b q M.R v) = (n:A)^3 • C (L v) := by
  obtain ⟨hi,he,hspin,hcube⟩ := M.admissible_ring G z
  have hu : q₀ ∈ D.inputs := h₀.symm ▸ stationary_input hs hk hf
  exact projected_jet_transfer hμ hcf h hs hk hf hL hr hn (F.marker 3)
    (F.continuous 3) (F.normalized 3) G ho M _ h₀ hx hi (F.invisible 3) (F.reverse 3)
    he hspin hcube (M.cellLaw b _ hx hu he ho hi hstat).center _ (M.fixed_ring G y)

end UniqueCFT.Report.Null
end
