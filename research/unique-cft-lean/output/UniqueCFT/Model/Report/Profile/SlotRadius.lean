module

public import UniqueCFT.Model.Report.Profile.FixedSlot
public import UniqueCFT.Analysis.Rigidity.Ward.NearbyBound

/-! A single insertion radius suffices for all scalar arguments
and all configurations in a compact subset of the separated locus. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Profile

open MeasureTheory QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Lift Null Spatial
open _root_.UniqueCFT.Report.Radial (Step Weight Space)
open _root_.UniqueCFT.Radial (scalarLevel)
open Rigidity.Profile (Config separation extend place)
open Rigidity.Profile.Short (radius_insert full_covered)
open scoped Classical TensorProduct

set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ} {μ : FieldLaw}
    {P : Protocol ν p} {n : ℕ} {w : Weight} {a : P.menu.A} {D : Step P n w a}
    {K : Kernel P.menu.A} {R Δ : ℝ} {good : ℕ → Prop}
    [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A]
    [TopologicalSpace P.menu.A] [DiscreteTopology P.menu.A]
    {hμ : IsSubsequentialScalingLimit ν p mesh μ} {hcf : IsConformalField μ Δ}
    {h : Fixed P D.slot μ n D.positive Δ K}
    {hs : Sound D μ Δ good} {hk : Eligible P D.slot μ K}
    {hf : Lift.step D μ Δ K =ᵐ[μ.toMeasure] K}
    {hL : Local K R} {hr : R < 1/2} {hn : 1 < n}
    {A : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A] {b : Base A}
    {q : A ⊗[ℝ] Space P.menu.A}
    (G : LevelFamily hμ hcf h hs hk hf hL hr hn b q (Arc.report b D q))
    (M : MenuAction Cube.action P.menu)
    (hq : Resampling.realPart b q = encoded P μ K w a)
    (hp : Resampling.RegularEnergy w a q) (ho : Odd n)
    (hspin : (Relabel.spin P.menu.flip P.menu.involutive).SymmetricRing w q)
    (hg : ∀ g, (Cube.action.relabel M.act g).SymmetricRing w q)
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    {ℓ : Arc.Local A P.menu.A →ₗ[A] A}
    (hℓ : StationaryLaw b w a q (Arc.Posterior.reverse w a q (Arc.report b D q))
      P.menu.flip (M.act Cube.negative) ℓ)

include hq hp ho hspin hg hℓ

theorem fixed_radius (i : ι) {S : Set (Config ι)} (hS : IsCompact S)
    (hδ : S ⊆ (separation ι).region) :
    ∃ r > (0 : ℝ), ∀ x ∈ S, ∀ s : Rigidity.Profile.Vector, 0 < ‖s‖ → ‖s‖ < r →
      ∀ u : Option ι → A ⊗[ℝ] ↥(scalarLevel hμ hcf),
        fixedSlot G ℓ (extend x (place x i + s)) u =
          markedKernel (Option ι) ℓ G.pairSection G.pairTransfer n
            (extend x (place x i + s)) u := by
  obtain ⟨r,_,hr,_,hw⟩ := full_covered i hS hδ
  refine ⟨r,hr,fun x hx s hs hs' u => ?_⟩
  have hd : dist (Rigidity.Profile.drop (Rigidity.Profile.Short.insertAt i x s)) x ≤ r := by
    change dist x x ≤ r
    rw [dist_self]
    exact hr.le
  have hm := (hw x hx _ hd ((radius_insert i x s).trans_le hs'.le)).2
  exact fixedSlot_scalar G M hq hp ho hspin hg hℓ _ ((hs.trans_eq
    (radius_insert i x s).symm).trans_le hm) u

end UniqueCFT.Report.Profile
end
