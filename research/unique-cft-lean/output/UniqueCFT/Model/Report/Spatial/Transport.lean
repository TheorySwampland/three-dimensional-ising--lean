module

public import UniqueCFT.Model.Report.Null.PosteriorParity
public import UniqueCFT.Lattice.Report.Spatial.Table

/-! The selected section intertwines a spatial motion of the radial
level with the actual permutation of the observed letters. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Spatial.Action

open MeasureTheory QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Coupling Lift Null
open _root_.UniqueCFT.Radial (Ambient level)
open scoped Classical

variable {G : Type} [Group G] [Fintype G] (D : Action G)
    {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ} {μ : FieldLaw}
    {R Δ : ℝ} (hμ : IsSubsequentialScalingLimit ν p mesh μ) (hcf : IsConformalField μ Δ)
    {P : Protocol ν p} {K : Kernel P.menu.A} (hL : Local K R) (h : Realized P μ K)
    (φ : G →* Equiv.Perm P.menu.A) (g : G)
    (hi : ∀ᵐ X ∂μ.toMeasure, ∀ b, (K ((D.motion g).rigid.sample X)).mass (φ g b) = (K X).mass b)

include hμ hi in
theorem record_motion (x : Site → P.menu.A) (m : ℕ) :
    ∀ᵐ X ∂μ.toMeasure,
      Lift.record K (box m) (D.transport φ g x) ((D.motion g).rigid.sample X) =
        Lift.record K (box m) x X := by
  have hh : ∀ᵐ X ∂μ.toMeasure, ∀ i : Site, ∀ b,
      (K ((D.motion g).rigid.sample (Coupling.shift (latticePoint 1 i) X))).mass (φ g b) =
        (K (Coupling.shift (latticePoint 1 i) X)).mass b :=
    ae_all_iff.mpr fun _ => (shift_preserving hμ _).quasiMeasurePreserving.ae hi
  filter_upwards [hh] with X hX
  symm
  refine Finset.prod_bij (fun i _ => (D.motion g).site i)
    (fun _ he => (D.box_stable m g _).mpr he)
    (fun _ _ _ _ he => (D.motion g).site.injective he)
    (fun i he => ⟨_,D.box_symm m g he,Equiv.apply_symm_apply _ i⟩) (fun i _ => ?_)
  rw [D.transport_site,(D.motion g).shift_sample,hX]

include hi in
theorem radial_motion (d : ℝ) (T : Module.End ℝ (level hcf.1 d))
    (ht : ∀ y, (T y).val.val =ᵐ[μ.toMeasure] y.val.val ∘ (D.motion g).rigid.sample)
    (w : level hcf.1 d) :
    D.reading φ g (radialSection hμ hcf hL h d w) =
      radialSection hμ hcf hL h d (T w) := by
  refine Subtype.ext (funext fun x => ?_)
  rw [D.reading_apply,radialSection_apply,radialSection_apply]
  exact posterior_motion hL ((D.motion g).rigid.preserving hμ)
    (D.record_motion hμ φ g hi x) (ht w)

end UniqueCFT.Report.Spatial.Action
end
