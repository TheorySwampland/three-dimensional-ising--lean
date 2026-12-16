module

public import UniqueCFT.Model.Report.Null.Section
public import UniqueCFT.Model.Report.Null.LevelParity
public import UniqueCFT.Lattice.Report.Null.TableParity
public import UniqueCFT.Conformal.Radial.ParityInsertion

/-! Transport the posterior prediction along a spin reversal or a
central inversion of the field. The kernel transformation only needs
to hold almost everywhere at the origin. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open MeasureTheory Filter Coupling Lift Projection
open _root_.UniqueCFT.Radial (Ambient level spinLp invertLp spinLp_ae invertLp_ae
  central central_shift neg_preserving)
open scoped Classical

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ} {μ : FieldLaw}
    {R Δ : ℝ} (hμ : IsSubsequentialScalingLimit ν p mesh μ) (hcf : IsConformalField μ Δ)
    {P : Protocol ν p} {K : Kernel P.menu.A} (hL : Local K R) (h : Realized P μ K)

private theorem motion_integral {u : TemperedField → TemperedField}
    (hp : MeasurePreserving u μ.toMeasure μ.toMeasure)
    {g : TemperedField → ℝ} (hg : AEStronglyMeasurable g μ.toMeasure) :
    (∫ X, g (u X) ∂μ.toMeasure) = ∫ X, g X ∂μ.toMeasure := by
  have he := integral_map hp.measurable.aemeasurable (hp.map_eq.symm ▸ hg)
  rw [hp.map_eq] at he
  exact he.symm

include hL in
theorem posterior_motion {u : TemperedField → TemperedField}
    (hp : MeasurePreserving u μ.toMeasure μ.toMeasure)
    {x y : Site → P.menu.A} (hr : ∀ m : ℕ, ∀ᵐ X ∂μ.toMeasure,
      Lift.record K (box m) y (u X) = Lift.record K (box m) x X)
    {F G : Ambient μ} (he : G =ᵐ[μ.toMeasure] F ∘ u) :
    posterior μ K F y = posterior μ K G x := by
  unfold posterior
  refine congrArg (limUnder atTop) (funext fun m => ?_)
  have hm := (bounded_record hL μ (box m) y).measurable
  rw [mean,mean,mass,mass,← motion_integral hp hm,
    ← motion_integral hp (g := fun X => F X * Lift.record K (box m) y X)
      ((Lp.aestronglyMeasurable F).mul hm)]
  congr 1
  · refine integral_congr_ae ?_
    filter_upwards [he,hr m] with X hX hX'
    rw [hX,hX',Function.comp_apply]
  exact integral_congr_ae (hr m)

include hμ in
theorem record_invert {ι : P.menu.A → P.menu.A}
    (hi : ∀ᵐ X ∂μ.toMeasure, ∀ b, (K (central.sample X)).mass (ι b) = (K X).mass b)
    (x : Site → P.menu.A) (m : ℕ) :
    ∀ᵐ X ∂μ.toMeasure, Lift.record K (box m) (ι ∘ x ∘ Neg.neg) (central.sample X) =
      Lift.record K (box m) x X := by
  have hh : ∀ᵐ X ∂μ.toMeasure, ∀ i : Site, ∀ b,
      (K (central.sample (Coupling.shift (-latticePoint 1 i) X))).mass (ι b) =
        (K (Coupling.shift (-latticePoint 1 i) X)).mass b :=
    ae_all_iff.mpr fun i => (shift_preserving hμ _).quasiMeasurePreserving.ae hi
  filter_upwards [hh] with X hX
  refine Finset.prod_bij (fun i _ => -i) (fun _ h => box_negative h)
    (fun _ _ _ _ he => neg_injective he) (fun i h => ⟨-i,box_negative h,neg_neg i⟩)
    (fun i _ => ?_)
  have he : latticePoint 1 (-i) = -latticePoint 1 i := by
    funext j
    simp [latticePoint]
  rw [central_shift,Function.comp_apply,Function.comp_apply,hX,he]

include hL in
theorem posterior_spin (hf : Parity K P.menu.flip) (u : Ambient μ) (x : Site → P.menu.A) :
    posterior μ K u (P.menu.flip ∘ x) = posterior μ K (spinLp hμ u) x := by
  refine posterior_motion hL (neg_preserving hμ) (fun m => .of_forall fun X => ?_)
    (spinLp_ae hμ u)
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_neg,Function.comp_apply,hf]

include hL in
theorem posterior_invert {ι : P.menu.A → P.menu.A}
    (hi : ∀ᵐ X ∂μ.toMeasure, ∀ b, (K (central.sample X)).mass (ι b) = (K X).mass b)
    (u : Ambient μ) (x : Site → P.menu.A) :
    posterior μ K u (ι ∘ x ∘ Neg.neg) = posterior μ K (invertLp hμ u) x :=
  posterior_motion hL (central.preserving hμ) (record_invert hμ hi x) (invertLp_ae hμ u)

theorem section_spin (hf : Parity K P.menu.flip) (d : ℝ) (w : level hcf.1 d) :
    tableSpin P.menu.flip (radialSection hμ hcf hL h d w) =
      radialSection hμ hcf hL h d (levelSpin hμ hcf d w) := by
  refine Subtype.ext (funext fun x => ?_)
  rw [tableSpin_apply,radialSection_apply,radialSection_apply]
  exact posterior_spin hμ hL hf w.val.val x

theorem section_invert {ι : P.menu.A → P.menu.A}
    (hi : ∀ᵐ X ∂μ.toMeasure, ∀ b, (K (central.sample X)).mass (ι b) = (K X).mass b)
    (d : ℝ) (w : level hcf.1 d) :
    tableInvert ι (radialSection hμ hcf hL h d w) =
      radialSection hμ hcf hL h d (levelInvert hμ hcf d w) := by
  refine Subtype.ext (funext fun x => ?_)
  rw [tableInvert_apply,radialSection_apply,radialSection_apply]
  exact posterior_invert hμ hL hi w.val.val x

end UniqueCFT.Report.Null
end
