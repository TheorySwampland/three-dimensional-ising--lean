module

public import UniqueCFT.Lattice.Report.Lift.Sound
public import UniqueCFT.Lattice.Report.Lift.GainLimit
import Mathlib.Tactic.Linarith

/-! Push the second moments of two possibly different kernels
through a common block. Fine table coordinates may overlap because
their random letters are conditionally independent given the field. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Lift

open Filter MeasureTheory QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Response.Block Radial
open scoped Classical Topology BoundedContinuousFunction

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {s : ℕ → ℕ} {μ : FieldLaw} {K H : Kernel P.menu.A}
    {W V : ∀ j, Allowed P (s j)} {n : ℕ} {hn : 0 < n} {Δ r R : ℝ}
    {A : Type} [Fintype A]

theorem Local.product_measurable {K : Kernel A} (h : Local K r) (x : Table n A) :
    Measurable (fun X => (product K n X).mass x) :=
  Finset.measurable_prod _ fun j _ =>
    (h.measurable (x j)).comp (Coupling.shift (latticePoint 1 j.val)).continuous.measurable

private theorem entries_eq {s : ℕ} (W : Allowed P s) (a : P.menu.A)
    (x : Table n P.menu.A) (σ : SpinConfiguration) :
    ((entries W.copies n).kernel σ).mass x =
      Instrument.likelihood W.copies (Seam.cell n 0) (Update.fill _ a x) σ := by
  unfold Instrument.likelihood
  rw [← Finset.prod_coe_sort]
  change (∏ j : Index n, ((W.copies j.val).kernel σ).mass (x j)) = _
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [Update.fill,dite_eq_left j.property]

theorem Paired.table_limit (h : Paired s W V μ K H)
    (x y : Table n P.menu.A) :
    Tendsto (fun j => ∫ σ, ((entries (W j).copies n).kernel σ).mass x *
      ((entries (V j).copies n).kernel σ).mass y ∂ν.val.toMeasure) atTop
      (𝓝 (∫ X, (product K n X).mass x * (product H n X).mass y ∂μ.toMeasure)) := by
  obtain ⟨a⟩ := (K 0).nonempty
  simp_rw [fun j => entries_eq (W j) a x,fun j => entries_eq (V j) a y,product_mass_eq K a,product_mass_eq H a]
  simpa only [FunLike.coe_one,Pi.one_apply,one_mul] using!
    h (Seam.cell n 0) (Seam.cell n 0) (Update.fill _ a x) (Update.fill _ a y) 1

variable {hK : Local K r} {hH : Local H R}

private theorem pair_mass (hK : Local K r) (hH : Local H R) (x : Table n P.menu.A × Table n P.menu.A) :
    Measurable (fun X => ((product K n X).pair (product H n X)).mass x) :=
  (hK.product_measurable x.1).mul (hH.product_measurable x.2)

theorem Paired.push (h : Paired s W V μ K H) (hs : IsScaleCovariant μ Δ)
    (hK : Local K r) (hH : Local H R) (hn : 0 < n)
    {f : ℕ → Table n P.menu.A × Table n P.menu.A → ℝ}
    {g : Table n P.menu.A × Table n P.menu.A → ℝ}
    (ht : ∀ x, Tendsto (fun j => f j x) atTop (𝓝 (g x))) :
    Tendsto (fun j => ∫ σ, (((entries (W j).copies n).kernel σ).pair
      ((entries (V j).copies n).kernel σ)).mean (f j) ∂ν.val.toMeasure) atTop
      (𝓝 (∫ X, ((product K n (fine n hn Δ X)).pair
        (product H n (fine n hn Δ X))).mean g ∂μ.toMeasure)) := by
  let U j := (entries (W j).copies n).together (entries (V j).copies n)
  let J (X : TemperedField) := (product K n X).pair (product H n X)
  have he (j) : (∫ σ, (((entries (W j).copies n).kernel σ).pair
      ((entries (V j).copies n).kernel σ)).mean (f j) ∂ν.val.toMeasure) =
      ((U j).law ν.val).mean (f j) := ((U j).law_mean ν.val (f j)).symm
  have hm : Measurable (fun X => (J X).mean g) :=
    Finset.measurable_sum _ fun x _ => (pair_mass hK hH x).mul_const _
  have hx (x : Table n P.menu.A × Table n P.menu.A) (_ : x ∈ Finset.univ) :
      Integrable (fun X => (J X).mass x * g x) μ.toMeasure := by
    apply Integrable.mul_const
    exact (integrable_const (1 : ℝ)).mono' (pair_mass hK hH x).aestronglyMeasurable
      (.of_forall fun X => by
        rw [Real.norm_eq_abs,abs_of_pos ((J X).positive x)]
        exact (J X).le_one x)
  have hp := fine_preserving hs hn
  simp_rw [he]
  change Tendsto _ atTop (𝓝 (∫ X, (J (fine n hn Δ X)).mean g ∂μ.toMeasure))
  rw [← integral_map hp.measurable.aemeasurable hm.aestronglyMeasurable,hp.map_eq]
  unfold Law.mean
  rw [integral_finsetSum _ hx]
  apply tendsto_finsetSum
  intro x _
  rw [integral_mul_const]
  exact (h.table_limit x.1 x.2).mul (ht x)

end UniqueCFT.Report.Lift
end
