module

public import UniqueCFT.Lattice.Report.Projection.Insert
public import UniqueCFT.Model.Report.Projection.Sphere
public import UniqueCFT.Model.Report.Projection.Contact
public import UniqueCFT.Model.Report.Projection.Centered
import UniqueCFT.Analysis.HarmonicProfile

/-! The instrument quotient gives a periodic local functional on
the actual magnetic field. In a small ball the discrepancy from the
sphere prediction has zero posterior when the ball misses all reports.
When one report meets the ball it is a signed change of that report. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Projection

open MeasureTheory Filter QFTModel.Ising3D Coupling Lift QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Radial (Ambient inside insideAt outsideAt sphereAt localSpace localSpace_mono
  LocalFunctional report_contact insideAt_contained sphere_test sphere_projection_bound
  project_of_bounded)
open scoped Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p} {i : P.menu.I}
    {μ : FieldLaw} {n : ℕ} {hn : 0 < n} {Δ : ℝ} {K : Kernel P.menu.A}
    (h : Fixed P i μ n hn Δ K) (w : Radial.Weight) (a : P.menu.A)
    {mesh : ℕ → ℝ} (hμ : IsSubsequentialScalingLimit ν p mesh μ) (hcf : IsConformalField μ Δ)
    {c : Point 2} {r R : ℝ} {u : Ambient μ}

theorem inside_bounded (r : ℝ) : Bornology.IsBounded (inside r) :=
  isBounded_iff_forall_norm_le.mpr ⟨r,fun x hx => (norm_le_euclidean_radius x).trans
    (show radius x < r from hx).le⟩

theorem insideAt_bounded (c : Point 2) (r : ℝ) : Bornology.IsBounded (insideAt c r) :=
  (inside_bounded _).subset (insideAt_contained c r)

include hμ hcf

theorem sphere_record (hL : Local K R) (hr : 0 < r) (hu : u ∈ localSpace μ (insideAt c r))
    (S : Finset Site) (hS : ∀ j ∈ S, Metric.ball (latticePoint 1 j) R ⊆ outsideAt c r)
    (x : Site → P.menu.A) :
    (∫ X, (u - (sphereAt μ c r).starProjection u) X * Lift.record K S x X ∂μ.toMeasure) = 0 :=
  sphere_test hμ hcf c hr hu _ (recorded hL x hS)
    (fun X => (abs_of_pos (positive K S x X)).trans_le (record_le K S x X))

theorem sphere_value (hw : w.value^2*ratio < 1) (hL : Local K R) (hr : 0 < r)
    (hu : u ∈ localSpace μ (insideAt c r)) (hb : ∃ B : ℝ, ∀ᵐ X ∂μ.toMeasure, |u X| ≤ B)
    (hc : (∀ j : Site, Metric.ball (latticePoint 1 j) R ⊆ outsideAt c r) ∨
      ∃ z : Site, (∀ j, j ≠ z → Metric.ball (latticePoint 1 j) R ⊆ outsideAt c r) ∧
        insideAt c r ⊆ Metric.ball (latticePoint 1 z) (P.menu.radius i)) :
    value h w a u = value h w a ((sphereAt μ c r).starProjection u) := by
  let S := sphereAt μ c r
  let v := S.starProjection u
  let d := u-v
  have hv : v ∈ localSpace μ (insideAt c r) := (S.starProjection_apply_mem u).1
  have hd : d ∈ localSpace μ (insideAt c r) := (localSpace μ _).sub_mem hu hv
  have hV := insideAt_bounded c r
  obtain ⟨T,hT⟩ := local_extension h w a hw hV
  rw [hT u hu,hT _ hv,← sub_eq_zero,← map_sub,← hT d hd]
  rcases hc with hc|⟨z,hz,hD⟩
  · exact value_local_zero h w a hw hV hd
      (fun J => sphere_record hμ hcf hL hr hu J (fun j _ => hc j))
  obtain ⟨B,hB⟩ := hb
  have hb' : ∃ C, ∀ᵐ X ∂μ.toMeasure, |d X| ≤ C := by
    refine ⟨B+B,?_⟩
    filter_upwards [Lp.coeFn_sub u v,hB,sphere_projection_bound c r hB] with X h₁ h₂ h₃
    exact (congrArg abs h₁).trans_le ((abs_sub _ _).trans (add_le_add h₂ h₃))
  have hd' := localSpace_mono μ hD hd
  obtain ⟨L,he⟩ := centered_signed h hμ z hd' hb'
  rw [← value_move h w a hμ hV hd (-z)]
  exact value_insert h w a hw Metric.isBounded_ball (translate_to_origin hμ z hd') L he
    (translated_zero h hμ z fun J hJ =>
      sphere_record hμ hcf hL hr hu J (fun j hj => hz j (by rintro rfl; exact hJ hj)))

theorem functional (hw : w.value^2*ratio < 1) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ Φ : LocalFunctional μ (Target h w a) ρ,
      Φ.value = value h w a ∧ Φ.Periodic hμ := by
  obtain ⟨R,hR,hR',hL⟩ := h.support
  obtain ⟨ρ,hρ,hc⟩ := report_contact hR hR' (P.radius_lt i)
  have hb (r : ℝ) := local_extension h w a hw (inside_bounded r)
  let Φ : LocalFunctional μ (Target h w a) ρ :=
    { value := value h w a
      bounded := hb
      project := fun c r hr hr₀ => project_of_bounded _ hb c r
        (fun _ hu hB => sphere_value h w a hμ hcf hw hL hr hu hB (hc c r hr hr₀)) }
  refine ⟨ρ,hρ,Φ,rfl,?_⟩
  intro z r x hx
  have hz : (fun i => (z i : ℝ)) = latticePoint 1 z := by ext; simp [latticePoint]
  rw [hz]
  exact value_move h w a hμ (inside_bounded r) hx z

end UniqueCFT.Report.Projection
end
