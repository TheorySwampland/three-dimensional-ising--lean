module

public import UniqueCFT.Lattice.Report.Lift.Compact
public import UniqueCFT.Lattice.Report.Projection.Signed
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! Scalar local observations can be approximated almost everywhere
by continuous observations of finitely many tests in exactly the same
open window. Symmetry is restored before returning to the simplex. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Lift

open MeasureTheory Filter QFTInfra.Foundation QFTModel.Ising3D Coupling
open scoped Topology Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {i : P.menu.I} {μ : FieldLaw} {K : Kernel P.menu.A} {s : ℕ → ℕ}
    {A : Type} [Fintype A] {r : ℝ}

theorem Local.approximate {H : Kernel A} (h : Local H r) (μ : FieldLaw) (b : A) :
    ∃ f : ℕ → TemperedField → ℝ, (∀ j, Continuous (f j)) ∧
      (∀ j, Measurable[localField (Metric.ball 0 r)] (f j)) ∧
      ∀ᵐ X ∂μ.toMeasure, Tendsto (fun j => f j X) atTop (𝓝 ((H X).mass b)) := by
  let g := fun X => (H X).mass b
  let V := Metric.ball (0 : Point 2) r
  have hg : MemLp g 2 μ.toMeasure :=
    MemLp.of_bound (h.measurable b).aestronglyMeasurable 1
      (.of_forall fun X => by
        rw [Real.norm_eq_abs,abs_of_pos ((H X).positive b)]
        exact (H X).le_one b)
  let u := hg.toLp g
  have hu : u ∈ lpMeas ℝ ℝ (localField V) 2 μ.toMeasure :=
    mem_lpMeas_iff_aestronglyMeasurable.mpr
      ((h b).stronglyMeasurable.aestronglyMeasurable.congr hg.coeFn_toLp.symm)
  obtain ⟨d,_,hd,ht⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  have hex (j : ℕ) : ∃ (f : TemperedField → ℝ) (v : Lp ℝ 2 μ.toMeasure),
      Continuous f ∧ Measurable[localField V] f ∧
      v =ᵐ[μ.toMeasure] f ∧ dist v u ≤ d j := by
    obtain ⟨n,φ,G,_,hφ,hG,_,v,hv,hvu⟩ := exists_cylinder V hu (hd j)
    refine ⟨fun X => G (fun i => X (φ i)),v,
      hG.comp (continuous_pi fun i => continuous_eval_const (φ i)),?_,hv,?_⟩
    · let _ : MeasurableSpace TemperedField := localField V
      exact hG.measurable.comp (Measurable.of_eval fun i =>
        measurable_eval (hφ i).1 (hφ i).2)
    exact (dist_comm _ _).trans_le hvu
  choose f v hc hm he hdist using hex
  have hv : Tendsto v atTop (𝓝 u) := tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ => dist_nonneg) hdist ht)
  obtain ⟨t,_,hl⟩ := ((tendstoInMeasure_of_tendsto_Lp hv).congr_left he).exists_seq_tendsto_ae
  refine ⟨f ∘ t,fun j => hc (t j),fun j => hm (t j),?_⟩
  filter_upwards [hl,hg.coeFn_toLp] with X hx hx'
  change u X = (H X).mass b at hx'
  rw [← hx']
  exact hx

theorem Eligible.symmetric (h : Eligible P i μ K) (w : Width ν p μ s) :
    ∃ f : ℕ → TemperedField → P.menu.A → ℝ,
      (∀ j b, Continuous (fun X => f j X b)) ∧
      (∀ j b, Measurable[localField (Metric.ball 0 (P.menu.radius i))] (fun X => f j X b)) ∧
      (∀ j X b, f j (-X) (P.menu.flip b) = f j X b) ∧
      ∀ᵐ X ∂μ.toMeasure, ∀ b, Tendsto (fun j => f j X b) atTop (𝓝 ((K X).mass b)) := by
  choose g hc hm hl using h.support.approximate μ
  let f := fun j X b => (g b j X + g (P.menu.flip b) j (-X))/2
  refine ⟨f,fun j b => ((hc b j).add ((hc _ j).comp continuous_neg)).div_const 2,
    ?_,?_,?_⟩
  · let _ : MeasurableSpace TemperedField := localField (Metric.ball 0 (P.menu.radius i))
    exact fun j b => ((hm b j).add ((hm _ j).comp (Projection.neg_local _))).div_const 2
  · intro j X b
    simp only [f,P.menu.involutive b,neg_neg,add_comm]
  rw [ae_all_iff]
  intro b
  have hn := (Projection.neg_preserving w.field).quasiMeasurePreserving.ae
    (hl (P.menu.flip b))
  filter_upwards [hl b,hn] with X hx hy
  have ht := (hx.add hy).div_const 2
  rw [h.flip,add_self_div_two] at ht
  exact ht

end UniqueCFT.Report.Lift
end
