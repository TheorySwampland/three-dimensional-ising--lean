module

public import StressTensor.Route.Polynomial.Regular.Convergence
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Analysis.SpecificLimits.Basic

/-! A lattice variable can be recovered from a fixed-scale family on the
limiting field whenever the distance to this family becomes small in
the iterated limit. The ambient spaces may differ by an isometric map. -/

@[expose] public section
noncomputable section
namespace StressTensor.Orbit

open Filter MeasureTheory
open scoped Topology

theorem recover_metric {X Y : Type*} [MetricSpace X] [MetricSpace Y] [CompleteSpace Y]
    {e : Y → X} (he : Isometry e) (x : ℕ → X) (y : ∀ t : ℝ, 0 < t → Y)
    (h : ∀ ε : ℝ, 0 < ε → ∃ τ : ℝ, 0 < τ ∧ ∀ t : ℝ, ∀ ht : 0 < t, t < τ →
      ∀ᶠ n in atTop, dist (x n) (e (y t ht)) < ε) :
    ∃ b : Y, Tendsto x atTop (𝓝 (e b)) ∧
      ∀ (s : ℕ → ℝ) (hs : ∀ n, 0 < s n), Tendsto s atTop (𝓝 0) →
        Tendsto (fun n => y (s n) (hs n)) atTop (𝓝 b) := by
  let t (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have ht (n) : 0 < t n := by unfold t; positivity
  have hu : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let u n := y (t n) (ht n)
  have hc : CauchySeq u := by
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    obtain ⟨τ,hτ,hb⟩ := h _ (half_pos hε)
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hu.eventually_lt_const hτ)
    refine ⟨N,fun i hi j hj => ?_⟩
    obtain ⟨n,hn,hm⟩ := ((hb _ (ht i) (hN i hi)).and (hb _ (ht j) (hN j hj))).exists
    rw [← he.dist_eq]
    exact (dist_triangle_left _ _ (x n)).trans_lt
      ((add_lt_add hn hm).trans_eq (add_halves ε))
  obtain ⟨b,hb⟩ := cauchySeq_tendsto_of_complete hc
  have hx : Tendsto x atTop (𝓝 (e b)) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨τ,hτ,ha⟩ := h _ (half_pos hε)
    obtain ⟨i,hi,hj⟩ := ((hu.eventually_lt_const hτ).and
      (Metric.tendsto_nhds.mp hb _ (half_pos hε))).exists
    filter_upwards [ha _ (ht i) hi] with n hn
    refine (dist_triangle _ (e (u i)) _).trans_lt ?_
    rw [he.dist_eq]
    exact (add_lt_add hn hj).trans_eq (add_halves ε)
  refine ⟨b,hx,fun s hs hlim => Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  obtain ⟨τ,hτ,ha⟩ := h _ (half_pos hε)
  filter_upwards [hlim.eventually_lt_const hτ] with i hi
  obtain ⟨n,hn,hm⟩ := ((ha _ (hs i) hi).and (Metric.tendsto_nhds.mp hx _ (half_pos hε))).exists
  rw [← he.dist_eq]
  exact (dist_triangle_left _ _ (x n)).trans_lt ((add_lt_add hn hm).trans_eq (add_halves ε))

variable {Ω Λ : Type*} [MeasurableSpace Ω] [MeasurableSpace Λ]
    {P : Measure Ω} {Q : Measure Λ}

def reprL1 (P : Measure Ω) (f : Ω → ℝ) : Lp ℝ 1 P := by
  classical
  exact if h : Integrable f P then h.toL1 f else 0

theorem reprL1_ae {f : Ω → ℝ} (hf : Integrable f P) : reprL1 P f =ᵐ[P] f := by
  classical
  rw [reprL1,dite_eq_left hf]
  exact hf.coeFn_toL1

theorem reprL1_dist {f : Ω → ℝ} {g : Λ → ℝ} {π : Ω → Λ}
    (hp : MeasurePreserving π P Q) (hf : Integrable f P) (hg : Integrable g Q) :
    dist (reprL1 P f) (Lp.compMeasurePreserving π hp (reprL1 Q g)) =
      ∫ ω, |f ω - g (π ω)| ∂P := by
  rw [L1.dist_eq_integral_dist]
  apply integral_congr_ae
  filter_upwards [reprL1_ae hf,Lp.coeFn_compMeasurePreserving (reprL1 Q g) hp,
    hp.quasiMeasurePreserving.ae (reprL1_ae hg)] with ω hf' hp' hg'
  rw [hf',hp',Function.comp_apply,hg',Real.dist_eq]

theorem recover_L1 {π : Ω → Λ} (hp : MeasurePreserving π P Q)
    (F : ℕ → Ω → ℝ) (G : ∀ t : ℝ, 0 < t → Λ → ℝ)
    (hi : ∀ n, Integrable (F n) P)
    (h : ∀ ε : ℝ, 0 < ε → ∃ τ : ℝ, 0 < τ ∧ ∀ t : ℝ, ∀ ht : 0 < t, t < τ →
      Integrable (G t ht) Q ∧ ∀ᶠ n in atTop, (∫ ω, |F n ω - G t ht (π ω)| ∂P) < ε) :
    ∃ J : Λ → ℝ, Measurable J ∧ TendstoInMeasure P F atTop (J ∘ π) ∧
      ∀ (s : ℕ → ℝ) (hs : ∀ n, 0 < s n), Tendsto s atTop (𝓝 0) →
        TendstoInMeasure Q (fun n => G (s n) (hs n)) atTop J := by
  have he := Lp.isometry_compMeasurePreserving (p := 1) (E := ℝ) hp
  obtain ⟨b,hb,hu⟩ := recover_metric he (fun n => reprL1 P (F n))
    (fun t ht => reprL1 Q (G t ht)) (by
      intro ε hε
      obtain ⟨τ,hτ,ht⟩ := h ε hε
      refine ⟨τ,hτ,fun t hpos hsmall => ?_⟩
      obtain ⟨hg,ha⟩ := ht t hpos hsmall
      filter_upwards [ha] with n hn
      rwa [reprL1_dist hp (hi n) hg])
  refine ⟨b,(Lp.stronglyMeasurable b).measurable,?_,?_⟩
  · exact (tendstoInMeasure_of_tendsto_Lp hb).congr (fun n => reprL1_ae (hi n))
      (Lp.coeFn_compMeasurePreserving b hp)
  intro s hs hs'
  refine (tendstoInMeasure_of_tendsto_Lp (hu s hs hs')).congr' ?_ EventuallyEq.rfl
  obtain ⟨τ,hτ,ht⟩ := h 1 one_pos
  filter_upwards [hs'.eventually_lt_const hτ] with n hn
  exact reprL1_ae (ht _ (hs n) hn).1

end StressTensor.Orbit
end
