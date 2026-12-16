module

public import UniqueCFT.Conformal.Pressure.Approximation.Transport
public import UniqueCFT.Conformal.Pressure.Displacement

/-! A double closure argument in the graph of the extended positive
form. For fixed width the smeared energy is continuous in the vector,
even when the unsmeared form is infinite. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure.Approximation

open Diamond.Domain Geometry.Wedge Filter Set MeasureTheory
open scoped InnerProductSpace ENNReal Topology Interval

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : TubeAxis H} {U : Flow (Motion H)} {M N : VonNeumannAlgebra H}
    {Ω ξ : H} {K s r : ℝ}

def testSet (M : VonNeumannAlgebra H) (Ω : H) (P : ℝ → Prop) : Set H :=
  {x | (∃ K : ℝ, 0 ≤ K ∧ P K ∧ Dominated M Ω x K) ∧
    ∃ L : ℝ, 0 ≤ L ∧ Dominated M.commutant Ω x L}

def testGraph (M N : VonNeumannAlgebra H) (Ω : H) (A : TubeAxis H)
    (P : ℝ → Prop) : Set (H × ℝ≥0∞) :=
  {p | 1/2 < ‖p.1‖ ∧ cost A p.1 = p.2 ∧ p.2 ≠ ⊤ ∧
    (∃ K : ℝ, 0 ≤ K ∧ P K ∧ Dominated N Ω p.1 K) ∧
    ∃ L : ℝ, 0 ≤ L ∧ Dominated M.commutant Ω p.1 L}

variable (h : HST M Ω U A)
include h

theorem average_continuous (hr : 0 < r) : Continuous (average U r) := by
  suffices LipschitzWith 1 (average U r) from this.continuous
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro x y
  rw [dist_eq_norm, dist_eq_norm, ← average_sub h.positive, NNReal.coe_one, one_mul]
  exact average_norm hr _

theorem average_cost_continuous (hr : 0 < r) :
    Continuous (fun v => cost A (average U r v)) := by
  simp_rw [cost_average h.positive hr, ← endpoint_energy h.positive hr]
  exact ENNReal.continuous_ofReal.comp (continuous_const.mul
    (Complex.continuous_im.comp ((average_continuous h hr).inner
      ((U r).continuous.sub continuous_id))))

theorem graph_closure (hx : ‖ξ‖ = 1) (hs : 0 < s) {P : ℝ → Prop}
    (hd : ξ ∈ closure (testSet M Ω P)) :
    (ξ, cost A ξ) ∈ closure (testGraph M (conjugate (U s) M) Ω A P) := by
  have hm := average_tendsto h.positive ξ
  have hc := cost_average_tendsto h.positive ξ
  apply isClosed_closure.mem_of_tendsto (hm.prodMk_nhds hc)
  have hb : 1/2 < ‖ξ‖ := by rw [hx]; norm_num
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hs),
      hm.norm.eventually (lt_mem_nhds hb)] with r hr hrs hrm
  change 0 < r at hr
  obtain ⟨z,hz,ht⟩ := mem_closure_iff_seq_limit.mp hd
  have hm' := ((average_continuous h hr).tendsto ξ).comp ht
  have hc' := ((average_cost_continuous h hr).tendsto ξ).comp ht
  apply isClosed_closure.mem_of_tendsto (hm'.prodMk_nhds hc')
  filter_upwards [hm'.norm.eventually (lt_mem_nhds hrm)] with n hn
  obtain ⟨⟨K,hK,hP,h₁⟩,L,hL,h₂⟩ := hz n
  exact subset_closure ⟨hn, rfl, cost_average_ne_top h.positive hr _,
    ⟨K,hK,hP,h₁.right h hr (show r < s from hrs).le⟩, L,hL,h₂.left h hr⟩

end UniqueCFT.Entropy.Pressure.Approximation
end
