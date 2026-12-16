module

public import UniqueCFT.Lattice.Report.Speed.Closed
import NonzeroQFT.AtlasUpperCubeGeometry
import Mathlib.Tactic.Linarith

/-! Uniform convergence to the reverse kernel on the closure of the
physical domain. This includes varying observables, such as the
derivative of the calibrated coarse letter. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Radial.Step

open Filter QFTModel.Ising3D
open ConstructiveQFT.Model.Ising3D.ScalingLimit (mem_box_iff_latticeRadius_le eventually_subset_box)
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n : ℕ} {w v : Weight} {a : P.menu.A}
    (D : Step P n w a) (x : Site → P.menu.A)
    {u : Space P.menu.A} {f : (Site → P.menu.A) → ℝ} {C ε : ℝ}

theorem expect_modulus (v : Weight) (C : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ j ≥ N, ∀ m ≥ N, ∀ u ∈ D.inputs, ∀ f, BoxBound v C f →
      dist (D.expect j x u f) (D.expect m x u f) ≤ ε := by
  obtain ⟨l,hl⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one
    (inv_nonneg.mpr v.pos.le) v.decay).const_mul C).eventually_le_const
      (show C*0 < ε/12 by rw [mul_zero]; positivity)).exists
  let B := |C|+1
  have hb : 0 < B := by unfold B; positivity
  have ht := (Reach.budget_limit (l+2)).const_mul B
  rw [mul_zero] at ht
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ht.eventually_le_const (show 0 < ε/12 by positivity))
  have hn : ∀ i ∈ box l, Response.Block.owner n i ∈ box (l+1) :=
    fun _ hi => owner_box D.positive (mem_box_iff_latticeRadius_le.mpr
      ((mem_box_iff_latticeRadius_le.mp hi).trans (Nat.le_mul_of_pos_left _ D.positive)))
  let M := max N (l+1)
  refine ⟨M,?_⟩
  intro j hj m hm u hu f hf
  let g := f ∘ cut a l
  have hg (z) : |g z| ≤ B :=
    (hf.size _).trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
  have hc (z) : |f z - g z| ≤ C * v.value⁻¹ ^ l :=
    hf.localize l _ _ (fun i hi => (cut_box a l z hi).symm)
  have h₁ (j : ℕ) (hj : M ≤ j) :
      dist (D.expect j x u f) (D.expect M x u g) ≤ ε/2 := by
    have hi := D.domain_inside (x := x) hu (le_max_right N (l+1)) hj hn
      (cut_reads a l f) hb hg
    have h₂ := hN j ((le_max_left _ _).trans hj)
    have h₃ := hN M (le_max_left _ _)
    refine ((dist_triangle _ (D.expect j x u g) _).trans (add_le_add
      (D.expect_gap j x u hc) hi)).trans ?_
    change C * v.value⁻¹ ^ l +
      B * (Reach.budget (l+2) (box j) (box j) + 3 * Reach.budget (l+2) (box M) (box M)) ≤ ε/2
    linarith only [hl,h₂,h₃,hε]
  exact (dist_triangle _ (D.expect M x u g) _).trans
    ((add_le_add (h₁ j hj) ((dist_comm _ _).trans_le (h₁ m hm))).trans_eq (add_halves ε))

theorem expect_limit (hu : u ∈ D.inputs) (hf : BoxBound v C f) :
    Tendsto (fun j => D.expect j x u f) atTop (𝓝 (D.reverse u f x)) := by
  apply tendsto_nhds_limUnder
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff.mpr
  intro ε he
  obtain ⟨N,hN⟩ := D.expect_modulus x v C (half_pos he)
  exact ⟨N,fun j hj m hm => (hN j hj m hm u hu f hf).trans_lt (half_lt_self he)⟩

theorem reverse_uniform {g : Space P.menu.A → (Site → P.menu.A) → ℝ}
    (hg : ∀ u ∈ D.inputs, BoxBound v C (g u)) :
    TendstoUniformlyOn (fun j u => D.expect j x u (g u)) (fun u => D.reverse u (g u) x)
      atTop D.inputs := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε he => ?_
  obtain ⟨N,hN⟩ := D.expect_modulus x v C (half_pos he)
  filter_upwards [eventually_ge_atTop N] with j hj u hu
  apply lt_of_le_of_lt _ (half_lt_self he)
  exact le_of_tendsto (((D.expect_limit x hu (hg u hu)).dist tendsto_const_nhds))
    ((eventually_ge_atTop N).mono fun m hm => hN m hm j hj _ hu _ (hg u hu))

theorem reverse_continuous (hf : BoxBound v C f) :
    ContinuousOn (fun u => D.reverse u f x) D.inputs :=
  (D.reverse_uniform x (g := fun _ => f) (fun _ _ => hf)).continuousOn
    (Eventually.of_forall fun j => (D.fixed_continuous j x f).continuousOn).frequently

theorem response_continuous (h : Space P.menu.A) (i : Site) :
    ContinuousOn (fun u => D.reverse u (D.response x u h i) x) D.inputs := by
  obtain ⟨B,hB,hc⟩ := D.logLetter_bound
  obtain ⟨k,hk⟩ := (eventually_subset_box (Seam.cell n i)).exists
  have hg (z) : Continuous (fun u => D.response x u h i z) := by
    let t := fun l => z (Formula.offset n i l).val
    have hd : Continuous (fun v => fderiv ℝ (D.logLetter t (x i)) v) :=
      continuous_iff_continuousAt.mpr fun v => (D.logLetter_analytic t (x i) v).fderiv.continuousAt
    exact hd.clm_apply continuous_const
  have hu := D.reverse_uniform x (g := fun u => D.response x u h i) (fun u hu =>
    (D.response_reads x u h i).boxBound_of_bound w hk (mul_nonneg hB (norm_nonneg _))
      (D.response_bound x u h hc (D.inputs_region hu) i))
  exact hu.continuousOn (Eventually.of_forall fun j =>
    (D.expect_continuous j x (g := fun u => D.response x u h i) hg).continuousOn).frequently

end UniqueCFT.Report.Radial.Step
end
