module

public import UniqueCFT.Lattice.Report.Projection.Signed
public import UniqueCFT.Lattice.Report.Projection.Posterior
public import UniqueCFT.Lattice.Report.Speed.Flip
public import UniqueCFT.Analysis.Scaling.Instrument

/-! The signed response is a posterior of the actual single-site
score. Its norm as a translated perturbation is controlled by the
sum of the L² norms of the signed kernel entries. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Projection

open MeasureTheory Filter QFTModel.Ising3D QFTInfra.Foundation Coupling Lift
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p} {i : P.menu.I}
    {μ : FieldLaw} {n : ℕ} {hn : 0 < n} {Δ : ℝ} {K : Kernel P.menu.A}
    (h : Fixed P i μ n hn Δ K) (w : Radial.Weight) (a : P.menu.A)

include h in
theorem physical_uniform (V : Set (Point 2)) (hv : Bornology.IsBounded V) :
    ∃ B, Uniform μ K V B := by
  obtain ⟨_,_,_,hL⟩ := h.support
  exact uniform hL h.realized h.lower P.menu.pos hv

def response (L : Signed P i) (x : Site → P.menu.A) : ℝ :=
  posterior μ K (L.score h (x 0)) x

def instrument (L : Direction P i) : Radial.Space P.menu.A :=
  bracket w a (response h (signed L))

theorem decay_response {B C : ℝ} (hU : Uniform μ K (region P i) B)
    (L : Signed P i) (hC : ∀ y, ‖L.score h y‖ ≤ C) :
    Decay ratio (B * C) (response h L) := by
  have he (y) := hU.decay (L.score_region h y)
  have hb (y) := mul_le_mul_of_nonneg_left (hC y) hU.nonneg
  refine ⟨ratio_pos,ratio_lt,mul_nonneg hU.nonneg ((norm_nonneg _).trans (hC (K 0).nonempty.some)),
    fun x => ((he (x 0)).bound x).trans (hb _),?_⟩
  intro m x y hxy
  rw [response,response,hxy _ (zero_box m)]
  exact ((he _).vary _ x y hxy).trans
    (mul_le_mul_of_nonneg_right (hb _) (pow_nonneg ratio_pos.le _))

theorem response_decay (L : Signed P i) : ∃ C, Decay ratio C (response h L) := by
  obtain ⟨_,hU⟩ := physical_uniform h _ (Metric.isBounded_ball (x := 0) (r := P.menu.radius i))
  refine ⟨_,decay_response h hU L (C := ∑ y, ‖L.score h y‖) ?_⟩
  exact fun y => Finset.single_le_sum (fun y _ => norm_nonneg (L.score h y))
    (Finset.mem_univ y)

theorem instrument_norm (hw : w.value^2 * ratio < 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ L : Direction P i, ‖instrument h w a L‖ ≤
      B * ∑ y, ‖L.vector μ y‖ := by
  obtain ⟨B,hU⟩ := physical_uniform h _ (Metric.isBounded_ball (x := 0) (r := P.menu.radius i))
  have hp := inv_nonneg.mpr P.menu.pos.le
  refine ⟨cost w ratio * B * P.menu.floor⁻¹,
    mul_nonneg (mul_nonneg (cost_nonneg w ratio_pos.le) hU.nonneg) hp,fun L => ?_⟩
  have hl (y) : ‖(signed L).score h y‖ ≤ P.menu.floor⁻¹ * ∑ y, ‖L.vector μ y‖ :=
    (score_norm h L y).trans (mul_le_mul_of_nonneg_left (Finset.single_le_sum
      (fun y _ => norm_nonneg (L.vector μ y)) (Finset.mem_univ y)) hp)
  rw [mul_assoc,mul_assoc]
  exact (decay_response h hU _ hl).norm_bracket hw a

def insert (μ : FieldLaw) (K : Kernel P.menu.A) (S : Finset Site) (x : Site → P.menu.A)
    (L : Signed P i) : ℝ :=
  ∫ X, L.val (x 0) X * Lift.record K (S.erase 0) x X ∂μ.toMeasure

theorem score_mean {S : Finset Site} (hs : 0 ∈ S) (L : Signed P i) (x : Site → P.menu.A) :
    mean μ K S x (L.score h (x 0)) = insert μ K S x L / mass μ K S x := by
  rw [mean,insert]
  congr 1
  apply integral_congr_ae
  filter_upwards [L.score_ae h (x 0)] with X hX
  have he : Lift.record K S x X = (K X).mass (x 0) * Lift.record K (S.erase 0) x X := by
    unfold Lift.record
    rw [← Finset.mul_prod_erase _ _ hs,show latticePoint 1 0 = 0 by ext; simp [latticePoint],
      Coupling.shift_zero]
  rw [hX,he,Signed.scoreFn,← mul_assoc,div_mul_cancel₀ _ ((K X).positive _).ne']

theorem response_limit (L : Signed P i) (x : Site → P.menu.A) :
    Tendsto (fun m => insert μ K (box m) x L / mass μ K (box m) x) atTop
      (𝓝 (response h L x)) := by
  obtain ⟨_,hU⟩ := physical_uniform h _ (Metric.isBounded_ball (x := 0) (r := P.menu.radius i))
  exact (hU.limit (L.score_region h (x 0)) x).congr fun m => score_mean h (zero_box m) L x

end UniqueCFT.Report.Projection
end
