module

public import UniqueCFT.Entropy.Loop.Anchor.Tip
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The actual sweep has Jacobian N² r (1 − cos (α − φ)).
The angular integral is over the near half of the opening. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Anchor.Bend

open Set Real MeasureTheory Geometry

variable (g : Bend)

def chart (N : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (N*p.1*sin (g.α-p.2),N*p.1*(cos (g.α-p.2)-1))

def differential (N : ℝ) (p : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ)
    !![N*sin (g.α-p.2), -(N*p.1)*cos (g.α-p.2);
      N*(cos (g.α-p.2)-1),N*p.1*sin (g.α-p.2)]).toContinuousLinearMap

theorem hasFDerivAt_chart (N : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (g.chart N) (g.differential N p) p := by
  unfold differential
  rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
  convert!
    HasFDerivAt.prodMk (𝕜 := ℝ)
      ((hasFDerivAt_fst.const_mul N).mul ((hasDerivAt_sin (g.α-p.2)).comp_hasFDerivAt p
        (hasFDerivAt_snd.const_sub _)))
      ((hasFDerivAt_fst.const_mul N).mul (((hasDerivAt_cos (g.α-p.2)).comp_hasFDerivAt p
        (hasFDerivAt_snd.const_sub _)).sub_const 1)) using 2 <;>
    simp [smul_smul,add_comm,mul_comm,neg_mul,smul_neg,neg_smul _ (ContinuousLinearMap.snd ℝ ℝ ℝ)]

theorem det_chart (N : ℝ) (p : ℝ × ℝ) :
    (g.differential N p).det = N^2*p.1*g.speed p.2 := by
  unfold differential speed
  simp only [LinearMap.det_toContinuousLinearMap,LinearMap.det_toLin,Matrix.det_fin_two_of]
  linear_combination N^2*p.1 * sin_sq_add_cos_sq (g.α-p.2)

def area (N s β : ℝ) :=
  (fun p : ℝ × ℝ => g.tip (N*p.1) p.2) '' (Ioo (s/4) (3*s/4) ×ˢ Ioo 0 (β/2))

theorem area_image (N s β : ℝ) :
    g.area N s β = Complex.measurableEquivRealProd.symm ''
      (g.chart N '' (Ioo (s/4) (3*s/4) ×ˢ Ioo 0 (β/2))) := by
  rw [image_image]
  rfl

variable {g} {N s β r : ℝ}

theorem scaled_interval (hN : 0 < N) (he : g.T = N*s) (hr : r ∈ Ioo (s/4) (3*s/4)) :
    N*r ∈ g.interval := by
  have ht : 0 < N*s := he ▸ g.total
  rw [interval,he]
  exact ⟨by linarith only [mul_lt_mul_of_pos_left hr.1 hN,ht],
    by linarith only [mul_lt_mul_of_pos_left hr.2 hN,ht]⟩

theorem Opening.chart_inj (h : g.Opening β) (hN : 0 < N) (he : g.T = N*s) :
    InjOn (g.chart N) (Ioo (s/4) (3*s/4) ×ˢ Ioo 0 (β/2)) := by
  rintro ⟨r,φ⟩ ⟨hr,hφ⟩ ⟨u,θ⟩ ⟨hu,hθ⟩ hv
  dsimp only at hr hφ hu hθ
  have hi := scaled_interval hN he hr
  have hj := scaled_interval hN he hu
  have ht : g.tip (N*r) φ = g.tip (N*u) θ := congrArg Complex.measurableEquivRealProd.symm hv
  have hk := congrArg g.clock ht
  rw [h.tip_clock hi hφ,h.tip_clock hj hθ] at hk
  have hr' := mul_left_cancel₀ hN.ne' hk
  subst u
  have hx : sin (g.α-φ) = sin (g.α-θ) :=
    mul_left_cancel₀ (g.positive hi).ne' (congrArg Complex.re ht)
  have hw {x : ℝ} (hx : x ∈ Ioo 0 (β/2)) : g.α-x ∈ Icc (-(π/2)) (π/2) :=
    ⟨by linarith only [(h.angles hx).1,pi_pos],(h.angles hx).2.1.le.trans (h.angles hx).2.2.le⟩
  exact Prod.ext rfl (sub_right_inj.mp (strictMonoOn_sin.injOn (hw hφ) (hw hθ) hx))

theorem Opening.area_subset (h : g.Opening β) (hN : 0 < N) (he : g.T = N*s) :
    g.area N s β ⊆ g.active := by
  rintro _ ⟨p,hp,rfl⟩
  exact h.tip_active (scaled_interval hN he hp.1) hp.2

def mass (g : Bend) (S : Finset Site → ℝ) (N β r : ℝ) :=
  ∫ φ in Ioo 0 (β/2), N^2*r*g.speed φ*g.price S (g.tip (N*r) φ)

theorem Opening.area_integral (h : g.Opening β) (hN : 0 < N) (he : g.T = N*s)
    {S : Finset Site → ℝ} {M : ℝ} (hs : Submodular S) (ht : TranslationInvariant S)
    (hm : SiteBound S M) (hd : ExteriorDecay S) :
    IntegrableOn (g.mass S N β) (Ioo (s/4) (3*s/4)) ∧
    (∫ r in Ioo (s/4) (3*s/4), g.mass S N β r) ≤
      exchange S g.active g.plate (g.flip g.plate) := by
  let A := Ioo (s/4) (3*s/4) ×ˢ Ioo 0 (β/2)
  let F := g.price S ∘ Complex.measurableEquivRealProd.symm
  let J (p : ℝ × ℝ) := N^2*p.1*g.speed p.2*g.price S (g.tip (N*p.1) p.2)
  have ha : MeasurableSet A := measurableSet_Ioo.prod measurableSet_Ioo
  have hh : ∀ p ∈ A, HasFDerivWithinAt (g.chart N) (g.differential N p) A p :=
    fun p _ => (g.hasFDerivAt_chart N p).hasFDerivWithinAt
  have hk : EqOn (fun p => |(g.differential N p).det| • F (g.chart N p)) J A := by
    intro p hp
    have hp' := g.positive (scaled_interval hN he hp.1)
    have hv := mul_pos hN hp'
    have hu : 0 ≤ g.speed p.2 := sub_nonneg.mpr (cos_le_one _)
    dsimp only
    rw [det_chart,abs_of_nonneg (mul_nonneg (by linarith only [hv] : 0 ≤ N^2*p.1) hu),smul_eq_mul]
    rfl
  obtain ⟨hi,hx⟩ := g.price_integral hs ht hm hd
  have hu := hi.mono_set (h.area_subset hN he)
  rw [area_image,Complex.volume_preserving_equiv_real_prod.symm.integrableOn_image
    Complex.measurableEquivRealProd.symm.measurableEmbedding] at hu
  have hin := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume ha hh
    (h.chart_inj hN he) F).mp hu
  have hj : IntegrableOn J A := hin.congr_fun hk ha
  have hv : (∫ z in g.area N s β, g.price S z) = ∫ p in A, J p := by
    rw [area_image,Complex.volume_preserving_equiv_real_prod.symm.setIntegral_image_emb
      Complex.measurableEquivRealProd.symm.measurableEmbedding]
    exact (integral_image_eq_integral_abs_det_fderiv_smul volume ha hh
      (h.chart_inj hN he) F).trans (setIntegral_congr_fun ha hk)
  change Integrable J ((volume.prod volume).restrict (Ioo (s/4) (3*s/4) ×ˢ Ioo 0 (β/2))) at hj
  change _ = ∫ p in Ioo (s/4) (3*s/4) ×ˢ Ioo 0 (β/2), J p ∂volume.prod volume at hv
  rw [← Measure.prod_restrict] at hj hv
  rw [integral_prod J hj] at hv
  exact ⟨hj.integral_prod_left,hv.symm.trans_le ((setIntegral_mono_set hi
    (.of_forall fun _ => g.price_nonneg hs hm _) (.of_forall fun _ hz => h.area_subset hN he hz)).trans_eq hx)⟩

end UniqueCFT.Entropy.Sweep.Anchor.Bend
end
