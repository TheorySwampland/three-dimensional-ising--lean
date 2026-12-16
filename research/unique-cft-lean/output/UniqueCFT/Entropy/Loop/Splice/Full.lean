module

public import UniqueCFT.Entropy.Loop.Splice.Sweep
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith

/-! The last negative arc meets the outer base disk. Its radius
can be less than one quarter of their combined radii, so the reach
comparison must include the full range of the two clocks. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Anchor.Bend

open Set Real MeasureTheory Geometry

variable (g : Bend) {ρ : ℝ}

def reach (N s β : ℝ) :=
  (fun p : ℝ × ℝ => g.tip (N*p.1) p.2) '' (Ioo (s/8) (7*s/8) ×ˢ Ioo 0 (β/2))

theorem reach_image (N s β : ℝ) :
    g.reach N s β = Complex.measurableEquivRealProd.symm ''
      (g.chart N '' (Ioo (s/8) (7*s/8) ×ˢ Ioo 0 (β/2))) := by
  rw [image_image]
  rfl

variable {g} {N s β r : ℝ}

theorem scaled_full (hN : 0 < N) (he : g.T = N*s) (hr : r ∈ Ioo (s/8) (7*s/8)) :
    N*r ∈ g.interval := by
  rw [interval,he]
  exact ⟨by linarith only [mul_lt_mul_of_pos_left hr.1 hN],
    by linarith only [mul_lt_mul_of_pos_left hr.2 hN]⟩

theorem Opening.chart_full (h : g.Opening β) (hN : 0 < N) (he : g.T = N*s) :
    InjOn (g.chart N) (Ioo (s/8) (7*s/8) ×ˢ Ioo 0 (β/2)) := by
  rintro ⟨r,φ⟩ ⟨hr,hφ⟩ ⟨u,θ⟩ ⟨hu,hθ⟩ hv
  dsimp only at hr hφ hu hθ
  have hi := scaled_full hN he hr
  have hj := scaled_full hN he hu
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

theorem Opening.reach_subset (h : g.Opening β) (hN : 0 < N) (he : g.T = N*s) :
    g.reach N s β ⊆ g.active := by
  rintro _ ⟨p,hp,rfl⟩
  exact h.tip_active (scaled_full hN he hp.1) hp.2


theorem Opening.payload_full (h : g.Opening β) (hdisk : g.Reserve ρ) (hN : 0 < N) (he : g.T = N*s)
    {S : Finset Site → ℝ} {M : ℝ} (hs : Submodular S) (ht : TranslationInvariant S)
    (hm : SiteBound S M) (hd : ExteriorDecay S) :
    IntegrableOn (g.payload ρ S N β) (Ioo (s/8) (7*s/8)) ∧
    (∫ r in Ioo (s/8) (7*s/8), g.payload ρ S N β r) ≤
      exchange S g.active (g.filled ρ) (g.flip (g.filled ρ)) := by
  let A := Ioo (s/8) (7*s/8) ×ˢ Ioo 0 (β/2)
  let F := g.cost ρ S ∘ Complex.measurableEquivRealProd.symm
  let J (p : ℝ × ℝ) := N^2*p.1*g.speed p.2*g.cost ρ S (g.tip (N*p.1) p.2)
  have ha : MeasurableSet A := measurableSet_Ioo.prod measurableSet_Ioo
  have hh : ∀ p ∈ A, HasFDerivWithinAt (g.chart N) (g.differential N p) A p :=
    fun p _ => (g.hasFDerivAt_chart N p).hasFDerivWithinAt
  have hk : EqOn (fun p => |(g.differential N p).det| • F (g.chart N p)) J A := by
    intro p hp
    have hp' := g.positive (scaled_full hN he hp.1)
    have hv := mul_pos hN hp'
    have hu : 0 ≤ g.speed p.2 := sub_nonneg.mpr (cos_le_one _)
    dsimp only
    rw [det_chart,abs_of_nonneg (mul_nonneg (by linarith only [hv] : 0 ≤ N^2*p.1) hu),smul_eq_mul]
    rfl
  obtain ⟨hi,hx⟩ := hdisk.integral hs ht hm hd
  have hu := hi.mono_set (h.reach_subset hN he)
  rw [reach_image,Complex.volume_preserving_equiv_real_prod.symm.integrableOn_image
    Complex.measurableEquivRealProd.symm.measurableEmbedding] at hu
  have hin := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume ha hh
    (h.chart_full hN he) F).mp hu
  have hj : IntegrableOn J A := hin.congr_fun hk ha
  have hv : (∫ z in g.reach N s β, g.cost ρ S z) = ∫ p in A, J p := by
    rw [reach_image,Complex.volume_preserving_equiv_real_prod.symm.setIntegral_image_emb
      Complex.measurableEquivRealProd.symm.measurableEmbedding]
    exact (integral_image_eq_integral_abs_det_fderiv_smul volume ha hh
      (h.chart_full hN he) F).trans (setIntegral_congr_fun ha hk)
  change Integrable J ((volume.prod volume).restrict (Ioo (s/8) (7*s/8) ×ˢ Ioo 0 (β/2))) at hj
  change _ = ∫ p in Ioo (s/8) (7*s/8) ×ˢ Ioo 0 (β/2), J p ∂volume.prod volume at hv
  rw [← Measure.prod_restrict] at hj hv
  rw [integral_prod J hj] at hv
  exact ⟨hj.integral_prod_left,hv.symm.trans_le ((setIntegral_mono_set hi
    (.of_forall fun _ => hdisk.nonneg hs hm _) (.of_forall fun _ hz => h.reach_subset hN he hz)).trans_eq hx)⟩

end UniqueCFT.Entropy.Sweep.Anchor.Bend
end
