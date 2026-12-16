module

public import UniqueCFT.Entropy.Loop.Splice.Trap
public import UniqueCFT.Entropy.Loop.Anchor.Jacobian
import Mathlib.Tactic.Linarith

/-! The area integral for the enlarged pair of tangent disks, in
lattice units. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Anchor.Bend

open Set Real MeasureTheory Geometry

variable {g : Bend} {ρ N s β : ℝ}

def payload (g : Bend) (ρ : ℝ) (S : Finset Site → ℝ) (N β r : ℝ) :=
  ∫ φ in Ioo 0 (β/2), N^2*r*g.speed φ*g.cost ρ S (g.tip (N*r) φ)

theorem Opening.payload_integral (h : g.Opening β) (hdisk : g.Reserve ρ) (hN : 0 < N) (he : g.T = N*s)
    {S : Finset Site → ℝ} {M : ℝ} (hs : Submodular S) (ht : TranslationInvariant S)
    (hm : SiteBound S M) (hd : ExteriorDecay S) :
    IntegrableOn (g.payload ρ S N β) (Ioo (s/4) (3*s/4)) ∧
    (∫ r in Ioo (s/4) (3*s/4), g.payload ρ S N β r) ≤
      exchange S g.active (g.filled ρ) (g.flip (g.filled ρ)) := by
  let A := Ioo (s/4) (3*s/4) ×ˢ Ioo 0 (β/2)
  let F := g.cost ρ S ∘ Complex.measurableEquivRealProd.symm
  let J (p : ℝ × ℝ) := N^2*p.1*g.speed p.2*g.cost ρ S (g.tip (N*p.1) p.2)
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
  obtain ⟨hi,hx⟩ := hdisk.integral hs ht hm hd
  have hu := hi.mono_set (h.area_subset hN he)
  rw [area_image,Complex.volume_preserving_equiv_real_prod.symm.integrableOn_image
    Complex.measurableEquivRealProd.symm.measurableEmbedding] at hu
  have hin := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume ha hh
    (h.chart_inj hN he) F).mp hu
  have hj : IntegrableOn J A := hin.congr_fun hk ha
  have hv : (∫ z in g.area N s β, g.cost ρ S z) = ∫ p in A, J p := by
    rw [area_image,Complex.volume_preserving_equiv_real_prod.symm.setIntegral_image_emb
      Complex.measurableEquivRealProd.symm.measurableEmbedding]
    exact (integral_image_eq_integral_abs_det_fderiv_smul volume ha hh
      (h.chart_inj hN he) F).trans (setIntegral_congr_fun ha hk)
  change Integrable J ((volume.prod volume).restrict (Ioo (s/4) (3*s/4) ×ˢ Ioo 0 (β/2))) at hj
  change _ = ∫ p in Ioo (s/4) (3*s/4) ×ˢ Ioo 0 (β/2), J p ∂volume.prod volume at hv
  rw [← Measure.prod_restrict] at hj hv
  rw [integral_prod J hj] at hv
  exact ⟨hj.integral_prod_left,hv.symm.trans_le ((setIntegral_mono_set hi
    (.of_forall fun _ => hdisk.nonneg hs hm _) (.of_forall fun _ hz => h.area_subset hN he hz)).trans_eq hx)⟩

end UniqueCFT.Entropy.Sweep.Anchor.Bend
end
