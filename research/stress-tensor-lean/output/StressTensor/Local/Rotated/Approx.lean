module

public import StressTensor.Local.Rotated.Sample

/-! Approximate the two projections of a frozen physical harmonic
simultaneously. The same smooth function works in both frames because
each family of active sensors lies inside a vanishing collar of the
same cube after rotation. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local.Rotated

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open UniqueCFT.Radial
open Affine.Rotated (coord mem_domain norm_mulVec)
open Grid (Box siteLift Physical)
open scoped Topology

variable {s M : ℕ} {δ ε : ℝ}

theorem sensor_outside (u : Point 2) (M : ℕ) (hs : 0 < s) (he : 2*(s:ℝ)⁻¹ ≤ δ) :
    ∀ z, ∀ᵐ x ∂volume, (M:ℝ) + δ < ‖x‖ → sensor u M s z x = 0 := by
  intro z
  have hU := householder_orthogonal u
  let g := coord (householder u) 0
  let V := embed (inner_subset u s M) z
  filter_upwards [Grid.Rigid.turn_ae hU 0 (siteLift s (2*M) V),
    (Affine.Rotated.coord_preserving hU 0).quasiMeasurePreserving.ae
      (Grid.siteLift_ae s (2*M) hs V)] with x h₁ h₂ hx
  have hout : (Grid.grid s).site (g x) ∉ inner u M s := by
    intro hi
    let y := latticePoint (Grid.mesh s) ((Grid.grid s).site (g x))
    have hnear : ‖y - g x‖ ≤ (s:ℝ)⁻¹ := by
      unfold y
      rw [Grid.mesh_eq s hs]
      exact Fourier.near hs _
    have hnorm : ‖g y‖ ≤ (M:ℝ) := (mem_domain.mp hi).2
    have hdist : ‖g y - x‖ ≤ δ := by
      have ht := norm_mulVec hU (y - g x)
      rw [Matrix.mulVec_sub] at ht
      have hy : g y = (householder u).mulVec y := (coord_mirror _ _).trans (mirror_motion _ _)
      have hz : (householder u).mulVec (g x) = x := by
        rw [← mirror_motion, show g x = _ from coord_mirror u x, mirror_twice]
      rw [← hy,hz] at ht
      exact ht.trans ((mul_le_mul_of_nonneg_left hnear zero_le_two).trans he)
    rw [norm_sub_rev] at hdist
    exact hx.not_ge ((norm_le_norm_sub_add x (g y)).trans
      ((add_le_add hdist hnorm).trans_eq (add_comm _ _)))
  change Grid.Rigid.turn hU 0 (siteLift s (2*M) V) x = 0
  rw [h₁, Function.comp_apply, h₂]
  split
  · unfold V
    rw [embed_apply, extension, dite_eq_right hout, mul_zero]
  · rfl

theorem box_outside (M : ℕ) (hs : 0 < s) (he : (s:ℝ)⁻¹ ≤ δ) :
    ∀ z, ∀ᵐ x ∂volume, (M:ℝ) + δ < ‖x‖ → siteLift s M z x = 0 := by
  intro z
  filter_upwards [Grid.siteLift_ae s M hs z] with x hz hx
  rw [hz]
  split
  · next hi =>
      have hm := (Grid.mem_box hs M _).mp hi
      rw [Grid.mesh_eq _ hs] at hm
      have hn := (Fourier.near hs x).trans he
      rw [norm_sub_rev] at hn
      exact False.elim (hx.not_ge ((norm_le_norm_sub_add x _).trans
        ((add_le_add hn hm).trans_eq (add_comm _ _))))
  · rfl

private theorem approximate {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (J : E →ₗᵢ[ℝ] Physical) (x : E) (v : Physical)
    {φ ψ : RealTest} (hp : dist v (ψ.toLp 2 volume) ≤ ε/3)
    (hb : ‖Support.band M δ ψ‖ ≤ ε/3)
    (hout : ∀ z, ∀ᵐ y ∂volume, (M:ℝ) + δ < ‖y‖ → J z y = 0)
    (h₁ : ∀ y, ‖y‖ ≤ (M:ℝ)-δ → φ y = ψ y) (h₂ : ∀ y, |ψ y - φ y| ≤ |ψ y|)
    (hx : dist (J x) (φ.toLp 2 volume) ≤ ε/3) :
    dist (project J v) x ≤ ε := by
  have ha := (project_dist J _ _).trans hp
  have hc := (Support.projection_bound J hout h₁ h₂).trans hb
  have hd := (project_dist J _ _).trans hx
  rw [project_apply, dist_comm x] at hd
  exact (dist_triangle _ _ _).trans ((add_le_add ha
    ((dist_triangle _ _ _).trans (add_le_add hc hd))).trans (by linarith))

theorem paired (u : Point 2) (M : ℕ) (v : Physical) (ε : ℝ) (he : 0 < ε) :
    ∃ φ : RealTest, tsupport (φ : Point 2 → ℝ) ⊆ {x | ‖x‖ < (M:ℝ)} ∧
      ∀ᶠ s in atTop, dist (project (siteLift s M) v) (Fourier.sample s M φ) ≤ ε ∧
        dist (project (sensor u M s) v) (Support.sample s (inner u M s) ((mirror u).pull φ)) ≤ ε := by
  have hd : DenseRange (SchwartzMap.toLpCLM ℝ ℝ 2 (volume : Measure (Point 2))) :=
    SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
  have ht : 0 < ε/3 := by positivity
  obtain ⟨ψ,hψ⟩ := hd.exists_dist_lt v ht
  have hm := Fourier.mesh.mono_right nhdsWithin_le_nhds
  obtain ⟨k,hk,hb⟩ := ((eventually_gt_atTop 0).and
    (((Support.band_limit M ψ).comp hm).eventually_le_const ht)).exists
  have hk' : 0 < (k:ℝ)⁻¹ := by positivity
  obtain ⟨φ,hφ,h₁,h₂⟩ := Support.trim ψ M hk'
  refine ⟨φ,hφ,?_⟩
  filter_upwards [eventually_gt_atTop 0, hm.eventually_le_const (half_pos hk'),
    Metric.tendsto_nhds.mp (Fourier.lift_tendsto hφ) _ ht,
    Metric.tendsto_nhds.mp (lift_sample u hφ) _ ht] with s hs hs' ha hc
  have hp : dist v (ψ.toLp 2 volume) ≤ ε/3 := hψ.le
  exact ⟨approximate _ _ _ hp hb (box_outside M hs (hs'.trans (half_le_self hk'.le))) h₁ h₂ ha.le,
    approximate _ _ _ hp hb (sensor_outside u M hs (by linarith only [hs'])) h₁ h₂ hc.le⟩

end StressTensor.Local.Rotated
end
