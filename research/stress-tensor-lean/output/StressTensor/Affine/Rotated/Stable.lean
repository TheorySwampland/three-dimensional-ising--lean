module

public import StressTensor.Affine.Rotated.Size
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Almost every physical point eventually has exactly the limiting
label and truncation decision. Stability is simultaneous over the labels,
so every choice of earlier cells in a priority order has the same limit. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Rotated

open QFTInfra.Foundation QFTModel.Ising3D Filter MeasureTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open Matrix StressTensor.Local UniqueCFT.Sampling
open ConstructiveQFT.Model.Ising3D.ScalingLimit (rotationPointEquiv)
open scoped Topology

variable {U : Tensor} {M L : ℕ}

theorem matrix_preserving (hU : U.transpose * U = 1) :
    MeasurePreserving U.mulVec volume volume := by
  have hd : |U.det| = 1 := by
    have h := congrArg Matrix.det hU
    rw [det_mul, det_transpose, det_one] at h
    exact (abs_eq_iff_mul_self_eq.mpr (h.trans (one_mul _).symm)).trans abs_one
  have hn := abs_pos.mp (hd.symm ▸ one_pos : 0 < |U.det|)
  refine ⟨(rotationPointEquiv U hU).continuous.measurable, ?_⟩
  rw [← Matrix.coe_mulVecLin, ← Matrix.toLin'_apply',
    Real.map_matrix_volume_pi_eq_smul_volume_pi hn, abs_inv, hd, inv_one,
    ENNReal.ofReal_one, one_smul]

theorem coord_preserving (hU : U.transpose * U = 1) (o : Point 2) :
    MeasurePreserving (coord U o) volume volume := by
  rw [show coord U o = U.transpose.mulVec ∘ (fun x : Point 2 => x + -o) by
    funext x; simp only [Function.comp_apply, coord, sub_eq_add_neg]]
  exact (matrix_preserving (transpose_orthogonal hU)).comp (measurePreserving_add_right volume (-o))

theorem coord_continuous (hU : U.transpose * U = 1) (o : Point 2) : Continuous (coord U o) :=
  (rotationPointEquiv U hU).symm.continuous.comp (continuous_id.sub continuous_const)

def sample (s : ℕ) (x : Point 2) : Point 2 :=
  latticePoint (Grid.mesh s) ((Grid.grid s).site x)

theorem sample_limit (x : Point 2) : Tendsto (fun s => sample s x) atTop (𝓝 x) :=
  tendsto_site Grid.vanishes Grid.grid x

theorem off_sphere (a : Point 2) (r : ℝ) :
    ∀ᵐ x ∂(volume : Measure (Point 2)), ‖x-a‖ ≠ r := by
  simpa only [ae_iff, ne_eq, not_not, ← dist_eq_norm, ← Metric.mem_sphere,
    Set.ofPred_mem_eq] using volume.addHaar_sphere a r

theorem owner_eventually (hU : U.transpose * U = 1) (o : Point 2) :
    ∀ᵐ x ∂volume, ∀ᶠ s in atTop, owner U o (sample s x) = owner U o x := by
  have h : ∀ᵐ x ∂volume, ∀ j : Site, ‖coord U o x - latticePoint 1 j‖ ≠ 1/2 :=
    ae_all_iff.mpr fun j => (coord_preserving hU o).quasiMeasurePreserving.ae
      (off_sphere (latticePoint 1 j) (1/2))
  filter_upwards [h] with x hx
  have he := (owner_near U o x).lt_of_ne (hx _)
  have ht := (((coord_continuous hU o).continuousAt.tendsto.comp (sample_limit x)).sub_const
    (latticePoint 1 (owner U o x))).norm
  filter_upwards [ht.eventually (gt_mem_nhds he)] with s hs
  exact owner_of_near hs

def patch (U : Tensor) (o : Point 2) (L M : ℕ) : Set (Point 2) :=
  {x | ‖x‖ ≤ L ∧ ‖coord U o x‖ ≤ M}

private theorem decision {u : ℕ → ℝ} {a b : ℝ}
    (h : Tendsto u atTop (𝓝 a)) (he : a ≠ b) : ∀ᶠ s in atTop, u s ≤ b ↔ a ≤ b := by
  rcases lt_or_gt_of_ne he with hl|hl
  · exact (h.eventually (gt_mem_nhds hl)).mono fun _ hu => iff_of_true (le_of_lt hu) hl.le
  exact (h.eventually (lt_mem_nhds hl)).mono fun _ hu => iff_of_false (not_le.mpr hu) hl.not_ge

theorem domain_eventually (hU : U.transpose * U = 1) (o : Point 2) (L M : ℕ) :
    ∀ᵐ x ∂volume, ∀ᶠ s in atTop, (Grid.grid s).site x ∈ domain U o s L M ↔ x ∈ patch U o L M := by
  have h := (coord_preserving hU o).quasiMeasurePreserving.ae (off_sphere 0 M)
  filter_upwards [off_sphere 0 L, h] with x hx hy
  rw [sub_zero] at hx hy
  have hs := sample_limit x
  have ht := (coord_continuous hU o).continuousAt.tendsto.comp hs
  filter_upwards [eventually_gt_atTop 0, decision hs.norm hx, decision ht.norm hy] with s hs h₁ h₂
  rw [mem_domain, Grid.mem_box hs]
  exact and_congr h₁ h₂

theorem cell_eventually (hU : U.transpose * U = 1) (o : Point 2) (L M : ℕ) (j : Site) :
    ∀ᵐ x ∂volume, ∀ᶠ s in atTop, (Grid.grid s).site x ∈ cell U o s L M j ↔
      x ∈ patch U o L M ∧ owner U o x = j := by
  filter_upwards [domain_eventually hU o L M, owner_eventually hU o] with x hx hy
  filter_upwards [hx,hy] with s hs ht
  rw [mem_cell, hs]
  exact and_congr_right fun _ => iff_of_eq (congrArg (· = j) ht)

theorem stable_union (hU : U.transpose * U = 1) (o : Point 2) (L : ℕ) (J : Finset (Labels M)) :
    Grid.Stable (fun s => J.biUnion fun j => cell U o s L M j.val) := by
  refine ⟨{x | x ∈ patch U o L M ∧ owner U o x ∈ J.image Subtype.val}, ?_⟩
  filter_upwards [domain_eventually hU o L M, owner_eventually hU o] with x hx hy
  filter_upwards [hx,hy] with s hs ht
  unfold sample at ht
  simp only [Finset.mem_biUnion, mem_cell, hs, ht, Finset.mem_image]
  exact ⟨fun ⟨j,hj,hp,he⟩ => ⟨hp,j,hj,he.symm⟩, fun ⟨hp,j,hj,he⟩ => ⟨j,hj,hp,he.symm⟩⟩

end StressTensor.Affine.Rotated
end
