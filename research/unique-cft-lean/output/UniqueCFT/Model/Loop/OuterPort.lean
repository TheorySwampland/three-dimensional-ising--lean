module

public import UniqueCFT.Model.Loop.Outer
public import UniqueCFT.Model.Loop.Frame
public import UniqueCFT.Lattice.Loop.ContactPort
import Mathlib.Tactic.Linarith

/-! Outer endpoints of a normal cut. Filling the missing circle turns
each union of a disk and its selected arms into a straight tube in a
rigid frame. Its homotheties localize independently of all other cuts. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Entropy Entropy.Sweep Entropy.Pulse Entropy.Sweep.Curve Entropy.Sweep.ArcLoop
open Entropy.Sweep.Inner.Saturation GNS.Spectrum
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Set Filter Real Metric
open scoped Topology

namespace Entropy.Sweep.Curve

variable {A : Set ℂ} {r a b : ℝ}

theorem Inset.tube_zero (hr : 0 < r) (ha : a ≤ 0) (hb : 0 ≤ b) :
    Inset (tube r a b) 0 := by
  filter_upwards [show ∀ᶠ s : ℝ in 𝓝[<] 1, s < 1 from self_mem_nhdsWithin,
    (eventually_gt_nhds (zero_lt_one : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds]
    with s hs hp z hz
  rw [smul_zero,sub_zero]
  have he : 0 < r - s*r := sub_pos.mpr (mul_lt_of_lt_one_left hr hs)
  obtain ⟨w,hw,hd⟩ := Metric.mem_closure_iff.mp hz _ he
  have hlo : a ≤ s*a := by linarith only [mul_le_mul_of_nonpos_right hs.le ha]
  have hhi : s*b ≤ b := mul_le_of_le_one_left hb hs.le
  have hs' := tube_mono hlo hhi _ ((scale_tube hp).mpr hw)
  obtain ⟨u,hu,hwu⟩ := (mem_tube_iff_exists (ha.trans hb)).mp hs'
  refine (mem_tube_iff_exists (ha.trans hb)).mpr ⟨u,hu,?_⟩
  rw [← dist_eq_norm] at hwu ⊢
  have hd' : dist (s • z) (s • w) < r - s*r := by
    rw [dist_smul₀,Real.norm_of_nonneg hp.le]
    exact (mul_le_of_le_one_left dist_nonneg hs.le).trans_lt hd
  exact (dist_triangle _ (s • w) _).trans_lt (by linarith only [hd',hwu])

theorem Inset.frame_zero (h : Inset A 0) (θ : Circle) (d : ℂ) :
    Inset (frame θ d ⁻¹' A) ((rotation θ).symm d) := by
  filter_upwards [h] with s hs z hz
  have ht := hs _ ((frame_isometry θ d).continuous.closure_preimage_subset _ hz)
  rw [smul_zero,sub_zero,frame,smul_sub] at ht
  rw [mem_preimage,frame,map_sub,map_smul,map_smul,LinearIsometryEquiv.apply_symm_apply,
    sub_smul,one_smul,sub_sub,sub_add_cancel]
  exact ht

theorem RegularUnions.symm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {M : Set ℂ → VonNeumannAlgebra H} {B U V : Set ℂ}
    (h : RegularUnions M B U V) : RegularUnions M B V U :=
  ⟨h.base,h.right,h.left,by rw [union_right_comm]; exact h.full⟩

end Entropy.Sweep.Curve

namespace FixedArmLimit

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {a t : ℕ → ℝ}
    {R : WightmanFamily 2} {α ρ u v : ℝ} {hμ : IsSubsequentialScalingLimit ν p a μ}
    {hR : IsWightmanReconstruction μ R} (h : FixedArmLimit hμ hR α t)

include h

theorem outer_wing (hp : 0 < ρ) (hu : u ≤ 0) (hv : 0 ≤ v) (θ : Circle) (d : ℂ) :
    OuterRegular (planeNet (completedGround hμ hR).net)
      (frame θ d ⁻¹' ball 0 ρ ∪ frame θ d ⁻¹' openWing ρ u v) := by
  let c := (rotation θ).symm d
  have he : frame θ d c = 0 := by
    simp only [Curve.frame,c,LinearIsometryEquiv.apply_symm_apply,sub_self]
  have hinc : ball (0 : ℂ) ρ ⊆ tube ρ u v := by
    simpa only [tube_singleton,Complex.ofReal_zero] using tube_mono hu hv ρ
  have hc := (frame_isometry θ d).continuous
  have ho := isOpen_tube ρ u v
  have ht := h.outer_inset (ho.preimage hc) (frame_window θ d (window_tube _ _ _)).bounded
    ⟨c,hinc (by rw [he]; exact mem_ball_self hp)⟩ ((Inset.tube_zero hp hu hv).frame_zero θ d)
  refine GNS.outer_fill ht ((isOpen_ball.preimage hc).union
    ((ho.sdiff isClosed_closedBall).preimage hc))
    (union_subset (preimage_mono hinc) (preimage_mono sdiff_subset)) ?_
  apply (Narrow.CurveCover.sphere c ρ).mono
  intro z hz
  have hm : frame θ d z ∈ closedBall 0 ρ :=
    by_contra fun hn => hz.2 (.inr ⟨hz.1,hn⟩)
  have hn : frame θ d z ∉ ball 0 ρ := fun hh => hz.2 (.inl hh)
  rw [mem_sphere,← (frame_isometry θ d).dist_eq z c,he]
  exact le_antisymm (mem_closedBall.mp hm) (not_lt.mp hn)

theorem outer_arms (hp : 0 < ρ) (hu : 0 ≤ u) (hv : 0 ≤ v) (θ : Circle) (d : ℂ) :
    RegularUnions (planeNet (completedGround hμ hR).net)
      (frame θ d ⁻¹' ball 0 ρ) (frame θ d ⁻¹' leftArm ρ u) (frame θ d ⁻¹' rightArm ρ v) := by
  refine ⟨?_,h.outer_wing hp (neg_nonpos.mpr hu) le_rfl θ d,h.outer_wing hp le_rfl hv θ d,?_⟩
  · rw [frame_disk]
    exact h.outer_inset isOpen_ball isBounded_ball (nonempty_ball.mpr hp) (Inset.disk hp)
  have he : leftArm ρ u ∪ rightArm ρ v = openWing ρ (-u) v := by
    unfold leftArm rightArm openWing
    rw [← tube_union (neg_nonpos.mpr hu) le_rfl hv ρ]
    ext z
    simp only [mem_union,Set.mem_sdiff,or_and_right]
  rw [union_assoc,← preimage_union,he]
  exact h.outer_wing hp (neg_nonpos.mpr hu) hv θ d

theorem outer_regular (hp : 0 < ρ) (m D : ℝ) (o : Bool) :
    RegularUnions (planeNet (completedGround hμ hR).net)
      (outerBase m D ρ o) (outerPiece m D ρ o false) (outerPiece m D ρ o true) := by
  have hl : 0 ≤ ρ*3 := mul_nonneg hp.le (by norm_num)
  have ht := h.outer_arms hp hl hl (rayFrame m o) (Complex.mk 0 (D-ρ))
  cases o
  · simpa only [outerBase,outerPiece,outerFrame,Bool.false_eq_true,ite_true,ite_false] using ht.symm
  simpa only [outerBase,outerPiece,outerFrame,Bool.true_eq_false,ite_true,ite_false] using ht

theorem outer_transfer (hα : 0 < α) (hp : 0 < ρ)
    (hr : AtRadius ν t (GNS.unitContact hμ hR) ρ) (m D : ℝ) (o : Bool) :
    Transfers (planeEntropy ν) (exp ∘ t) (GNS.vacuum R)
      (planeNet (completedGround hμ hR).net) (outerBase m D ρ o)
      (outerPiece m D ρ o false) (outerPiece m D ρ o true) := by
  have hl : 0 ≤ ρ*3 := mul_nonneg hp.le (by norm_num)
  have hw := Windows.arm ρ hl hl
  have ht := (h.arm_transfer hα hp hr (u := 3) (v := 3) (by norm_num) (by norm_num)).frame
    (planeEntropy_translation ν) (fun _ => exp_pos _) (GNS.vacuum_information R).unit
    (GNS.completed_rigid hμ hR) hw (rayFrame m o) (Complex.mk 0 (D-ρ))
  cases o
  · simpa only [outerBase,outerPiece,outerFrame,Bool.false_eq_true,ite_true,ite_false] using
      ht.symm (GNS.vacuum_information R).unit (GNS.completed_local hμ hR)
        (hw.frame (rayFrame m false) (Complex.mk 0 (D-ρ)))
  simpa only [outerBase,outerPiece,outerFrame,Bool.true_eq_false,ite_true,ite_false] using ht

end FixedArmLimit
end UniqueCFT
end
