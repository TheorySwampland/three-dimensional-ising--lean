module

public import StressTensor.Cone.Test
public import UniqueCFT.Conformal.Radial.Strong
import UniqueCFT.Field.TwoPointGeometry
import UniqueCFT.Conformal.Diamond.Scale

/-! Positive radial time shrinks every probe toward the origin. The
sample dilation already includes the field dimension, so the folded
word transforms without an additional coefficient. -/

@[expose] public section
noncomputable section
namespace StressTensor.Cone

open Filter QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open StressTensor.Separation UniqueCFT.Radial
open Real (exp exp_pos)
open scoped Topology

variable {f g : RealTest} {n : ℕ} {r : ℝ}

def dilate (Δ t : ℝ) (f : RealTest) : RealTest := UniqueCFT.Diamond.scaleTest Δ (-t) f

theorem dilate_apply (Δ t : ℝ) (f : RealTest) (x : Point 2) :
    dilate Δ t f x = exp (-t * (Δ-3)) * f (exp t • x) := by
  rw [dilate, UniqueCFT.Diamond.scaleTest_apply, neg_neg]

theorem test_dilate (Δ t : ℝ) (c : Fin 4) (f : RealTest) :
    test c (dilate Δ t f) = dilate Δ t (test c f) := by
  ext x
  simp only [test_apply, dilate_apply, act_smul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem word_dilate (Δ t : ℝ) (c : Fin n → Fin 4) (f : Fin n → RealTest) (ω : TemperedField) :
    word c (fun i => dilate Δ t (f i)) ω = word c f (sample Δ t ω) := by
  simp only [word, reading, test_dilate, sample_apply]
  rfl

theorem dilate_support (Δ t : ℝ) (hf : Probe f) :
    tsupport ⇑(dilate Δ t f) ⊆ (fun x => exp (-t) • x) '' tsupport ⇑f :=
  ((UniqueCFT.GNS.Spectrum.Edge.supported_scaleTest Δ (-t) (tsupport ⇑f) f).mp
    ⟨hf.compact, Set.Subset.rfl⟩).2

theorem Probe.dilate (hf : Probe f) (Δ t : ℝ) : Probe (dilate Δ t f) := by
  refine ⟨((UniqueCFT.GNS.Spectrum.Edge.supported_scaleTest Δ (-t) (tsupport ⇑f) f).mp
    ⟨hf.compact, Set.Subset.rfl⟩).1, ?_, ?_⟩
  · intro x
    rw [dilate_apply]
    exact mul_nonneg (exp_pos _).le (hf.nonneg _)
  intro x hx
  obtain ⟨y, hy, rfl⟩ := dilate_support Δ t hf hx
  exact ⟨mul_pos (exp_pos _) (hf.chamber y hy).1, mul_pos (exp_pos _) (hf.chamber y hy).2⟩

theorem dilate_disjoint (Δ t : ℝ) (hf : Probe f) (hg : Probe g)
    (hd : Disjoint (tsupport ⇑f) (tsupport ⇑g)) :
    Disjoint (tsupport ⇑(dilate Δ t f)) (tsupport ⇑(dilate Δ t g)) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  obtain ⟨u, hu, rfl⟩ := dilate_support Δ t hf hx
  obtain ⟨v, hv, he⟩ := dilate_support Δ t hg hy
  have e := smul_right_injective (Point 2) (exp_pos _).ne' he
  exact Set.disjoint_left.mp hd hu (e ▸ hv)

theorem dilate_inside (Δ t : ℝ) (hf : Probe f) (hi : tsupport ⇑f ⊆ inside r) :
    tsupport ⇑(dilate Δ t f) ⊆ inside (exp (-t) * r) := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := dilate_support Δ t hf hx
  exact (radius_scale (exp_pos _) y).trans_lt (mul_lt_mul_of_pos_left (hi hy) (exp_pos _))

theorem dilate_outside (Δ t : ℝ) (hf : Probe f) (ho : tsupport ⇑f ⊆ outside r) :
    tsupport ⇑(dilate Δ t f) ⊆ outside (exp (-t) * r) := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := dilate_support Δ t hf hx
  exact (mul_lt_mul_of_pos_left (ho hy) (exp_pos _)).trans_eq (radius_scale (exp_pos _) y).symm

theorem Probe.interior (hf : Probe f) : ∃ R : ℝ, tsupport ⇑f ⊆ inside R := by
  have hc : Continuous radius := by unfold radius; fun_prop
  obtain ⟨R, hR⟩ := hf.compact.isCompact.bddAbove_image hc.continuousOn
  exact ⟨R + 1, fun x hx => (hR (Set.mem_image_of_mem _ hx)).trans_lt (lt_add_one R)⟩

theorem Probe.exterior (hf : Probe f) : ∃ R : ℝ, 0 < R ∧ tsupport ⇑f ⊆ outside R := by
  have hc : Continuous radius := by unfold radius; fun_prop
  have hp (x : Point 2) (hx : x ∈ tsupport ⇑f) : 0 < radius x :=
    UniqueCFT.radius_pos_of_ne x (fun h => (hf.chamber x hx).1.ne' (congrFun h 0))
  obtain ⟨R, hR, h⟩ := hf.compact.isCompact.exists_forall_le' hc.continuousOn hp
  exact ⟨R / 2, half_pos hR, fun x hx => (half_lt_self hR).trans_le (h x hx)⟩

theorem eventual_inside (Δ : ℝ) (hf : Probe f) (hr : 0 < r) :
    ∀ᶠ t : ℝ in atTop, tsupport ⇑(dilate Δ t f) ⊆ inside r := by
  obtain ⟨R, hR⟩ := hf.interior
  have h := Real.tendsto_exp_neg_atTop_nhds_zero.mul_const R
  rw [zero_mul] at h
  filter_upwards [h.eventually_lt_const hr] with t ht
  exact fun _ hx => lt_trans (dilate_inside Δ t hf hR hx) ht

theorem eventual_outside (Δ : ℝ) (hf : Probe f) (_hr : 0 < r) :
    ∀ᶠ t : ℝ in atTop, tsupport ⇑(dilate Δ (-t) f) ⊆ outside r := by
  obtain ⟨R, hR, ho⟩ := hf.exterior
  filter_upwards [(Real.tendsto_exp_atTop.atTop_mul_const hR).eventually
    (eventually_gt_atTop r)] with t ht
  have h := dilate_outside Δ (-t) hf ho
  rw [neg_neg] at h
  exact fun _ hx => lt_trans ht (h hx)

end StressTensor.Cone
end
