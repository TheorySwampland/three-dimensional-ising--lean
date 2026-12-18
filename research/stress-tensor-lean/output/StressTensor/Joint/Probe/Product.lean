module

public import StressTensor.Joint.Probe.Bound
import UniqueCFT.Field.Coupling.Dense

/-! L² multiplication by bounded local readings. Bounded cylinders are
used only for the equality testing an individual pair, before taking
any limit. This leaves the exterior L² test unrestricted. -/

@[expose] public section
noncomputable section
namespace StressTensor.Joint.Probe

open MeasureTheory Filter QFTInfra.Foundation QFTModel.Ising3D Submodule
open QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Coupling
open UniqueCFT.Radial (Ambient localSpace)
open KernelScale (space)
open scoped Topology RealInnerProductSpace

variable {μ : FieldLaw} {F G X Y : Ambient μ} {B C : ℝ} {U V W : Set (Point 2)}

open scoped Classical in
def packet (F G : Ambient μ) : Ambient μ :=
  if h : MemLp (fun ω => F ω * G ω) 2 μ.toMeasure then h.toLp _ else 0

theorem packet_ae (h : Capped (μ := μ) F) (G : Ambient μ) :
    packet (μ := μ) F G =ᵐ[μ.toMeasure] fun ω => F ω * G ω := by
  obtain ⟨C,hC⟩ := h
  have hm : MemLp (fun ω => F ω * G ω) 2 μ.toMeasure := by
    refine (Lp.memLp G).of_le_mul (c := C)
      ((Lp.aestronglyMeasurable F).mul (Lp.aestronglyMeasurable G)) ?_
    filter_upwards [hC] with ω hω
    rw [norm_mul, Real.norm_eq_abs (F ω)]
    exact mul_le_mul_of_nonneg_right hω (norm_nonneg _)
  rw [packet, dite_eq_left hm]
  exact hm.coeFn_toLp

theorem packet_local (h : Capped (μ := μ) F) (hf : F ∈ localSpace μ U)
    (hg : G ∈ localSpace μ U) : packet (μ := μ) F G ∈ localSpace μ U := by
  have hu : AEStronglyMeasurable[localField U] F μ.toMeasure :=
    mem_lpMeas_iff_aestronglyMeasurable.mp hf
  have hv : AEStronglyMeasurable[localField U] G μ.toMeasure :=
    mem_lpMeas_iff_aestronglyMeasurable.mp hg
  exact mem_lpMeas_iff_aestronglyMeasurable.mpr ((hu.mul hv).congr (packet_ae h G).symm)

theorem packet_dist (hf : ∀ᵐ ω ∂μ.toMeasure, |F ω| ≤ B)
    (hx : Capped (μ := μ) X) (hy : ∀ᵐ ω ∂μ.toMeasure, |Y ω| ≤ C) :
    ‖packet (μ := μ) F G - packet (μ := μ) X Y‖ ≤ B * ‖G - Y‖ + C * ‖F - X‖ := by
  apply le_trans (norm_sub_le_norm_sub_add_norm_sub _ (packet (μ := μ) F Y) _)
  apply add_le_add
  · apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hf,Lp.coeFn_sub (packet (μ := μ) F G) (packet (μ := μ) F Y),
      packet_ae (μ := μ) (F := F) ⟨_,hf⟩ G,packet_ae (μ := μ) (F := F) ⟨_,hf⟩ Y,
      Lp.coeFn_sub G Y] with ω hω h₁ h₂ h₃ h₄
    rw [h₁,Pi.sub_apply,h₂,h₃,← mul_sub,h₄,Pi.sub_apply,norm_mul,Real.norm_eq_abs (F ω)]
    exact mul_le_mul_of_nonneg_right hω (norm_nonneg _)
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [hy,Lp.coeFn_sub (packet (μ := μ) F Y) (packet (μ := μ) X Y),
    packet_ae (μ := μ) (F := F) ⟨_,hf⟩ Y,packet_ae hx Y,Lp.coeFn_sub F X]
    with ω hω h₁ h₂ h₃ h₄
  rw [h₁,Pi.sub_apply,h₂,h₃,← sub_mul,h₄,Pi.sub_apply,norm_mul,mul_comm,Real.norm_eq_abs (Y ω)]
  exact mul_le_mul_of_nonneg_right hω (norm_nonneg _)

theorem packet_tendsto {f g : ℕ → Ambient μ}
    (hf : Tendsto f atTop (𝓝 X)) (hg : Tendsto g atTop (𝓝 Y))
    (hb : ∀ᶠ n in atTop, ∀ᵐ ω ∂μ.toMeasure, |f n ω| ≤ B)
    (hx : Capped (μ := μ) X) (hy : Capped (μ := μ) Y) :
    Tendsto (fun n => packet (μ := μ) (f n) (g n)) atTop (𝓝 (packet (μ := μ) X Y)) := by
  obtain ⟨C,hC⟩ := hy
  have ht := ((hg.sub_const Y).norm.const_mul B).add ((hf.sub_const X).norm.const_mul C)
  simp only [sub_self,norm_zero,mul_zero,add_zero] at ht
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (hb.mono fun _ hn => packet_dist hn hx hC) ht

theorem test_bounded (h : ∀ Z ∈ localSpace μ U, Capped (μ := μ) Z → ⟪Z,F⟫ = ⟪Z,G⟫)
    (hx : X ∈ localSpace μ U) : ⟪X,F⟫ = ⟪X,G⟫ := by
  have hc : IsClosed {Z : Ambient μ | ⟪Z,F⟫ = ⟪Z,G⟫} :=
    isClosed_eq (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)
  refine closure_minimal (s := (Cylinder.functions U μ.toMeasure : Set (Ambient μ))) ?_ hc
    (Cylinder.total U μ.toMeasure hx)
  intro Z hZ
  obtain ⟨ι,hi,f,A,C,hA,hC,he⟩ := hZ
  have hm : Measurable[localField U] (Cylinder.read f) :=
    Cylinder.read_local f
  refine h Z (mem_lpMeas_iff_aestronglyMeasurable.mpr
    ((hA.measurable.comp hm).stronglyMeasurable.aestronglyMeasurable.congr he.symm)) ⟨C,?_⟩
  filter_upwards [he] with ω hω
  rw [hω]
  exact hC _

end StressTensor.Joint.Probe
end
