module

public import UniqueCFT.Model.Loop.UnitContact
public import UniqueCFT.Entropy.Curve.Conserve
import Mathlib.Analysis.Normed.MulAction
import Mathlib.Tactic.Linarith

/-! A translation of the log mesh acts as a common dilation on all
three open components of a cut. It does not alter the continuum
charge because one unitary implements the dilation on the three regions. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep

open PulseWord.Algebra Set Real Filter

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {M : Set ℂ → VonNeumannAlgebra H} {S : Finset Site → ℝ}
    {t : ℕ → ℝ} {d R r : ℝ} {A B U V : Set ℂ}

private theorem magnify_preimage (hd : 0 < d) (X : Set ℂ) :
    magnify d X = (fun z => d⁻¹ • z) ⁻¹' X := by
  ext z
  constructor
  · rintro ⟨w,hw,rfl⟩
    rwa [mem_preimage,inv_smul_smul₀ hd.ne']
  intro hz
  exact ⟨_,hz,smul_inv_smul₀ hd.ne' z⟩

theorem Curve.Transfers.unshift
    (h : Curve.Transfers S (exp ∘ (fun i => t i + log d)) Ω M B U V)
    (hΩ : ‖Ω‖ = 1) (hs : PlanarMap Ω M M (fun z => d⁻¹ • z))
    (hd : 0 < d) (hw : Curve.Windows B U V) :
    Curve.Transfers S (exp ∘ t) Ω M (magnify d B) (magnify d U) (magnify d V) := by
  obtain ⟨w,hw',hm⟩ := hs
  have hc : Curve.charge Ω M (magnify d B) (magnify d U) (magnify d V) =
      Curve.charge Ω M B U V := by
    rw [Curve.charge,Curve.charge,magnify_preimage hd,magnify_preimage hd,magnify_preimage hd,
      hm _ hw.base hw.base_bound,hm _ hw.left hw.left_bound,hm _ hw.right hw.right_bound,
      ← conjugate_join]
    simpa only [hw'] using chargeAt_conjugate w hΩ (M B) (join (M B) (M U)) (M V)
  have he (n : ℕ) (X : Set ℂ) :
      magnify (exp (t n)) (magnify d X) = magnify (exp (t n + log d)) X := by
    simp only [magnify,image_image,smul_smul,exp_add,exp_log hd]
  apply h.converges.congr _ hc.symm
  exact Eventually.of_forall fun n => by simp only [Curve.reading,Function.comp_apply,he]

namespace ArcLoop

theorem CutTransfer.unshift
    (h : CutTransfer S (exp ∘ (fun i => t i + log d)) Ω M A B)
    (hΩ : ‖Ω‖ = 1) (hs : PlanarMap Ω M M (fun z => d⁻¹ • z))
    (hd : 0 < d) (hw : ContactPair A B) :
    CutTransfer S (exp ∘ t) Ω M (magnify d A) (magnify d B) := by
  have hc (X : Set ℂ) : closure (magnify d X) = magnify d (closure X) := by
    rw [magnify_preimage hd,magnify_preimage hd]
    exact ((Homeomorph.smulOfNeZero d⁻¹ (inv_ne_zero hd.ne')).preimage_closure _).symm
  have hi := smul_right_injective ℂ hd.ne'
  have he := Curve.Transfers.unshift h hΩ hs hd hw.windows
  rw [CutTransfer,hc,hc]
  simpa only [magnify,image_inter hi,image_sdiff hi] using he

theorem ContactCuts.from_unit
    (h : ContactCuts S (exp ∘ (fun i => t i + log (R+r))) Ω M (1-r/(R+r)) (r/(R+r)))
    (hΩ : ‖Ω‖ = 1) (hs : PlanarMap Ω M M (fun z => (R+r)⁻¹ • z))
    (hd : 0 < R+r) (hq : r/(R+r) ∈ Ioo (0:ℝ) (2/3)) :
    ContactCuts S (exp ∘ t) Ω M R r := by
  have hg : Gap (1-r/(R+r)+r/(R+r)) (r/(R+r)) :=
    ⟨hq.1,by linarith only [hq.2]⟩
  constructor
  · have he := h.gap.unshift hΩ hs hd hg.contact_gap
    simpa only [long₁,long₂,magnify_region hd,sub_add_cancel,mul_one,mul_div_cancel₀ _ hd.ne']
      using he
  intro j hj
  have he := (h.step j hj).unshift hΩ hs hd (hg.contact_step hj)
  simpa only [stepFirst,stepSecond,magnify_region hd,sub_add_cancel,mul_one,
    mul_div_cancel₀ _ hd.ne'] using he

end ArcLoop
end UniqueCFT.Entropy.Sweep
end
