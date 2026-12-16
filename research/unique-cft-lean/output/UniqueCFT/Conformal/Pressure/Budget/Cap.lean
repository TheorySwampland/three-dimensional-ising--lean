module

public import UniqueCFT.Conformal.Pressure.Budget.Window
public import UniqueCFT.Entropy.Pulse.NotchCompare
public import UniqueCFT.Entropy.Isolated.Bound

/-! A round-ended comparison tube at any radius in the prescribed
interval fits inside the smaller opening and covers a common shallow
probe. This comparison retains the numerical isolated-window price. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure.Budget

open Geometry.Wedge Geometry.Pulse PulseWord.Algebra Pulse Isolated Set
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : Geometry.Wedge.System H} {Ω : H} {g : ℝ → ℝ} {w r : ℝ}

def probe (w : ℝ) := rectangle (-(w/16)) (w/16) (w/256)

theorem probe_open (w : ℝ) : IsOpen (probe w) := open_rectangle _ _ _

theorem probe_inside (w : ℝ) : probe w ⊆ opening (w/2) := by
  rintro z ⟨⟨hx,hy⟩,hu,hv⟩
  exact ⟨⟨by linarith,by linarith⟩,hu,by linarith⟩

theorem probe_shift (w : ℝ) :
    (fun z : ℂ => z + (↑(-(w/8)) : ℂ)) ⁻¹' probe w ⊆ shallowWindow (w/4) (w/16) (w/256) := by
  intro z hz
  simp only [mem_preimage,probe,rectangle,mem_ofPred_eq,mem_Ioo,
    Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,add_zero] at hz
  exact ⟨by linarith [hz.1.1],by linarith [hz.1.2],hz.2⟩

theorem cap_shift (hw : 0 < w) (hr : r ∈ Ioo (w/32) (w/16)) :
    capWindow (2*r) (w/4) ⊆ (fun z : ℂ => z + (↑(-(w/8)) : ℂ)) ⁻¹' opening (w/2) := by
  intro z hz
  have hv : capWidth (2*r) z.im ≤ r := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by linarith [hr.1],by linarith only [sq_nonneg (z.im-r)]⟩
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hz
  simp only [mem_preimage,opening,rectangle,mem_ofPred_eq,mem_Ioo,
    Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,add_zero]
  exact ⟨⟨by linarith [hr.2],by linarith [hr.2]⟩,h₁,by linarith [hr.2]⟩

theorem cap_cost (S : Geometry.Wedge.System H) (hΩ : ‖Ω‖ = 1) (hu : S.modular.vacuum = Ω)
    (hw : 0 < w) (hr : r ∈ Ioo (w/32) (w/16))
    (hc : BoundAt Ω (planeNet S.net) g r) :
    chargeAt Ω (planeNet S.net (above 0)).commutant
      (planeNet S.net (opening (w/2))).commutant (planeNet S.net (probe w)) ≤
      ENNReal.ofReal (seriesCost r (w/4) g) := by
  let x := -(w/8)
  have hm := chargeAt_conjugate (S.weyl.op (-x) 0) hΩ
    (planeNet S.net (above 0)).commutant (planeNet S.net (opening (w/2))).commutant
    (planeNet S.net (probe w))
  have hfix : S.weyl.op (-x) 0 Ω = Ω := by rw [← hu,S.vacuum_weyl]
  have ha : (fun z => z + (x:ℂ)) ⁻¹' above 0 = above 0 := by ext z; simp [above]
  rw [hfix,← conjugate_commutant,← conjugate_commutant,Capped.plane_move _ _ (open_above _),
    ha,Capped.plane_move _ _ (opening_open _),Capped.plane_move _ _ (probe_open _)] at hm
  rw [← hm]
  have h₁ : 0 < w/16 := by positivity
  have h₂ : 2*(w/16) < w/4 := by linarith
  have h₃ : 0 < w/256 := by positivity
  have h₄ : w/256 < r := by linarith [hr.1]
  have h₅ : 2*r*(w/256) < (w/16)^2 := by nlinarith [hr.2]
  have hk := planeNet_monotone S.net
  have hi := probe_shift w
  have ho := cap_shift hw hr
  have hq := hi.trans (shallow_inside h₁ h₄)
  have he : (fun z => z + (x:ℂ)) ⁻¹' probe w ⊆ above 0 := fun _ hz => (hi hz).2.2.1
  exact (chargeAt_le_of_interval hΩ le_rfl (anti (hk ho)) (anti (hk he)) (anti (hk hq))).trans
    ((chargeAt_mono _ _ _ (hk hi)).trans (hc h₁ h₂ h₃ h₄ h₅))

end UniqueCFT.Entropy.Pressure.Budget
end
