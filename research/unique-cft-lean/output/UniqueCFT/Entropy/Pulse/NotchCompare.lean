module

public import UniqueCFT.Entropy.Pulse.NotchTube
public import UniqueCFT.Entropy.Pulse.NotchSeam
public import UniqueCFT.Geometry.Pulse.PlaneShift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A straight comparison tube fits between the opening and its
surrounding rectangle. The horizontal translation is a Weyl motion
and hence also acts on the unbounded straight cut. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse.Capped

open UniqueCFT.Geometry Geometry.Pulse Geometry.Wedge PulseWord.Algebra Set
open scoped ENNReal

variable {a L β : ℝ} {i j : Rails a L} {w : NotchInterval i j β} {s : NotchScale w}

private theorem width_le {R y : ℝ} (hR : 0 < R) : capWidth (2*R) y ≤ R := by
  apply Real.sqrt_le_iff.mpr
  exact ⟨hR.le,by linarith only [sq_nonneg (y-R)]⟩

private theorem reserves (o : NotchBox s) :
    ∃ l x : ℝ, 2*w.m < l ∧
      (∀ R ∈ Ioo (8*(s.r*β)) (16*(s.r*β)),
        capWindow (2*R) l ⊆ (fun z => z + (x:ℂ)) ⁻¹' o.window) ∧
      ((fun z => z + (x:ℂ)) ⁻¹' o.opening) ⊆ shallowWindow l w.m (2*(s.r*β)) := by
  refine ⟨w.d-w.b-8*w.m,w.b+4*w.m,by linarith only [w.length,w.buffer],?_,?_⟩
  · intro R hR z hz
    have hr := mul_pos s.positive w.positive
    have hw := width_le (y := z.im) (show 0 < R by linarith only [hr,hR.1])
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hz
    simp only [mem_preimage,NotchBox.window,rectangle,mem_ofPred_eq,mem_Ioo,
      Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,add_zero,
      NotchBox.left,NotchBox.right,NotchBox.depth]
    exact ⟨⟨by linarith only [h₃,hw,hR.2,s.narrow,o.pos,w.buffer],
      by linarith only [h₄,hw,hR.2,s.narrow,o.pos,w.buffer]⟩,h₁,
      by linarith only [h₂,hR.2,hr,o.pos]⟩
  · intro z hz
    simp only [mem_preimage,NotchBox.opening,rectangle,mem_ofPred_eq,mem_Ioo,
      Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,add_zero,
      NotchBox.start,NotchBox.stop] at hz
    exact ⟨by linarith only [hz.1.1,o.pos],by linarith only [hz.1.2,o.pos],hz.2⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : Wedge.System H} {Ω : H}

theorem plane_move (S : Wedge.System H) (x : ℝ) {A : Set ℂ} (ha : IsOpen A) :
    conjugate (S.weyl.op (-x) 0) (planeNet S.net A) =
      planeNet S.net ((fun z => z + (x:ℂ)) ⁻¹' A) := by
  have ht : IsOpen ((fun z => z + (x:ℂ)) ⁻¹' A) :=
    ha.preimage (continuous_id.add continuous_const)
  rw [planeNet_open _ ha,planeNet_open _ ht,← shifted_develop,
    S.weyl_image _ _ _ (isOpen_develop ha)]
  have he (p : Point) : weylMove (-x) 0 p = p - plane (x:ℂ) := by
    obtain ⟨q,y,v⟩ := p
    simp [weylMove,nullMove,plane,sub_eq_add_neg]
  apply congrArg S.net.alg
  ext p
  simp only [mem_image,he,shifted,mem_ofPred_eq]
  constructor
  · rintro ⟨q,hq,rfl⟩
    simpa using hq
  · exact fun h => ⟨_,h,add_sub_cancel_right _ _⟩

theorem planar_cost (S : Wedge.System H) (hΩ : ‖Ω‖ = 1)
    (hu : S.modular.vacuum = Ω) (hc : IsolatedCost Ω (planeNet S.net)) (o : NotchBox s) :
    chargeAt Ω (planeNet S.net (above 0)).commutant
      (planeNet S.net o.window).commutant (planeNet S.net o.opening) ≠ ⊤ := by
  obtain ⟨l,x,hl,hv,he⟩ := reserves o
  have hr := mul_pos s.positive w.positive
  have hn := pow_lt_pow_left₀ s.narrow (by positivity) (by decide : 2 ≠ 0)
  have hsq : 2*(16*(s.r*β))*(2*(s.r*β)) < w.m^2 := by
    linarith only [hn,sq_nonneg (s.r*β)]
  have h := hc.compare hΩ (planeNet_monotone _) w.buffer hl (by linarith only [hr])
    (by linarith only [hr]) (by linarith only [hr]) hsq hv he
  have hm := chargeAt_conjugate (S.weyl.op (-x) 0) hΩ
    (planeNet S.net (above 0)).commutant (planeNet S.net o.window).commutant
    (planeNet S.net o.opening)
  have hfix : S.weyl.op (-x) 0 Ω = Ω := by rw [← hu,S.vacuum_weyl]
  have ha : (fun z => z + (x:ℂ)) ⁻¹' above 0 = above 0 := by
    ext z
    simp [above]
  rw [hfix,← conjugate_commutant,← conjugate_commutant,plane_move _ _ (open_above _),
    ha,plane_move _ _ o.window_open,plane_move _ _ o.opening_open] at hm
  rwa [← hm]

end UniqueCFT.Entropy.Pulse.Capped
end
