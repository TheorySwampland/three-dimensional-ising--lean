module

public import UniqueCFT.Conformal.Pressure.ThinDual
public import UniqueCFT.Entropy.Pulse.ThinRange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Simultaneous admissibility of shallow openings

After one fixed horizontal placement the open subgraph of a compact
roof fits in the cap window for every sufficiently small scale. The
rate of decrease of the scale can be chosen independently.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse

open Geometry.Wedge Geometry.Pulse PulseWord.Algebra Set Filter
open UniqueCFT.Modular.Inclusion Notch
open scoped ENNReal Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {Ω : H} {M : Set ℂ → VonNeumannAlgebra H} {f : Profile}
    {x t : ℝ}

def placedRoof (t x : ℝ) (f : Profile) : Profile := fun y => t * f (y+x)

theorem roof_placed (hf : Roof f) (ht : 0 < t) (x : ℝ) : Roof (placedRoof t x f) := by
  have h : placedRoof t x f = shallow t⁻¹ (-x) f := by
    funext y
    simp [shallow,placedRoof,sub_neg_eq_add,mul_comm]
  rw [h]
  exact hf.shrink (inv_pos.mpr ht) (-x)

theorem exposed_placed (t x : ℝ) (f : Profile) :
    (fun z : ℂ => z+(x:ℂ)) ⁻¹' opening (t • f) = opening (placedRoof t x f) := by
  ext z
  simp [opening,above,lower,placedRoof]

theorem upper_placed (t x : ℝ) (f : Profile) :
    (fun z : ℂ => z+(x:ℂ)) ⁻¹' upper (t • f) 0 = upper (placedRoof t x f) 0 := by
  ext z
  simp [Notch.upper,placedRoof]

theorem ThinRange.choice (h : ThinRange Ω M) (hm : Monotone M) (hf : Roof f) :
    ∃ x O, ∀ᶠ t in 𝓝[>] (0:ℝ), Choice Ω M (placedRoof t x f) O := by
  obtain ⟨R,hR,hw⟩ := h
  obtain ⟨r,hr,hs⟩ := hf.compact
  obtain ⟨D,hD,hu⟩ := hf.height
  let L := 2*r+4
  have hl : 2*1 < L := by unfold L; linarith only [hr]
  obtain ⟨_,_,hw'⟩ := hw one_pos hl
  have he : Tendsto (fun t : ℝ => t*D) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds (by simpa using
      ((show Tendsto (fun t : ℝ => t) (𝓝 0) (𝓝 0) from tendsto_id).mul_const D))
  have hq : Tendsto (fun t : ℝ => 2*R*(t*D)) (𝓝[>] 0) (𝓝 0) := by
    simpa using he.const_mul (2*R)
  refine ⟨-(r+2),capWindow (2*R) L,?_⟩
  filter_upwards [self_mem_nhdsWithin,he.eventually_lt_const hR,
    hq.eventually_lt_const (show 0 < (1:ℝ)^2 by norm_num)] with t ht he' hq'
  have ht' : 0 < t := ht
  have hbound (y : ℝ) : placedRoof t (-(r+2)) f y ≤ t*D :=
    mul_le_mul_of_nonneg_left (hu _) ht'.le
  have hh : opening (placedRoof t (-(r+2)) f) ⊆ shallowWindow L 1 (t*D) := by
    rintro z ⟨hp,hb⟩
    have hz : z.im < t * f (z.re+ -(r+2)) := hb
    have hsmall : |z.re + -(r+2)| < r := by
      by_contra! hn
      rw [hs _ hn,mul_zero] at hz
      exact hz.not_ge (show 0 < z.im from hp).le
    obtain ⟨hl,hr⟩ := abs_lt.mp hsmall
    exact ⟨by linarith only [hl],by unfold L; linarith only [hr],
      hp,hz.trans_le (hbound z.re)⟩
  have hc : chargeAt Ω (M (above 0)).commutant (M (capWindow (2*R) L)).commutant
      (M (shallowWindow L 1 (t*D))) ≠ ⊤ := by
    have hb := hw' 0 (t*D) (mul_pos ht' hD)
    simp only [pow_zero,one_mul] at hb
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hb he' hq')
  refine ⟨open_capWindow _ _,cap_bounded _ _,fun _ hz => hz.1,
    hh.trans (shallow_inside one_pos he'),?_,
    ne_top_of_le_ne_top hc (chargeAt_mono _ _ _ (hm hh))⟩
  have hw₀ : 0 ≤ capWidth (2*R) R := Real.sqrt_nonneg _
  refine ⟨⟨L/2,R⟩,⟨hR,show R < 2*R by linarith only [hR],?_,?_⟩,?_⟩
  · change -capWidth (2*R) R < L/2
    linarith only [hl,hw₀]
  · change L/2 < L + capWidth (2*R) R
    linarith only [hl,hw₀]
  · change placedRoof t (-(r+2)) f (L/2) - 0 < R
    rw [sub_zero]
    exact (hbound _).trans_lt he'

theorem ThinControl.choice (h : ThinControl Ω M) (hm : Monotone M) (hf : Roof f) :
    ∃ x O, ∀ᶠ t in 𝓝[>] (0:ℝ), Choice Ω M (placedRoof t x f) O :=
  h.range.choice hm hf

end UniqueCFT.Entropy.Pulse
end
