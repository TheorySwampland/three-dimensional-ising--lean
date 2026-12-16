module

public import UniqueCFT.Geometry.Pulse.LineBoost
public import UniqueCFT.Entropy.Pulse.Short.Frame
public import UniqueCFT.Entropy.Pulse.Short.LongStrip
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A fixed-depth detector of length L, shortened by a fixed margin on
each side. After one fixed boost, the residual reading against the moved
rail has arbitrarily small cost per unit length. This gives the flat
lower comparison without differentiating an infinite-wedge reading. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse.Short

open Geometry.Wedge Geometry.Pulse PulseWord.Algebra
open Filter Set
open scoped ENNReal Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {N : Net H} {R : ℝ}

private theorem residual {C ε L : ℝ} (hC : 0 < C) (hε : 0 < ε)
    (hL : 4*C/ε ≤ L) : C * (1 + L / (4*C/ε)) ≤ ε/2 * L := by
  have he : C * (L / (4*C/ε)) = ε * L / 4 := by field_simp
  rw [mul_add, mul_one, he]
  linarith only [(div_le_iff₀ hε).mp hL]

variable [TopologicalSpace.SeparableSpace H] {C z : ℝ}

theorem line_of_long_strip (s : RailSchedule N Ω R) (v : Vacuum Ω) (hR : 0 < R)
    (hl : Sweep.PlanarLocal (planeNet N)) (ht : Sweep.PlanarRigid Ω (planeNet N))
    (hb : Boosts Ω N) (hc : 0 < C) (he : ExteriorBound Ω (planeNet N) C)
    (hz : LongStrip (rectangle Ω N) (2*R) z) :
    Line s v z := by
  intro ε hε
  let d := 4*C/ε
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨D,hD,hstrip⟩ := hz.margin (ε/2) (half_pos hε)
  obtain ⟨A,B,M,r,hA,hB,hM,hr,hgeom'⟩ := line_boost (show 0 < 2*R by positivity) hD hd
  obtain ⟨L₀,hL₀⟩ := eventually_atTop.mp
    ((hgeom'.and (hstrip M hM)).and (eventually_ge_atTop d))
  refine ⟨A,B,L₀,hA,hB,?_⟩
  intro L hL i j hg hk hj hjk
  obtain ⟨⟨⟨x,y,ℓ,t,hℓ,ht',hm,h₁,h₂⟩,h₃⟩,h₄⟩ := hL₀ L hL
  have hk' : ∀ b, 2*R ≤ j.val.k b := by
    have h : i.val.k ≤ j.val.k := hj.2
    rw [hk] at h
    exact h
  have hu : rectangle Ω N D (L-2*M) (2*R) ≤
      ((s.windows L).family v).cost j i + C * (1 + L/d) := by
    have hL' : 0 ≤ L := i.val.length
    apply flat_detector s v hl ht hg hk hj (by positivity)
    intro F hf hx
    exact he.frame v.unit hl hb hc.le hr hd hℓ ht' hm
      (isOpen_develop (isOpen_lineBox _ _ _ _)) j.val.open_lower h₁ (h₂ j.val hk' hjk) hf hx
  have hc' : C * (1 + L/d) ≤ ε/2 * L := residual hc hε h₄
  linarith only [h₃, hu, hc']

end UniqueCFT.Entropy.Pulse.Short
end
