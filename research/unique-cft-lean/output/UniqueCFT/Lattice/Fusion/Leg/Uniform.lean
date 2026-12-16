module

public import UniqueCFT.Lattice.Fusion.Leg.Selection
public import UniqueCFT.Lattice.Fusion.Leg.Mass
public import UniqueCFT.Lattice.Fusion.Leg.Read

/-! Enlarging the common comparison constant and transferring the
field-mass bound to arbitrary free boxes. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Fusion

open QFTModel.Ising3D Filter Mixing
open IsingI.BoxHit (density)

theorem LegBounds.mono {ν : CriticalState} {n m D N : ℕ} {C C' ε : ℝ}
    (h : LegBounds ν n m D N C ε) (hC : C ≤ C') : LegBounds ν n m D N C' ε where
  inner_pos := h.inner_pos
  outer_pos := h.outer_pos
  shrink := h.shrink
  nonempty := h.nonempty
  short_zero := h.short_zero
  short := h.short
  start := h.start
  finish := h.finish
  inner := h.inner
  outer := h.outer
  far := h.far
  forward := h.forward
  reverse := h.reverse
  same i := (h.same i).trans (mul_le_mul_of_nonneg_right hC (sq_nonneg _))
  pair u hu v hv := (h.pair u hu v hv).trans hC
  zero v hv := (h.zero v hv).trans hC
  endBound i z hz v hv := (h.endBound i z hz v hv).trans hC

theorem window_box_dose (ν : CriticalState) (p : NormalizationTest) {l r : ℝ} {f : RealTest}
    (hf : WindowTest l r f) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ L : ℕ,
      (∑ i, boxDose ν p n f L i) ≤ C / Real.sqrt (density ν n) := by
  obtain ⟨C,hC,h⟩ := window_dose ν p hf
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with n hn
  intro L
  have hs := hn (box L)
  rwa [← Finset.sum_coe_sort] at hs

end UniqueCFT.Fusion
end
