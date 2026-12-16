module

public import UniqueCFT.Entropy.Roll.LinearProbe

/-! A single unit-radius probe pays for every sufficiently short
trajectory. The extra radius scale appears only in the mesh factor. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Roll

open Real Set Metric Geometry.Collar.Probe
open Geometry.Roll.Linear (monotone)
open Geometry (planeReading conditional)

variable {S : Finset Site → ℝ} {M N r b δ h ℓ : ℝ}

def probeFee (S : Finset Site → ℝ) (N b δ h : ℝ) :=
  Curve.reading S N (ball 0 1) (reserve 1 b δ \ closedBall 0 1) (crown 1 b δ h)

theorem shorter (g : Short r b δ h) (hℓ : ℓ ∈ Icc 0 h) : Short r b δ ℓ := by
  refine ⟨g.toValid,g.initial,hℓ.1,hℓ.2.trans g.short,hℓ.2.trans g.depth,?_⟩
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hℓ.2 (by norm_num : (0:ℝ) ≤ 4))
    (sq_nonneg _)).trans g.front

theorem unit_short (g : Short 1 b δ h) (hr : 0 < r) (hℓ : ℓ ∈ Icc 0 (r*h)) :
    Short r b δ ℓ := by
  have ht := g.scale hr
  rw [mul_one] at ht
  exact shorter ht hℓ

theorem window_reserve (r b δ : ℝ) : Window (reserve r b δ \ closedBall 0 r) :=
  Window.sdiff ⟨(reserve_closed _ _ _).measurableSet,(reserve_compact _ _ _).isBounded⟩
    (window_closedBall _ _)

theorem window_crown (g : Short r b δ h) :
    Window (crown r b δ h) :=
  window_rotation ((Geometry.Roll.Linear.window_swept r g.run.slope.1.le h).sdiff
    (window_closedBall 0 r)) (pole b δ)

theorem probeFee_mono (hs : Submodular S) (hn : 0 < N)
    (g : Short 1 b δ h) (hℓ : ℓ ∈ Icc 0 h) :
    probeFee S N b δ ℓ ≤ probeFee S N b δ h := by
  have hu := window_reserve 1 b δ
  exact Curve.reading_mono hs hn (window_ball _ _) hu (window_crown (shorter g hℓ))
    hu (window_crown g) (g.separated.symm.mono_left sdiff_subset) Subset.rfl
    (image_mono (sdiff_subset_sdiff_left (monotone _ _ hℓ.2)))

theorem normalized_probe (hs : StripEntropy S M) (hn : 0 < N)
    (g : Short 1 b δ h) (hr : 0 < r) (hℓ : ℓ ∈ Icc 0 (r*h)) :
    conditional (planeReading S) (ball 0 (N*r))
        (Geometry.Roll.Linear.swept (N*r) (slope b δ) (N*ℓ)) (probe (N*r) b δ) ≤
      probeFee S (N*r) b δ h := by
  have hl : ℓ/r ∈ Icc 0 h := ⟨div_nonneg hℓ.1 hr.le,(div_le_iff₀' hr).mpr hℓ.2⟩
  have he := probe_payment hs (mul_pos hn hr) (shorter g hl)
  rw [mul_one,mul_assoc,mul_div_cancel₀ ℓ hr.ne'] at he
  exact he.trans_le (probeFee_mono hs.submod (mul_pos hn hr) g hl)

end UniqueCFT.Entropy.Sweep.Roll
end
