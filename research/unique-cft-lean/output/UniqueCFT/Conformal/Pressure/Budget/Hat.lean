module

public import UniqueCFT.Conformal.Pressure.Budget.Charge
import Mathlib.Tactic.Positivity

/-! Nested compact profiles and a common horizontal interval. The
larger profile covers every permitted translate of the smaller one
while twice the larger height still fits in the probe. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure.Budget

open Geometry.Wedge Geometry.Pulse PulseWord.Algebra Pulse Set
open UniqueCFT.Modular.Inclusion

def hat (w d : ℝ) : Profile := fun x => max 0 (min (w/1024) (d-|x|))

variable {w t : ℝ}

theorem hat_bound (hw : 0 < w) (d y : ℝ) : hat w d y ≤ w/1024 :=
  max_le (by positivity) (min_le_left _ _)

theorem hat_direction (hw : 0 < w) (d : ℝ) : Direction (hat w d) :=
  ⟨fun _ => le_max_left _ _,by unfold hat; fun_prop,_,hat_bound hw d⟩

theorem hat_cover (hw : 0 < w) (y : ℝ) (hy : y ∈ Icc (-(w/256)) (w/256)) :
    w/1024 ≤ hat w (w/64) y := by
  apply le_max_of_le_right
  apply le_min le_rfl
  linarith [abs_le.mpr hy]

theorem hat_size (hw : 0 < w) (y : ℝ) :
    (hat w (w/32) + hat w (w/32)) y ≤ w/512 := by
  rw [Pi.add_apply]
  linarith [hat_bound hw (w/32) y]

theorem hat_support (w y : ℝ) (hy : (hat w (w/32) + hat w (w/32)) y ≠ 0) :
    |y| ≤ w/32 := by
  by_contra! h
  have he : hat w (w/32) y = 0 :=
    max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr h.le))
  exact hy (by rw [Pi.add_apply,he,zero_add])

theorem hat_shift (ht : t ∈ Icc 0 (w/256)) :
    translateProfile (hat w (w/64)) t ≤ hat w (w/32) := by
  intro y
  apply max_le_max le_rfl
  apply min_le_min le_rfl
  have h := abs_sub (y+t) t
  rw [add_sub_cancel_right,abs_of_nonneg ht.1] at h
  linarith [ht.1,ht.2]

theorem remainder_shift (hw : 0 < w) (ht : t ∈ Icc 0 (w/256)) :
    (fun z => z + (t : ℂ)) ⁻¹' remainder w ⊆ remainder (w/2) := by
  intro z hz
  obtain ⟨hp,hh⟩ := (rest_rectangle hw).mp hz
  simp only [Complex.add_re,Complex.ofReal_re,Complex.add_im,Complex.ofReal_im,add_zero] at hp hh
  apply (rest_rectangle (half_pos hw)).mpr
  refine ⟨hp,?_⟩
  rcases hh with hh | hh
  · have he := abs_add_le z.re t
    rw [abs_of_nonneg ht.1] at he
    exact Or.inl (by linarith [ht.2])
  · exact Or.inr (by linarith)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} (K : Kinematics G)

theorem shift_rest (hw : 0 < w) (ht : t ∈ Icc 0 (w/256)) :
    conjugate (K.weyl.op (-t) 0) (G.net.alg (rest w)) ≤ G.net.alg (rest (w/2)) := by
  rw [rest_eq,rest_eq]
  change conjugate (K.system.weyl.op _ _) (planeNet K.system.net _) ≤ _
  rw [Capped.plane_move _ _ (remainder_open _)]
  exact planeNet_monotone _ (remainder_shift hw ht)

include K in
theorem hat_window [TopologicalSpace.SeparableSpace H] (hl : Sweep.PlanarLocal (planeNet G.net))
    (hh : HorizontalRemoval G.net) (hw : 0 < w) :
    ShiftWindow G.vacuum (oppositeCut G.net) (G.net.alg (rest w)) (G.net.alg (rest (w/2)))
      (hat w (w/64)) (hat w (w/32)) (w/256) :=
  opposite_window K (by positivity) (hat_direction hw _) (hat_direction hw _)
    (G.net.mono (rest_antitone (half_le_self hw.le))) (rest_approx hl _)
    (raised_apart G hh hw (hat_support w) (hat_size hw))
    (fun _ ht => hat_shift ht) (fun _ ht => shift_rest K hw ht)

end UniqueCFT.Entropy.Pressure.Budget
end
