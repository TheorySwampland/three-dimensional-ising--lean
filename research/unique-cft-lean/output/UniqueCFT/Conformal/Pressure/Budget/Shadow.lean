module

public import UniqueCFT.Conformal.Pressure.Budget.Cap
public import UniqueCFT.Conformal.Notch.Result

/-! The causal shadow of a localized increase of the flat profile
is contained in the original half-plane and the small test rectangle.
This gives the algebra inclusion by removal of the horizontal seam. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure.Budget

open Geometry.Wedge Geometry.Pulse PulseWord.Algebra Set

def extended (w : ℝ) : Set ℂ :=
  {z | z.im < 0 ∨ |z.re| < w/16 ∧ z.im < w/256}

theorem extended_open (w : ℝ) : IsOpen (extended w) :=
  (open_below 0).union ((isOpen_lt Complex.continuous_re.abs continuous_const).inter
    (isOpen_lt Complex.continuous_im continuous_const))

variable {w : ℝ} {f : Profile}

theorem shadow_upper (hw : 0 < w) (hf : ∀ x, f x ≠ 0 → |x| ≤ w/32)
    (hb : ∀ x, f x ≤ w/512) : opposite f ⊆ develop (extended w) := by
  intro p hp z hz
  change reflect p ∈ region (-f) at hp
  have hn : 0 < -p.1 := pos_of_mem hp
  have ht : p.2.2 < f p.2.1 := by
    have h := lt_cover hp p.2.1
    simpa [cover,reflect] using h
  have hc := not_lt.mp (mem_shadow.mp hz)
  change (p.1-z.im)*(p.2.2-z.im) + (p.2.1-z.re)^2 ≤ 0 at hc
  apply or_iff_not_imp_left.mpr
  intro hu
  have h₀ : 0 ≤ z.im := le_of_not_gt hu
  have hv : z.im ≤ p.2.2 := by
    by_contra! h
    have he := mul_pos_of_neg_of_neg (show p.1-z.im < 0 by linarith) (sub_neg.mpr h)
    linarith [sq_nonneg (p.2.1-z.re)]
  have hx := hf _ ((h₀.trans hv).trans_lt ht).ne'
  have hb' := ht.trans_le (hb _)
  refine ⟨?_,by linarith⟩
  by_contra! hfar
  have hzero : f z.re = 0 := by_contra fun h => by linarith [hf _ h]
  have hgap : p.2.2 * (-p.1) < (p.2.1-z.re)^2 := by
    apply (lt_div_iff₀ hn).mp
    have h := lt_cover hp z.re
    simp only [cover,reflect,Pi.neg_apply,hzero,neg_zero] at h
    linarith only [h]
  have hq : -p.1 < p.2.2 := by
    by_contra! h
    nlinarith only [mul_le_mul_of_nonneg_right h h₀,sq_nonneg z.im,hgap,hc]
  have hd : w/32 ≤ |p.2.1-z.re| := by
    have he := abs_sub p.2.1 (p.2.1-z.re)
    rw [sub_sub_cancel] at he
    linarith only [hfar,hx,he]
  have ha : (z.im-p.1)*(p.2.2-z.im) ≤ (w/256)*(w/512) :=
    mul_le_mul (by linarith) (by linarith) (sub_nonneg.mpr hv) (by positivity)
  nlinarith only [sq_pos_of_pos hw,ha,hc,sq_abs (p.2.1-z.re),
    pow_le_pow_left₀ (show 0 ≤ w/32 by positivity) hd 2]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {N : Net H}

theorem base_below (N : Net H) : oppositeCut N 0 = Pulse.planeNet N (below 0) := by
  rw [Pulse.planeNet_open _ (open_below _),oppositeCut,opposite,neg_zero,
    show (0 : Profile) = Geometry.Wedge.const 0 from rfl]
  congr 1
  rw [region_const,develop_below_plane]
  ext p
  simp only [mem_ofPred_eq,mem_preimage,reflect,neg_pos]

theorem upper_cover (hh : Pulse.HorizontalRemoval N) (hw : 0 < w)
    (hf : ∀ x, f x ≠ 0 → |x| ≤ w/32) (hb : ∀ x, f x ≤ w/512) :
    oppositeCut N f ≤ join (oppositeCut N 0) (Pulse.planeNet N (probe w)) := by
  rw [base_below]
  refine (N.mono (shadow_upper hw hf hb)).trans ?_
  rw [← Pulse.planeNet_open _ (extended_open _)]
  apply hh.join (t := 0) (extended_open _) (open_below _) (probe_open _)
  rintro z (h | ⟨hr,ht⟩) hz
  · exact Or.inl h
  by_cases hn : z.im < 0
  · exact Or.inl hn
  · exact Or.inr ⟨abs_lt.mp hr,(le_of_not_gt hn).lt_of_ne (Ne.symm hz),ht⟩

end UniqueCFT.Entropy.Pressure.Budget
end
