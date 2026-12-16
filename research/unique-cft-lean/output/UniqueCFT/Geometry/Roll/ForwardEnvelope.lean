module

public import UniqueCFT.Geometry.Roll.ForwardPath
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The two endpoint circles and the two tangency curves contain
the entire boundary of a disk moving at unit speed with constant
radial velocity. There is no uniqueness assumption on contact times. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Roll

open Set Metric Real Filter
open scoped Topology

variable {c v : ℝ → ℂ} {s k h : ℝ} {z : ℂ}

structure Travel (c v : ℝ → ℂ) : Prop where
  center : ContDiff ℝ 1 c
  speed : ContDiff ℝ 1 v
  first : ∀ s, HasDerivAt (fun t => (c t).re) (v s).re s
  second : ∀ s, HasDerivAt (fun t => (c t).im) (v s).im s
  unit : ∀ s, (v s).re^2 + (v s).im^2 = 1

def envelope (c v : ℝ → ℂ) (k b : ℝ) (s : ℝ) : ℂ :=
  c s + (1+k*s) • ((-k) • v s + b • (Complex.I * v s))

theorem Travel.smooth (p : Travel c v) (k b : ℝ) :
    ContDiff ℝ 1 (envelope c v k b) := by
  have hc := p.center
  have hv := p.speed
  unfold envelope
  fun_prop

theorem Travel.normal (p : Travel c v) (hs : s ∈ Ioo 0 h)
    (hr : ∀ t ∈ Icc 0 h, 0 ≤ 1+k*t)
    (he : dist z (c s) = 1+k*s) (hm : ∀ t ∈ Icc 0 h, 1+k*t ≤ dist z (c t)) :
    (z.re-(c s).re)*(v s).re + (z.im-(c s).im)*(v s).im = -k*(1+k*s) := by
  let f := fun t => (z.re-(c t).re)^2 + (z.im-(c t).im)^2 - (1+k*t)^2
  have hf (t : ℝ) : f t = dist z (c t)^2 - (1+k*t)^2 := by
    rw [dist_eq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
    simp only [f,sq]
  have hl : IsLocalMin f s := by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with t ht
    rw [hf,hf,he,sub_self]
    exact sub_nonneg.mpr (pow_le_pow_left₀ (hr _ (Ioo_subset_Icc_self ht))
      (hm _ (Ioo_subset_Icc_self ht)) 2)
  have hd := hl.hasDerivAt_eq_zero (((((p.first s).const_sub z.re).pow 2).add
    (((p.second s).const_sub z.im).pow 2)).sub
      ((((hasDerivAt_id' s).const_mul k).const_add 1).pow 2))
  norm_num at hd
  linarith only [hd]

private theorem tangent_offset {a b u v r : ℝ}
    (hv : u^2+v^2=1) (hd : a^2+b^2=r^2) (he : a*u+b*v = -k*r)
    (hk : |k| ≤ 1) :
    b*u-a*v = r*√(1-k^2) ∨ b*u-a*v = r*(-√(1-k^2)) := by
  have hn : 0 ≤ 1-k^2 := sub_nonneg.mpr (by
    simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg k) hk 2)
  have hq : (b*u-a*v)^2 = (r*√(1-k^2))^2 := by
    rw [mul_pow,Real.sq_sqrt hn]
    linear_combination (a^2+b^2)*hv + hd - (a*u+b*v-k*r)*he
  rw [mul_neg]
  exact sq_eq_sq_iff_eq_or_eq_neg.mp hq

private theorem at_envelope {b : ℝ} (p : Travel c v)
    (he : (z.re-(c s).re)*(v s).re + (z.im-(c s).im)*(v s).im = -k*(1+k*s))
    (hb : (z.im-(c s).im)*(v s).re - (z.re-(c s).re)*(v s).im = (1+k*s)*b) :
    envelope c v k b s = z := by
  have hv := p.unit s
  apply Complex.ext <;> simp only [envelope,Complex.add_re,Complex.add_im,
    Complex.smul_re,Complex.smul_im,smul_eq_mul,Complex.mul_re,Complex.mul_im,
    Complex.I_re,Complex.I_im]
  · linear_combination (z.re-(c s).re)*hv - (v s).re*he + (v s).im*hb
  · linear_combination (z.im-(c s).im)*hv - (v s).im*he - (v s).re*hb

theorem Travel.frontier (p : Travel c v) (hk : |k| ≤ 1)
    (hr : ∀ t ∈ Icc 0 h, 0 ≤ 1+k*t) :
    frontier (drift c k h) ⊆
      sphere (c 0) (1+k*0) ∪ sphere (c h) (1+k*h) ∪
        envelope c v k (√(1-k^2)) '' Icc 0 h ∪ envelope c v k (-√(1-k^2)) '' Icc 0 h := by
  intro z hz
  rw [(drift_open _ _ _).frontier_eq] at hz
  have hm : ∀ t ∈ Icc 0 h, 1+k*t ≤ dist z (c t) :=
    fun t ht => le_of_not_gt fun hv => hz.2 ⟨t,ht,hv⟩
  obtain ⟨s,hs,he⟩ := drift_witness p.center.continuous hz.1
  have ha := he.antisymm (hm s hs)
  rcases hs.1.eq_or_lt with hh|h₁
  · subst s; exact Or.inl (Or.inl (Or.inl (mem_sphere.mpr ha)))
  rcases hs.2.eq_or_lt with hh|h₂
  · subst s; exact Or.inl (Or.inl (Or.inr (mem_sphere.mpr ha)))
  have hn := p.normal ⟨h₁,h₂⟩ hr ha hm
  have hsq := congrArg (fun x : ℝ => x^2) ha
  rw [dist_eq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im] at hsq
  simp only [← sq] at hsq
  rcases tangent_offset (p.unit s) hsq hn hk with hb|hb
  · exact Or.inl (Or.inr ⟨s,hs,at_envelope p hn hb⟩)
  exact Or.inr ⟨s,hs,at_envelope p hn hb⟩

end UniqueCFT.Geometry.Roll
end
