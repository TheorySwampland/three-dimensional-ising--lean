module

public import UniqueCFT.Analysis.Quadrature.Pack
public import UniqueCFT.Analysis.Quadrature.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity

/-! Pure derivatives of the periodized sum are estimated on a
single fundamental cell and then translated. No mixed partials are
needed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Quadrature

open Filter Function
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Point → E} {H p : ℕ} {A M : ℝ}

def curve (f : Point → E) (x : Point) (i : Fin 3) (t : ℝ) :=
  f (x + t • Pi.single i (1:ℝ))

omit [NormedSpace ℝ E] [NormedAddCommGroup E] in
theorem curve_add (f : Point → E) (x : Point) (i : Fin 3) (s t : ℝ) :
    curve f x i (s+t) = curve f (x+s • Pi.single i (1:ℝ)) i t := by
  rw [curve,curve,add_smul,add_assoc]

omit [NormedSpace ℝ E] in
theorem curve_periodic (H : ℕ) (f : Point → E) (x : Point) (i : Fin 3) :
    Periodic (curve (pack H f) x i) (H:ℝ)⁻¹ := by
  have hv : castIndex (Pi.single i 1) = Pi.single i (1:ℝ) := by
    funext j
    by_cases hj : j = i <;> simp [hj]
  intro t
  have he := pack_shift H f (x + t • Pi.single i (1:ℝ)) (Pi.single i 1)
  rw [offset,hv,add_comm] at he
  rw [curve,curve,add_smul,← add_assoc,he]

theorem curve_derivative (hH : 0 < H) (hs : ∀ x, A < ‖x‖ → f x = 0)
    (hc : ∀ x i, ContDiff ℝ p (curve f x i))
    (hd : ∀ x i, ‖iteratedDeriv p (curve f x i) 0‖ ≤ M) (x : Point) (i : Fin 3) :
    ContDiffAt ℝ p (curve (pack H f) x i) 0 ∧
      ‖iteratedDeriv p (curve (pack H f) x i) 0‖ ≤ ((active H A).card:ℝ)*M := by
  obtain ⟨v,hv⟩ := shift_small hH x
  let y := offset H v + x
  let g := fun z => curve f (offset H z+y) i
  have hg (z) : ContDiffAt ℝ p (g z) 0 := (hc _ i).contDiffAt
  have he : curve (pack H f) x i =ᶠ[𝓝 0] fun t => ∑ z ∈ active H A, g z t := by
    have ht : Continuous (fun t : ℝ => ‖y + t • Pi.single i (1:ℝ)‖) := by fun_prop
    have hl : ‖y + (0:ℝ) • Pi.single i (1:ℝ)‖ < 2 := by
      rw [zero_smul,add_zero]
      exact lt_of_le_of_lt hv (by norm_num)
    filter_upwards [(ht.tendsto 0).eventually_le_const hl] with t h
    rw [curve,← pack_shift H f _ v,← add_assoc,pack_sum hH hs h]
    exact Finset.sum_congr rfl fun z _ => by rw [← add_assoc]; rfl
  have hl : ContDiffAt ℝ p (fun t => ∑ z ∈ active H A, g z t) 0 :=
    ContDiffAt.sum fun z _ => hg z
  refine ⟨hl.congr_of_eventuallyEq he,?_⟩
  rw [he.iteratedDeriv_eq p,iteratedDeriv_fun_sum (fun z _ => hg z)]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun z _ => hd (offset H z+y) i).trans_eq ?_)
  rw [Finset.sum_const,nsmul_eq_mul]

theorem curve_diff (hH : 0 < H) (hp : 1 ≤ p) (hs : ∀ x, A < ‖x‖ → f x = 0)
    (hc : ∀ x i, ContDiff ℝ p (curve f x i))
    (hd : ∀ x i, ‖iteratedDeriv p (curve f x i) 0‖ ≤ M)
    (x : Point) (i : Fin 3) (s t : ℝ) :
    ‖curve (pack H f) x i s - curve (pack H f) x i t‖ ≤
      (H:ℝ)⁻¹^p * (((active H A).card:ℝ)*M) := by
  have he (a : ℝ) :
      ContDiffAt ℝ p (fun t => curve (pack H f) x i (a+t)) 0 ∧
      ‖iteratedDeriv p (fun t => curve (pack H f) x i (a+t)) 0‖ ≤ ((active H A).card:ℝ)*M := by
    simp_rw [curve_add]
    exact curve_derivative hH hs hc hd _ _
  apply order_oscillation (curve_periodic H f x i) (by positivity) hp _ _ s t
  · apply contDiff_iff_contDiffAt.mpr
    intro a
    have hh := (he a).1
    have ht : ContDiffAt ℝ p (fun y => curve (pack H f) x i (a+(y-a))) a := by
      apply ContDiffAt.comp (g := fun t => curve (pack H f) x i (a+t)) (f := fun y => y-a) a
      · simpa only [sub_self] using hh
      · fun_prop
    simpa only [add_sub_cancel] using ht
  · intro a
    simpa only [iteratedDeriv_comp_const_add,add_zero] using (he a).2

end UniqueCFT.Rigidity.Quadrature
end
