module

public import UniqueCFT.Analysis.Rigidity.Velocity.SupportMeanKernel

/-! A small parameter displacement can absorb an error in transporting
a velocity. Averaging along a fine mesh removes this displacement.
It suffices to choose a common mesh for the finitely many vertices
under consideration. No regularity in the parameter is required. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity

open Set Filter
open scoped Classical RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ℝ → E → Set E} {F : E → ℝ} {C : ℝ} {S : Set E} {x y : E}

def ShiftSupport (S : Set E) (K : ℝ → E → Set E) (C : ℝ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ t ∈ Icc (0:ℝ) 1, ∀ s ∈ Icc t 1,
    ‖y-x‖ ≤ 16*C*(‖x‖+‖y‖)*(s-t) →
    ‖y-x‖^2 ≤ support (K s) y (y-x) - support (K t) x (y-x)

variable [FiniteDimensional ℝ E]

namespace SupportMean

theorem edge (hC : 1 ≤ C) (h : ∀ z ∈ S, Family K F C z) (hs : ShiftSupport S K C)
    (hx : x ∈ S) (hy : y ∈ S) :
    ∀ᶠ n in atTop, ‖y-x‖^2/2 ≤ mean K n y (y-x) - mean K n x (y-x) := by
  by_cases he : y = x
  · subst y
    simp
  have hc := zero_le_one.trans hC
  have h₁ := mul_nonneg hc (norm_nonneg x)
  have h₂ := mul_nonneg hc (norm_nonneg y)
  let R := C*(‖x‖+‖y‖)
  have hR : ‖y-x‖ ≤ R := (norm_sub_le _ _).trans (by
    rw [add_comm]
    exact le_mul_of_one_le_left (by positivity) hC)
  have hm : C*‖x‖ ≤ R := by unfold R; rw [mul_add]; exact le_add_of_nonneg_right h₂
  have hn : C*‖y‖ ≤ R := by unfold R; rw [mul_add]; exact le_add_of_nonneg_left h₁
  refine compare (fun t => support (K t) x (y-x)) (fun t => support (K t) y (y-x))
    (norm_pos_iff.mpr (sub_ne_zero.mpr he)) hR ?_ ?_ ?_
  · intro t ht
    exact (le_abs_self _).trans (((h x hx).bound t ht _).trans
      (mul_le_mul_of_nonneg_left hm (norm_nonneg _)))
  · intro t ht
    exact (abs_le.mp (((h y hy).bound t ht _).trans
      (mul_le_mul_of_nonneg_left hn (norm_nonneg _)))).1
  intro t ht s hu hd
  exact hs x hx y hy t ht s hu (by rw [mul_assoc 16 C]; exact hd)

theorem finite_speed (hC : 1 ≤ C) (h : ∀ z ∈ S, Family K F C z)
    (hs : ShiftSupport S K C) {T : Set E} (ht : T.Finite) (hh : T ⊆ S) :
    Chain.Speed T F C := by
  have he : ∀ᶠ n : ℕ in atTop, ∀ x ∈ T, ∀ y ∈ T,
      ‖y-x‖^2/2 ≤ mean K n y (y-x) - mean K n x (y-x) :=
    (eventually_all_finite ht).mpr fun _ hx =>
      (eventually_all_finite ht).mpr fun _ hy => edge hC h hs (hh hx) (hh hy)
  obtain ⟨n,hn,he⟩ := ((eventually_gt_atTop 0).and he).exists
  apply support_speed (K := core K F C n)
  · intro x hx
    obtain ⟨u,hu,_⟩ := (h x (hh hx)).maximizer hn 0
    refine ⟨⟨u,hu⟩,fun v hv => ⟨hv.1.1,?_,hv.1.2.2⟩⟩
    exact (half_le_self (sq_nonneg _)).trans hv.1.2.1
  intro x hx y hy
  rw [(h x (hh hx)).support_eq hn,(h y (hh hy)).support_eq hn]
  exact he x hx y hy

end SupportMean

theorem support_mean_speed (hC : 1 ≤ C)
    (h : ∀ z ∈ S, SupportMean.Family K F C z)
    (hs : ShiftSupport S K C) : Chain.Speed S F C := by
  intro n p hp
  let T := p '' Iic n
  have ht : T.Finite := (finite_Iic n).image p
  have hh : T ⊆ S := image_subset_iff.mpr fun i hi => hp i hi
  exact SupportMean.finite_speed hC h hs ht hh n p (fun i hi => ⟨i,hi,rfl⟩)

end UniqueCFT.Rigidity.Velocity
end
