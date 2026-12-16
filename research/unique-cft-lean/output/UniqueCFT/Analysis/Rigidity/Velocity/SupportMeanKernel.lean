module

public import UniqueCFT.Analysis.Rigidity.Velocity.Support
public import UniqueCFT.Analysis.Rigidity.Velocity.RefineShape
public import UniqueCFT.Analysis.Rigidity.Velocity.SupportMeanShift
import Mathlib.Analysis.Convex.Combination

/-! A finite average of support functions is itself realized by
admissible velocities. Its maximizer is a convex combination of
maximizers for the individual closed fibers. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.SupportMean

open Set Finset
open scoped Classical RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ℝ → E → Set E} {F : E → ℝ} {C : ℝ} {x : E} {n : ℕ}

def Family (K : ℝ → E → Set E) (F : E → ℝ) (C : ℝ) (x : E) : Prop :=
  ∀ t ∈ Icc (0:ℝ) 1, (K t x).Nonempty ∧ K t x ⊆ body F C x

def mean (K : ℝ → E → Set E) (n : ℕ) (x w : E) :=
  (n:ℝ)⁻¹ * ∑ i ∈ range n, support (K (i/(n:ℝ))) x w

def core (K : ℝ → E → Set E) (F : E → ℝ) (C : ℝ) (n : ℕ) (x : E) : Set E :=
  {u ∈ body F C x | ∀ w, ⟪w,u⟫ ≤ mean K n x w}

variable [FiniteDimensional ℝ E]

theorem Family.bound (h : Family K F C x) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1)
    (w : E) : |support (K t) x w| ≤ ‖w‖*(C*‖x‖) := by
  obtain ⟨hne,hb⟩ := h t ht
  obtain ⟨u,hu,he⟩ := support_max hne (fun _ hv => (hb hv).1) w
  have hv := closure_minimal hb (body_compact F C x).isClosed hu
  rw [he]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hv.1 (norm_nonneg _))

theorem Family.maximizer (h : Family K F C x) (hn : 0 < n) (w : E) :
    ∃ v ∈ core K F C n x, mean K n x w = ⟪w,v⟫ := by
  have ht (i : ℕ) (hi : i ∈ range n) :
      ∃ u ∈ closure (K (i/(n:ℝ)) x), support (K (i/(n:ℝ))) x w = ⟪w,u⟫ := by
    obtain ⟨hne,hb⟩ := h _ (node_mem (Finset.mem_range.mp hi))
    exact support_max hne (fun _ hv => (hb hv).1) w
  choose! u hu he using ht
  let v := ∑ i ∈ range n, (n:ℝ)⁻¹ • u i
  have h₀ : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hv : v ∈ body F C x := by
    refine (body_convex F C x).sum_mem (fun i _ => by positivity) ?_ ?_
    · rw [sum_const,card_range,nsmul_eq_mul,mul_inv_cancel₀ h₀.ne']
    intro i hi
    exact closure_minimal (h _ (node_mem (Finset.mem_range.mp hi))).2
      (body_compact F C x).isClosed (hu i hi)
  have hi (d : E) : ⟪d,v⟫ = (n:ℝ)⁻¹ * ∑ i ∈ range n, ⟪d,u i⟫ := by
    simp only [v,inner_sum,real_inner_smul_right,mul_sum]
  refine ⟨v,⟨hv,fun d => ?_⟩,?_⟩
  · rw [hi,mean]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr h₀.le)
    refine sum_le_sum fun i hi' => ?_
    have hb := (h _ (node_mem (Finset.mem_range.mp hi'))).2
    exact le_support (fun _ hv => (hb hv).1) d (hu i hi')
  rw [hi,mean]
  exact congrArg ((n:ℝ)⁻¹ * ·) (sum_congr rfl he)

theorem Family.support_eq (h : Family K F C x) (hn : 0 < n) (w : E) :
    support (core K F C n) x w = mean K n x w := by
  obtain ⟨u,hu,he⟩ := h.maximizer hn w
  have : Nonempty (core K F C n x) := ⟨⟨u,hu⟩⟩
  refine le_antisymm (ciSup_le fun v => v.property.2 w) ?_
  rw [he]
  exact le_support (K := core K F C n) (x := x) (C := C*‖x‖) (fun _ hv => hv.1.1) w (subset_closure hu)

end UniqueCFT.Rigidity.Velocity.SupportMean
end
