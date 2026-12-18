module
public import StressTensor.Route.Edge

/-! Two-sided comparisons with explicit multiplicative costs. -/

@[expose] public section
noncomputable section
namespace StressTensor.Route

open Filter QFTModel.Ising3D
open scoped Topology

structure Comparison (c x y : ℝ) : Prop where
  rate : 0 ≤ c
  left : 0 ≤ x
  right : 0 ≤ y
  lower : c * x ≤ y
  reverse : c * y ≤ x

namespace Comparison

variable {c d x y z : ℝ}

theorem symm (h : Comparison c x y) : Comparison c y x :=
  ⟨h.rate, h.right, h.left, h.reverse, h.lower⟩

theorem trans (h : Comparison c x y) (k : Comparison d y z) : Comparison (c*d) x z := by
  refine ⟨mul_nonneg h.rate k.rate, h.left, k.right, ?_, ?_⟩
  · rw [mul_comm c, mul_assoc]
    exact (mul_le_mul_of_nonneg_left h.lower k.rate).trans k.lower
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left k.reverse h.rate).trans h.reverse

theorem refl (hx : 0 ≤ x) : Comparison 1 x x :=
  ⟨zero_le_one, hx, hx, (one_mul x).le, (one_mul x).le⟩

theorem scale (h : Comparison c x y) {a : ℝ} (ha : 0 ≤ a) : Comparison c (a*x) (a*y) := by
  refine ⟨h.rate, mul_nonneg ha h.left, mul_nonneg ha h.right, ?_, ?_⟩
  · rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left h.lower ha
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left h.reverse ha

theorem weaken (h : Comparison c x y) (hd : 0 ≤ d) (hle : d ≤ c) : Comparison d x y :=
  ⟨hd, h.left, h.right, (mul_le_mul_of_nonneg_right hle h.left).trans h.lower,
    (mul_le_mul_of_nonneg_right hle h.right).trans h.reverse⟩

theorem limit {F G : ℕ → ℝ} (hf : Tendsto F atTop (𝓝 x)) (hg : Tendsto G atTop (𝓝 y))
    (h : ∀ᶠ n in atTop, Comparison c (F n) (G n)) : Comparison c x y :=
  ⟨h.exists.choose_spec.rate, ge_of_tendsto hf (h.mono fun _ a => a.left),
    ge_of_tendsto hg (h.mono fun _ a => a.right),
    le_of_tendsto_of_tendsto (hf.const_mul c) hg (h.mono fun _ a => a.lower),
    le_of_tendsto_of_tendsto (hg.const_mul c) hf (h.mono fun _ a => a.reverse)⟩

theorem upper (h : Comparison c x y) (hc : 0 < c) : y ≤ c⁻¹ * x :=
  (le_inv_mul_iff₀ hc).mpr h.reverse

end Comparison

structure Rule (β : ℝ) where
  d : ℝ
  m : ℕ
  pos : 0 < d
  lt : d < 1
  poly : Polynomial.Expansion β d m

namespace Rule

variable {β : ℝ} (r : Rule β) {f : Fold} {R : ℕ} {x y : Site} {W : BoxConfig R → ℝ}

theorem exists_rule (hb : 0 < β) : Nonempty (Rule β) := by
  obtain ⟨d,m,hp,hl,h⟩ := Polynomial.expansion hb
  exact ⟨⟨d,m,hp,hl,h⟩⟩

def rate : ℝ := r.d ^ 2 / Cost (2 + r.m)

theorem rate_pos : 0 < r.rate := div_pos (pow_pos r.pos 2) (cost_pos _)

theorem rate_le : r.rate ≤ r.d ^ 2 :=
  div_le_self (sq_nonneg _) (one_le_cost _)

theorem rate_le_d : r.rate ≤ r.d :=
  r.rate_le.trans (by rw [sq]; exact mul_le_of_le_one_right r.pos.le r.lt.le)

theorem rate_lt_one : r.rate < 1 := r.rate_le_d.trans_lt r.lt

theorem compare_edge (E : Edges f R) (hx : Valid f R x) (hy : Valid f R y)
    (hu : FreeOrbit f x) (hv : FreeOrbit f y) (hne : x ≠ y)
    (h : ∃ i : Fin 3, y = x + Pi.single i 1 ∨ x = y + Pi.single i 1)
    (hwx : Positive f R x 0 W) (hwy : Positive f R y 0 W) :
    Comparison r.rate (avg β (fun σ => AD f R x σ * W σ))
      (avg β (fun σ => AD f R y σ * W σ)) := by
  refine ⟨r.rate_pos.le, r.poly.nonneg E ((Good.AD hx).mul hwx.good),
    r.poly.nonneg E ((Good.AD hy).mul hwy.good), ?_,
    r.poly.move E r.pos hx hy hu hne.symm h hwx⟩
  obtain ⟨i,hi⟩ := h
  exact r.poly.move E r.pos hy hx hv hne ⟨i,hi.symm⟩ hwy

end Rule
end StressTensor.Route
end
