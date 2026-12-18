module

public import Mathlib.Analysis.InnerProductSpace.Continuous
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Real harmonics suffice for the weak limit of the finite signal
derivative. The approximation can be kept uniformly bounded on the
whole noise space, even when only a compact set is fitted. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

inductive Harmonic : (E → ℝ) → Prop
  | wave (v : E) (a : ℝ) : Harmonic (fun x => Real.cos (⟪x,v⟫ + a))
  | add {f g : E → ℝ} (hf : Harmonic f) (hg : Harmonic g) : Harmonic (fun x => f x + g x)
  | scale (a : ℝ) {f : E → ℝ} (hf : Harmonic f) : Harmonic (fun x => a * f x)

namespace Harmonic

variable {f g : E → ℝ}

theorem continuous (h : Harmonic f) : Continuous f := by
  induction h with
  | wave v a => fun_prop
  | add _ _ ih ig => exact ih.add ig
  | scale a _ ih => exact continuous_const.mul ih

theorem bounded (h : Harmonic f) : ∃ C : ℝ, ∀ x, |f x| ≤ C := by
  induction h with
  | wave v a => exact ⟨1, fun _ => Real.abs_cos_le_one _⟩
  | add _ _ ih ig =>
    obtain ⟨A,hA⟩ := ih
    obtain ⟨B,hB⟩ := ig
    exact ⟨A+B, fun x => (abs_add_le _ _).trans (add_le_add (hA x) (hB x))⟩
  | scale a _ ih =>
    obtain ⟨A,hA⟩ := ih
    exact ⟨|a| * A, fun x => (abs_mul _ _).le.trans
      (mul_le_mul_of_nonneg_left (hA x) (abs_nonneg _))⟩

theorem const (c : ℝ) : Harmonic (fun _ : E => c) := by
  simpa using scale c (wave (0 : E) 0)

theorem wave_mul (v : E) (a : ℝ) (h : Harmonic g) :
    Harmonic (fun x => Real.cos (⟪x,v⟫ + a) * g x) := by
  induction h with
  | wave w b =>
    convert scale (1/2) ((wave (v+w) (a+b)).add (wave (v-w) (a-b))) using 1
    funext x
    rw [inner_add_right, inner_sub_right, show ⟪x,v⟫ + ⟪x,w⟫ + (a+b) =
      (⟪x,v⟫ + a) + (⟪x,w⟫ + b) by ring, show ⟪x,v⟫ - ⟪x,w⟫ + (a-b) =
      (⟪x,v⟫ + a) - (⟪x,w⟫ + b) by ring, Real.cos_add (⟪x,v⟫ + a), Real.cos_sub]
    ring
  | add _ _ ih ig => simp only [mul_add]; exact ih.add ig
  | scale c _ ih => simpa only [mul_left_comm c] using scale c ih

theorem mul (hf : Harmonic f) (hg : Harmonic g) : Harmonic (fun x => f x * g x) := by
  induction hf with
  | wave v a => exact wave_mul v a hg
  | add _ _ ih ig => simp only [add_mul]; exact ih.add ig
  | scale c _ ih => simp only [mul_assoc]; exact scale c ih

def algebra (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    Subalgebra ℝ C(E,ℝ) where
  carrier := {f | Harmonic ⇑f}
  algebraMap_mem' c := const c
  add_mem' hf hg := add hf hg
  mul_mem' hf hg := mul hf hg
  one_mem' := const 1
  zero_mem' := const 0

theorem separates : (algebra E).SeparatesPoints := by
  intro x y h
  let v := (Real.pi / ‖x-y‖^2) • (x-y)
  let a := -⟪y,v⟫
  let f : C(E, ℝ) := ⟨_, (wave v a).continuous⟩
  have hxy : ⟪x,v⟫ + a = Real.pi := by
    rw [show a = -⟪y,v⟫ from rfl, ← sub_eq_add_neg, ← inner_sub_left]
    unfold v
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, div_mul_cancel₀ _ (by
      exact pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)))]
  refine ⟨_, ⟨f, show f ∈ algebra E from wave v a, rfl⟩, ?_⟩
  change Real.cos (⟪x,v⟫ + a) ≠ Real.cos (⟪y,v⟫ + a)
  rw [hxy, Real.cos_pi, show ⟪y,v⟫ + a = 0 from add_neg_cancel _, Real.cos_zero]
  norm_num


/-- Applying a continuous scalar function on the bounded range of a
harmonic can be uniformly approximated by other harmonics. -/
theorem compose (hf : Harmonic f) (φ : C(ℝ,ℝ)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ g : E → ℝ, Harmonic g ∧ ∀ x, |g x - φ (f x)| < δ := by
  let f₀ : C(E, ℝ) := ⟨f, hf.continuous⟩
  let P := ContinuousMap.compRightAlgHom ℝ ℝ f₀
  let B := (algebra E).comap P
  have hB : B.SeparatesPoints := by
    intro x y h
    exact ⟨_, ⟨ContinuousMap.id ℝ, show ContinuousMap.id ℝ ∈ B from hf, rfl⟩, h⟩
  obtain ⟨C,hC⟩ := hf.bounded
  obtain ⟨g,hg,he⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints
      hB φ (isCompact_Icc (a := -C) (b := C)) hδ
  refine ⟨_, show Harmonic (fun x => g (f x)) from hg, fun x => ?_⟩
  simpa only [Real.norm_eq_abs] using he (f x) (abs_le.mp (hC x))

/-- A second polynomial approximation clips a possibly very large
approximant without changing the values needed on the chosen compact. -/
theorem approximate {K : Set E} (hK : IsCompact K) (hf : Continuous f) {B ε : ℝ}
    (hb : ∀ x, |f x| ≤ B) (hε : 0 < ε) :
    ∃ g : E → ℝ, Harmonic g ∧ (∀ x, |g x| ≤ B + ε) ∧ ∀ x ∈ K, |g x - f x| < ε := by
  have hp : 0 < ε/2 := half_pos hε
  obtain ⟨g, hg, hnear⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints
      separates ⟨f,hf⟩ hK hp
  have hnear' (x) (hx : x ∈ K) : |g x - f x| < ε/2 := by
    simpa only [Real.norm_eq_abs, ContinuousMap.coe_mk] using hnear x hx
  let R := B + ε/2
  have hR : 0 ≤ R := add_nonneg ((abs_nonneg _).trans (hb 0)) hp.le
  let φ : C(ℝ,ℝ) := ⟨fun y => max (-R) (min R y), by fun_prop⟩
  have hφ (x) : |φ x| ≤ R :=
    abs_le.mpr ⟨le_max_left _ _, max_le (neg_le_self hR) (min_le_left _ _)⟩
  have he (x) (hx : x ∈ K) : φ (g x) = g x := by
    have ht : |g x| ≤ R := by
      unfold R
      linarith [(abs_sub_abs_le_abs_sub (g x) (f x)), hnear' x hx, hb x]
    exact (congrArg (max (-R)) (min_eq_right (abs_le.mp ht).2)).trans
      (max_eq_right (abs_le.mp ht).1)
  obtain ⟨u,hu,hs⟩ := compose (show Harmonic ⇑g from hg) φ hp
  refine ⟨u,hu,fun x => ?_,fun x hx => ?_⟩
  · have := hφ (g x)
    unfold R at this
    linarith only [this, hs x, abs_sub_abs_le_abs_sub (u x) (φ (g x))]
  · have ha := hs x
    rw [he x hx] at ha
    exact (abs_sub_le _ (g x) _).trans_lt (by linarith only [ha, hnear' x hx])

end Harmonic
end StressTensor.Local
end
