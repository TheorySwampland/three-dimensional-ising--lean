module

public import UniqueCFT.Analysis.Rigidity.Arc.Denominator
public import Mathlib.Order.Filter.Germ.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Tactic.Positivity

/-! For a bounded ring of germs the elements dominated by a weight form
an ideal. Multiplication multiplies the weights, so a homogeneous
dependence relation gives an estimate even on the common zero locus. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Arc

open Filter

variable {E R ι : Type*} [CommRing R] {l : Filter E} {φ : R →+* Germ l ℂ}

/-- Every coefficient in the source ring has some bounded representative. -/
def BoundedImage (φ : R →+* Germ l ℂ) : Prop :=
  ∀ a, ∃ u : E → ℂ, φ a = ↑u ∧ ∃ C > (0:ℝ), ∀ᶠ x in l, ‖u x‖ ≤ C

namespace BoundedImage

variable (g : BoundedImage φ)

def control (g : BoundedImage φ) (m : E → ℝ) : Ideal R where
  carrier := {a | ∃ u : E → ℂ, φ a = ↑u ∧
    ∃ C > (0:ℝ), ∀ᶠ x in l, ‖u x‖ ≤ C * |m x|}
  zero_mem' := by
    refine ⟨0,by rw [map_zero,Germ.coe_zero],1,zero_lt_one,?_⟩
    exact Eventually.of_forall fun x => by simp
  add_mem' := by
    rintro a b ⟨u,hu,C,hC,h⟩ ⟨v,hv,D,hD,k⟩
    refine ⟨u+v,by rw [map_add,hu,hv,Germ.coe_add],C+D,add_pos hC hD,?_⟩
    filter_upwards [h,k] with x hx kx
    rw [Pi.add_apply,add_mul]
    exact (norm_add_le _ _).trans (add_le_add hx kx)
  smul_mem' := by
    rintro a b ⟨v,hv,D,hD,k⟩
    obtain ⟨u,hu,C,hC,h⟩ := g a
    refine ⟨u*v,by rw [smul_eq_mul,map_mul,hu,hv,Germ.coe_mul],C*D,mul_pos hC hD,?_⟩
    filter_upwards [h,k] with x hx kx
    rw [Pi.mul_apply,norm_mul,mul_assoc]
    exact mul_le_mul hx kx (norm_nonneg _) hC.le

theorem control_mono {m M : E → ℝ} (hm : ∀ x, |m x| ≤ |M x|) :
    g.control m ≤ g.control M := by
  rintro a ⟨u,hu,C,hC,h⟩
  exact ⟨u,hu,C,hC,h.mono fun x hx => hx.trans (mul_le_mul_of_nonneg_left (hm x) hC.le)⟩

theorem control_mul (m M : E → ℝ) :
    g.control m * g.control M ≤ g.control (m * M) := by
  apply Ideal.mul_le.mpr
  rintro a ⟨u,hu,C,hC,h⟩ b ⟨v,hv,D,hD,k⟩
  refine ⟨u*v,by rw [map_mul,hu,hv,Germ.coe_mul],C*D,mul_pos hC hD,?_⟩
  filter_upwards [h,k] with x hx kx
  rw [Pi.mul_apply,Pi.mul_apply,norm_mul,abs_mul,mul_mul_mul_comm]
  exact mul_le_mul hx kx (norm_nonneg _) (by positivity)

theorem control_pow {J : Ideal R} {m : E → ℝ} (hj : J ≤ g.control m) (n : ℕ) :
    J^n ≤ g.control (m^n) := by
  induction n with
  | zero =>
    rw [pow_zero,pow_zero]
    intro a _
    obtain ⟨u,hu,C,hC,h⟩ := g a
    exact ⟨u,hu,C,hC,by simpa using h⟩
  | succ n ih =>
    rw [pow_succ,pow_succ]
    exact (Ideal.mul_mono ih hj).trans (g.control_mul _ _)

theorem generator {a : R} {u : E → ℂ} {m : E → ℝ} (hu : φ a = ↑u)
    (h : ∀ᶠ x in l, ‖u x‖ ≤ m x) : a ∈ g.control m := by
  refine ⟨u,hu,1,zero_lt_one,?_⟩
  filter_upwards [h] with x hx
  rw [one_mul]
  exact hx.trans (le_abs_self _)

theorem estimate {a : R} {u : E → ℂ} {m : E → ℝ} (hu : φ a = ↑u)
    (ha : a ∈ g.control m) : ∃ C > (0:ℝ), ∀ᶠ x in l, ‖u x‖ ≤ C * |m x| := by
  obtain ⟨v,hv,C,hC,h⟩ := ha
  refine ⟨C,hC,?_⟩
  filter_upwards [Germ.coe_eq.mp (hu.symm.trans hv),h] with x hx kx
  simpa only [hx] using kx

end BoundedImage

namespace Dependent

variable {f : ι → R} {h : R} {m : E → ℝ} {u : E → ℂ}

/-- A weight which bounds each generator up to a constant also controls
every element integrally dependent on the generated ideal. -/
theorem estimate (hd : Dependent f h) (g : BoundedImage φ) (hh : φ h = ↑u)
    (hm : ∀ x, 0 ≤ m x) (hf : ∀ i, f i ∈ g.control m) :
    ∃ C > (0:ℝ), ∀ᶠ x in l, ‖u x‖ ≤ C * m x := by
  let M := fun x => max (m x) ‖u x‖
  have hM (x) : 0 ≤ M x := (hm x).trans (le_max_left _ _)
  have hi : Ideal.span (Set.range f) ≤ g.control m :=
    Ideal.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact hf i)
  have hj : Ideal.span (Set.range f) ⊔ Ideal.span {h} ≤ g.control M := by
    refine sup_le (hi.trans (g.control_mono ?_)) (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
    · intro x
      rw [abs_of_nonneg (hm x),abs_of_nonneg (hM x)]
      exact le_max_left _ _
    · exact g.generator hh (Eventually.of_forall fun x => le_max_right _ _)
  obtain ⟨n,hn⟩ := hd
  have hp := (Ideal.mul_mono hi (g.control_pow hj n)).trans (g.control_mul _ _)
  have hp' : φ (h^(n+1)) = ↑(u^(n+1)) := by rw [map_pow,hh,Germ.coe_pow]
  obtain ⟨C,hC,hc⟩ := g.estimate hp' (hp hn)
  refine ⟨C+1,by positivity,?_⟩
  filter_upwards [hc] with x hx
  rw [Pi.pow_apply,norm_pow,Pi.mul_apply,Pi.pow_apply,abs_mul,
    abs_of_nonneg (hm x),abs_of_nonneg (pow_nonneg (hM x) _)] at hx
  rw [add_mul,one_mul]
  rcases le_or_gt ‖u x‖ (m x) with hle | hgt
  · exact hle.trans (le_add_of_nonneg_left (mul_nonneg hC.le (hm x)))
  · have he : M x = ‖u x‖ := max_eq_right hgt.le
    rw [he,pow_succ',← mul_assoc] at hx
    exact (le_of_mul_le_mul_right hx (pow_pos ((hm x).trans_lt hgt) n)).trans
      (le_add_of_nonneg_right (hm x))

/-- For a finite generating family the weight may be its sup norm. -/
theorem bound [Fintype ι] (hd : Dependent f h) (g : BoundedImage φ)
    (hh : φ h = ↑u) {F : E → ι → ℂ} (hf : ∀ i, φ (f i) = ↑(fun x => F x i)) :
    ∃ C > (0:ℝ), ∀ᶠ x in l, ‖u x‖ ≤ C * ‖F x‖ := by
  refine hd.estimate (m := fun x => ‖F x‖) g hh (fun _ => norm_nonneg _) ?_
  exact fun i => g.generator (hf i) (Eventually.of_forall fun x => norm_le_pi_norm (F x) i)

end Dependent

end UniqueCFT.Rigidity.Arc
end
