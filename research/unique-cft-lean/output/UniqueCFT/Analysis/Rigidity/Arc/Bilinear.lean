module

public import UniqueCFT.Analysis.Rigidity.Arc.Bound
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Tactic.Positivity

/-! Uniform control of a bilinear field from control of its scalar
entries. The two basis estimates also cover the zero-dimensional case. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Arc

open Filter Module

variable {E R ι σ X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CommRing R] {l : Filter X} {φ : R →+* Filter.Germ l ℂ}

theorem BoundedImage.coordinate (g : BoundedImage φ) {F : X → E} {a : R}
    (c : E →L[ℝ] ℝ) (he : φ a = ↑(fun x => (c (F x) : ℂ))) :
    a ∈ g.control (fun x => ‖F x‖) := by
  refine ⟨_,he,‖c‖+1,by positivity,?_⟩
  apply Eventually.of_forall
  intro x
  rw [Complex.norm_real,abs_of_nonneg (norm_nonneg _)]
  exact c.le_of_opNorm_le (lt_add_one _).le _

theorem bilinear_bound [Finite ι] (b : Basis ι ℝ E) {m : X → ℝ}
    (hm : ∀ x, 0 ≤ m x) {B : X → E →L[ℝ] E →L[ℝ] ℝ}
    (hb : ∀ i j, ∃ C > (0:ℝ), ∀ᶠ x in l, ‖B x (b i) (b j)‖ ≤ C * m x) :
    ∃ A : ℝ, ∀ᶠ x in l, ∀ a c, ‖B x a c‖ ≤ A * m x * ‖a‖ * ‖c‖ := by
  choose C _ hc using hb
  obtain ⟨A,hA⟩ := (Set.finite_range (fun v : ι × ι => C v.1 v.2)).bddAbove
  obtain ⟨P,hP,hp⟩ := b.exists_opNorm_le (F := ℝ)
  obtain ⟨Q,_,hq⟩ := b.exists_opNorm_le (F := E →L[ℝ] ℝ)
  refine ⟨Q*(P*|A|),?_⟩
  have he : ∀ᶠ x in l, ∀ i j, ‖B x (b i) (b j)‖ ≤ C i j * m x :=
    eventually_all.mpr fun i => eventually_all.mpr (hc i)
  filter_upwards [he] with x hx
  have hu : 0 ≤ |A| * m x := mul_nonneg (abs_nonneg _) (hm x)
  have hw : ‖B x‖ ≤ Q * (P * (|A| * m x)) := by
    refine hq (mul_nonneg hP.le hu) fun i => hp hu fun j => ?_
    exact (hx i j).trans (mul_le_mul_of_nonneg_right
      ((hA (Set.mem_range_self (i,j))).trans (le_abs_self A)) (hm x))
  intro a c
  rw [mul_assoc Q, mul_assoc P]
  exact (B x a).le_of_opNorm_le ((B x).le_of_opNorm_le hw a) c

theorem BoundedImage.bilinear [Finite ι] (g : BoundedImage φ) (b : Basis ι ℝ E)
    {f : σ → R} {F : X → E}
    (hf : ∀ i, f i ∈ g.control (fun x => ‖F x‖))
    {B : X → E →L[ℝ] E →L[ℝ] ℝ}
    (hb : ∀ i j, ∃ h : R, Dependent f h ∧ φ h = ↑(fun x => (B x (b i) (b j) : ℂ))) :
    ∃ A : ℝ, ∀ᶠ x in l, ∀ a c, ‖B x a c‖ ≤ A * ‖F x‖ * ‖a‖ * ‖c‖ := by
  refine bilinear_bound b (m := fun x => ‖F x‖) (fun x => norm_nonneg _) ?_
  intro i j
  obtain ⟨h,hd,he⟩ := hb i j
  simpa only [Complex.norm_real] using hd.estimate g he (fun x => norm_nonneg _) hf

end UniqueCFT.Rigidity.Arc
end
