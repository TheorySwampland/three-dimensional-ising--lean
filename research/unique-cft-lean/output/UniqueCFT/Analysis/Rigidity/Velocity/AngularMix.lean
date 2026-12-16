module

public import UniqueCFT.Analysis.Rigidity.Velocity.AngularFamily
public import UniqueCFT.Analysis.Rigidity.Velocity.Ratio
public import UniqueCFT.Analysis.Rigidity.Velocity.RefineJoint
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Mixing velocity fields leaves the three rate comparisons and
all transverse estimates intact. Chords of length zero use rate one. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity

open Set
open scoped RealInnerProductSpace Classical

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a b C ε η : ℝ} {F : E → ℝ} {d u v : E} {p V W : ι → E}

theorem rate_mix (hab : a+b = 1) (d u v : E) :
    rate d (a • u+b • v) = a*rate d u+b*rate d v := by
  by_cases hd : d = 0
  · simp [rate,hd,hab]
  rw [rate,rate,rate,ite_eq_right hd,ite_eq_right hd,ite_eq_right hd,inner_add_right,
    real_inner_smul_right,real_inner_smul_right]
  ring

theorem comparable.mix {e d u v x y : ℝ} (h : comparable ε η e d u v)
    (k : comparable ε η e d x y) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b = 1) :
    comparable ε η e d (a*u+b*x) (a*v+b*y) := by
  intro he hd
  obtain ⟨h₁,h₂,h₃⟩ := h he hd
  obtain ⟨k₁,k₂,k₃⟩ := k he hd
  have hh := congrArg (fun t => t*ε) hab
  refine ⟨?_,?_,?_⟩
  · linarith only [hh,mul_le_mul_of_nonneg_left h₁ ha,mul_le_mul_of_nonneg_left k₁ hb]
  · linarith only [congrArg (fun t => t*d) hh,mul_le_mul_of_nonneg_left h₂ ha,
      mul_le_mul_of_nonneg_left k₂ hb]
  intro hv
  linarith only [hh,mul_le_mul_of_nonneg_left (h₃ hv) ha,mul_le_mul_of_nonneg_left (k₃ hv) hb]

theorem chord_mix (a b : ℝ) (V W : ι → E) (s : ι × ι) :
    chord (a • V+b • W) s = a • chord V s + b • chord W s := by
  simp only [chord,Pi.add_apply,Pi.smul_apply]
  module

theorem Linked.mix (h : Linked F C ε p V) (k : Linked F C ε p W)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b = 1) :
    Linked F C ε p (a • V+b • W) := by
  refine ⟨fun i => body_convex _ _ _ (h.vertex i) (k.vertex i) ha hb hab,
    fun i j => (h.pair i j).mix (k.pair i j) ha hb hab,fun s => ?_,fun s => ?_⟩
  · rw [chord_mix,rate_mix hab]
    exact convex_Icc _ _ (h.bounds s) (k.bounds s) ha hb hab
  rw [chord_mix,rate_mix hab]
  let G : (ι → E) → E := fun U => chord U s - rate (chord p s) (chord U s) • chord p s
  rw [show a • chord V s + b • chord W s -
      (a * rate (chord p s) (chord V s) + b * rate (chord p s) (chord W s)) • chord p s =
      a • G V + b • G W by unfold G; module]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul_of_nonneg ha,norm_smul_of_nonneg hb]
  exact (add_le_add (mul_le_mul_of_nonneg_left (h.error s) ha)
    (mul_le_mul_of_nonneg_left (k.error s) hb)).trans_eq (by rw [← add_mul,hab,one_mul])

theorem rate_continuous (d : E) : Continuous (rate d) := by
  by_cases hd : d = 0
  · simpa only [show rate d = fun _ => (1:ℝ) by ext; simp [rate,hd]] using
      (continuous_const (y := (1:ℝ)) : Continuous (fun _ : E => (1:ℝ)))
  have he : rate d = fun v => ⟪d,v⟫ / ‖d‖^2 := by ext; simp [rate,hd]
  rw [he]
  exact (innerSL ℝ d).continuous.div_const _

omit [InnerProductSpace ℝ E] in
theorem chord_continuous (s : ι × ι) :
    Continuous (fun V : ι → E => chord V s) :=
  (continuous_apply s.2).sub (continuous_apply s.1)

end UniqueCFT.Rigidity.Velocity
end
