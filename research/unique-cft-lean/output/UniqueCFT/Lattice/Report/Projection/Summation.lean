module

public import UniqueCFT.Lattice.Report.ReverseBound
import IsingI.Harnack.Cut
import NonzeroQFT.AtlasUpperCubeGeometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The radial modulus gives a translation bound and is closed under
summation with a summable envelope. A bounded additive measurement
therefore commutes with such a sum. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open QFTModel.Ising3D Radial Filter
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius mem_box_iff_latticeRadius_le)
open scoped Classical Topology

variable {A : Type} {C B K : ℝ} {w : Weight} {f g : (Site → A) → ℝ}

namespace BoxBound

theorem shift_le (hf : BoxBound w C f) {n : ℕ} {j : Site} (hj : j ∈ box n) :
    BoxBound w (2*C*w.value^n) (f ∘ Projection.shift j) := by
  have hp := w.pos
  have hc := hf.nonneg
  have h₁ : C ≤ 2*C := by linarith
  refine ⟨by positivity,fun x => (hf.size _).trans (h₁.trans
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ w.lo.le))),?_⟩
  intro m x y h
  rw [inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  rcases le_total m n with hl|hl
  · apply mul_le_mul _ (pow_le_pow_right₀ w.lo.le hl) (by positivity) (by positivity)
    rw [two_mul]
    exact (abs_sub _ _).trans (add_le_add (hf.size _) (hf.size _))
  have he (k : Site) (hk : k ∈ box (m-n)) :
      Projection.shift j x k = Projection.shift j y k := by
    apply h
    apply mem_box_iff_latticeRadius_le.mpr
    have ht := IsingI.Harnack.radius_triangle (j+k) j 0
    rw [add_sub_cancel_left,sub_zero,sub_zero] at ht
    have := mem_box_iff_latticeRadius_le.mp hj
    have := mem_box_iff_latticeRadius_le.mp hk
    omega
  have hu := hf.localize (m-n) _ _ he
  rw [inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity)] at hu
  rw [show w.value^m = w.value^(m-n)*w.value^n by rw [← pow_add,Nat.sub_add_cancel hl],← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hu.trans h₁) (by positivity)

theorem translated (hf : BoxBound w C f) (j : Site) :
    BoxBound w (2*C*w.value^latticeRadius j) (f ∘ Projection.shift j) :=
  hf.shift_le (mem_box_iff_latticeRadius_le.mpr le_rfl)

theorem add (hf : BoxBound w C f) (hg : BoxBound w B g) : BoxBound w (C+B) (f+g) := by
  refine ⟨add_nonneg hf.nonneg hg.nonneg,fun x =>
    (abs_add_le _ _).trans (add_le_add (hf.size x) (hg.size x)),?_⟩
  intro m x y h
  rw [Pi.add_apply,Pi.add_apply,add_sub_add_comm,add_mul]
  exact (abs_add_le _ _).trans (add_le_add (hf.localize m x y h) (hg.localize m x y h))

theorem constant (w : Weight) (b : ℝ) : BoxBound w |b| (fun _ : Site → A => b) := by
  have := w.pos
  exact ⟨abs_nonneg _,fun _ => le_rfl,fun _ _ _ _ => by rw [sub_self,abs_zero]; positivity⟩

variable {ι : Type} {b : ι → ℝ} {v : ι → (Site → A) → ℝ}

theorem sum (h : ∀ i, BoxBound w (b i) (v i)) (S : Finset ι) :
    BoxBound w (∑ i ∈ S, b i) (∑ i ∈ S, v i) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty,Finset.sum_empty]
    have h₀ := constant (A := A) w 0
    rw [abs_zero] at h₀
    exact h₀
  | @insert i S hi ih => rw [Finset.sum_insert hi,Finset.sum_insert hi]; exact (h i).add ih

theorem series (h : ∀ i, BoxBound w (b i) (v i)) (hb : HasSum b C)
    (hv : ∀ x, HasSum (fun i => v i x) (f x)) :
    BoxBound w C f := by
  refine ⟨le_of_tendsto_of_tendsto tendsto_const_nhds hb
    (.of_forall fun S => (sum h S).nonneg),?_,?_⟩
  · intro x
    refine le_of_tendsto_of_tendsto (hv x).abs hb (.of_forall fun S => ?_)
    simpa only [Finset.sum_apply] using (sum h S).size x
  intro m x y he
  refine le_of_tendsto_of_tendsto ((hv x).sub (hv y)).abs
    (hb.mul_const (w.value⁻¹ ^ m)) (.of_forall fun S => ?_)
  simpa only [Finset.sum_apply,Finset.sum_sub_distrib] using (sum h S).localize m x y he

end BoxBound

namespace Projection

structure Measurement (w : Weight) (L : ((Site → A) → ℝ) → ℝ) (K : ℝ) : Prop where
  bound : ∀ {f C}, BoxBound w C f → |L f| ≤ K*C
  add : ∀ {f g C B}, BoxBound w C f → BoxBound w B g → L (f+g) = L f + L g
  zero : ∀ b, L (fun _ => b) = 0
  translate : ∀ {f C}, BoxBound w C f → ∀ j, L (f ∘ shift j) = L f

namespace Measurement

variable {L : ((Site → A) → ℝ) → ℝ} (h : Measurement w L K)
    {ι : Type} {b : ι → ℝ} {v : ι → (Site → A) → ℝ}

include h

theorem finite (hv : ∀ i, BoxBound w (b i) (v i)) (S : Finset ι) :
    L (∑ i ∈ S, v i) = ∑ i ∈ S, L (v i) := by
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.sum_empty]; exact h.zero 0
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,h.add (hv i) (BoxBound.sum hv S),ih]

theorem series (hv : ∀ i, BoxBound w (b i) (v i)) (hb : Summable b)
    (hf : ∀ x, HasSum (fun i => v i x) (f x)) :
    HasSum (fun i => L (v i)) (L f) := by
  have ht := (tendsto_const_nhds (x := ∑' i, b i)).sub hb.hasSum
  rw [sub_self] at ht
  rw [HasSum,tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun S => ?_)
    (by simpa only [mul_zero] using ht.const_mul K)
  let u (i : ι) := if i ∈ S then (0 : (Site → A) → ℝ) else v i
  let c (i : ι) := if i ∈ S then (0 : ℝ) else b i
  have hu (i : ι) : BoxBound w (c i) (u i) := by
    by_cases hi : i ∈ S
    · have h₀ := BoxBound.constant (A := A) w 0
      rw [abs_zero] at h₀
      simp only [c,u,ite_eq_left hi]
      exact h₀
    simpa [c,u,hi] using hv i
  have hcut (g : ι → ℝ) : HasSum (fun i => if i ∈ S then g i else 0) (∑ i ∈ S, g i) := by
    have ha : ∑ i ∈ S, (if i ∈ S then g i else 0) = ∑ i ∈ S, g i :=
      Finset.sum_congr rfl fun i hi => ite_eq_left hi
    rw [← ha]
    exact hasSum_sum_of_ne_finset_zero fun i hi => ite_eq_right hi
  have hc : HasSum c ((∑' i, b i) - ∑ i ∈ S, b i) := by
    convert hb.hasSum.sub (hcut b) using 1
    funext i
    by_cases hi : i ∈ S <;> simp [c,hi]
  have hf' (x) : HasSum (fun i => u i x) ((f - ∑ i ∈ S, v i) x) := by
    rw [Pi.sub_apply,Finset.sum_apply]
    convert (hf x).sub (hcut (fun i => v i x)) using 1
    funext i
    by_cases hi : i ∈ S <;> simp [u,hi]
  have he := BoxBound.series hu hc hf'
  have hr := h.add he (BoxBound.sum hv S)
  rw [sub_add_cancel,h.finite hv S] at hr
  rw [Real.dist_eq,abs_sub_comm,hr,add_sub_cancel_right]
  exact h.bound he

end Measurement
end Projection
end UniqueCFT.Report
end
