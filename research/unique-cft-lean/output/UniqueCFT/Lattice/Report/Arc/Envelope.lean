module

public import UniqueCFT.Lattice.Report.Arc.Path
import NonzeroQFT.AtlasUpperCubeGeometry
import Mathlib.Tactic.Ring

/-! The coordinate path adds one factor of the radius to the
exponential envelope. This is summable in the three-dimensional
lattice, without changing the weight of the modulus. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Path

open QFTModel.Ising3D Projection
open Radial (Weight)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (latticeRadius)
open scoped Classical

variable {Y : Type} {r C D : ℝ} {f : (Site → Y) → ℝ} {w : Weight}

theorem summable_radius {t : ℝ} (ht : 0 ≤ t) (hl : t < 1) :
    Summable (fun i : Site => (latticeRadius i:ℝ) * t ^ latticeRadius i) := by
  let s := Real.sqrt t
  have h₀ : 0 ≤ s := Real.sqrt_nonneg t
  have h₁ : s < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by simpa using hl)
  let g (n : ℕ) := (n:ℝ) * s ^ n
  have hg : Summable g := by
    simpa only [g,pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1
      (show ‖s‖ < 1 by rwa [Real.norm_eq_abs,abs_of_nonneg h₀])
  refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_
    ((summable_sites h₀ h₁).mul_left (∑' n, g n))
  intro i
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (hg.le_tsum (latticeRadius i) fun n _ => by unfold g; positivity) (by positivity))
  unfold g
  rw [mul_assoc,← mul_pow,← sq,show s^2=t from Real.sq_sqrt ht]

theorem grow (hf : BoxBound w C f) (hl : C ≤ D) : BoxBound w D f := by
  have hp := w.pos
  exact ⟨hf.nonneg.trans hl,fun x => (hf.size x).trans hl,fun m x y h =>
    (hf.localize m x y h).trans (mul_le_mul_of_nonneg_right hl (by positivity))⟩

theorem negate (hf : BoxBound w C f) : BoxBound w C (-f) := by
  refine ⟨hf.nonneg,fun x => by rw [Pi.neg_apply,abs_neg]; exact hf.size _,?_⟩
  intro m x y h
  rw [Pi.neg_apply,Pi.neg_apply,neg_sub_neg,abs_sub_comm]
  exact hf.localize m x y h

def term (a : Y) (f : (Site → Y) → ℝ) (i : Fin 3) (j : Site) :=
  component i j (orderedChange a f j)

def envelope (w : Weight) (r C : ℝ) (j : Site) :=
  (latticeRadius j:ℝ) * (8*C*(w.value^2*r)^latticeRadius j)

theorem envelope_summable (hr : 0 < r) (hw : w.value^2*r < 1) (C : ℝ) :
    Summable (envelope w r C) := by
  refine ((summable_radius (by positivity) hw).mul_left (8*C)).congr fun j => ?_
  rw [envelope]
  ring

theorem term_bound (hf : Decay r C f) (hw : w.value^2*r < 1) (a : Y)
    (i : Fin 3) (j : Site) : BoxBound w (envelope w r C j) (term a f i j) := by
  let b := 8*C*(w.value^2*r)^latticeRadius j
  let v (n : Fin (j i).natAbs) := orderedChange a f j ∘ shift (visit i j n.val)
  have hv (n) : BoxBound w b (v n) := by
    have ht := (hf.orderedChange_box hw a j).shift_le (visit_mem i j n.isLt.le)
    convert ht using 1
    unfold b
    rw [mul_pow,mul_pow,← pow_mul,two_mul,pow_add]
    ring
  have hs := BoxBound.sum hv Finset.univ
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  have he : (j i).natAbs * b ≤ envelope w r C j := by
    have hr := hf.pos
    have hC := hf.nonneg
    unfold envelope
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast coord_bound j i) (by positivity)
  have he' : term a f i j =
      if 0 ≤ j i then ∑ n, v n else -(∑ n, v n) := by
    funext x
    simp only [term,component,weight]
    rw [← Fin.sum_univ_eq_sum_range (fun n => orderedChange a f j (shift (visit i j n) x))]
    split <;> simp only [one_mul,neg_mul,Pi.neg_apply,Finset.sum_apply,v,Function.comp_apply]
  rw [he']
  split
  · exact grow hs he
  · exact grow (negate hs) he

theorem term_summable (hf : Decay r C f) (hw : w.value^2*r < 1) (a : Y)
    (i : Fin 3) (x : Site → Y) : Summable (fun j => term a f i j x) :=
  Summable.of_norm_bounded (envelope_summable hf.pos hw C) fun j =>
    (Real.norm_eq_abs _).trans_le ((term_bound hf hw a i j).size x)

theorem series_bound (hf : Decay r C f) (hw : w.value^2*r < 1) (a : Y)
    (i : Fin 3) : BoxBound w (∑' j, envelope w r C j) (fun x => ∑' j, term a f i j x) :=
  BoxBound.series (term_bound hf hw a i) (envelope_summable hf.pos hw C).hasSum
    (fun x => (term_summable hf hw a i x).hasSum)

end UniqueCFT.Report.Arc.Path
end
