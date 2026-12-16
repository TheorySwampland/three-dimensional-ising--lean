module

public import UniqueCFT.Lattice.Report.Polymer.Boundary
import Mathlib.Tactic.Ring

/-! Comparing unnormalized pairs of weights. The estimate passes
through positive mixtures without a lower bound on the total mass. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Polymer

open QFTModel.Ising3D Filter
open scoped Classical Topology

variable {A X Y Z W : Type} {p i : Site} {J I S T : Finset Site} {n m : ℕ}
  {r t C D K L : ℝ}

variable {H : Site → Type} [∀ i, Fintype (H i)] {a b : Site → A} {u v : HiddenState H}

variable {ι : Type} {U V : Finset ι}

def Tracks (p : ℂ) (C : ℝ) (z w : ℂ) := ‖z - p * w‖ ≤ C*w.re

namespace Tracks

variable {b : ℂ} {z y : ℂ}

theorem sum (I : Finset ι) {f g : ι → ℂ} (h : ∀ i ∈ I, Tracks b C (f i) (g i)) :
    Tracks b C (∑ i ∈ I, f i) (∑ i ∈ I, g i) := by
  unfold Tracks
  rw [Finset.mul_sum,← Finset.sum_sub_distrib,Complex.re_sum,Finset.mul_sum]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum h)

theorem times (h : Tracks b C z y) (ht : 0 ≤ t) :
    Tracks b C (z * t) (y * t) := by
  unfold Tracks at *
  rw [← mul_assoc,← sub_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,← mul_assoc]
  exact mul_le_mul_of_nonneg_right h ht

theorem div (h : Tracks b C z y) (ht : 0 < t) :
    Tracks b C (z / t) (y / t) := by
  simp only [div_eq_mul_inv,← Complex.ofReal_inv]
  exact h.times (inv_nonneg.mpr ht.le)

theorem ratio (h : Tracks b C z y) (hy : y ≠ 0) (hc : 0 ≤ C) : ‖b - z/y‖ ≤ C := by
  rw [norm_sub_rev,div_sub' hy,mul_comm y b,norm_div,div_le_iff₀ (norm_pos_iff.mpr hy)]
  exact le_trans h (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) hc)

theorem of_quotient (hy : ‖y‖ = y.re) (hy' : y ≠ 0) (h : ‖b-z/y‖ ≤ C) : Tracks b C z y := by
  rw [norm_sub_rev,div_sub' hy',mul_comm y b,norm_div,div_le_iff₀ (norm_pos_iff.mpr hy'),hy] at h
  exact h

theorem limit {P : Type} {l : Filter P} [l.NeBot] {f g : P → ℂ}
    (hf : Tendsto f l (𝓝 z)) (hg : Tendsto g l (𝓝 y))
    (h : ∀ᶠ i in l, Tracks b C (f i) (g i)) : Tracks b C z y :=
  le_of_tendsto_of_tendsto (hf.sub (hg.const_mul b)).norm
    ((Complex.continuous_re.continuousAt.tendsto.comp hg).const_mul C) h

theorem extend {f g : HiddenState H → ℂ} (hs : S ⊆ I)
    (he : ∀ x, Tracks b C (total S f x) (total S g x)) (x : HiddenState H) :
    Tracks b C (total I f x) (total I g x) := by
  induction I using Finset.strongInductionOn generalizing x with
  | _ I ih =>
    by_cases hi : I ⊆ S
    · exact (Finset.Subset.antisymm hi hs).symm ▸ he x
    obtain ⟨i,hi,hn⟩ := Finset.not_subset.mp hi
    have hh : S ⊆ I.erase i :=
      fun j hj => Finset.mem_erase.mpr ⟨by rintro rfl; exact hn hj,hs hj⟩
    rw [total_erase hi,total_erase hi]
    exact sum _ fun _ _ => ih _ (Finset.erase_ssubset hi) hh _

theorem attach {f g : HiddenState H → ℂ} {v : HiddenState H → ℝ}
    (he : ∀ x, Tracks b C (total S f x) (total S g x))
    (hv : ∀ x, 0 ≤ v x) (hu : ∀ x y, (∀ i, i ∉ S → x i = y i) → v x = v y)
    (x : HiddenState H) :
    Tracks b C (total S (fun z => f z * v z) x) (total S (fun z => g z * v z) x) := by
  have hh (x y) (h : ∀ i, i ∉ S → x i = y i) : (v x:ℂ) = v y := congrArg _ (hu x y h)
  rw [total_factor _ _ hh,total_factor _ _ hh]
  exact (he x).times (hv x)

end Tracks

end UniqueCFT.Report.Polymer
end
