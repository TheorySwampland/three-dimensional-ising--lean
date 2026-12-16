module

public import UniqueCFT.Lattice.Fusion.Leg.Shell
import NonzeroQFT.AtlasUpperCubeGeometry
import IsingI.Harnack.Cut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Sampling on the sublattice whose three coordinates are even.
The radial interval is unchanged. A translated copy of a small cube
lies in every shell, including radii one through three. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Fusion

open QFTModel.Ising3D hiding box
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (box spinCorrelation latticeRadius mem_box_iff_latticeRadius_le box_card_cast)

def evenShell (s : ℕ) : Finset Site := (shell s).filter fun z => ∀ i, z i % 2 = 0

variable {s n D i j : ℕ} {z w : Site}

theorem evenShell_subset (s : ℕ) : evenShell s ⊆ shell s := Finset.filter_subset _ _

theorem evenShell_even (hz : z ∈ evenShell s) (i : Fin 3) : z i % 2 = 0 :=
  (Finset.mem_filter.mp hz).2 i

theorem mem_evenShell : z ∈ evenShell s ↔
    s ≤ latticeRadius z ∧ latticeRadius z ≤ 2*s ∧ ∀ i, z i % 2 = 0 := by
  rw [evenShell,Finset.mem_filter,mem_shell,and_assoc]

private def inset (s : ℕ) (x : Site) : Site :=
  fun i => 2 * (x i + if i = 0 then (((s+1)/2 + s/4 : ℕ) : ℤ) else 0)

private theorem inset_injective (s : ℕ) : Function.Injective (inset s) := by
  intro x y h
  funext i
  have he := congrFun h i
  unfold inset at he
  omega

private theorem inset_mem {x : Site} (hx : x ∈ box (s/4)) : inset s x ∈ evenShell s := by
  have hb (i : Fin 3) : (x i).natAbs ≤ s/4 :=
    (IsingI.Harnack.coord_bound x i).trans (mem_box_iff_latticeRadius_le.mp hx)
  rw [mem_evenShell]
  refine ⟨?_,Finset.sup_le fun i _ => ?_,?_⟩
  · apply le_trans _ (IsingI.Harnack.coord_bound (inset s x) 0)
    simp only [inset,ite_true]
    have := hb 0
    omega
  · change (inset s x i).natAbs ≤ 2*s
    have := hb i
    unfold inset
    split <;> omega
  · intro i
    unfold inset
    omega

theorem evenShell_card (s : ℕ) : (s:ℝ)^3 ≤ 27 * ((evenShell s).card:ℝ) := by
  have hc : (box (s/4)).card ≤ (evenShell s).card :=
    Finset.card_le_card_of_injOn (inset s) (fun _ hx => inset_mem hx)
      (inset_injective s).injOn
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hc) (by norm_num))
  rw [box_card_cast,show (27:ℝ) = 3^3 by norm_num,← mul_pow]
  apply pow_le_pow_left₀ (Nat.cast_nonneg _)
  exact_mod_cast (show s ≤ 3*(2*(s/4)+1) by omega)

theorem evenShell_nonempty (hs : 0 < s) : (evenShell s).Nonempty := by
  have hp := (pow_pos (Nat.cast_pos.mpr hs : 0 < (s:ℝ)) 3).trans_le (evenShell_card s)
  exact Finset.card_pos.mp (Nat.cast_pos (α := ℝ) |>.mp
    (pos_of_mul_pos_right hp (by norm_num)))

theorem evenShell_distance (hd : 0 < D) (hij : i < j)
    (hz : z ∈ evenShell (shellRadius n D i)) (hw : w ∈ evenShell (shellRadius n D j)) :
    D * latticeRadius z ≤ latticeRadius w :=
  shell_distance hd hij (evenShell_subset _ hz) (evenShell_subset _ hw)

theorem evenShell_compare (hs : 0 < s) :
    ((shell s).card:ℝ) ≤ 3375 * (evenShell s).card := by
  have h₁ : (1:ℝ) ≤ s := by exact_mod_cast hs
  have h₂ : 2 * ((2*s:ℕ):ℝ) + 1 ≤ 5 * (s:ℝ) := by push_cast; linarith
  calc
    _ ≤ ((box (2*s)).card:ℝ) := Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))
    _ ≤ (5 * (s:ℝ))^3 := by
      rw [box_card_cast]
      exact pow_le_pow_left₀ (by positivity) h₂ _
    _ ≤ _ := by
      rw [mul_pow]
      linarith only [evenShell_card s]

theorem evenShell_normalized_row (ν : CriticalState) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℕ, 0 < s → ∀ z ∈ evenShell s,
      (∑ w ∈ evenShell s, spinCorrelation ν (w-z) / spinCorrelation ν w) ≤
        C * (evenShell s).card := by
  obtain ⟨C,hC,h⟩ := shell_normalized_row ν
  refine ⟨C*3375,by positivity,?_⟩
  intro s hs z hz
  refine (Finset.sum_le_sum_of_subset_of_nonneg (evenShell_subset s)
    (fun w _ _ => div_nonneg (spin_pos ν (w-z)).le (spin_pos ν w).le)).trans ?_
  rw [mul_assoc]
  exact (h s hs z (evenShell_subset s hz)).trans
    (mul_le_mul_of_nonneg_left (evenShell_compare hs) hC.le)

theorem evenShell_average (ν : CriticalState) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℕ, 0 < s →
      (∑ z ∈ evenShell s, ∑ w ∈ evenShell s, spinCorrelation ν (w-z) / spinCorrelation ν w) ≤
        C * ((evenShell s).card : ℝ)^2 := by
  obtain ⟨C,hC,h⟩ := evenShell_normalized_row ν
  refine ⟨C,hC,fun s hs => (Finset.sum_le_sum (h s hs)).trans_eq ?_⟩
  rw [Finset.sum_const,nsmul_eq_mul]
  ring

end UniqueCFT.Fusion
end
