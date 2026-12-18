module

public import StressTensor.Affine.Exchange.Summation

/-! Relative row and radius gains for actual increments of the same
microscopic table. The split occurs at one quarter of the support radius. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Exchange

open MeasureTheory QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Mixing (SpinLocal)
open UniqueCFT.Report.Response (size size_nonneg)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius mem_box_iff_latticeRadius_le)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid (translate translate_zero)

variable {ν : CriticalState} {D D' : Finset Site} {F G : Reading}
    {s t : ℕ} {A : Tensor} {B : ℝ}

theorem size_sub_le (ν : CriticalState) (hf : SpinLocal D F) (hg : SpinLocal D' G) :
    size ν (F-G) ≤ size ν F + size ν G := by
  have hi := hf.integrable ν.val
  have hj := hg.integrable ν.val
  unfold size
  rw [← integral_add hi.abs hj.abs]
  exact integral_mono (hi.sub hj).abs (hi.abs.add hj.abs) (fun σ => abs_sub _ _)

def slice (ν : CriticalState) (m : Mode) (s t : ℕ) (A : Tensor) (n : ℕ) (i : Site) : Reading :=
  if n = 0 then 0 else entry ν m (box (n*t)) s t A (m.step t • i)

theorem slice_local (ν : CriticalState) (m : Mode) (s t : ℕ) (A : Tensor) (n : ℕ) (i : Site) :
    SpinLocal (box (n*t)) (slice ν m s t A n i) := by
  rw [slice]
  split
  · exact fun _ _ _ => rfl
  exact mixed_local _ _ _ _ _ _ _ _

theorem Decay.slice_spatial (h : Decay ν A s t B) (m : Mode) (n : ℕ) (i : Site) :
    (1 + distance m t i)^12 * size ν (slice ν m s t A n i) ≤ B := by
  rw [slice]
  split
  · simpa only [size, Pi.zero_apply, abs_zero, integral_zero, mul_zero] using h.nonneg
  exact h.spatial m n (by omega) i

theorem Decay.slice_shrink (h : Decay ν A s t B) (m : Mode) {n : ℕ} (hn : 4 ≤ n)
    (i : Site) (hi : 4*latticeRadius (m.step t • i) ≤ n*t) :
    (n:ℝ)^12 * size ν (increment (slice ν m s t A) n i) ≤ B := by
  have hz : latticeRadius (0:Site) = 0 := by
    simpa only [zero_smul, zero_mul] using UniqueCFT.Report.Seam.radius_mul 0 (0:Site)
  have ht : box (n*t) ⊆ translate 0 (box ((n+1)*t)) := by
    rw [translate_zero]
    exact fun _ e => mem_box_iff_latticeRadius_le.mpr
      ((mem_box_iff_latticeRadius_le.mp e).trans (Nat.mul_le_mul_right t (Nat.le_succ n)))
  have he := h.shrink m n hn i hi 0 _ (by rw [hz]; omega) ht
  rw [translate_zero] at he
  simp only [increment, slice, ite_eq_right (by omega : n+1 ≠ 0),
    ite_eq_right (by omega : n ≠ 0)]
  exact he

/-- A spatial twelfth power or a radial twelfth power pays for the
same product. No regularity of the sequence of priority orders is used. -/
private theorem split_weight {d n a : ℝ} (hd : 0 ≤ d) (hn : 0 ≤ n) (ha : 0 ≤ a)
    (hb : 0 ≤ B) (hs : (1+d)^12 * a ≤ 2*B)
    (hr : 4*(1+d) ≤ n → n^12 * a ≤ B) :
    (n+1)^5 * (1+d)^7 * a ≤ 6250 * B := by
  rcases le_total n (4*(1+d)) with h|h
  · have hl : n+1 ≤ 5*(1+d) := by linarith
    calc
      _ ≤ (5*(1+d))^5 * (1+d)^7 * a := by gcongr
      _ = 3125 * ((1+d)^12 * a) := by ring
      _ ≤ 3125 * (2*B) := by gcongr
      _ = _ := by ring
  have hl : n+1 ≤ 2*n := by linarith
  have hu : 1+d ≤ n := by linarith
  calc
    _ ≤ (2*n)^5 * n^7 * a := by gcongr
    _ = 32 * (n^12 * a) := by ring
    _ ≤ 32 * B := mul_le_mul_of_nonneg_left (hr h) (by norm_num)
    _ ≤ _ := by gcongr; norm_num

structure WeightedRows (ν : CriticalState) (m : Mode) (t : ℕ) (B : ℝ)
    (F : ℕ → Site → Reading) : Prop where
  nonneg : 0 ≤ B
  zero : ∀ i, F 0 i = 0
  support : ∀ n i, SpinLocal (box (n*t)) (F n i)
  spatial : ∀ n i, (1 + distance m t i)^12 * size ν (F n i) ≤ B
  shrink : ∀ n, 4 ≤ n → ∀ i, 4*latticeRadius (m.step t • i) ≤ n*t →
    (n:ℝ)^12 * size ν (increment F n i) ≤ B

theorem Decay.weighted (h : Decay ν A s t B) (m : Mode) :
    WeightedRows ν m t B (slice ν m s t A) :=
  ⟨h.nonneg,fun _ => by simp only [slice, ite_true],slice_local ν m s t A,
    h.slice_spatial m,fun _ hn => h.slice_shrink m hn⟩

theorem WeightedRows.increment_bound {m : Mode} {F : ℕ → Site → Reading}
    (h : WeightedRows ν m t B F) (ht : 0 < t) (n : ℕ) (i : Site) :
    ((n+1:ℕ):ℝ)^5 * (1 + distance m t i)^7 * size ν (increment F n i) ≤
      6250 * B := by
  have hd := distance_nonneg m t i
  rw [Nat.cast_succ]
  refine split_weight hd (Nat.cast_nonneg _) (size_nonneg _ _) h.nonneg ?_ (fun hn => ?_)
  · apply (mul_le_mul_of_nonneg_left (size_sub_le ν
      (h.support (n+1) i) (h.support n i))
      (by positivity : 0 ≤ (1 + distance m t i)^12)).trans
    rw [mul_add, two_mul]
    exact add_le_add (h.spatial _ i) (h.spatial _ i)
  have hn' : 4 ≤ n := by exact_mod_cast (by linarith : (4:ℝ) ≤ n)
  apply h.shrink n hn' i
  have he : 4 * distance m t i ≤ (n:ℝ) := by linarith
  rw [distance_eq _ ht, ← mul_div_assoc] at he
  exact_mod_cast (div_le_iff₀ (by positivity : 0 < (t:ℝ))).mp he

end StressTensor.Affine.Exchange
end
