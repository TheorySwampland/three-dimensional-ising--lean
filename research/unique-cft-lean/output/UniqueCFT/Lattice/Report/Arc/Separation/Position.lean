module

public import UniqueCFT.Lattice.Report.Arc.Separation.Spatial
public import UniqueCFT.Lattice.Report.Arc.Separation.Trim
public import UniqueCFT.Lattice.Report.Arc.Separation.Mass
public import UniqueCFT.Lattice.Report.Arc.Separation.Tower
import Mathlib.Tactic.Positivity

/-! Controlling the location of a marked letter and its translates.
A bounded range of small separations can always be charged to the
diameter bound without changing its exponent. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Separation

open QFTModel.Ising3D Null Radial Posterior
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius mem_box_iff_latticeRadius_le)
open IsingI.Harnack (radius_triangle)
open scoped Classical TensorProduct

variable {ι : Type*} {s : Scale ι} {Y A : Type} [CommRing A] [Algebra ℝ A]
    {f g : ι → ℝ} {k : ι → ℕ} {v : ι → Site} {F : ι → A ⊗[ℝ] ↥(localized Y)}

theorem Scale.Bound.small {C : ℝ} (h : s.coarse.Bound f)
    (hc : 0 ≤ C) (he : ∀ i, f i ≠ 0 → s.gap i ≤ C) : s.Bound f := by
  obtain ⟨Q,D,hD,hd⟩ := Scale.coarse_iff.mp h
  refine ⟨Q,fun N => ⟨C^N*D,by positivity,fun i => ?_⟩⟩
  by_cases hi : f i = 0
  · rw [hi,abs_zero,mul_zero]
    exact mul_nonneg (by positivity) (pow_nonneg (s.extent_pos i).le _)
  rw [mul_assoc]
  exact mul_le_mul (pow_le_pow_left₀ (s.gap_pos i).le (he i hi) N) (hd i)
    (abs_nonneg _) (pow_nonneg hc N)

theorem Scale.Rows.small {C : ℝ} (h : s.coarse.Rows F) (hc : 0 ≤ C)
    (he : ∀ i, F i ≠ 0 → s.gap i ≤ C) : s.Rows F := by
  intro l p
  exact (h l p).small hc fun i hi => he i fun hu => hi (by rw [hu,map_zero,map_zero])

def Short (s : Scale ι) (k : ι → ℕ) : Prop := s.coarse.Bound (fun i => (k i:ℝ))

theorem Short.const (s : Scale ι) (c : ℕ) : Short s (fun _ => c) := s.constant _

theorem Short.add {m : ι → ℕ} (h : Short s k) (hm : Short s m) :
    Short s (fun i => k i + m i) := by
  simp only [Short,Nat.cast_add]
  exact Scale.Bound.add h hm

theorem Short.mul (h : Short s k) (c : ℕ) : Short s (fun i => c*k i) := by
  simp only [Short,Nat.cast_mul]
  exact Scale.Bound.const_mul h _

theorem Short.succ (h : Short s k) : s.coarse.Bound (fun i => 1+(k i:ℝ)) :=
  (s.constant 1).add h

theorem Short.mono {m : ι → ℕ} (h : Short s k) (hm : ∀ i, m i ≤ k i) : Short s m :=
  Scale.Bound.le h fun i => by rw [Nat.abs_cast]; exact Nat.cast_le.mpr (hm i)

theorem Short.pull {κ : Type*} (h : Short s k) (u : κ → ι) : Short (s.pull u) (fun i => k (u i)) :=
  Scale.Bound.pull h u

theorem Scale.Rows.translate (h : s.Rows F) (hv : Short s (fun i => latticeRadius (v i))) :
    s.Rows (fun i => shiftA A Y (v i) (F i)) :=
  h.shift v (fun p => hv.succ.pow p)

theorem Short.scale (h : Short s (fun i => latticeRadius (v i))) (n : ℕ) :
    Short s (fun i => latticeRadius (n • v i)) := by
  simpa only [Seam.radius_mul] using h.mul n

theorem ReadsBox.translate {k m : ℕ} {f : A ⊗[ℝ] ↥(localized Y)} (h : ReadsBox k f)
    (z : Site) (hz : latticeRadius z + k ≤ m) : ReadsBox m (shiftA A Y z f) := by
  intro x y hxy
  rw [shiftA_eval,shiftA_eval]
  exact h _ _ fun i hi => hxy _ (Resampling.place z hz ⟨i,hi⟩).property

theorem ReadsBox.outside {k m : ℕ} {f : A ⊗[ℝ] ↥(localized Y)} (h : ReadsBox k f)
    (z u : Site) (hz : m + k < latticeRadius (z-u)) :
    Outside u m (shiftA A Y z f) := by
  intro x y hxy
  rw [shiftA_eval,shiftA_eval]
  apply h
  intro i hi
  apply hxy
  intro hh
  have he := mem_box_iff_latticeRadius_le.mp hh
  have ht := radius_triangle z (z+i) u
  rw [show z - (z+i) = 0-i by abel,
    IsingI.Harnack.radius_symm 0 i,sub_zero,
    show z+i-u = -u+(z+i) by abel] at ht
  have := mem_box_iff_latticeRadius_le.mp hi
  omega

end UniqueCFT.Report.Arc.Separation
end
