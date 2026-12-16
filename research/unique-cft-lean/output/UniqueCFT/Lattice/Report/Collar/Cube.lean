module

public import UniqueCFT.Lattice.Report.Collar.Stage
import IsingI.Harnack.Cut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Joint control of the six faces, for the known interior or for any
known exterior containing a four-clearance neighborhood. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Collar

open MeasureTheory Entropy Mixing
open Entropy.Transfer (pair triple)
open ConstructiveQFT.Model.Ising3D.ScalingLimit

open IsingI.Harnack (radius_triangle)

/-- The full collar added to a cube of radius r. -/
def layer (r h : ℕ) : Finset Site := box (r+h) \ box r

@[simp] theorem loss_empty (ν : ProbabilityMeasure SpinConfiguration) (A B : Finset Site) :
    loss ν ∅ A B = 0 := by
  rw [loss_comm, loss, Finset.union_empty, variationOf_self]

private lemma six {M : ℝ} {N : ℕ} (hm : 0 ≤ M) (f : ℕ → ℝ) (hz : f 0 = 0)
    (hp : 0 ≤ f 6)
    (hh : ∀ i < 6, ∃ u, f (i+1) ≤ f i + u ∧ (N : ℝ) * u ^ 2 ≤ M) :
    N * f 6 ^ 2 ≤ (36 : ℝ) * M := by
  have hstep (i : ℕ) (hi : i ≤ 6) : Real.sqrt N * f i ≤ (i : ℝ) * Real.sqrt M := by
    induction i with
    | zero => simp [hz]
    | succ i ih =>
      obtain ⟨u, hu, hub⟩ := hh i hi
      have hru : Real.sqrt N * u ≤ Real.sqrt M := by
        refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N), Real.sq_sqrt hm]
        exact hub
      refine (mul_le_mul_of_nonneg_left hu (Real.sqrt_nonneg N)).trans ?_
      rw [mul_add, Nat.cast_succ, add_mul, one_mul]
      exact add_le_add (ih (by omega)) hru
  have hz' := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) hp) (hstep 6 le_rfl) 2
  rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg N), Real.sq_sqrt hm] at hz'
  norm_num at hz'
  exact hz'

private lemma frame {k R r h : ℕ} {W : Finset Site} (hsize : r+h ≤ k * R)
    (hw : box (r+h+4*R) ⊆ W) {i : ℕ} :
    BoundedAt (stage r h (i+1) \ stage r h i) 0 k R ∧
      (∀ y ∈ stage r h (i+1), ∀ z, latticeRadius (z - y) ≤ 4 * R → z ∈ W) := by
  constructor
  · intro x hx
    rw [sub_zero]
    exact (mem_box_iff_latticeRadius_le.mp
      ((stage_between r h (i+1)).2 (Finset.mem_sdiff.mp hx).1)).trans hsize
  · intro y hy z hz
    have hs := mem_box_iff_latticeRadius_le.mp ((stage_between r h (i+1)).2 hy)
    have ht := radius_triangle z y 0
    simp only [sub_zero] at ht
    exact hw (mem_box_iff_latticeRadius_le.mpr (by omega))

private lemma stage_apart {r h i R : ℕ} {B : Finset Site}
    (hp : Apart (layer r h) B R) :
    Apart (stage r h (i+1) \ stage r h i) B R :=
  fun s hs => hp s (face_layer_subset hs)

/-- Both one-sided estimates for a shell. The integer N may be as
large as the clearance divided by the thickness. -/
theorem exists_cube_squared (ν : CriticalState) (k : ℕ) :
    ∃ (b : ℕ) (K : ℝ), 1 ≤ b ∧ 0 ≤ K ∧
      ∀ (R r h N : ℕ), b ≤ R → 5 * R ≤ 2 * r → h ≤ R → r+h ≤ k * R → h*N ≤ R →
      ∀ B : Finset Site, Apart (layer r h) B (4 * R) →
      N * loss ν.val (layer r h) (box r) B ^ 2 ≤ K ∧
      ∀ W : Finset Site, box (r+h+4*R) ⊆ W →
        N * loss ν.val (layer r h) (W \ box (r+h)) B ^ 2 ≤ K := by
  obtain ⟨b, M, hb, hm, hf⟩ := exists_advance_bound ν k
  refine ⟨b, 36 * M, hb, by positivity, ?_⟩
  intro R r h N hr hw hs hsize hn B hp
  constructor
  · let f := fun i => loss ν.val (stage r h i \ box r) (box r) B
    have hz : f 0 = 0 := by simp [f, stage_zero]
    change N * loss ν.val (box (r+h) \ box r) (box r) B ^ 2 ≤ _
    rw [← stage_six]
    refine six hm f hz (loss_nonneg _ _ _ _) ?_
    intro i hi
    obtain ⟨d, hd, ht⟩ := stage_face hs hw hi
    refine ⟨loss ν.val (stage r h (i+1) \ stage r h i) (stage r h i) B,
      loss_inside ν.val B (stage_between r h i).1 ht.sub, ?_⟩
    exact hf 0 R hr _ _ _ d N ht.inside
      (frame hsize (Finset.Subset.refl _)).1 (stage_apart hp)
      ((Nat.mul_le_mul_right N hd).trans hn)
  · intro W hW
    let f := fun i => loss ν.val (stage r h i \ box r) (W \ stage r h i) B
    have hz : f 0 = 0 := by simp [f, stage_zero]
    change N * loss ν.val (box (r+h) \ box r) (W \ box (r+h)) B ^ 2 ≤ _
    rw [← stage_six]
    refine six hm f hz (loss_nonneg _ _ _ _) ?_
    intro i hi
    obtain ⟨d, hd, ht⟩ := stage_face hs hw hi
    obtain ⟨hbd, hpad⟩ := frame (i := i) hsize hW
    have hsub : stage r h (i+1) ⊆ W := by
      intro y hy
      refine hpad y hy y ?_
      rw [sub_self, latticeRadius_eq_zero.mpr rfl]
      exact Nat.zero_le _
    refine ⟨loss ν.val (stage r h (i+1) \ stage r h i) (W \ stage r h (i+1)) B,
      loss_outside ν.val B (stage_between r h i).1 ht.sub hsub, ?_⟩
    exact hf 0 R hr _ _ _ (-d) N (ht.outside (hd.trans hs) hpad) hbd (stage_apart hp)
      ((Nat.mul_le_mul_right N ((neg_radius _).trans_le hd)).trans hn)

end UniqueCFT.Report.Collar
end
