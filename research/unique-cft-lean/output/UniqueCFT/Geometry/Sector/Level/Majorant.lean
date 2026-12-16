module

public import UniqueCFT.Geometry.Sector.Level.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.Linarith

/-! Uniform Lipschitz majorants on the entire angular line. The
bound on the height makes their influence radius finite at every
positive slope. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Sector.Level

open Filter Set
open scoped Topology

variable {H : (ℝ → ℝ) → ℝ} {a b c d z : ℝ} {F G : ℝ → ℝ} {A B : Set ℝ}

def majorant (F : ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ := ⨆ y, F y - n * dist x y

variable {n : ℕ} {x y δ : ℝ}

theorem majorant_le (h : ∀ y, F y - n * dist x y ≤ b) : majorant F n x ≤ b :=
  ciSup_le h

namespace Band

variable (hf : Band c d F)
include hf

theorem term_le (n : ℕ) (x y : ℝ) : F y - n * dist x y ≤ majorant F n x := by
  refine le_ciSup (f := fun z => F z - n * dist x z) ?_ y
  refine ⟨d,?_⟩
  rintro _ ⟨z,rfl⟩
  exact (sub_le_self _ (by positivity)).trans (hf.bounds z).2

theorem below_majorant (n : ℕ) (x : ℝ) : F x ≤ majorant F n x := by
  simpa only [dist_self,mul_zero,sub_zero] using hf.term_le n x x

theorem majorant_mono : Antitone (majorant F) := by
  intro n m h x
  exact majorant_le fun y =>
    (sub_le_sub_left (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) dist_nonneg) _).trans
      (hf.term_le _ _ _)

private theorem compare (n : ℕ) (x z : ℝ) :
    majorant F n x ≤ majorant F n z + n * dist x z := by
  apply majorant_le
  intro y
  have h := mul_le_mul_of_nonneg_left (dist_triangle z x y) (Nat.cast_nonneg n (α := ℝ))
  rw [dist_comm z x] at h
  linarith only [h,hf.term_le n z y]

theorem majorant_lipschitz (n : ℕ) : LipschitzWith (n : NNReal) (majorant F n) := by
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro x y
  have h := hf.compare n y x
  rw [dist_comm y x] at h
  rw [Real.dist_eq,abs_le]
  simp only [NNReal.coe_natCast]
  constructor <;> linarith only [h,hf.compare n x y]

theorem majorant_continuous (n : ℕ) : Continuous (majorant F n) :=
  (hf.majorant_lipschitz n).continuous

theorem majorant_band (n : ℕ) : Band c d (majorant F n) :=
  ⟨(hf.majorant_continuous n).upperSemicontinuous,fun x =>
    ⟨(hf.bounds x).1.trans (hf.below_majorant n x), majorant_le fun y =>
      (sub_le_self _ (by positivity)).trans (hf.bounds y).2⟩⟩

theorem majorant_local (_hδ : 0 < δ) (hn : d - c ≤ n * δ)
    (hb : c ≤ b) (hF : ∀ y, dist x y < δ → F y ≤ b) : majorant F n x ≤ b := by
  apply majorant_le
  intro y
  rcases lt_or_ge (dist x y) δ with h | h
  · exact (sub_le_self _ (by positivity)).trans (hF _ h)
  have ht := hn.trans (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))
  linarith only [ht,hb,(hf.bounds y).2]

theorem majorant_const (hδ : 0 < δ) (hn : d - c ≤ n * δ)
    (hF : ∀ y, dist x y < δ → F y = c) : majorant F n x = c :=
  (hf.majorant_local hδ hn le_rfl (fun y hy => (hF y hy).le)).antisymm
    ((hf.majorant_band n).bounds x).1

theorem majorant_limit (x : ℝ) :
    Tendsto (fun n => majorant F n x) atTop (𝓝 (F x)) := by
  refine tendsto_order.mpr ⟨fun _ h => Eventually.of_forall fun n =>
    h.trans_le (hf.below_majorant n x),?_⟩
  intro b hb
  obtain ⟨r,hx,hr⟩ := exists_between hb
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp (hf.regular x r hx)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ((d-c)/δ))]
    with n hn
  refine lt_of_le_of_lt (hf.majorant_local hδ ((div_le_iff₀ hδ).mp hn)
    ((hf.bounds x).1.trans hx.le) ?_) hr
  intro y hy
  exact (show F y < r from hd (Metric.mem_ball.mpr ((dist_comm _ _).trans_lt hy))).le

end Band

end UniqueCFT.Geometry.Sector.Level
end
