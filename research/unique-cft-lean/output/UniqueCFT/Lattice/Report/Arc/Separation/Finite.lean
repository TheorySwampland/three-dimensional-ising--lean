module

public import UniqueCFT.Lattice.Report.Arc.Separation.Rows
public import UniqueCFT.Lattice.Report.Arc.PosteriorRapid
import Mathlib.Tactic.Positivity

/-! Replacing the infinite posterior by a finite posterior on a
bounded reading, with constants uniform in the exterior table. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Separation

open QFTModel.Ising3D Null TensorProduct Radial Posterior
open scoped Classical TensorProduct

variable {ι : Type*} {s : Scale ι} {Y A : Type} [Fintype Y] [CommRing A] [Algebra ℝ A]
    [FiniteDimensional ℝ A] {B : Null.Base A} {n : ℕ} {w : Weight} {a : Y}
    {q : A ⊗[ℝ] Space Y} {T : Reading B n Y} {j m : ι → ℕ}

def delay (h : Solved w a q T) : ℕ := h.rapid.choose

theorem delay_pos (h : Solved w a q T) : 0 < delay h := h.rapid.choose_spec.1

def near (s : Scale ι) (j : ι → ℕ) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ i, s.gap i ≤ K*(1+(j i:ℝ))

theorem near.mono (h : near s j) (he : ∀ i, j i ≤ m i) : near s m := by
  obtain ⟨K,hK,h⟩ := h
  exact ⟨K,hK,fun i => (h i).trans (mul_le_mul_of_nonneg_left
    (add_le_add_right (Nat.cast_le.mpr (he i)) _) hK)⟩

theorem near.pull {κ : Type*} (h : near s j) (u : κ → ι) :
    near (s.pull u) (fun k => j (u k)) := by
  obtain ⟨K,hK,h⟩ := h
  exact ⟨K,hK,fun k => h (u k)⟩

def discrepancy (w : Weight) (a : Y) (q : A ⊗[ℝ] Space Y) (T : Reading B n Y)
    (j : ℕ) (x e : Site → Y) (f : A ⊗[ℝ] ↥(localized Y)) :=
  expect w a q T j x e (fun y => eval y f) - eval x (reverse w a q T f)

theorem discrepancy_smul (j : ℕ) (x e : Site → Y) (f : A ⊗[ℝ] ↥(localized Y)) (b : A) :
    discrepancy w a q T j x e (b • f) = b * discrepancy w a q T j x e f := by
  simp only [discrepancy,map_smul,smul_eq_mul,expect_mul,mul_sub]

theorem discrepancy_add (j : ℕ) (x e : Site → Y)
    (f g : A ⊗[ℝ] ↥(localized Y)) :
    discrepancy w a q T j x e (f+g) =
      discrepancy w a q T j x e f + discrepancy w a q T j x e g := by
  simp only [discrepancy,map_add,expect_add,add_sub_add_comm]

theorem real_error (h : Solved w a q T)
    (hj : ∀ i, delay h * (m i + 1) ≤ j i) (hs : near s j)
    (x e : ι → Site → Y) {f : ι → ↥(localized Y)}
    (hf : ∀ i, Reads (box (m i)) (f i).val) (hb : ∀ i y, |(f i).val y| ≤ 1) :
    s.Value (fun i => discrepancy w a q T (j i) (x i) (e i) (1 ⊗ₜ[ℝ] f i)) := by
  intro l
  obtain ⟨K,hK,hk⟩ := hs
  refine ⟨0,fun N => ?_⟩
  obtain ⟨C,hC,hc⟩ := h.rapid.choose_spec.2 l N
  refine ⟨K^N*C,by positivity,fun i => ?_⟩
  have hh := hc (j i) (m i) (hj i) (x i) (e i) (f i) (hf i) (hb i)
  simp only [discrepancy,eval_tmul,← Algebra.algebraMap_eq_smul_one,pow_zero,mul_one]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (s.gap_pos i).le (hk i) N)
    (abs_nonneg _)).trans ?_
  rw [mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left hh (pow_nonneg hK _)

theorem row_error (h : Solved w a q T)
    (hj : ∀ i, delay h * (m i + 1) ≤ j i) (hs : near s j)
    (x e : ι → Site → Y) {f : ι → ↥(localized Y)}
    (hf : ∀ i, Reads (box (m i)) (f i).val)
    (hb : s.coarse.Bound (fun i => gauge 0 (f i))) (c : A) :
    s.Value (fun i => discrepancy w a q T (j i) (x i) (e i) (c ⊗ₜ[ℝ] f i)) := by
  let d := fun i => gauge 0 (f i) + 1
  have hd (i) : 0 < d i := add_pos_of_nonneg_of_pos (apply_nonneg _ _) zero_lt_one
  let g := fun i => (d i)⁻¹ • f i
  have hg (i) : Reads (box (m i)) (g i).val := fun y z he =>
    congrArg ((d i)⁻¹ * ·) (hf i y z he)
  have hh (i y) : |(g i).val y| ≤ 1 := by
    change |(d i)⁻¹ * (f i).val y| ≤ 1
    rw [abs_mul,abs_of_pos (inv_pos.mpr (hd i)),inv_mul_le_iff₀ (hd i),mul_one]
    exact (gauge_point 0 (f i) y).trans (le_add_of_nonneg_right zero_le_one)
  have hl : s.coarse.Value (fun i => d i • c) :=
    (show s.coarse.Value (fun _ => c) from fun l => s.constant (l c)).smul
      (hb.add (s.constant 1))
  refine ((real_error h hj hs x e hg hh).left hl).congr fun i => ?_
  rw [← discrepancy_smul,smul_tmul',smul_eq_mul,mul_one,smul_tmul]
  simp only [g,smul_inv_smul₀ (hd i).ne']

def ReadsBox (k : ℕ) (F : A ⊗[ℝ] ↥(localized Y)) : Prop :=
  ∀ x y, (∀ z ∈ box k, x z = y z) → eval x F = eval y F

theorem finite_error (h : Solved w a q T)
    (hj : ∀ i, delay h * (m i + 1) ≤ j i) (hs : near s j)
    (x e : ι → Site → Y) {F : ι → A ⊗[ℝ] ↥(localized Y)}
    (hf : ∀ i, ReadsBox (m i) (F i)) (hb : s.coarse.Rows F) :
    s.Value (fun i => discrepancy w a q T (j i) (x i) (e i) (F i)) := by
  let b := Module.finBasis ℝ A
  let U := fun k i => b k ⊗ₜ[ℝ] coefficient (b.coord k) (F i)
  have hu (k) : s.Value (fun i => discrepancy w a q T (j i) (x i) (e i) (U k i)) := by
    apply row_error h hj hs x e _ (hb _ _)
    intro i y z he
    rw [←eval_coefficient,←eval_coefficient,hf i y z he]
  have ht (t : Finset _) :
      s.Value (fun i => discrepancy w a q T (j i) (x i) (e i) (∑ k ∈ t, U k i)) := by
    induction t using Finset.induction with
    | empty => intro l; simp only [Finset.sum_empty,discrepancy,map_zero,expect,mul_zero,
                 Finset.sum_const_zero,sub_zero]; exact s.zero
    | @insert k t hk ih =>
      simp only [Finset.sum_insert hk,discrepancy_add]
      exact (hu k).add ih
  simpa only [U,reassemble] using ht Finset.univ

end UniqueCFT.Report.Arc.Separation
end
