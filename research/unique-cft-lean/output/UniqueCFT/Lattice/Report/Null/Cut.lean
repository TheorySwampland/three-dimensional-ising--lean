module

public import UniqueCFT.Lattice.Report.Null.Criterion
public import Mathlib.Analysis.Normed.Group.FunctionSeries
import NonzeroQFT.AtlasUpperCubeGeometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Polynomially weighted control of the discarded letters in a
rapidly localized reading. All estimates are pointwise in the table,
so conditioning on an arbitrarily rare exterior record costs nothing. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open QFTModel.Ising3D MeasureTheory Filter
open ConstructiveQFT.Model.Ising3D.ScalingLimit (mem_box_iff_latticeRadius_le)
open scoped Classical

variable {A : Type} {f : ℕ → (Site → A) → ℝ} {b : ℕ → ℝ}

def truncation (f : ℕ → (Site → A) → ℝ) (k : ℕ) (x : Site → A) : ℝ :=
  ∑ j ∈ Finset.range (k/40), f j x

theorem box_included {j k : ℕ} (hj : j ∈ Finset.range (k/40)) : box j ⊆ box k := by
  rw [Finset.mem_range] at hj
  exact fun _ hi => mem_box_iff_latticeRadius_le.mpr
    ((mem_box_iff_latticeRadius_le.mp hi).trans (by omega))

theorem truncation_reads (hf : ∀ j, Reads (box j) (f j)) (k : ℕ) :
    Reads (box k) (truncation f k) :=
  fun x y he => Finset.sum_congr rfl fun j hj =>
    hf j x y (fun i hi => he i (box_included hj hi))

theorem rapid_tail (hb : ∀ j x, |f j x| ≤ b j)
    (hs : ∀ p : ℕ, Summable (fun j : ℕ => (1+(j:ℝ))^p * b j))
    (N : ℕ) (k : ℕ) (x : Site → A) :
    (1+(k:ℝ))^N * |(∑' j, f j x) - truncation f k x| ≤
      41^N * ∑' j : ℕ, (1+(j:ℝ))^N * b j := by
  let m := k / 40
  let g := fun j : ℕ => (1+(j:ℝ))^N * b j
  have hp (j) : 0 ≤ b j := (abs_nonneg _).trans (hb j x)
  have ht : Summable (fun j => f j x) := by
    have h₀ : Summable b := by simpa using hs 0
    exact h₀.of_norm_bounded fun j => by rw [Real.norm_eq_abs]; exact hb j x
  have he : (∑' j, f j x) - truncation f k x = ∑' j, f (j+m) x :=
    sub_eq_of_eq_add' (ht.sum_add_tsum_nat_add m).symm
  have hg : Summable g := hs N
  have hm : Summable (fun j => g (j+m)) := (summable_nat_add_iff _).mpr hg
  have hn : Summable (fun j => f (j+m) x) := (summable_nat_add_iff _).mpr ht
  have hq : (∑' j, g (j+m)) ≤ ∑' j, g j := by
    rw [← hg.sum_add_tsum_nat_add m]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun j _ =>
      mul_nonneg (by positivity) (hp j))
  rw [he]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ (41:ℝ)^N))
  rw [←Real.norm_eq_abs,← Real.norm_of_nonneg (by positivity : 0 ≤ (1+(k:ℝ))^N),←norm_mul]
  refine (hn.hasSum.mul_left _).norm_le_of_bounded (hm.hasSum.mul_left _) fun j => ?_
  have hl : k ≤ (j+m+1)*40 := by unfold m; omega
  have hl' : (k:ℝ) ≤ ((j:ℝ)+m+1)*40 := by exact_mod_cast hl
  have hw : 1+(k:ℝ) ≤ 41*(1+((j+m:ℕ):ℝ)) := by
    rw [Nat.cast_add]
    linarith only [hl',Nat.cast_nonneg (α := ℝ) j,Nat.cast_nonneg (α := ℝ) m]
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (1+(k:ℝ))^N)]
  unfold g
  rw [←mul_assoc,←mul_pow]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) hw _) (hb _ _) (abs_nonneg _) (by positivity)

variable [Fintype A] [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A]
    [MeasurableSingletonClass A] {μ : Measure (Site → A)} [IsFiniteMeasure μ]
    [μ.IsOpenPosMeasure] {Q : Site → (Site → A) → Law A} {a : A}

theorem invisible_of_truncation (h : Lawful μ Q a)
    (hf : ∀ j, Reads (box j) (f j)) (hb : ∀ j x, |f j x| ≤ b j)
    (hs : ∀ p : ℕ, Summable (fun j : ℕ => (1+(j:ℝ))^p * b j))
    (hc : ∀ d : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, ∀ O : Finset Site, Disjoint O (box k) →
      ∀ x, (1+(k:ℝ))^d * |fixedMean μ O x (truncation f k)| ≤ C) :
    (fun x => ∑' j, f j x) ∈ invisible Q a := by
  let _ : Nonempty A := ⟨a⟩
  have h₀ : Summable b := by simpa using hs 0
  have hp (j) : 0 ≤ b j := (abs_nonneg _).trans (hb j (fun _ => a))
  have ht := continuous_tsum (fun j => (hf j).continuous) h₀
    (fun j x => by rw [Real.norm_eq_abs]; exact hb j x)
  refine (h.invisible_iff ht).mpr ?_
  intro d
  obtain ⟨C,hC,hc'⟩ := hc d
  let D := 41^d * ∑' j : ℕ, (1+(j:ℝ))^d * b j
  have hD : 0 ≤ D := mul_nonneg (by positivity)
    (tsum_nonneg fun j => mul_nonneg (by positivity) (hp j))
  refine ⟨D+C,add_nonneg hD hC,fun k O ho x => ?_⟩
  have hq : 0 < (1+(k:ℝ))^d := by positivity
  have hh : |fixedMean μ O x (fun y => (∑' j, f j y) - truncation f k y)| ≤ D/(1+(k:ℝ))^d :=
    fixedMean_bound (fun y _ => (le_div_iff₀' hq).mpr (rapid_tail hb hs d k y))
  rw [fixedMean,integral_sub (integrable_reading μ ht).integrableOn
      (integrable_reading μ (truncation_reads hf k).continuous).integrableOn,sub_div] at hh
  have hx : ∀ z w : ℝ, |z| ≤ |z-w| + |w| :=
    fun z w => by simpa only [sub_add_cancel] using abs_add_le (z-w) w
  refine (mul_le_mul_of_nonneg_left (hx _ (fixedMean μ O x (truncation f k))) hq.le).trans ?_
  rw [mul_add]
  exact add_le_add ((le_div_iff₀' hq).mp hh) (hc' k O ho x)

end UniqueCFT.Report.Null
end
