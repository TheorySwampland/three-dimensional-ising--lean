module

public import IsingI.Shell.Budget
public import IsingI.Shell.Density
public import IsingI.WireBound.Field
import NonGaussianQFT.Grid.Limit
import NonGaussianQFT.Mirror.MMS

/-! Turn a positive fraction of a shell into a normalized probe. Near
each vertex the row is paid for by susceptibility, and outside the
near cube every correlation is bounded by the shell density. -/

@[expose] public section
noncomputable section
namespace IsingI.Shell

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid BoxHit

/-- The uniform field on a finite set of sites with high magnetization
has unit mass in amplitude units. -/
theorem probe_of_high {V : Type*} [Fintype V] {J : V → V → ℝ}
    {H : V → ℝ} {B : Set V} {q A ε : ℝ} (hq : 0 < q)
    (S : Finset V) (hS : 0 < S.card) (hB : ∀ i ∈ S, i ∉ B)
    (hhigh : ∀ i ∈ S, ε * q ≤ DSS.mean J H i)
    (hrow : ∀ i, (∑ j ∈ S, DSS.correlation J 0 i j) ≤ A * S.card * q^2) :
    ∃ f : V → ℝ, Probe J H B A ε q f := by
  classical
  let c : ℝ := ((S.card : ℝ) * q)⁻¹
  let f (i : V) := if i ∈ S then c else 0
  have hcard : 0 < (S.card : ℝ) := Nat.cast_pos.mpr hS
  have hc : 0 ≤ c := by unfold c; positivity
  have he (w : V → ℝ) : (∑ i, f i * w i) = c * ∑ i ∈ S, w i := by
    simp only [f, ite_mul, zero_mul, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.univ_inter, Finset.mul_sum]
  refine ⟨f, fun i => ite_nonneg hc le_rfl, ?_, ?_, ?_, ?_⟩
  · intro i hi
    exact ite_eq_right fun h => hB i h hi
  · have hm := he (fun _ => 1)
    simp only [mul_one, Finset.sum_const, nsmul_eq_mul] at hm
    rw [hm]
    unfold c
    field_simp
    exact le_rfl
  · intro i
    rw [row, he]
    refine (mul_le_mul_of_nonneg_left (hrow i) hc).trans_eq ?_
    unfold c
    field_simp
  · rw [he]
    calc
      _ = c * ∑ _i ∈ S, ε * q := by
        rw [Finset.sum_const, nsmul_eq_mul]
        unfold c
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum hhigh) hc

/-- The numerical constant comes from testing sites in a set of size
at least (R/16)³, with R the outer shell radius. -/
def rowCost : ℝ := 16^3 + 27

theorem rowCost_pos : 0 < rowCost := by unfold rowCost; norm_num

variable {T : Finset Site} {s r : ℕ}

/-- The size assumption alone suffices, independently of the shape
of the test region or of the ambient free domain. -/
theorem row_bound (ν : CriticalState) (hs : 0 < s) (S : Finset ↥T)
    (hS : s^3 ≤ S.card) (i : ↥T) :
    (∑ j ∈ S, DSS.correlation (Harnack.coupling (graph T)) 0 i j) ≤
      rowCost * S.card * Real.sqrt (density ν (16*s)) ^ 2 := by
  let R := 16*s
  have hR : 0 < R := Nat.mul_pos (by decide) hs
  have hR' : 0 < (R : ℝ) := Nat.cast_pos.mpr hR
  have hq := density_pos ν hR
  let z (j : ↥T) := j.val - i.val
  have hz : Function.Injective z := fun _ _ h => Subtype.ext (sub_left_inj.mp h)
  have hnear : (∑ j ∈ S, if z j ∈ box R then spinCorrelation ν (z j) else 0) ≤
      boxSusceptibility ν R := by
    rw [← Finset.sum_filter]
    refine Finset.sum_le_sum_of_injOn (g := spinCorrelation ν) (t := box R)
      z hz.injOn ?_ (fun _ _ => le_rfl) (fun _ _ _ => ν.spinCorrelation_nonneg _)
    intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    exact (Finset.mem_filter.mp hj).2
  have hpoint (j : ↥T) :
      DSS.correlation (Harnack.coupling (graph T)) 0 i j ≤
        (if z j ∈ box R then spinCorrelation ν (z j) else 0) + 27 * density ν R := by
    rw [Harnack.grid_correlation]
    refine (G_le_spinCorrelation ν T _ _).trans ?_
    by_cases hj : z j ∈ box R
    · rw [ite_eq_left hj]
      exact le_add_of_nonneg_right (by positivity)
    · rw [ite_eq_right hj, zero_add]
      have hdist : R ≤ latticeRadius (z j) :=
        (lt_of_not_ge (mt mem_box_iff_latticeRadius_le.mpr hj)).le
      refine (ν.selectionMMS.upper _).trans ((ν.selectionMMS.antitone hdist).trans ?_)
      rw [density, ← mul_div_assoc, le_div_iff₀ (by positivity), mul_comm]
      exact ν.selectionMMS.axial_cube_le R hR
  have hcard : (R : ℝ)^3 ≤ 16^3 * (S.card : ℝ) := by
    unfold R
    rw [Nat.cast_mul, Nat.cast_ofNat, mul_pow]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hS) (by norm_num)
  have hχ : boxSusceptibility ν R ≤ 16^3 * (S.card : ℝ) * density ν R := by
    calc
      _ = (R : ℝ)^3 * density ν R := by rw [density]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hcard hq.le
  rw [Real.sq_sqrt hq.le]
  refine (Finset.sum_le_sum fun j _ => hpoint j).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  refine (add_le_add_left (hnear.trans hχ) _).trans_eq ?_
  unfold rowCost R
  ring

/-- A set of s³ high sites outside the separator pays for one failed
test at distance 16s. -/
theorem probe_of_sites (ν : CriticalState) {o : Site} {ε : ℝ}
    {H : ↥T → ℝ} (hs : 0 < s) (S : Finset ↥T) (hS : s^3 ≤ S.card)
    (hhigh : ∀ i ∈ S, 3*r < latticeRadius (i.val - o) ∧
      ε * Real.sqrt (density ν (16*s)) ≤ DSS.mean (Harnack.coupling (graph T)) H i) :
    ∃ f : ↥T → ℝ, Probe (Harnack.coupling (graph T)) H
      {i : ↥T | latticeRadius (i.val - o) ≤ 3*r} rowCost ε
        (Real.sqrt (density ν (16*s))) f :=
  probe_of_high (Real.sqrt_pos.mpr (density_pos ν (by positivity))) S
    ((pow_pos hs 3).trans_le hS) (fun i hi => (hhigh i hi).1.not_ge)
    (fun i hi => (hhigh i hi).2) (row_bound ν hs S hS)

end IsingI.Shell
end
