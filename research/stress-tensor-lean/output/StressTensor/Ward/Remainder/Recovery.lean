module

public import StressTensor.Ward.Remainder.Basic
public import StressTensor.Ward.Remainder.Dyadic
public import StressTensor.Ward.Quadratic.Parity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Recover the magnetic product outside the first remote shell.
Only the difference of two successive cutoffs uses a small-window
estimate. The final distant product needs a uniform mass bound. -/

@[expose] public section
noncomputable section
namespace StressTensor.Ward.Remainder

open MeasureTheory QFTModel.Ising3D
open UniqueCFT.Mixing (SpinLocal)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open Affine.Exchange (pairing)

variable {ν : CriticalState} {D : Finset Site} {s n k m : ℕ} {a B C e : ℝ}
    {o : Site} {v : Fin m → Site → ℝ} {F : SpinConfiguration → ℝ}

def Remote (ν : CriticalState) (o : Site) (n : ℕ) (F : SpinConfiguration → ℝ)
    (e B : ℝ) : Prop :=
  ∀ k : ℕ, n ≤ k → ∀ (T : Finset Site), (∀ x ∈ T, k ≤ latticeRadius (x-o)) →
    ∀ G, SpinLocal T G → |pairing ν F G| ≤ B * ((n:ℝ)/k)^e * UniqueCFT.Report.Response.size ν G

def region (D : Finset Site) (o : Site) (k : ℕ) :=
  D.filter fun x => k ≤ latticeRadius (x-o)

theorem magnetic_local (D : Finset Site) (o : Site) (v : Fin m → Site → ℝ) (h : k ≤ n) :
    SpinLocal (region D o k) (magnetic D (outside o n v)) := by
  intro σ τ he
  apply Finset.prod_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro x hx
  by_cases hy : n ≤ latticeRadius (x-o)
  · rw [spinValue,spinValue,he x (Finset.mem_filter.mpr ⟨hx,h.trans hy⟩)]
  simp [outside,farWeight,hy]

theorem magnetic_step (D : Finset Site) (o : Site) (v : Fin m → Site → ℝ) (k : ℕ) :
    SpinLocal (region D o k)
      (fun σ => magnetic D (outside o k v) σ - magnetic D (outside o (2*k) v) σ) :=
  fun σ τ h => congrArg₂ (· - ·) (magnetic_local D o v le_rfl σ τ h)
    (magnetic_local D o v (by omega : k ≤ 2*k) σ τ h)

theorem pairing_step (ν : CriticalState) (D : Finset Site) (o : Site)
    (v : Fin m → Site → ℝ) (k : ℕ) {E : Finset Site} (hf : SpinLocal E F) :
    pairing ν F (magnetic D (outside o k v)) - pairing ν F (magnetic D (outside o (2*k) v)) =
      pairing ν F (fun σ => magnetic D (outside o k v) σ -
        magnetic D (outside o (2*k) v) σ) := by
  have h := magnetic_local D o v (le_rfl : k ≤ k)
  have h' := magnetic_local D o v (le_rfl : 2*k ≤ 2*k)
  simp only [pairing,mul_sub]
  exact (integral_sub ((hf.product h).integrable ν.val) ((hf.product h').integrable ν.val)).symm

private theorem radial_power (ha : 0 < a) (hn : 0 < n) (hk : 0 < k) (e : ℝ) :
    ((n:ℝ)/k)^e * (a*k)^(9/4:ℝ) = (a*n)^e * (a*k)^(9/4-e) := by
  have hp : 0 < a*k := by positivity
  have he : (n:ℝ)/k * (a*k) = a*n := by field_simp
  rw [show (9/4:ℝ) = e + (9/4-e) by ring, Real.rpow_add hp, ← mul_assoc,
    ← Real.mul_rpow (by positivity) hp.le, he,add_sub_cancel]

theorem recover (h : Removal ν D s v a C) (hc : 0 < C) (ha : 0 < a)
    (he : 0 < e) (hu : e < 9/4) (hB : 0 ≤ B) (hn : 0 < n) (hs : s ≤ n)
    (hs' : a*n ≤ 1) {E : Finset Site} (hf : SpinLocal E F) (hr : Remote ν o n F e B) :
    |pairing ν F (magnetic D (outside o n v))| ≤ B*C*(a*n)^e * cost e := by
  apply dyadic (fun k => pairing ν F (magnetic D (outside o k v))) n hn ha
    (hs'.trans (by norm_num)) hu (by positivity)
  · intro k hk hk'
    have ht := hn.trans_le hk
    have hh : (n:ℝ)/k ≤ a*n := by
      rw [div_le_iff₀ (by positivity),mul_right_comm a]
      exact le_mul_of_one_le_left (by positivity) hk'.le
    refine (hr k hk (region D o k) (fun _ hx => (Finset.mem_filter.mp hx).2)
      _ (magnetic_local D o v le_rfl)).trans ?_
    rw [mul_right_comm B C]
    exact mul_le_mul (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) hh he.le) hB)
      (h.mass o k) (UniqueCFT.Report.Response.size_nonneg _ _) (by positivity)
  intro k hk hk'
  rw [pairing_step ν D o v k hf]
  refine (hr k hk (region D o k) (fun _ hx => (Finset.mem_filter.mp hx).2)
    _ (magnetic_step D o v k)).trans ?_
  refine (mul_le_mul_of_nonneg_left (h.step o k (hs.trans hk) hk') (by positivity)).trans_eq ?_
  rw [mul_mul_mul_comm,radial_power ha hn (hn.trans_le hk),← mul_assoc]

end StressTensor.Ward.Remainder
end
