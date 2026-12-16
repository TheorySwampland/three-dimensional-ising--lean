module

public import UniqueCFT.Lattice.Report.Collar.Annulus
public import UniqueCFT.Lattice.Report.Collar.Separation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A common macroscopic clearance and a choice of arbitrarily thin
positive-width collars, even with moving integer radii. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Collar

open Filter QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

def Physical (a : ℕ → ℝ) (R : ℕ → ℕ) (x : ℝ) : Prop :=
  Tendsto (fun n => a n * (R n : ℝ)) atTop (𝓝 x)

variable {a : ℕ → ℝ} {R S : ℕ → ℕ} {x y : ℝ}

theorem Physical.add (h : Physical a R x) (g : Physical a S y) :
    Physical a (fun n => R n + S n) (x+y) := by
  unfold Physical at *
  simpa only [Nat.cast_add, mul_add] using h.add g

theorem Physical.nsmul (h : Physical a R x) (m : ℕ) :
    Physical a (fun n => m * R n) (m * x) := by
  unfold Physical at *
  simp only [Nat.cast_mul, mul_left_comm (a _)]
  exact h.const_mul _

theorem Physical.lt (h : Physical a R x) (g : Physical a S y) (ha : IsVanishingMesh a)
    (hxy : x < y) : ∀ᶠ n in atTop, R n < S n := by
  unfold Physical at *
  filter_upwards [h.eventually_lt g hxy] with n hn
  exact (Nat.cast_lt (α := ℝ)).mp ((mul_lt_mul_iff_right₀ (ha.1 n)).mp hn)

theorem Physical.sub (h : Physical a R x) (g : Physical a S y) (ha : IsVanishingMesh a)
    (hy : y < x) : Physical a (fun n => R n - S n) (x-y) := by
  have ht := g.lt h ha hy
  unfold Physical at *
  apply (h.sub g).congr'
  filter_upwards [ht] with n hn
  rw [Nat.cast_sub hn.le, mul_sub]

theorem Physical.diverges (h : Physical a R x) (ha : IsVanishingMesh a)
    (hx : 0 < x) : Tendsto R atTop atTop := by
  refine tendsto_atTop.mpr fun m => ?_
  filter_upwards [(radius_atTop ha hx h).eventually (eventually_ge_atTop (m : ℝ))] with n hn
  exact Nat.cast_le.mp hn

variable {U V J : ℕ → ℕ} {W : ℕ → Finset Site} {z : ℝ}

/-- The inner and outer records are box U and W minus box V. The host W
need only contain some fixed positive amount beyond the outer surface. -/
theorem physical_shell (ha : IsVanishingMesh a)
    (hx : 0 < x) (hy : x < y) (hz : y < z)
    (hu : Physical a U x) (hv : Physical a V y) (hj : Physical a J z)
    (hw : ∀ᶠ n in atTop, box (J n) ⊆ W n) :
    ∃ k : ℕ, ∀ N : ℕ, 1 ≤ N →
      ∃ (R r t : ℕ → ℕ) (x' y' : ℝ), x/2 < x' ∧ x' < x ∧ y < y' ∧ y' < z ∧
        Physical a r x' ∧ Physical a (fun n => V n + t n) y' ∧
        Tendsto R atTop atTop ∧ ∀ᶠ n in atTop, ∃ h : ℕ, r n + h = U n ∧
          Shell k N (R n) (r n) h (V n) (t n) (W n) := by
  let q := min x (min (y-x) (z-y)) / 16
  have hq : 0 < q := by
    unfold q
    exact div_pos (lt_min hx (lt_min (sub_pos.mpr hy) (sub_pos.mpr hz))) (by norm_num)
  have hxq : 16 * q ≤ x := by unfold q; linarith only [min_le_left x (min (y-x) (z-y))]
  have hyq : 16 * q ≤ y-x := by
    unfold q
    linarith only [(min_le_right x (min (y-x) (z-y))).trans (min_le_left _ _)]
  have hzq : 16 * q ≤ z-y := by
    unfold q
    linarith only [(min_le_right x (min (y-x) (z-y))).trans (min_le_right _ _)]
  obtain ⟨k,hk⟩ := exists_nat_gt (z/q)
  have hk' := (div_lt_iff₀ hq).mp hk
  let d n := ⌊q / a n⌋₊
  have hd : Physical a d q := tendsto_floor_distance ha hq tendsto_const_nhds
  refine ⟨k, ?_⟩
  intro N hn
  let u := q / (2 * N)
  have hn' : 1 ≤ (N : ℝ) := by exact_mod_cast hn
  have hu' : 0 < u := by unfold u; positivity
  have hnu : (N : ℝ) * u = q/2 := by
    have hn₀ : (N : ℝ) ≠ 0 := by linarith only [hn']
    unfold u
    field_simp
  have hqu : u ≤ q/2 := (le_mul_of_one_le_left hu'.le hn').trans_eq hnu
  let t n := ⌊u / a n⌋₊
  have ht : Physical a t u := tendsto_floor_distance ha hu' tendsto_const_nhds
  have hr := hu.sub ht ha (by linarith)
  refine ⟨d, _, t, x-u, y+u, by linarith, by linarith, by linarith, by linarith, hr, hv.add ht,
    hd.diverges ha hq, ?_⟩
  have hs := ht.lt hu ha (by linarith)
  have hb := (hd.nsmul 5).lt (hr.nsmul 2) ha (by norm_num; linarith)
  have hc := (hv.add ht).lt (hd.nsmul k) ha (by linarith)
  have hg := (hu.add (hd.nsmul 4)).lt hv ha (by norm_num; linarith)
  have hm := (ht.nsmul N).lt hd ha (by linarith)
  have hw' := ((hv.add ht).add (hd.nsmul 4)).lt hj ha (by norm_num; linarith)
  filter_upwards [hs, hb, hc, hg, hm, hw', hw] with n hn₁ hn₂ hn₃ hn₄ hn₅ hn₆ hn₇
  have he := Nat.sub_add_cancel hn₁.le
  have hm' : t n * N ≤ d n := by rw [mul_comm]; exact hn₅.le
  exact ⟨t n, he, hn₂.le, hn₃.le, by rw [he]; exact hn₄.le, hm', hm',
    (box_sub hn₆.le).trans hn₇⟩

end UniqueCFT.Report.Collar
end
