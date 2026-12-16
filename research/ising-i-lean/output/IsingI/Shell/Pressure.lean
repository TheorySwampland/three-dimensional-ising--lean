module

public import IsingI.Shell.Probe
public import IsingI.Wired.Local
import IsingI.WireBound.Geometry
import IsingI.Barrier.GridPatch
import IsingI.Wall.Basic

/-! Uniform interaction cost for a positive field supported beyond
the separator, under a pointwise linear-response bound there. -/

@[expose] public section
noncomputable section
namespace IsingI.Shell

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid BoxHit Filter
open Barrier WireBound

/-- A bound that is uniform over the test field and its outer radius. -/
def PressureCap (T : Finset Site) (o : Site) (r : ℕ) (t C q : ℝ) : Prop :=
  let J := Harnack.coupling (graph T)
  let H := boxField t T o r
  ∀ f : ↥T → ℝ, 0 ≤ f →
    (∀ i : ↥T, latticeRadius (i.val-o) ≤ 3*r → f i = 0) →
    (∀ i : ↥T, row J f i ≤ rowCost * q) →
    P J (H + f) - P J H - P J f ≤ C

/-- Magnetization at the separator before applying the test field. -/
theorem boundary_mean {T : Finset Site} {o : Site} {r : ℕ}
    (hr : 0 < r) {t : ℝ} (ht : 0 ≤ t) (i : ↥T) (hi : latticeRadius (i.val-o) = 3*r) :
    DSS.mean (Harnack.coupling (graph T)) (boxField t T o r) i ≤ wiredArm r := by
  apply mean_le_wiredArm T i r hr _ (boxField_nonneg ht _ _ _)
  intro j hj
  apply ite_eq_right
  intro hmem
  have hm := WireBound.mem_cube.mp hmem
  have hdist := WireBound.radius_triangle i.val j.val o
  rw [WireBound.radius_symm i.val j.val] at hdist
  omega

/-- After choosing the inner radius, all test fields with sufficiently
small response obey the same pressure cap on a common tail of volumes. -/
theorem pressure_cap (ν : CriticalState) (K : ℝ) (hK : 0 < K) :
    ∃ R : ℕ, ∃ C : ℝ, ∀ r ≥ R, wiredArm r ≤ K * Real.sqrt (density ν r) →
      ∀ (o : Site) (t : ℝ), 0 ≤ t →
        ∀ᶠ T : Finset Site in atTop, PressureCap T o r t C (Real.sqrt (density ν r)) := by
  have hA := rowCost_pos
  obtain ⟨R, L, C, hpatch⟩ := patch_grid ν (K + 2*rowCost) (by positivity)
  refine ⟨R+1, C, ?_⟩
  intro r hr hw o t ht
  filter_upwards [eventually_ge_atTop (translate o (box (L*r)))] with T hT
  intro f hf hv hrow
  refine hpatch r (by omega) T o hT (boxField t T o r) f (boxField_nonneg ht _ _ _) hf
    (fun i hi => ite_eq_right fun h => hi.not_ge (WireBound.mem_cube.mp h)) hv ?_
  intro i hi
  have hJ := Harnack.coupling_nonneg (graph T)
  have hu := (boundary_mean (r := r) (o := o) (by omega) ht i hi).trans hw
  have hm := (mean_le_row hJ hf i).trans (hrow i)
  exact (Wall.mean_add_le hJ (boxField t T o r) hf i).trans (by linarith only [hu, hm])

/-- A pressure cap forces an upper bound for the number of failed probes. -/
theorem PressureCap.count {T : Finset Site} {o : Site} {r n : ℕ} {t C q₀ q a ε : ℝ}
    {f : ↥T → ℝ} (h : PressureCap T o r t C q₀)
    (hb : Budget (Harnack.coupling (graph T)) (boxField t T o r)
      {i : ↥T | latticeRadius (i.val-o) ≤ 3*r} rowCost ε q₀ q n f)
    (hq₀ : 0 ≤ q₀) (hq : 0 ≤ q) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hsmall : 6 * rowCost * a ≤ ε) : (n : ℝ) * (a * ε / 2) ≤ C := by
  refine (hb.cross_lower (Harnack.coupling_nonneg _) ha hsmall).trans <|
    h (a • f) (fun i => mul_nonneg ha (hb.nonneg i)) ?_ ?_
  · intro i hi
    simp only [Pi.smul_apply, smul_eq_mul, hb.vanish i hi, mul_zero]
  · intro i
    have hrow : row (Harnack.coupling (graph T)) f i ≤ rowCost * q₀ :=
      (le_add_of_nonneg_right (mul_nonneg rowCost_pos.le hq)).trans (hb.response i)
    have hmul : row (Harnack.coupling (graph T)) (a • f) i =
        a * row (Harnack.coupling (graph T)) f i := by
      simp only [row, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
    exact hmul.le.trans ((mul_le_mul_of_nonneg_left hrow ha).trans
      (mul_le_of_le_one_left (mul_nonneg rowCost_pos.le hq₀) ha'))

end IsingI.Shell
end
