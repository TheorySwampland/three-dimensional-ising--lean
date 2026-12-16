module

public import UniqueCFT.Lattice.Transfer.Annulus
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# A fixed positive radial gap gives both oriented reports

All lattice radii and centers are rounded only after choosing the
physical gap. No grid alignment of the center is required.
-/

@[expose] public section
noncomputable section

namespace UniqueCFT.Transfer

open MeasureTheory Filter Entropy Entropy.Kosaki QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory Sharp Narrow.Germ
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (latticeRadius translationSite norm_latticePoint_translationSite_sub_le)
open scoped Topology

variable {Ω Ξ : Type*} [MeasurableSpace Ω] [mΞ : MeasurableSpace Ξ]
    {P : Measure Ω} {Z : Ω → Ξ}
    {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {μ : FieldLaw} {K : CorrelationKernel} {σ : ℕ → Ω → SpinConfiguration}
    {A B : ℕ → Finset Site}

structure RadialGap (a : ℕ → ℝ) (A B : ℕ → Finset Site) where
  center : Position
  inner : ℝ
  outer : ℝ
  nonneg : 0 ≤ inner
  gap : inner < outer
  left : ∀ᶠ n in atTop, ∀ i ∈ A n, dist (latticePoint (a n) i) center ≤ inner
  right : ∀ᶠ n in atTop, ∀ j ∈ B n, outer ≤ dist (latticePoint (a n) j) center

def RadialGap.comp (g : RadialGap a A B) {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) :
    RadialGap (a ∘ k) (A ∘ k) (B ∘ k) where
  center := g.center
  inner := g.inner
  outer := g.outer
  nonneg := g.nonneg
  gap := g.gap
  left := hk.eventually g.left
  right := hk.eventually g.right

theorem rounded_center (ha : IsVanishingMesh a) (z : Position) :
    Tendsto (fun n => latticePoint (a n) (translationSite (a n) z)) atTop (𝓝 z) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) ?_ ha.2
  intro n
  rw [dist_eq_norm]
  exact norm_latticePoint_translationSite_sub_le (ha.1 n) z

theorem RadialGap.sensors (g : RadialGap a A B) (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hK : RepresentsSeparatedMoments μ K)
    (hw : TileWindows ν p a σ P (MeasurableSpace.comap Z mΞ) Set.univ) :
    ∃ c : CubicSeparation A B,
      (∀ ε : ℝ, 0 < ε → Nonempty (Sensor ν σ P Z A c.wall ε)) ∧
      (∀ ε : ℝ, 0 < ε → Nonempty (Sensor ν σ P Z B c.wall ε)) := by
  let q := (g.outer - g.inner) / 12
  let x := g.inner + q
  let y := g.outer - q
  have hq : 0 < q := div_pos (sub_pos.mpr g.gap) (by norm_num)
  have hx : 0 < x := add_pos_of_nonneg_of_pos g.nonneg hq
  have hgap : y - x = 10 * q := by unfold x y q; ring
  have hy : x < y := by linarith
  have hy' : 0 < y := hx.trans hy
  let o n := translationSite (a n) g.center
  let r n := ⌊x / a n⌋₊
  let R n := ⌊y / a n⌋₊
  let d n := ⌊(2*q) / a n⌋₊
  let w n := r n + 2 * d n
  have ho := rounded_center hμ.1 g.center
  have hr : Tendsto (fun n => a n * (r n : ℝ)) atTop (𝓝 x) :=
    tendsto_floor_distance hμ.1 hx tendsto_const_nhds
  have hR : Tendsto (fun n => a n * (R n : ℝ)) atTop (𝓝 y) :=
    tendsto_floor_distance hμ.1 hy' tendsto_const_nhds
  have hd : Tendsto (fun n => a n * (d n : ℝ)) atTop (𝓝 (2*q)) :=
    tendsto_floor_distance hμ.1 (by positivity) tendsto_const_nhds
  have hw' : Tendsto (fun n => a n * (w n : ℝ)) atTop (𝓝 (x + 2*(2*q))) := by
    simpa only [w, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_add,
      mul_left_comm (a _) (2 : ℝ)] using hr.add (hd.const_mul 2)
  have hp : 0 < q / 8 := by positivity
  have near : ∀ᶠ n in atTop, Report.Collar.Near (a n) (o n) (r n) (R n) (d n) g.center x y q := by
    filter_upwards [Metric.tendsto_nhds.mp ho _ hp, Metric.tendsto_nhds.mp hr _ hp,
      Metric.tendsto_nhds.mp hR _ hp, Metric.tendsto_nhds.mp hd _ hp]
      with n hn h₁ h₂ h₃
    rw [Real.dist_eq] at h₁ h₂ h₃
    exact ⟨hμ.1.1 n, hq, hgap, hn.le, h₁.le, h₂.le, h₃.le⟩
  have ha : ∀ᶠ n in atTop, ∀ i ∈ A n, latticeRadius (i - o n) ≤ r n := by
    filter_upwards [near, g.left] with n hn hl
    intro i hi
    apply (Nat.cast_le (α := ℝ)).mp
    apply (mul_le_mul_iff_right₀ hn.positive).mp
    have he : x = g.inner + q := rfl
    linarith only [he, hq, hl i hi, (abs_le.mp hn.inner).1, (abs_le.mp (hn.radial i)).1]
  have hb : ∀ᶠ n in atTop, ∀ j ∈ B n, R n ≤ latticeRadius (j - o n) := by
    filter_upwards [near, g.right] with n hn hl
    intro j hj
    apply (Nat.cast_le (α := ℝ)).mp
    apply (mul_le_mul_iff_right₀ hn.positive).mp
    have he : y = g.outer - q := rfl
    linarith only [he, hq, hl j hj, (abs_le.mp hn.outer).2, (abs_le.mp (hn.radial j)).2]
  obtain ⟨k, hk⟩ := exists_nat_gt ((y+q)/q)
  have hk' : 0 < k := Nat.cast_pos (α := ℝ) |>.mp (lt_trans (by positivity) hk)
  have hg : Tendsto d atTop atTop := by
    refine tendsto_atTop.mpr fun b => ?_
    filter_upwards [(Report.Collar.radius_atTop hμ.1 (by positivity) hd).eventually
      (eventually_ge_atTop (b : ℝ))] with n hn
    exact_mod_cast hn
  have hgeo : ∀ᶠ n in atTop, w n ≤ k * d n ∧
      (∀ i ∈ A n, latticeRadius (i - o n) + d n ≤ w n) ∧
      ∀ j ∈ B n, w n + d n ≤ latticeRadius (j - o n) := by
    filter_upwards [near, ha, hb] with n hn h₁ h₂
    have hf := hn.fits
    have hg := hn.aspect ((div_lt_iff₀ hq).mp hk).le
    unfold w
    exact ⟨by omega, fun i hi => by have := h₁ i hi; omega, fun j hj => by have := h₂ j hj; omega⟩
  let c : CubicSeparation A B := ⟨o, w, d, k, hk', hg, hgeo⟩
  have hwall (n : ℕ) (i : Site) (hi : i ∈ c.wall n) : latticeRadius (i-o n) = w n :=
    mem_shell.mp hi
  refine ⟨c, fun ε he => exists_sensor hμ hK hw ho hx.le (by linarith : x < x + 2 * (2*q))
    hr hw' ha (Eventually.of_forall fun n i hi => (hwall n i hi).ge) he, ?_⟩
  intro ε he
  exact (exists_sensor hμ hK hw ho (by positivity : 0 ≤ x + 2 * (2*q)) (by linarith)
    hw' hR (A := c.wall) (Eventually.of_forall fun n i hi => (hwall n i hi).le) hb he).map Sensor.symm

end UniqueCFT.Transfer
end
