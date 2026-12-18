module

public import StressTensor.PrimaryShift.Reading
public import StressTensor.Primary.Basic
import StressTensor.Contact.Test
import UniqueCFT.Lattice.Observation.CellSupport
import NonzeroQFT.AtlasUpperCubeGeometry

/-! Separate first the macroscopic exterior points from one another and
from the origin, then fit two smaller cubes around the magnetic pair.
The limits in the two radii are taken in that order. -/

@[expose] public section
noncomputable section
namespace StressTensor.PrimaryShift

open Filter QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open StressTensor.Joint
open scoped Topology

variable {k m b : ℕ} {a : ℕ → ℝ} {ρ d : ℝ} {u v : Point 2}
    {x : Config 2 k} {y : Config 2 m}

structure Outside (x : Config 2 k) (y : Config 2 m) (ρ : ℝ) : Prop where
  positive : 0 < ρ
  separate : IsSeparated x y
  distant : Apart (Sum.elim x y) ρ
  center : ∀ i, 2 * ρ < ‖Sum.elim x y i‖

theorem outside_exists (h : IsSeparated (Fin.cons (0 : Point 2) x) y) :
    ∃ ρ : ℝ, Outside x y ρ := by
  obtain ⟨hs,hx,hy⟩ := Conservation.head_separated_iff.mp h
  have hi : Function.Injective (Sum.elim x y) := Sum.elim_injective.mpr (separated_iff.mp hs)
  have hn (i) : Sum.elim x y i ≠ 0 := by cases i with
    | inl i => exact hx i
    | inr i => exact hy i
  have ht : Tendsto (fun t : ℝ => 2*t) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0)
      from nhdsWithin_le_nhds).const_mul (2 : ℝ)
  have he : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), Outside x y ρ := by
    filter_upwards [self_mem_nhdsWithin, eventually_apart hi,
      eventually_all.mpr fun i => ht.eventually_lt_const (norm_pos_iff.mpr (hn i))] with ρ hp hd hc
    exact ⟨hp, hs, hd, hc⟩
  exact he.exists

theorem round_tendsto (ha : IsVanishingMesh a) (u : Point 2) :
    Tendsto (fun n => latticePoint (a n) (roundSite (a n) u)) atTop (𝓝 u) := by
  have hm : Tendsto a atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ha.2, Eventually.of_forall ha.1⟩
  exact (sample_tendsto (x := ![u]) (p := sample ![u]) (fun _ hp => nearest _ hp) 0).comp hm

theorem round_norm (ha : IsVanishingMesh a) (u : Point 2) :
    Tendsto (fun n => a n * (latticeRadius (roundSite (a n) u) : ℝ)) atTop (𝓝 ‖u‖) :=
  (round_tendsto ha u).norm.congr (fun n => Contact.physical_norm (ha.1 n) _)

theorem Outside.spaced (h : Outside x y ρ) (ha : IsVanishingMesh a) :
    ∀ᶠ n in atTop, Spaced (sample x (a n)) (sample y (a n)) (layer ρ (a n)) := by
  let p := fun n => Sum.elim (sample x (a n)) (sample y (a n))
  have hm (i) : Tendsto (fun n => latticePoint (a n) (p n i)) atTop (𝓝 (Sum.elim x y i)) := by
    cases i with
    | inl i => exact round_tendsto ha (x i)
    | inr i => exact round_tendsto ha (y i)
  have hz (i) : ∀ᶠ n in atTop, 2 * layer ρ (a n) ≤ latticeRadius (p n i) := by
    filter_upwards [((layer_tendsto ha h.positive).const_mul 2).eventually_lt
      (hm i).norm (h.center i)] with n hn
    rw [Contact.physical_norm (ha.1 n), mul_left_comm] at hn
    exact_mod_cast ((mul_lt_mul_iff_right₀ (ha.1 n)).mp hn).le
  filter_upwards [layer_large ha h.positive, h.distant.eventually ha h.positive hm,
    eventually_all.mpr hz] with n hl hd hn
  exact ⟨hl,hd,hn⟩

structure Fits (u v : Point 2) (d : ℝ) : Prop where
  positive : 0 < d
  left : ‖u‖ < 3*d
  right : ‖v‖ < 3*d
  gap : 2*d < dist u v

theorem Fits.separated (h : Fits u v d) (ho : Outside x y ρ) (hd : 3*d < ρ) :
    IsSeparated x (Fin.cons u (Fin.cons v y)) := by
  have near {w : Point 2} (hw : ‖w‖ < 3*d) (i) : Sum.elim x y i ≠ w := by
    intro he
    have hz := ho.center i
    rw [he] at hz
    linarith only [hd, hw, hz, ho.positive]
  have huv : u ≠ v := dist_pos.mp ((mul_pos two_pos h.positive).trans h.gap)
  obtain ⟨hx,hy,hxy⟩ := separated_iff.mp ho.separate
  rw [separated_iff, Fin.cons_injective_iff, Fin.cons_injective_iff]
  refine ⟨hx, ⟨?_, ⟨?_,hy⟩⟩, ?_⟩
  · rintro ⟨j,hj⟩
    cases j using Fin.cases with
    | zero => exact huv.symm hj
    | succ j => exact near h.left (.inr j) hj
  · rintro ⟨j,hj⟩
    exact near h.right (.inr j) hj
  · intro i j
    cases j using Fin.cases with
    | zero => exact near h.left (.inl i)
    | succ j =>
      rw [Fin.cons_succ]
      cases j using Fin.cases with
      | zero => exact near h.right (.inl i)
      | succ j => exact hxy i j

theorem Fits.discrete (h : Fits u v d) (ha : IsVanishingMesh a)
    (hρ : 0 < ρ) (hd : (b:ℝ)*d < ρ) (N : ℕ) :
    ∀ᶠ n in atTop, N ≤ layer d (a n) ∧ b * layer d (a n) ≤ ⌊ρ / a n⌋₊ ∧
      latticeRadius (roundSite (a n) u) ≤ 3*layer d (a n) ∧
      latticeRadius (roundSite (a n) v) ≤ 3*layer d (a n) ∧
      2*layer d (a n) ≤ latticeRadius (roundSite (a n) u - roundSite (a n) v) := by
  have hR := UniqueCFT.tendsto_floor_distance ha hρ (v := fun _ => ρ) tendsto_const_nhds
  have hs := layer_tendsto ha h.positive
  have ht := ha.2.mul_const (N:ℝ)
  rw [zero_mul] at ht
  filter_upwards [ht.eventually_lt hs h.positive, (hs.const_mul (b:ℝ)).eventually_lt hR hd,
    (round_norm ha u).eventually_lt (hs.const_mul 3) h.left,
    (round_norm ha v).eventually_lt (hs.const_mul 3) h.right,
    (hs.const_mul 2).eventually_lt ((round_tendsto ha u).dist (round_tendsto ha v)) h.gap]
    with n hl hr hu hv hg
  rw [UniqueCFT.Observation.site_distance (ha.1 n), mul_left_comm] at hg
  rw [mul_left_comm] at hr
  rw [mul_left_comm] at hu hv
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact_mod_cast ((mul_lt_mul_iff_right₀ (ha.1 n)).mp hl).le
  · exact_mod_cast ((mul_lt_mul_iff_right₀ (ha.1 n)).mp hr).le
  · exact_mod_cast ((mul_lt_mul_iff_right₀ (ha.1 n)).mp hu).le
  · exact_mod_cast ((mul_lt_mul_iff_right₀ (ha.1 n)).mp hv).le
  · exact_mod_cast ((mul_lt_mul_iff_right₀ (ha.1 n)).mp hg).le

end StressTensor.PrimaryShift
end
